module

public import Core.Trusted.Instr
public import Mathlib.Data.Nat.Pairing

/-
  What the hardware and the host contribute. The rows here are the hardware assumptions a program selects; the
  further named assumptions of the platform and the host (coherent DMA, no undeclared bus master, an intact
  image, faults that miss the runtime's bookkeeping, the persistence domain, the host contract) are listed in
  the header of `Goal.Legs`, the one list of named assumptions. A hardware choice `Hw`
  fixes the durations of the instructions, which outside parties the hardware confines to the cells they hold
  (an IOMMU or the host's memory protection) and the hash function. Fairness of hardware and host is not a
  field: it is a property of a run (`FairRun`), and the progress leg ranges over fair runs only. A row of the
  catalogue is a named property of hardware choices; a program selects rows, and the goal assumes the
  selected rows of the one fixed catalogue `catalogue` defined here, with the named assumptions of `Goal.Legs`. The model of the language selects
  rows; it never writes one, and no goal theorem chooses its own catalogue.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- What an instruction shows the hardware before it executes: its address, the values of the registers,
    the memory address it accesses (zero when none) and the bases of the cells it names by handle (an erase,
    a comparison, a key, a nonce: their lines are what it touches). The duration may depend on all of it (a
    divider whose time depends on its operands, a predictor indexed by the address, a cache hit or miss). -/
structure View where
  pc : Nat
  reg : Reg → Nat
  addr : Nat
  bases : List Nat

/-- What an executed instruction shows the timing state: its address, the address it continues at (the
    outcome of a branch), the memory address it accesses (zero when none) and the registers before and
    after (the values it computes, loads and stores). Predictors, prefetchers that follow loaded values,
    store forwarding and value-dependent buffers may remember any of it. -/
structure Touch where
  pc : Nat
  next : Nat
  addr : Nat
  before : Reg → Nat
  after : Reg → Nat
  /-- The bases of the cells the instruction names by handle. -/
  bases : List Nat
  /-- The payload of the answer the instruction takes (zero for every other instruction): the host's work on
      an input may follow its value. -/
  taken : Nat

/-- A choice of the hardware and the host for a whole run. The microarchitectural state (caches, predictors,
    buffers) is a number per timing cell; every domain uses the timing cell `timingCell d`, so domains with the
    same cell share it and domains with different cells are partitioned. -/
structure Hw where
  /-- The duration of an instruction, given the state of the timing cell of the acting domain and what the
      instruction shows before it executes. -/
  dur : Instr → Nat → View → Nat
  /-- The timing cell of each domain. -/
  timingCell : Nat → Nat
  /-- How an instruction changes the state of the timing cell of its domain, given what it shows: caches,
      predictors and buffers may remember addresses, branch outcomes and values. -/
  touch : Nat → Instr → Touch → Nat
  /-- The time a clock of a domain that is not time-partitioned shows after the program's steps so far,
      each given by its context and duration: other software and the program's own contexts all delay it. -/
  wall : List (Nat × Nat) → Nat
  /-- The domains that are time-partitioned: their clock shows their own elapsed time, and no other domain
      delays them, so an observer sees their events at times that depend on their own durations only. -/
  isolated : Nat → Bool
  /-- The hash function the hardware computes (`hash` instruction). No row constrains it, but `CryptoOk`
      (required by `rowsHold`) assumes second-preimage resistance of it in both operands, on which the
      microcode unit and the TPM measurement chain rely. -/
  hash : Nat → Nat → Nat
  /-- The outside parties the hardware confines to the cells they hold. -/
  confined : Ctx → Bool
  /-- The memory may change a word by itself (radiation, row hammering, wear). It changes data: the code is
      fetched from the image, never from memory the program addresses (on A, B and S alike), and the goal
      assumes the platform keeps the image intact (read-only pages with error correction, or a verified load). -/
  faults : Bool
  /-- Registers and execution units may change a value by themselves (a flipped bit in a register or in
      the result of an instruction). A fault of the processor hits data only: the goal assumes of hardware
      whose processor faults that the instruction pointer, the flags and the fetched code keep their values (a
      skipped or redirected instruction is no fault it models, on A, B or S alike); a program that needs more
      selects the row `reliableCompute`, under which the processor does not fault at all, and S assumes that of
      every hardware (`Goal.CodeModel.hwOkS`). -/
  cpuFaults : Bool
  /-- The hardware or the host may stop the machine (a power loss, a reset, the host ending the program);
      the scheduler and the outside never can. -/
  crashes : Bool
  /-- A write becomes visible to every other context at once (multi-copy atomicity; x86 and Arm v8 for
      normal memory are; RISC-V's base model is not multi-copy atomic, its TSO is an optional extension). -/
  mca : Bool
  /-- The timing cells the outside shares (other software on the same core or cache): it may change their
      state at any time. -/
  outsideTouches : Nat → Bool
  /-- A fence stops transient execution along the path it lies on and ends the context's own bypass of its
      older stores: the target table emits a speculation barrier with every fence (`lfence` on x86, `sb` on Arm
      with FEAT_SB, `dsb sy; isb` on older Arm cores; RISC-V has no architectural barrier, so on an out-of-order
      RISC-V core the row `speculationBarrier` holds of no hardware). Without it a fence orders memory, and speculation runs past it. What other contexts sample from the
      buffers of the core no fence clears (`bufferSampling`): a buffer clear such as `verw` clears one core's
      buffers only, never the copies a sibling or another context holds. -/
  specBarrier : Bool
  /-- A load may run transiently past the context's own newer stores to the same word and see the value one of
      them overwrote (speculative store bypass), across a crash, until, where fences are speculation barriers, a
      fence of the context (on A and B; S lets a load bypass buffered stores whatever fences came before);
      hardware with the bypass switched off (row `dataIndependent`) does not. -/
  storeBypass : Bool := true
  /-- A transient load may take a value the buffers of the core still hold from any context's update (every
      class, including MSBDS, MFBDS, MLPDS, TAA, GDS, CacheOut/L1DES, SRBDS/CrossTalk, L1TF/Foreshadow, TSA-SQ,
      TSA-L1, RFDS, Zenbleed, LVI, stale MMIO data and stale data of another context), across a crash, and may
      take the word memory holds at any address (load-address and load-value prediction, as SLAP and FLOP on
      Apple cores); no fence ends it; hardware immune to every such class (row `bufferSamplingOff`) does not.
      Where speculation does not follow the code (`specFollowsCode`), a load may take the current word at any
      address also without it: another process reads through the host's speculation. -/
  bufferSampling : Bool := true
  /-- Speculation follows the code: a transient run starts where its context stands and is sent elsewhere only
      by mispredicting the direction of a conditional branch, or straight on past a jump (straight-line
      speculation stays): processors without phantom speculation, branch-type confusion or return-address
      injection (SRSO), with indirect-branch and return speculation restricted (eIBRS or IBPB, retpoline or IBT,
      RSB filling) and branch-history injection mitigated (BHI_DIS_S or a clearing sequence), for code with no
      indirect branch and no return, as the code of the language has none (row `speculationFollowsCode`; it does
      not hold of a processor with phantom speculation). Without it a run starts and goes anywhere, and a load
      may take the current word at any address (another process reads through the host's speculation). -/
  specFollowsCode : Bool := false
  /-- The keyed hash the hardware computes (`mac` instruction) of a key word and a data word. No row
      constrains it, but `CryptoOk` assumes of it, over the keys the store issues, that its value reveals
      nothing of the data to one who lacks the key, that it binds the datum (distinct data give distinct
      values at an issued key), and that a known datum and its value reveal neither the key nor the value
      at any other datum under that key. -/
  mac : Nat → Nat → Nat := fun _ _ => 0
  /-- The key store of the hardware: the key of the key cell at each base and generation, generated by the
      hardware at the cell's creation and held outside memory, so no program writes it and no access or
      system call reads it; a key cell created again at a base it had before gets its own key, after a crash too:
      the key store is volatile and a crash loses every key, the durable cell created again included (its words
      persist, its key does not). That the outside knows no such key, and that keys of distinct creations are
      independent, is part of the cryptographic assumption. -/
  keyOf : Nat → Nat → Nat := fun _ _ => 0
  /-- The host takes a send in time and footprint independent of its payload (the host contract states a
      blind path, `S.SysIO.blind`); a program's rows tie it to its contract (`Goal.CodeModel.rowsHold`). -/
  blindHost : Bool := false
  /-- The words of a page: an IOMMU and a host's memory protection map whole pages, so a party confined
      to a cell reaches every word of the pages the extent of the cell touches (`OnPages`). 512 words
      are 4 KiB; other machines map 16 KiB or 64 KiB pages (or finer protection), and the granule is a
      property of the platform, not a constant of the model. -/
  pageWords : Nat := 512
  /-- A device's write is visible to the processors at once, as a store is (coherent DMA); on a platform
      without it, a device's writes reach memory when the interconnect decides, and the program's outside
      writes through handles need not be the writes it reads back. -/
  dmaCoherent : Bool := true
  /-- Revoking a confined party's window (unmapping it) completes the invalidation of every device
      translation cache before any later access, so no stale translation reaches the cell again. -/
  iommuFlushOnRevoke : Bool := true
  /-- Eight aligned bytes persist atomically on power failure (ADR/eADR): a crash never tears a word
      between its old and new durable contents. -/
  persistAtomic8 : Bool := true

/-- The cryptographic hardness the goal assumes of the hardware's hash functions and key store, as a
    predicate on the hardware choice: the keyed hash reveals nothing of its data to one who lacks the key
    (perfect secrecy form: every output is reachable for every datum under some key), binds the datum
    (injective in the datum at every issued key: distinct data give distinct values, so a digest fixes
    what was hashed), and a known datum with its value determines neither the key nor the value at any
    other datum under that key (some other issued key agrees on the datum and differs on the other); the
    unkeyed hash has no second preimage (injective in both arguments); and distinct key cells hold
    distinct keys. -/
def Hw.CryptoOk (h : Hw) : Prop :=
  (∀ d₁ d₂ b g, ∃ b' g', h.mac (h.keyOf b' g') d₁ = h.mac (h.keyOf b g) d₂) ∧
    (∀ a b a' b', h.hash a b = h.hash a' b' → a = a' ∧ b = b') ∧
    (∀ b g d d', h.mac (h.keyOf b g) d = h.mac (h.keyOf b g) d' → d = d') ∧
    (∀ b g d, ∃ b' g', h.keyOf b' g' ≠ h.keyOf b g ∧
      h.mac (h.keyOf b' g') d = h.mac (h.keyOf b g) d) ∧
    (∀ b g b' g', h.keyOf b g = h.keyOf b' g' → b = b' ∧ g = g') ∧
    (∀ b g d d', d ≠ d' → ∃ b'' g'',
      h.mac (h.keyOf b'' g'') d = h.mac (h.keyOf b g) d ∧
      h.mac (h.keyOf b'' g'') d' ≠ h.mac (h.keyOf b g) d')

/-- The platform assumptions the goal makes of the hardware choice beyond `CryptoOk`: a page is a power
    of two words, every instruction takes positive time, the unshared clock starts at zero and advances by
    every appended duration, devices write coherently with the revocation of their translations flushing
    every cache, and eight aligned bytes persist atomically. Beyond any predicate on `Hw` the platform
    also owes what the legs' header lists (the host's behaviour, no undeclared bus master, no physical
    observation): among these, the rows that partition timing hold only where the shared memory
    controller, its DRAM banks and the interconnect are partitioned in time as well (and a timing flush
    only where shared timing state is partitioned or held still), and the random source the probabilistic
    legs draw from is fresh and independent — instantiation duties of the platform, named here rather than
    modelled. `CryptoOk` is an idealisation over unbounded words (its injectivities, its perfect-secrecy
    reachability and its key uniqueness alike); a realising hash and mac must be collision-resistant and
    unforgeable at their uses (the microcode digest, the TPM measurement chain, the mac's datum binding). -/
def Hw.PlatformOk (h : Hw) : Prop :=
  h.CryptoOk ∧ (∃ k, h.pageWords = 2 ^ k) ∧ (∀ ins w v, 0 < h.dur ins w v) ∧
    h.wall [] = 0 ∧ (∀ tl x, h.wall tl + x.2 ≤ h.wall (tl ++ [x])) ∧
    h.dmaCoherent = true ∧ h.iommuFlushOnRevoke = true ∧ h.persistAtomic8 = true

/-- The platform premise bundle holds jointly: the `CryptoOk` witness at a 512-word page, unit durations
    and the summed timeline as its clock. -/
theorem Hw.PlatformOk_erfuellbar : ∃ h : Hw, h.PlatformOk := by
  obtain ⟨h, hh⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨{ h with pageWords := 512, dur := (fun _ _ _ => 1), wall := (fun tl => tl.foldl (fun acc p => acc + p.2) 0),
            dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true },
    hh, ⟨9, by decide⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
  intro tl x
  show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
  rw [List.foldl_append]
  exact Nat.le_refl _

/-- The cryptographic premise bundle holds jointly: pairing as hash and key store (a key's number read as
    the triple of its two unpaired parts), with the keyed hash `pair (a ^^^ d) (b ^^^ (c * d))` of the
    triple `(a, b, c)` the key number decodes to, satisfies every clause of `CryptoOk`. -/
theorem Hw.CryptoOk_erfuellbar : ∃ h : Hw, h.CryptoOk := by
  refine ⟨{ dur := fun _ _ _ => 0, timingCell := fun _ => 0, touch := fun _ _ _ => 0, wall := fun _ => 0,
            isolated := fun _ => false, hash := Nat.pair, confined := fun _ => false, faults := false,
            cpuFaults := false, crashes := false, mca := false, outsideTouches := fun _ => true,
            specBarrier := false,
            mac := fun k d => Nat.pair ((Nat.unpair k).1 ^^^ d)
              (((Nat.unpair (Nat.unpair k).2).1) ^^^ (((Nat.unpair (Nat.unpair k).2).2) * d)),
            keyOf := Nat.pair }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- perfect secrecy: reach the target output at `d₁` under a key with third component `0`
    intro d₁ d₂ b g
    obtain ⟨a0, b0, c0, hK0⟩ : ∃ a0 b0 c0, Nat.pair b g = Nat.pair a0 (Nat.pair b0 c0) :=
      ⟨(Nat.unpair (Nat.pair b g)).1, (Nat.unpair (Nat.unpair (Nat.pair b g)).2).1,
       (Nat.unpair (Nat.unpair (Nat.pair b g)).2).2, by simp [Nat.pair_unpair]⟩
    refine ⟨(Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁) (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).1,
      (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁) (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).2, ?_⟩
    have hgoal : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).1 (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).2)).1 ^^^ d₁)
        ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).1 (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).2)).2).1) ^^^
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).1 (Nat.unpair (Nat.pair (a0 ^^^ d₂ ^^^ d₁)
          (Nat.pair (b0 ^^^ (c0 * d₂)) 0))).2)).2).2) * d₁))
        = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d₂)
          ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d₂))) := by
      rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
      simp only [Nat.unpair_pair]
      simp [Nat.xor_assoc]
    exact hgoal
  · intro a b a' b' h
    have h2 : Nat.pair a b = Nat.pair a' b' := h
    exact Nat.pair_eq_pair.mp h2
  · intro b g d d' h
    have hpair : Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d)
        ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))
        = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d')
        ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d')) := h
    have h1 : ((Nat.unpair (Nat.pair b g)).1) ^^^ d = ((Nat.unpair (Nat.pair b g)).1) ^^^ d' :=
      (Nat.pair_eq_pair.mp hpair).1
    have key : ∀ x : Nat, ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ x) = x := by
      intro x
      simp [← Nat.xor_assoc]
    calc d = ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ d) := (key d).symm
      _ = ((Nat.unpair (Nat.pair b g)).1) ^^^ (((Nat.unpair (Nat.pair b g)).1) ^^^ d') := by rw [h1]
      _ = d' := key d'
  · intro b g d
    obtain ⟨a0, b0, c0, hK0⟩ : ∃ a0 b0 c0, Nat.pair b g = Nat.pair a0 (Nat.pair b0 c0) :=
      ⟨(Nat.unpair (Nat.pair b g)).1, (Nat.unpair (Nat.unpair (Nat.pair b g)).2).1,
       (Nat.unpair (Nat.unpair (Nat.pair b g)).2).2, by simp [Nat.pair_unpair]⟩
    by_cases hc0 : c0 = 0
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2, ?_, ?_⟩
      · have hne : Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2 ≠ Nat.pair b g := by
          rw [Nat.pair_unpair, hK0]
          intro hEq
          have h3 := (Nat.pair_eq_pair.mp hEq).2
          have h4 := (Nat.pair_eq_pair.mp h3).2
          rw [hc0] at h4
          exact Nat.one_ne_zero h4
        exact hne
      · have hgoal : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).1) ^^^ d)
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).2) * d))
          = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d)
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          rw [hc0]
          simp [Nat.xor_assoc]
        exact hgoal
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2, ?_, ?_⟩
      · have hne : Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2 ≠ Nat.pair b g := by
          rw [Nat.pair_unpair, hK0]
          intro hEq
          have h3 := (Nat.pair_eq_pair.mp hEq).2
          have h4 := (Nat.pair_eq_pair.mp h3).2
          exact hc0 h4.symm
        exact hne
      · have hgoal : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).1) ^^^ d)
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).2) * d))
          = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d)
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          simp
        exact hgoal
  · intro b g b' g' h
    have h2 : Nat.pair b g = Nat.pair b' g' := h
    exact Nat.pair_eq_pair.mp h2
  · intro b g d d' hd
    obtain ⟨a0, b0, c0, hK0⟩ : ∃ a0 b0 c0, Nat.pair b g = Nat.pair a0 (Nat.pair b0 c0) :=
      ⟨(Nat.unpair (Nat.pair b g)).1, (Nat.unpair (Nat.unpair (Nat.pair b g)).2).1,
       (Nat.unpair (Nat.unpair (Nat.pair b g)).2).2, by simp [Nat.pair_unpair]⟩
    by_cases hc0 : c0 = 0
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2, ?_, ?_⟩
      · have hgoal : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).1) ^^^ d)
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).2) * d))
          = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d)
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          rw [hc0]
          simp [Nat.xor_assoc]
        exact hgoal
      · have hne : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).1) ^^^ d')
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ d) 1))).2)).2).2) * d'))
          ≠ Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d')
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d'))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          rw [hc0]
          intro hEq
          have hsnd := (Nat.pair_eq_pair.mp hEq).2
          simp only [Nat.zero_mul, Nat.xor_zero] at hsnd
          apply hd
          have h0 : d ^^^ d' = 0 := by
            have htmp := congrArg (fun t => b0 ^^^ t) hsnd
            simp [← Nat.xor_assoc] at htmp
            exact htmp
          calc d = (d ^^^ d') ^^^ d' := by simp [Nat.xor_assoc]
            _ = d' := by rw [h0]; simp
        exact hne
    · refine ⟨(Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1,
        (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2, ?_, ?_⟩
      · have hgoal : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).1) ^^^ d)
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).2) * d))
          = Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d)
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          simp
        exact hgoal
      · have hne : Nat.pair (((Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).1) ^^^ d')
          ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).1) ^^^
            ((((Nat.unpair (Nat.unpair (Nat.pair (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).1
            (Nat.unpair (Nat.pair a0 (Nat.pair (b0 ^^^ (c0 * d)) 0))).2)).2).2) * d'))
          ≠ Nat.pair (((Nat.unpair (Nat.pair b g)).1) ^^^ d')
            ((((Nat.unpair (Nat.unpair (Nat.pair b g)).2).1) ^^^ (((Nat.unpair (Nat.unpair (Nat.pair b g)).2).2) * d'))) := by
          rw [Nat.pair_unpair, Nat.unpair_pair, Nat.unpair_pair, hK0]
          simp only [Nat.unpair_pair]
          intro hEq
          have hsnd := (Nat.pair_eq_pair.mp hEq).2
          simp only [Nat.zero_mul, Nat.xor_zero] at hsnd
          apply hd
          have hmul : c0 * d = c0 * d' := by
            have htmp := congrArg (fun t => b0 ^^^ t) hsnd
            simp [← Nat.xor_assoc] at htmp
            exact htmp
          exact mul_left_cancel₀ hc0 hmul
        exact hne

/-- A row of the catalogue: a named property of hardware choices. -/
structure Row where
  name : String
  holds : Hw → Prop

/-- The word `l` lies on a page that the extent of `size` words at `base` touches, on hardware `h` with
    its page size in words. -/
def OnPages (h : Hw) (base size l : Nat) : Prop :=
  base / h.pageWords * h.pageWords ≤ l ∧ l < (base + size + h.pageWords - 1) / h.pageWords * h.pageWords

/-- The words an allocation clears, read from the view (zero for every other instruction). -/
def allocWords (ins : Instr) (v : View) : Nat := match ins with
  | .alloc _ sz .. => v.reg sz
  | .allocS _ _ sz .. => v.reg sz
  | _ => 0

/-- The one catalogue of rows. Row `i` is read as `i = 16 * arg + kind`: kind 0 confines the outside
    party `arg` to the pages of the cells it holds (an IOMMU or the host's memory protection, which map whole
    pages, `OnPages`), until the program revokes the cell (the unmapping and the invalidation of the
    translation complete before the revocation does: the device's own translation cache, as PCIe ATS keeps
    one, is invalidated and the writes the IOMMU translated before are drained, which stock VFIO does not do);
    kind 1 makes the clock of domain `arg` show its own elapsed time; kind 2 gives domain `arg` a timing cell
    that no other domain and not the outside uses (rows 1 and 2 hold only of hardware whose shared memory
    controller, DRAM banks and interconnect are partitioned in time too, as row 14 names); kind 3 is reliable memory under a named defence (error correction, refresh
    against row hammering): memory holds what was written; kind 4 bounds the duration of every instruction by
    `arg`, that of an allocation by `arg` per word it clears (a worst-case execution time; an erasure, a
    persist or a revocation of a large cell acts on all of it, so the row holds only of hardware that does
    that within `arg` too, and a send or a take only with a host of bounded latency; a bound of zero would describe only hardware whose instructions take no
    time, which no processor is, so it holds of no hardware); kind 5 is timing independent of values (data-independent timing
    with store bypass, predictive store forwarding and value-following prefetch switched off, at a frequency
    that does not follow the data: a fixed clock, so no power-dependent frequency scaling shows a Hamming
    weight): durations and the timing
    state depend on instruction and memory addresses, the cells an instruction names and branch outcomes
    only, never on the values of registers, except for division and remainder, which no processor's mode makes
    data-independent, an unkeyed hash, whose operands every processor may let its time follow, a send to and a
    take from a host whose path is not blind (`Hw.blindHost`; to a blind host only the payload of a send is
    exempt, every other register may still show in its time), and allocation, whose clearing takes time by its
    size (the row leaves the time of each of these free to follow every register: a program under the row holds
    no secret in a register at such an instruction that it must keep from the timing); where the
    core samples its buffers the timing state may still show values; kind 6 makes
    every constant-time comparison take exactly `arg`, never zero; kind 7 is reliable registers and execution units under
    a named defence (lockstep cores, hardened logic); kind 8 is a machine that never stops by itself
    (uninterrupted power, a host that never ends the program); kind 9 is multi-copy-atomic hardware; kind 10
    is a speculation barrier with every fence (on AMD only where `lfence` is made dispatch-serialising, MSR
    `C001_1029` bit 1, as Linux sets it; no out-of-order RISC-V core has one, so a program that needs the row,
    every program with a key among them, cannot be deployed there); kind 11 persists eight aligned bytes
    atomically on power failure (ADR/eADR); kind 13 writes coherently from devices with every revocation
    flushing the device translation caches;
    kind 12 is speculation that follows the code (transient runs start where their context stands and leave
    it only by a mispredicted conditional branch or straight on past a jump, on processors without phantom
    speculation, branch-type confusion or SRSO, and with a host that mitigates its own branch-target and return
    speculation on every entry, IBPB or a safe return, BHI_DIS_S, eIBRS: otherwise another process reads the
    program's pages through the host's speculation); kind 14 is a timing flush (`flushTiming` leaves the timing
    cell in one state, whatever it held and whatever the instruction shows, and takes one duration: a flush of
    every cache, predictor, TLB and buffer of the core padded to its worst case). It holds only of hardware whose
    timing cells are state of one core: every state shared between cores (the last-level cache, DRAM row
    buffers, frequency scaling) is partitioned between the domains or held still (row `partitioned`, cache
    colouring, fixed frequency), since no flush of a core resets it; RISC-V, without a standard flush, has no
    such row; kind 15 is hardware on which no context reads another's data transiently from the core: immune to
    every class of such reading, including every buffer-sampling class (MSBDS, MFBDS, MLPDS, TAA, GDS, stale
    MMIO data, CacheOut/L1DES, SRBDS/CrossTalk where a key store or a random source uses the shared staging
    buffer), cache-tag based forwarding (L1TF/Foreshadow), the transient scheduler attacks of AMD (TSA-SQ,
    TSA-L1), register-file leaks (RFDS, Zenbleed), load value injection (LVI), load-address and load-value
    prediction (SLAP, FLOP) and forwarding stale data of another context. -/
def catalogue (i : Nat) : Row :=
  match i % 16 with
  | 0 => ⟨"confined", fun h => h.confined (i / 16) = true ∧ h.pageWords ≠ 0⟩
  | 1 => ⟨"isolated", fun h => h.isolated (i / 16) = true⟩
  | 2 => ⟨"partitioned", fun h => (∀ d, d ≠ i / 16 → h.timingCell d ≠ h.timingCell (i / 16)) ∧
      h.outsideTouches (h.timingCell (i / 16)) = false⟩
  | 3 => ⟨"reliable", fun h => h.faults = false⟩
  | 4 => ⟨"bounded", fun h => 0 < i / 16 ∧ ∀ ins w v, h.dur ins w v ≤ i / 16 * (1 + allocWords ins v)⟩
  | 5 => ⟨"dataIndependent", fun h =>
      ((∀ ins w v v', (∀ o r a b, ins = .arith o r a b → o ≠ .div ∧ o ≠ .mod) →
        (∀ k sz lb kd pu ly ex, ins ≠ .alloc k sz lb kd pu ly ex) → (∀ k st sz lb kd pu ly ex, ins ≠ .allocS k st sz lb kd pu ly ex) → (∀ r a b, ins ≠ .hash r a b) →
        (∀ q pl lb ch rel au, ins = .send q pl lb ch rel au → h.blindHost = true ∧ ∀ r, r ≠ pl → v.reg r = v'.reg r) →
        (∀ m q, ins = .take m q → h.blindHost = true ∧ v.reg q = v'.reg q) → v.pc = v'.pc → v.addr = v'.addr →
        v.bases = v'.bases → h.dur ins w v = h.dur ins w v')) ∧
      (h.bufferSampling = false → ∀ ins w t t', (∀ o r a b, ins = .arith o r a b → o ≠ .div ∧ o ≠ .mod) →
        (∀ k sz lb kd pu ly ex, ins ≠ .alloc k sz lb kd pu ly ex) → (∀ k st sz lb kd pu ly ex, ins ≠ .allocS k st sz lb kd pu ly ex) → (∀ r a b, ins ≠ .hash r a b) →
        (∀ q pl lb ch rel au, ins = .send q pl lb ch rel au →
          h.blindHost = true ∧ ∀ r, r ≠ pl → t.before r = t'.before r) →
        (∀ m q, ins = .take m q → h.blindHost = true ∧ t.before q = t'.before q) →
        t.pc = t'.pc → t.next = t'.next → t.addr = t'.addr → t.bases = t'.bases → h.touch w ins t = h.touch w ins t') ∧
      h.storeBypass = false⟩
  | 6 => ⟨"compare", fun h => 0 < i / 16 ∧ ∀ r a b w v, h.dur (.ctEq r a b) w v = i / 16⟩
  | 7 => ⟨"reliableCompute", fun h => h.cpuFaults = false⟩
  | 8 => ⟨"noCrash", fun h => h.crashes = false⟩
  | 9 => ⟨"multiCopyAtomic", fun h => h.mca = true⟩
  | 10 => ⟨"speculationBarrier", fun h => h.specBarrier = true⟩
  | 11 => ⟨"persistAtomic", fun h => h.persistAtomic8 = true⟩
  | 12 => ⟨"speculationFollowsCode", fun h => h.specFollowsCode = true⟩
  | 13 => ⟨"dmaCoherent", fun h => h.dmaCoherent = true ∧ h.iommuFlushOnRevoke = true⟩
  | 14 => ⟨"timingFlush", fun h => (∀ w w' t t', h.touch w .flushTiming t = h.touch w' .flushTiming t') ∧
      ∀ w w' v v', h.dur .flushTiming w v = h.dur .flushTiming w' v'⟩
  | 15 => ⟨"bufferSamplingOff", fun h => h.bufferSampling = false⟩
  | _ => ⟨"none", fun _ => False⟩

end Gabbro.Core.Ref
