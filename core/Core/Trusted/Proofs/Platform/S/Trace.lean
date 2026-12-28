module

public import Core.Trusted.Platform.S.Trace
public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Proofs.Platform.S.Satisfiable.Satisfiable
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.S

/-- An ending step lies in the trace: `ends` at `i` already bounds `i`, so a `Fin`-indexed form would
    add nothing; thread indices stay `Nat`, threads being an unbounded slot map. -/
theorem STrace.ends_lt {tr : STrace} {i k : Nat} (h : tr.ends i k) : i < tr.length := by
  have hi : ∃ s e, tr[i]? = some (s, e) := by
    rcases h with ⟨s, _, _, _, _, _, hi, -, -⟩ | ⟨s, _, hi, -, -⟩ | ⟨s, _, hi, -, -⟩
    · exact ⟨s, _, hi⟩
    · exact ⟨s, _, hi⟩
    · exact ⟨s, _, hi⟩
  obtain ⟨_, _, hi⟩ := hi
  by_contra hc
  have hge : tr.length ≤ i := by omega
  rw [List.getElem?_eq_none_iff.mpr hge] at hi
  cases hi

/-- The thread of the wrap witness trace: key region at `4096` of `8` bytes, destination region at `8192`
    of `8` bytes. -/
def witWrapThread : Thread where
  rip := 0
  reg := fun q => if q = .rdi then 4096 else if q = .rsi then 8 else if q = .rdx then 8192
    else if q = .rcx then 8 else if q = .rbx then 8192 else 0
  flags := ⟨false, false, false, false, false, false⟩
  buf := []
  done := false
  entry := 0

/-- A state of the wrap witness trace: thread `0` as above, at the given `rip`, zero memory. -/
def witWrapState (rip : Nat) : SState where
  threads := fun j => if j = 0 then some { witWrapThread with rip := rip } else none
  mem := fun _ => 0
  durable := fun _ => 0
  hist := []
  stopping := []

/-- The image of the wrap witness trace: an allocation of the key region (kind `1`) at `0`, of the
    destination region at `1`, a wrap of the key into the destination word at `2`, a store overwriting
    that word at `3`, and a load of it at `4`. -/
def witWrapImg : SImage where
  code := fun a => if a = 0 then some (.movRI .rax 0) else if a = 1 then some (.movRI .rax 0)
    else if a = 2 then some (.movRI .rax 0) else if a = 3 then some (.store ⟨.rbx, 0⟩ .rax)
    else if a = 4 then some (.load .rax ⟨.rbx, 0⟩) else none
  ann := fun a => if a = 0 then some (.alloc .rdi .rsi 0 1 0)
    else if a = 1 then some (.alloc .rdx .rcx 0 0 0)
    else if a = 2 then some (.wrap .rdi .rdx) else none
  decl :=
    { ctxOf := fun _ => some 0, outside := fun _ => false, domain0 := fun _ => 0, level := fun _ => 0,
      clearance := fun _ => 0, memLimit := fun _ => none, budget := fun _ => none, share := fun _ => none,
      holdLimit := fun _ => none, reach := fun _ => none, release := fun _ _ => false,
      protocol := fun _ => none, session := fun _ => none, ctDuration := none, recover := fun _ => false,
      deterministic := false, faults := none, items := fun _ => false, random := fun _ => [], ends := [],
      terminates := fun _ => false, expected := fun _ => none, privacy := fun _ => none,
      guess := fun _ => none, qlabel := fun _ => 0, durable := none }
  io := genericContract.io

/-- The wrap witness trace: the two allocations, the wrap, its overwriting store, and the load. -/
def witWrapTrace : STrace :=
  [(witWrapState 0, .exec 0 0), (witWrapState 1, .exec 0 1), (witWrapState 2, .exec 0 2),
    (witWrapState 3, .exec 0 3), (witWrapState 4, .exec 0 4)]

/-- Satisfiable: `CryptoHygiene` holds on a trace where a wrap's destination word is overwritten by the
    thread's own store after the wrap and only then read back — the store at step `3` heals the wrap at
    step `2` for the load at step `4` (`WrapHealed` with the wrap step `2`, whose own drain would not
    count). No access reaches the key region, no other operation reads the destination back first. -/
theorem cryptoHygiene_wrap_erfuellbar : ∃ img tr, CryptoHygiene tr img ∧
    ∃ i key dest j m, tr.op img i = some (.wrap key dest) ∧ i < m ∧ m < j ∧
      WrapHealed tr img i m dest (some 0) ∧ key = 4096 ∧ dest = 8192 := by
  have hlen : witWrapTrace.length = 5 := rfl
  have hs0 : witWrapTrace[0]? = some (witWrapState 0, SEv.exec 0 0) := rfl
  have hs1 : witWrapTrace[1]? = some (witWrapState 1, SEv.exec 0 1) := rfl
  have hs2 : witWrapTrace[2]? = some (witWrapState 2, SEv.exec 0 2) := rfl
  have hs3 : witWrapTrace[3]? = some (witWrapState 3, SEv.exec 0 3) := rfl
  have hs4 : witWrapTrace[4]? = some (witWrapState 4, SEv.exec 0 4) := rfl
  have hevent : ∀ {i : Nat} {s : SState} {e : SEv}, witWrapTrace[i]? = some (s, e) →
      i < 5 ∧ s = witWrapState i ∧ e = .exec 0 i := by
    intro i s e h
    have hi : i < 5 := by
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      rwa [hlen] at hlt
    interval_cases i
    · rw [hs0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, h.1.symm, h.2.symm⟩
    · rw [hs1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, h.1.symm, h.2.symm⟩
    · rw [hs2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, h.1.symm, h.2.symm⟩
    · rw [hs3] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, h.1.symm, h.2.symm⟩
    · rw [hs4] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨by omega, h.1.symm, h.2.symm⟩
  have hcrash : ∀ a b, ¬ CrashBetween witWrapTrace a b := by
    rintro a b ⟨k, s, -, -, h⟩
    obtain ⟨-, -, he⟩ := hevent h
    cases he
  have hop0 : witWrapTrace.op witWrapImg 0 = some (.alloc 4096 8 0 1 0 [(0, 8)]) := rfl
  have hop1 : witWrapTrace.op witWrapImg 1 = some (.alloc 8192 8 0 0 0 [(0, 8)]) := rfl
  have hop2 : witWrapTrace.op witWrapImg 2 = some (.wrap 4096 8192) := rfl
  have hop3 : witWrapTrace.op witWrapImg 3 = none := rfl
  have hop4 : witWrapTrace.op witWrapImg 4 = none := rfl
  have hopnone : ∀ {i : Nat}, ¬ i < 5 → witWrapTrace.op witWrapImg i = none := by
    intro i hi
    have hn : witWrapTrace[i]? = none := List.getElem?_eq_none (by omega)
    simp only [STrace.op, hn]
  have hopwrap : ∀ {i k d : Nat}, witWrapTrace.op witWrapImg i = some (.wrap k d) →
      i = 2 ∧ k = 4096 ∧ d = 8192 := by
    intro i k d h
    by_cases hi : i < 5
    · interval_cases i
      · rw [hop0] at h; cases h
      · rw [hop1] at h; cases h
      · rw [hop2] at h
        simp only [Option.some.injEq, SOpV.wrap.injEq] at h
        exact ⟨rfl, h.1.symm, h.2.symm⟩
      · rw [hop3] at h; cases h
      · rw [hop4] at h; cases h
    · rw [hopnone hi] at h; cases h
  have hopalloc : ∀ {i b s l kd p : Nat} {ly : List (Nat × Nat)},
      witWrapTrace.op witWrapImg i = some (.alloc b s l kd p ly) →
      (i = 0 ∧ b = 4096 ∧ s = 8 ∧ kd = 1) ∨ (i = 1 ∧ b = 8192 ∧ s = 8 ∧ kd = 0) := by
    intro i b s l kd p ly h
    by_cases hi : i < 5
    · interval_cases i
      · rw [hop0] at h
        simp only [Option.some.injEq, SOpV.alloc.injEq] at h
        exact Or.inl ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.2.1.symm⟩
      · rw [hop1] at h
        simp only [Option.some.injEq, SOpV.alloc.injEq] at h
        exact Or.inr ⟨rfl, h.1.symm, h.2.1.symm, h.2.2.2.1.symm⟩
      · rw [hop2] at h; cases h
      · rw [hop3] at h; cases h
      · rw [hop4] at h; cases h
    · rw [hopnone hi] at h; cases h
  have hopnotcrypto : ∀ {i k p : Nat} {n : Option Nat},
      witWrapTrace.op witWrapImg i ≠ some (.crypto k n p) := by
    intro i k n p h
    by_cases hi : i < 5
    · interval_cases i
      · rw [hop0] at h; cases h
      · rw [hop1] at h; cases h
      · rw [hop2] at h; cases h
      · rw [hop3] at h; cases h
      · rw [hop4] at h; cases h
    · rw [hopnone hi] at h; cases h
  have hthread : ∀ {i : Nat}, i < 5 → witWrapTrace.thread i = some 0 := by
    intro i hi
    interval_cases i <;> rfl
  have hendsNever : ∀ f b, ¬ EndsRegion witWrapTrace witWrapImg f b := by
    intro f b h
    rcases h with ⟨r, hh⟩ | hh | hh
    · by_cases hf : f < 5
      · interval_cases f
        · rw [hop0] at hh; cases hh
        · rw [hop1] at hh; cases hh
        · rw [hop2] at hh; cases hh
        · rw [hop3] at hh; cases hh
        · rw [hop4] at hh; cases hh
      · rw [hopnone hf] at hh; cases hh
    all_goals
      by_cases hf : f < 5
      · interval_cases f
        · rw [hop0] at hh; cases hh
        · rw [hop1] at hh; cases hh
        · rw [hop2] at hh; cases hh
        · rw [hop3] at hh; cases hh
        · rw [hop4] at hh; cases hh
      · rw [hopnone hf] at hh; cases hh
  have hb : ∀ {x y : Nat}, x < y → y < 5 → SHb witWrapTrace witWrapImg x y :=
    fun hxy hy => SHb.po hxy (hthread (by omega)) (hthread hy) (hcrash _ _)
  have halloc0 : Allocates witWrapTrace witWrapImg 0 4096 8 0 := ⟨1, 0, [(0, 8)], hop0⟩
  have halloc1 : Allocates witWrapTrace witWrapImg 1 8192 8 0 := ⟨0, 0, [(0, 8)], hop1⟩
  have hlive0 : ∀ {i : Nat}, 0 < i → i ≤ 4 → LiveAt witWrapTrace witWrapImg 0 i := by
    intro i h1 h2
    refine ⟨4096, 8, 0, halloc0, hb h1 (by omega), hcrash _ _, ?_⟩
    intro f _ hend _
    exact (hendsNever f 4096 hend).elim
  have hlive1 : ∀ {i : Nat}, 1 < i → i ≤ 4 → LiveAt witWrapTrace witWrapImg 1 i := by
    intro i h1 h2
    refine ⟨8192, 8, 0, halloc1, hb h1 (by omega), hcrash _ _, ?_⟩
    intro f _ hend _
    exact (hendsNever f 8192 hend).elim
  have hlos1 : ∀ k base, ¬ LosesAt witWrapTrace witWrapImg k base 1 := by
    intro k base h
    rcases h with ⟨-, dst, w, hop⟩ | hE | ⟨k', c, -, hop, -, -⟩ | hop | hends | hstops | ⟨d, -, hop⟩
    · rw [hop1] at hop; cases hop
    · exact hendsNever 1 base hE
    · rw [hop1] at hop; cases hop
    · rw [hop1] at hop; cases hop
    · rcases hends with ⟨s, k', n, args, r, ps, htr, -, -⟩ | ⟨s, k', htr, -, -⟩ | ⟨s, kk, htr, -, -⟩
      · obtain ⟨-, -, he⟩ := hevent htr; cases he
      · obtain ⟨-, -, he⟩ := hevent htr; cases he
      · obtain ⟨-, -, he⟩ := hevent htr; cases he
    · obtain ⟨s, k', n, args, r, ps, t, htr, -, -, -, -, -⟩ := hstops
      obtain ⟨-, -, he⟩ := hevent htr; cases he
    · rw [hop1] at hop; cases hop
  have hthread0 : witWrapTrace.thread 0 = some 0 := rfl
  have hthread1 : witWrapTrace.thread 1 = some 0 := rfl
  have hholdsKey : HoldsAt witWrapTrace witWrapImg 0 4096 2 := by
    refine HoldsBy.given (w' := true) (hb (x := 0) (y := 2) (by omega) (by omega)) (hcrash _ _) ?_
      (fun h => by cases h) ?_
    · exact Or.inl ⟨8, 0, halloc0, hthread0, rfl⟩
    · intro l hl1 hl2 hlos
      have hl : l = 1 := by
        have h1 := shb_lt hl1
        have h2 := shb_lt hl2
        omega
      subst hl
      exact hlos1 0 4096 hlos
  have hholdsDest : HoldsWith witWrapTrace witWrapImg 0 8192 2 true := by
    refine HoldsBy.given (w' := true) (hb (x := 1) (y := 2) (by omega) (by omega)) (hcrash _ _) ?_
      (fun h => h) ?_
    · exact Or.inl ⟨8, 0, halloc1, hthread1, rfl⟩
    · intro l hl1 hl2 _
      have h1 := shb_lt hl1
      have h2 := shb_lt hl2
      omega
  have haccess : ∀ {i : Nat} {a : SAccess}, witWrapTrace.access witWrapImg i = some a →
      (i = 3 ∧ a = ⟨0, 8192, true, 0, false, false⟩) ∨
        (i = 4 ∧ a = ⟨0, 8192, false, 0, false, false⟩) := by
    intro i a h
    by_cases hi : i < 5
    · interval_cases i
      · have h0 : witWrapTrace.access witWrapImg 0 = none := rfl
        rw [h0] at h; cases h
      · have h1 : witWrapTrace.access witWrapImg 1 = none := rfl
        rw [h1] at h; cases h
      · have h2 : witWrapTrace.access witWrapImg 2 = none := rfl
        rw [h2] at h; cases h
      · have h3 : witWrapTrace.access witWrapImg 3 =
            some ⟨0, 8192, true, 0, false, false⟩ := rfl
        rw [h3] at h
        exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
      · have h4 : witWrapTrace.access witWrapImg 4 =
            some ⟨0, 8192, false, 0, false, false⟩ := rfl
        rw [h4] at h
        exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
    · have hn : witWrapTrace[i]? = none := List.getElem?_eq_none (by omega)
      have hnone : witWrapTrace.access witWrapImg i = none := by simp only [STrace.access, hn]
      rw [hnone] at h; cases h
  have hheal : WrapHealed witWrapTrace witWrapImg 2 3 8192 (some 0) := by
    refine Or.inl ⟨witWrapState 3, 0, 3, { witWrapThread with rip := 3 }, ⟨.rbx, 0⟩,
      hs3, rfl, rfl, ⟨.rax, rfl⟩, ?_, ?_, ?_⟩
    · exact le_rfl
    · exact le_rfl
    · omega
  refine ⟨witWrapImg, witWrapTrace, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    2, 4096, 8192, 4, 3, hop2, by omega, by omega, hheal, rfl, rfl⟩
  · intro i a c hacc hlk
    obtain ⟨b, s, l, p, ly, hop, hle, hlt, -⟩ := hlk
    have haddr : a.addr = 8192 := by
      rcases haccess hacc with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    rcases hopalloc hop with ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, hk⟩
    · omega
    · cases hk
  · intro i s k n args r ps party base size w htr _ c x _ _ hlk
    obtain ⟨-, -, he⟩ := hevent htr
    cases he
  · intro i s k n args r ps a len htr _ x c _ _ hlk
    obtain ⟨-, -, he⟩ := hevent htr
    cases he
  · intro i key nonce p hop
    exact (hopnotcrypto hop).elim
  · intro i s k rip d kr a htr hcode
    obtain ⟨hi5, -, he⟩ := hevent htr
    have hkr : k = 0 ∧ rip = i := by
      have hinj : SEv.exec k rip = SEv.exec 0 i := he
      simp only [SEv.exec.injEq] at hinj
      exact hinj
    obtain ⟨rfl, rfl⟩ := hkr
    interval_cases rip
    · change (some (SInstr.movRI .rax 0)) = some (.mac d kr a) at hcode; cases hcode
    · change (some (SInstr.movRI .rax 0)) = some (.mac d kr a) at hcode; cases hcode
    · change (some (SInstr.movRI .rax 0)) = some (.mac d kr a) at hcode; cases hcode
    · change (some (SInstr.store ⟨.rbx, 0⟩ .rax)) = some (.mac d kr a) at hcode; cases hcode
    · change (some (SInstr.load .rax ⟨.rbx, 0⟩)) = some (.mac d kr a) at hcode; cases hcode
  · intro i j base size size' label label' p p' ly ly' hji hopj hopi
    have hj0 : j = 0 := by
      rcases hopalloc hopj with ⟨hj, -, -, -⟩ | ⟨-, -, -, hk⟩
      · exact hj
      · cases hk
    have hi0 : i = 0 := by
      rcases hopalloc hopi with ⟨hi, -, -, -⟩ | ⟨-, -, -, hk⟩
      · exact hi
      · cases hk
    subst hj0; subst hi0
    exact (Nat.lt_irrefl 0 hji).elim
  · intro i key dest hop
    obtain ⟨rfl, rfl, rfl⟩ := hopwrap hop
    refine ⟨⟨0, 8, 0, 0, [(0, 8)], hop0, hlive0 (by omega) (by omega)⟩,
      ⟨0, hthread (by omega), hholdsKey⟩,
      ⟨1, 0, 8192, 8, 0, ⟨8192, 8, 0, 0, [(0, 8)], hop1, le_rfl, by omega,
        hlive1 (by omega) (by omega)⟩, rfl, halloc1, le_rfl, by omega, ?_,
        0, hthread (by omega), hholdsDest⟩⟩
    intro x _ _ h
    change (false = true) at h
    cases h
  · intro i key dest j s k rip t o hwrap htr ht hij hread hlt1 hlt2
    obtain ⟨rfl, rfl, rfl⟩ := hopwrap hwrap
    obtain ⟨hj5, hsj, he⟩ := hevent htr
    have hkr : k = 0 ∧ rip = j := by
      have hinj : SEv.exec k rip = SEv.exec 0 j := he
      simp only [SEv.exec.injEq] at hinj
      exact hinj
    obtain ⟨rfl, rfl⟩ := hkr
    have ht_eq : t = { witWrapThread with rip := rip } := by
      rw [hsj] at ht
      change (some { witWrapThread with rip := rip }) = some t at ht
      exact (Option.some.inj ht).symm
    subst ht_eq
    interval_cases rip
    · rcases hread with ⟨d, hc⟩ | ⟨l, r, hc⟩
      · change (some (SInstr.store ⟨.rbx, 0⟩ .rax)) = _ at hc; cases hc
      · change (some (SInstr.store ⟨.rbx, 0⟩ .rax)) = _ at hc; cases hc
    · exact ⟨3, by omega, by omega, hcrash _ _, hheal⟩
  · intro i key dest j s k n args r ps a len _ htr _ _ _ _
    obtain ⟨-, -, he⟩ := hevent htr
    cases he
  · intro i key dest j s party ad _ htr _ _ _
    obtain ⟨-, -, he⟩ := hevent htr
    cases he
  · refine ⟨?_, ⟨?_, ?_⟩⟩
    · intro i key dest j s k n args r ps party base size w _ htr _ _ _ _
      obtain ⟨-, -, he⟩ := hevent htr
      cases he
    · intro i s htr
      obtain ⟨-, -, he⟩ := hevent htr
      cases he
    · intro i s htr
      obtain ⟨-, -, he⟩ := hevent htr
      cases he

/-- Satisfiable: `WrapHealed` by the drain of a store issued after the wrap (step 1 stores, step 2
    drains it over the destination word), the first drain disjunct. -/
theorem wrapHealed_drain_erfuellbar : ∃ img tr, WrapHealed tr img 0 2 8192 (some 0) := by
  refine ⟨witWrapImg, [(witWrapState 2, .exec 0 2), (witWrapState 3, .exec 0 3),
    (witWrapState 3, .drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)], ?_⟩
  refine Or.inr (Or.inl ⟨witWrapState 3, 0, ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl, le_rfl,
    le_rfl, Or.inl ⟨1, by omega, ?_⟩⟩)
  refine ⟨0, 3, ⟨.rbx, 0⟩, .rax, witWrapState 3, { witWrapThread with rip := 3 }, 0, rfl, rfl, rfl,
    by omega, by omega, Or.inl rfl, ?_,
    .inl ⟨witWrapState 3, ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl, rfl, rfl⟩⟩
  rintro ⟨k, s, hk1, hk2, hk⟩
  interval_cases k
  · change (some (witWrapState 3, SEv.exec 0 3)) = some (s, SEv.crash) at hk
    cases hk
  · change (some (witWrapState 3, SEv.drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)) =
      some (s, SEv.crash) at hk
    cases hk

/-- Satisfiable: `WrapHealed` by the drain of a call's store issued after the wrap, the call disjunct
    with its count condition (no earlier store, no earlier drain). -/
theorem wrapHealed_callDrain_erfuellbar : ∃ img tr, WrapHealed tr img 0 2 8192 (some 0) := by
  refine ⟨witWrapImg, [(witWrapState 2, .exec 0 2),
    (witWrapState 2, .call 0 0 [] 0 [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩]),
    (witWrapState 3, .drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)], ?_⟩
  refine Or.inr (Or.inl ⟨witWrapState 3, 0, ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl, le_rfl,
    le_rfl, Or.inr ⟨1, witWrapState 2, 0, [], 0, [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩], [],
      [], 0, rfl, rfl, by omega, Nat.zero_le _, Or.inl rfl, ?_, rfl⟩⟩)
  rintro ⟨k, s, hk1, hk2, hk⟩
  interval_cases k
  · change (some (witWrapState 2, SEv.call 0 0 [] 0 [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩])) =
      some (s, SEv.crash) at hk
    cases hk
  · change (some (witWrapState 3, SEv.drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)) =
      some (s, SEv.crash) at hk
    cases hk

/-- The state at the drain step of the call-stop witness: thread 0, signalled to stop (on the
    stopping list), still holds the call's store in its buffer; thread 1 is the stopper. -/
def witStopState : SState where
  threads := fun j => if j = 0 then
    some { witWrapThread with buf := [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩] }
    else if j = 1 then some witWrapThread else none
  mem := fun _ => 0
  durable := fun _ => 0
  hist := []
  stopping := [(0, 1)]

/-- Satisfiable: `WrapHealed` by the ordinary drain of a signalled thread's buffered call store
    (the call at step 1 issued the store after the wrap; at step 2 thread 0, on the stopping list,
    drains it — a stop itself drains nothing, the buffer drains afterwards), the drain disjunct's
    call subcase, with no reading thread. -/
theorem wrapHealed_callStop_erfuellbar : ∃ img tr, WrapHealed tr img 0 2 8192 none := by
  refine ⟨witWrapImg, [(witWrapState 2, .exec 0 2),
    (witWrapState 2, .call 0 0 [] 0 [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩]),
    (witStopState, .drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)], ?_⟩
  refine Or.inr (Or.inl ⟨witStopState, 0, ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩, rfl, le_rfl,
    le_rfl, Or.inr ⟨1, witWrapState 2, 0, [], 0, [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩], [],
      [], 0, rfl, rfl, by omega, Nat.zero_le _, Or.inl rfl, ?_, rfl⟩⟩)
  rintro ⟨k, s, hk1, hk2, hk⟩
  interval_cases k
  · change (some (witWrapState 2, SEv.call 0 0 [] 0 [⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩])) =
      some (s, SEv.crash) at hk
    cases hk
  · change (some (witStopState, SEv.drain 0 ⟨8192, [0, 0, 0, 0, 0, 0, 0, 0]⟩)) =
      some (s, SEv.crash) at hk
    cases hk

/-- Satisfiable: without split-lock detection (`SHw.splitDetect = false`), a locked instruction crossing a
    cache line runs atomically (`SStep.exec` with `Exec.locked`, the bus-lock case) instead of trapping. -/
theorem splitExec_erfuellbar : ∃ s', SStep (fun _ => some (.locked .xchg ⟨.rax, 60⟩ .rax)) genericOs shwZero
    (SState.start genericOs) (.exec 0 0) s' :=
  ⟨_, @SStep.exec (fun _ => some (.locked .xchg ⟨.rax, 60⟩ .rax)) genericOs shwZero (SState.start genericOs) 0
    (Thread.start genericOs.startRegs genericOs.startFlags) _ (.locked .xchg ⟨.rax, 60⟩ .rax) _ rfl rfl rfl rfl rfl
    (Exec.locked .xchg ⟨.rax, 60⟩ .rax (cmpFlags 0 0) rfl)
    (fun n h => by change (none : Option Nat) = some n at h; cases h)
    (by intro h; cases h) (fun _ _ _ _ => Or.inl rfl) List.not_mem_nil⟩

end Gabbro.Core.S
