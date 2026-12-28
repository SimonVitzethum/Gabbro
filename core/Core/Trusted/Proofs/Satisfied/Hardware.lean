module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.Platform.S.Whole.Pages

/-!
  The hardware and the host the witnesses run on: a choice of A's hardware on which every row holds that a well-formed
  text can select (a comparison of constant duration takes one unit), the choice of S that goes with it for a text, and
  the generic host under any selection a text makes, with the output path blind.
-/

@[expose] public section

namespace Gabbro.Core

open Gabbro.Core.Ref

/-- A row the witnesses' hardware keeps: the duration bound is positive, a comparison takes one unit, and a page has
    512 words. -/
def Kept (i : Nat) : Prop := (i % 32 = 4 → 0 < i / 32) ∧ (i % 32 = 6 → i / 32 = 1) ∧ (i % 32 = 16 → 9 ≤ i / 32)

/-- Hardware on which every row holds, with the keyed hash of `h`: no crash, no fault, unit durations. -/
def goodHw (h : Hw) (blind : Bool) (lvl rev : Nat → Nat) : Hw :=
  { h with
    pageWords := 512, dur := fun _ _ _ => 1, timingCell := fun d => d, touch := fun _ _ _ => 0
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, clock := fun _ => countingClock 0 1, fixedFreq := true
    isolated := fun _ => true, confined := fun _ => true, outsideTouches := fun _ => false
    faults := false, cpuFaults := false, crashes := false
    mca := true, storeBypass := false, bufferSampling := false, specBarrier := true, specFollowsCode := true
    rsbSafe := true, bhiSafe := true, divStaleSafe := true, dmaCoherent := true, iommuFlushOnRevoke := true
    persistAtomic8 := true, stableHw := true, noPartialReset := true, freshRandom := true, imageIntact := true
    fair := true, fairBound := 1, authenticLink := true, noSignals := true, messageOrdered := true, lineDelivered :=
        true, zeroesFresh := true
    noUndeclaredAccess := true, deviceReadsQuiet := true, residentPrivate := true, noPhysicalObservation := true
    noRestore := true
    memPartitioned := fun _ => true, corePartitioned := fun _ => true
    blindHost := blind, domLevel := lvl, reveals := rev, freeTold := false }

theorem goodHw_platform (h : Hw) (blind : Bool) (lvl rev : Nat → Nat) : (goodHw h blind lvl rev).PlatformOk :=
  ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩

/-- Every row a well-formed text can select holds on it. -/
theorem goodHw_row {h : Hw} (hc : h.CryptoOk) (blind : Bool) (lvl rev : Nat → Nat) {i : Nat} (hi : Kept i) :
    (catalogue i).holds (goodHw h blind lvl rev) := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  obtain ⟨h4, h6, h16⟩ := hi
  unfold catalogue
  generalize i % 32 = k at hlt h4 h6 h16
  match k, hlt with
  | 0, _ => exact ⟨rfl, rfl, by show (512 : Nat) ≠ 0; omega⟩
  | 1, _ => exact ⟨rfl, rfl, rfl⟩
  | 2, _ => exact ⟨fun _ hd => hd, rfl, rfl, rfl⟩
  | 3, _ => exact rfl
  | 4, _ => exact ⟨h4 rfl, fun _ _ _ => Nat.mul_pos (h4 rfl) (by omega)⟩
  | 5, _ =>
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha]
      exact rfl
    · rw [if_neg ha]
      exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | 6, _ => exact ⟨by rw [h6 rfl]; omega, fun _ _ _ _ _ => (h6 rfl).symm⟩
  | 7, _ => exact rfl
  | 8, _ => exact rfl
  | 9, _ => exact rfl
  | 10, _ => exact rfl
  | 11, _ => exact rfl
  | 12, _ => exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  | 13, _ =>
    show Row.holds (if i / 32 = 1 then _ else _) _
    split <;> exact rfl
  | 14, _ => exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  | 15, _ => exact ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
  | 16, _ => exact Nat.pow_le_pow_right (n := 2) (by omega) (h16 rfl)
  | 17, _ => exact rfl
  | 18, _ => exact rfl
  | 19, _ => exact ⟨rfl, Nat.one_pos⟩
  | 20, _ => exact rfl
  | 21, _ => exact rfl
  | 22, _ =>
    show Row.holds (if i / 32 = 1 then _ else _) _
    split <;> exact rfl
  | 23, _ => exact hc
  | 24, _ => show Row.holds (if _ = 1 then _ else _) _; split <;> exact rfl
  | 25, _ => exact rfl
  | 26, _ => exact rfl
  | 27, _ => exact rfl
  | 28, _ => exact countingClock_holds (fun _ => Nat.two_pow_pos 63) Nat.one_pos rfl
  | 29, _ => exact rfl
  | 30, _ => exact rfl
  | 31, _ => exact rfl
  | k + 32, h => exact absurd h (by omega)

/-- The hardware of S that goes with it for the text `p`. -/
def goodSHw (h : Hw) (p : String) : S.SHw :=
  { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf, retAddr := fun i => i % 2 ^ 32
    doit := true, fixedFreq := true, valPrefetch := false, specBarrier := true, specFollowsCode := true
    rsbSafe := true, bhiSafe := true, divStaleSafe := true, sampling := false, bufLimit := some 0
    stableHw := true, monotonicClock := true, noPartialReset := true, storeBypass := false, imageIntact := true
    authenticLink := true, pageBytes := 4096, persistAtomic8 := true
    memPartitioned := fun _ => true, corePartitioned := fun _ => true
    confined := fun c => decide (32 * c ∈ rowsOfText p) }

namespace Goal

/-- The rows of a text hold on A's choice. -/
theorem rowsHold_good {h : Hw} (hc : h.CryptoOk) (M : CodeModel) (p : String) (hk : ∀ i ∈ rowsOfText p, Kept i) :
    M.rowsHold p (goodHw { h with pool := M.pool p } (((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false)
        (M.decl p).level
      (M.decl p).reveal) :=
  ⟨fun i hi => goodHw_row (h := { h with pool := M.pool p }) hc _ _ _ (hk i hi), goodHw_platform _ _ _ _, rfl, rfl, rfl,
      rfl, rfl⟩

/-- The choice of S is one its rows admit. -/
theorem hwOkS_good {h : Hw} (hc : h.CryptoOk) (M : CodeModel) (p : String) (hk : ∀ i ∈ rowsOfText p, Kept i)
    (hl : ∀ i, ((M.simage p).code i).isSome → i < 2 ^ 32) : M.hwOkS p (goodSHw h p) := by
  refine ⟨goodHw h false (fun _ => 0) (fun _ => 0), fun i hi => goodHw_row hc _ _ _ (hk i hi),
    goodHw_platform h _ _ _, rfl, rfl, rfl, rfl, rfl, (contractOf_page p).symm, nofun, nofun, nofun,
    fun i => Nat.mod_lt _ (Nat.two_pow_pos 32),
    fun i j hi hj hij => ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ⟨0, rfl⟩, fun c => ?_, rfl, fun _ _ => rfl⟩
  · show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (hl i hi), Nat.mod_eq_of_lt (hl j hj)]
    exact hij
  · refine decide_eq_true_iff.trans ⟨fun h => ⟨_, h, Nat.mul_mod_right 32 c, Nat.mul_div_right c (Nat.succ_pos 31)⟩, ?_⟩
    rintro ⟨i, hi, h0, rfl⟩
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]

/-- What the image of a text is made of, read without its text: its declarations from its lines `ds`. -/
theorem image_reads (M : CodeModel) {p : String} {ds : List DeclLine} (h : declLines p = ds) :
    (M.simage p).io = (M.scontract p).io ∧
    ((M.simage p).decl.qlabel = fun q => ds.foldl (fun n d => match d with
      | .label q' m => if q' = q then m else n | _ => n) 0 |||
        (ds.foldl (fun o d => match d with
          | .channel n' p l => if n' = q then some (p, l) else o | _ => o) none).elim 0 Prod.snd) ∧
    ((M.simage p).decl.random = fun q => ds.foldl (fun o d => match d with
      | .random q' ws => if q' = q then ws else o | _ => o) []) ∧
    ((M.simage p).decl.privacy = fun q => ds.foldl (fun o d => match d with
      | .privacy q' p r => if q' = q then some (p, r) else o | _ => o) none) ∧
    ((M.simage p).decl.guess = fun q => ds.foldl (fun o d => match d with
      | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none) := by
  subst h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The image of a text is its code, its marks, its declarations and what its contract says. -/
theorem simage_eq (M : CodeModel) (p : String) {l : List (S.SInstr × Option S.SOp)} (hl : M.srules.code p = l) :
    M.simage p = ⟨fun a => (l[a]?).map Prod.fst, fun a => (l[a]?).bind Prod.snd, M.sdeclOf p, (M.scontract p).io,
      (M.scontract p).loaded, (M.scontract p).zeroesMaps,
      (M.scontract p).clock⟩ := by
  subst hl
  rfl

end Goal

namespace S

/-- The generic host as a contract `c` with a blind output path selects it. -/
def blindOs (c : OsContract) : Os :=
  { genericOs with persistent := c.persistent, signals := c.signals, loaded := c.loaded }

/-- It keeps the contract, whatever the text selects. -/
theorem osOk_blindOs (pe : Nat → Bool) (a b z s t : Bool) (l : List (Nat × Nat)) :
    OsOk { blindContract with
        persistent := pe, freshRandom := a, fairSched := b, zeroesMaps := z, signals := s, clock := t,
        loaded := l }
      (blindOs { blindContract with
        persistent := pe, freshRandom := a, fairSched := b, zeroesMaps := z, signals := s, clock := t,
        loaded := l }) := by
  have hg := osOk_genericOs.2
  exact {
    total := hg.total
    answerWord := hg.answerWord
    inputsFree := hg.inputsFree
    readsOnly := hg.readsOnly
    stores := hg.stores
    spawns := hg.spawns
    exits := hg.exits
    stops := hg.stops
    spawnAnswers := hg.spawnAnswers
    spawnFails := hg.spawnFails
    stopAnswer := hg.stopAnswer
    mapsFixed := hg.mapsFixed
    persists := fun _ => rfl
    blindAnswers := hg.blindAnswers
    blindSpawns := hg.blindSpawns
    revokeAnswer := hg.revokeAnswer
    keepsRegs := hg.keepsRegs
    keepsFlags := hg.keepsFlags
    mapsAgree := hg.mapsAgree
    fixedAgree := hg.fixedAgree
    blocksAgree := hg.blocksAgree
    disjointMaps := hg.disjointMaps
    freshRandom := fun _ => ⟨rfl, fun _ _ n args _ _ _ _ _ _ hn h => by
      have hn' : n = 0 ∨ n = 9 := by
        by_contra hc
        have : (genericContract.io.input n args) = none := by
          show (if n = 0 then _ else if n = 9 ∧ _ then _ else none) = none
          rw [if_neg fun h => hc (.inl h), if_neg fun h => hc (.inr h.1)]
        rw [show blindContract.io.input n args = none from this] at hn
        cases hn
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      rcases hn' with rfl | rfl <;> exact h2⟩
    zeroesMaps := fun _ => rfl
    fairSched := fun _ => ⟨rfl, Nat.one_pos⟩
    blindPayload := hg.blindPayload
    faultAnswer := hg.faultAnswer
    signalsAgree := rfl
    fillFault := hg.fillFault
    looksAgree := hg.looksAgree
    unmapsAgree := hg.unmapsAgree
    loads := rfl
    awaitsAgree := hg.awaitsAgree
    timeForward := fun _ => ⟨2, Nat.two_pos, fun _ _ _ _ _ _ _ hn h => genericOs_time hn h⟩ }

end S

end Gabbro.Core
