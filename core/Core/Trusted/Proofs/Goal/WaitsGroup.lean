module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Run.TheoremMain
public import Core.Trusted.Proofs.Goal.WaitsGroupNil
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Proofs.Platform.S.Contract

/-!
  The premise bundles of the three group-extension conjuncts (`WaitsGroupWitnessA/B/S` in
  `Goal.LegsS`) hold jointly: two accepted, bidirectionally linked programs whose contexts both
  stand at a `take` of the fed question and wait on each other. On A the system waits with no
  step; in B both executions are empty (read off the empty A run, which keeps every guarantee);
  on S both traces are empty and the first thread stands at a `syscall` (the generic input
  call) of the fed channel. The hardware `h` and `hw` are the ones of `rowsHold_erfuellbar`
  and `hwOkS_erfuellbar` (rows 3 and 7, page 4096), for the two session texts below.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The caller side of the one-transition session on channel `0`, question `0`. -/
def waitTextA : String := "declare session 0 0 0 0 0 0 1\n"

/-- The other side of the same session. -/
def waitTextB : String := "declare session 0 0 1 0 0 0 1\n"

/-- The fake model: every instruction takes question `0` into register `0`; the two texts above
    are accepted; on S every program is the one `syscall` at address `0`. -/
def waitModel : CodeModel := {
  elaborate := fun _ => ⟨fun _ => some (.take 0 0), fun _ => 0⟩,
  accepts := fun p => p == waitTextA || p == waitTextB,
  siteOf := fun _ _ => none,
  srules := ⟨fun p => [p], fun _ => [(S.SInstr.syscall, none)]⟩ }

/-- Satisfiable: for the two session texts of the waiting group, `rowsHold` and `hwOkS` hold
    jointly at one hardware choice (rows 3 and 7 selected, a 4096-byte page, no fault). -/
theorem waitModel_witness_hw : ∃ h hw, ∀ p, p = waitTextA ∨ p = waitTextB →
    waitModel.rowsHold p h ∧ waitModel.hwOkS p hw := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, specWindow := 0, stableHw := true } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    stableHw := true, monotonicClock := true, noPartialReset := true,
    pageBytes := 4096, confined := fun _ => false } with hwdef
  refine ⟨h, hw, fun p hp => ?_⟩
  have htext : rowsOfText p = [29] := by rcases hp with rfl | rfl <;> rfl
  have hfault : (waitModel.decl p).faults = none := by rcases hp with rfl | rfl <;> rfl
  have hcode : (waitModel.code p).instr = fun _ => some (.take 0 0) := by
    rcases hp with rfl | rfl <;> rfl
  have hblind : ¬ ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true := by
    intro hh
    rcases hp with rfl | rfl <;> change (false = true) at hh <;> cases hh
  have hmac : ¬ ((∃ pc r k d pu, (waitModel.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (waitModel.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (waitModel.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (waitModel.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (waitModel.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode] at hpc <;> cases hpc
  have hct : ¬ ∃ pc r a b, (waitModel.code p).instr pc = some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode] at hpc
    cases hpc
  have hrows : waitModel.rowsOf p = [29] := by
    simp only [CodeModel.rowsOf, htext]
  have hrowsS : waitModel.rowsOfS p = [29] := by
    simp only [CodeModel.rowsOfS, hrows]
  have hplat : h.PlatformOk := ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩
  have hcodeN : ∀ a, 1 ≤ a → (waitModel.simage p).code a = none := by
    intro a ha
    show (([(S.SInstr.syscall, none)] : List (S.SInstr × Option S.SOp))[a]?).map Prod.fst = none
    rw [List.getElem?_eq_none_iff.mpr (by exact ha)]
    rfl
  have hblindEq : h.blindHost =
      ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false := by
    rcases hp with rfl | rfl <;> rfl
  refine ⟨⟨fun i hi => ?_, hplat, hblindEq⟩, ⟨h, ?_, hplat, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    fun i => by show i % 2 ^ 32 < 2 ^ 32; exact Nat.mod_lt i (by omega), ?_,
    fun _ => ⟨rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, (fun _ => rfl),
    fun hcon => ?_, fun hcon => ?_, (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), (by first | (intro d hcon; obtain ⟨i, hi, hm, -⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact absurd hm.1 (by decide)) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; subst hi; cases hm <;> done) | (intro _; rfl)), ⟨0, rfl⟩, ?_,
    rfl⟩⟩
  · rw [hrows] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    rfl
  · intro i hi
    rw [hrowsS] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    rfl
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro hc
    change (false = true) at hc
    cases hc
  · intro i j hi hj hij
    have hi0 : i = 0 := by
      by_contra hne
      have h1 : 1 ≤ i := by omega
      rw [hcodeN i h1] at hi
      cases hi
    have hj1 : 1 ≤ j := by omega
    rw [hcodeN j hj1] at hj
    cases hj
  · obtain ⟨i, hi, hm⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_singleton] at hi
    subst hi
    cases hm
  · exact absurd hcon (by rw [hrowsS]; decide)
  · intro c
    constructor
    · intro hc
      change (false = true) at hc
      cases hc
    · intro hc
      obtain ⟨i, hi, hm, -⟩ := hc
      rw [hrowsS] at hi
      simp only [List.mem_singleton] at hi
      subst hi
      cases hm

/-- The wire out of program `0` resp. `1` on the one link of the waiting group. -/
theorem waitsGroup_out : ∀ k (x : Wire), x ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k →
    (k = 0 ∧ x = ⟨0, 1, 0, 0⟩) ∨ (k = 1 ∧ x = ⟨0, 0, 0, 0⟩) := by
  intro k w hw
  by_cases hk0 : k = 0
  · subst hk0
    have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
    rw [ho, List.mem_singleton] at hw
    exact Or.inl ⟨rfl, hw⟩
  · by_cases hk1 : k = 1
    · subst hk1
      have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
      rw [ho, List.mem_singleton] at hw
      exact Or.inr ⟨rfl, hw⟩
    · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k = [] := by
        have h0 : (0 : Nat) ≠ k := fun hh => hk0 hh.symm
        have h1 : (1 : Nat) ≠ k := fun hh => hk1 hh.symm
        unfold Wiring.out
        simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
          List.append_nil]
      rw [ho] at hw
      cases hw

/-- The two session texts declare dual sessions on the link, with labels flowing. -/
theorem waitsGroup_dual : DualSessions
    (fun k => waitModel.decl ([waitTextA, waitTextB].getD k "")) 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] := by
  refine ⟨fun l hl => ?_, fun k x y hx hy _ => ?_, fun l hl ts hts t ht t' ht' _ _ _ => ?_,
    fun k₁ k₂ x y hx hy hp _ _ => ?_, fun l hl => ?_⟩
  · rw [List.mem_singleton] at hl
    subst hl
    refine ⟨?_, ?_, ?_, rfl, rfl, [(0, false, 0, 1)], rfl, rfl⟩
    · show (0 : Nat) < 2
      omega
    · show (1 : Nat) < 2
      omega
    · show (0 : Nat) ≠ 1
      omega
  · rcases waitsGroup_out k x hx with ⟨hkx, rfl⟩ | ⟨hkx, rfl⟩ <;>
      rcases waitsGroup_out k y hy with ⟨hky, rfl⟩ | ⟨hky, rfl⟩
    · rfl
    · omega
    · omega
    · rfl
  · rw [List.mem_singleton] at hl
    subst hl
    have hts' : ts = [(0, false, 0, 1)] := by
      change some (0, false, [(0, false, 0, 1)]) = some (0, false, ts) at hts
      injection hts with hts
      cases hts
      rfl
    subst hts'
    rw [List.mem_singleton] at ht ht'
    rw [ht, ht']
  · rcases waitsGroup_out k₁ x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases waitsGroup_out k₂ y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hp (show ¬ (1 : Nat) = 0 by omega)
    · exact absurd hp (show ¬ (0 : Nat) = 1 by omega)
    · exact ⟨rfl, rfl⟩
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨rfl, rfl⟩

/-- Satisfiable: a waiting group on A — accepted linked programs, a system run that waits all
    along (no step is `Broken`), and both contexts of the group at a `take` of the fed question. -/
theorem waitsGroupWitnessA_erfuellbar : ∃ M : CodeModel, M.WaitsGroupWitnessA := by
  obtain ⟨h, _, hkey⟩ := waitModel_witness_hw
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => h, [⟨0, 1, 0, 0, 0, 0, 0, 0⟩],
    fun _ => ((fun k => waitModel.init ([waitTextA, waitTextB].getD k "")), []),
    fun _ _ => none, 0, 0,
    [(0, 0), (1, 0)], ?_, ⟨fun k => k, fun l hl => ?_⟩, ?_, ?_,
    waitsGroup_dual, rfl, fun _ => SysStep.wait, ?_, ?_, Or.inl rfl, ?_, ?_, ?_⟩
  · intro hh
    cases hh
  · rw [List.mem_singleton] at hl
    subst hl
    show (0 : Nat) < 1
    omega
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (hkey waitTextA (Or.inl rfl)).1
    · exact (hkey waitTextB (Or.inr rfl)).1
  · intro s _ hs hb
    omega
  · intro s hs _
    omega
  · exact Nat.zero_le 0
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      · show (0 : Nat) < 2
        omega
      · exact ⟨0, 0, rfl, rfl, rfl, Or.inl rfl,
          ⟨0, 0, 0, 0⟩, by
            show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1
            have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
            rw [ho]
            exact List.mem_singleton_self _, rfl, rfl, rfl⟩
    · refine ⟨?_, (0, 0), by
        show (0, 0) ∈ [(0, 0), (1, 0)]
        exact List.mem_cons_self, ?_⟩
      · show (1 : Nat) < 2
        omega
      · exact ⟨0, 0, rfl, rfl, rfl, Or.inl rfl,
          ⟨0, 1, 0, 0⟩, by
            show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0
            have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
            rw [ho]
            exact List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- Satisfiable: a waiting group in B — the empty executions of the two programs (ExecutionOf by
    the reading of the empty A run), crash-free, both contexts waiting at the fed `take`. -/
theorem waitsGroupWitnessB_erfuellbar : ∃ M : CodeModel, M.WaitsGroupWitnessB := by
  obtain ⟨h, _, hkey⟩ := waitModel_witness_hw
  have hexecB : ∀ k, k < 2 → waitModel.execsB ([waitTextA, waitTextB].getD k "")
      h (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
    intro k hk
    have hempty : ∀ i, (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))).event i = none :=
      fun i => List.getElem?_nil
    have hconf : Confined (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
      intro i c d hh a shp hi
      rw [hempty i] at hi
      cases hi
    have hsh : SharesConfined (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))) := by
      intro i c d hh shp hi
      rw [hempty i] at hi
      cases hi
    refine ⟨?_, rfl, fun i c m hi => (ofList_nil_event_false hi).elim,
      fun i hh e a d hi => (ofList_nil_event_false hi).elim,
      fun i l v hi => (ofList_nil_event_false hi).elim,
      fun i c base size gen owner label kind purpose dur ly shp hi =>
        (ofList_nil_event_false hi).elim⟩
    exact AB.readX_executionOf (dR := durableOfText ([waitTextA, waitTextB].getD k ""))
      (dom := waitModel.initDom ([waitTextA, waitTextB].getD k ""))
      (code := waitModel.code ([waitTextA, waitTextB].getD k ""))
      (decl := waitModel.decl ([waitTextA, waitTextB].getD k "")) (hw := h)
      (u := waitModel.init ([waitTextA, waitTextB].getD k "")) (ReachesBy.refl _)
      (runGuarantees_nil _ _ _) hconf hsh
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => h, [⟨0, 1, 0, 0, 0, 0, 0, 0⟩],
    fun k => Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
      (durableOfText ([waitTextA, waitTextB].getD k "")), fun _ _ _ => false, [(0, 0), (1, 0)],
    ?_, ⟨fun k => k, fun l hl => ?_⟩, ?_, ?_, waitsGroup_dual, ?_, ?_, ?_, ?_⟩
  · intro hh
    cases hh
  · rw [List.mem_singleton] at hl
    subst hl
    show (0 : Nat) < 1
    omega
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact (hkey waitTextA (Or.inl rfl)).1
    · exact (hkey waitTextB (Or.inr rfl)).1
  · refine ⟨?_, ?_, ?_, ?_, ?_, fun k i => i, ?_, ?_⟩
    · intro k hk
      exact hexecB k hk
    · intro k i j hj
      exact (Bool.false_ne_true hj).elim
    · intro k i i' j j' hj
      exact (Bool.false_ne_true hj).elim
    · intro k k' i i' j j' hj
      exact (Bool.false_ne_true hj).elim
    · intro j idx c m _ hj
      exact (ofList_nil_event_false hj).elim
    · intro k i j _ _ hj
      have hj0 : j < 0 := hj
      omega
    · intro k i j x hj _
      exact (Bool.false_ne_true hj).elim
  · intro k i _
    have hn : (Execution.ofList [] (waitModel.initDom ([waitTextA, waitTextB].getD k ""))
        (durableOfText ([waitTextA, waitTextB].getD k ""))).event i = none :=
      List.getElem?_nil
    constructor <;> intro hkcr <;> rw [hn] at hkcr <;> cases hkcr
  · intro hh
    cases hh
  · intro p hp
    have hempty : ∀ i, (Execution.ofList []
        (waitModel.initDom ([waitTextA, waitTextB].getD p.1 ""))
        (durableOfText ([waitTextA, waitTextB].getD p.1 ""))).event i = none :=
      fun i => List.getElem?_nil
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      · show (0 : Nat) < 2
        omega
      refine ⟨[], TCtl.init _ 0, 0, 0, Or.inl rfl, ?_, ⟨?_, ?_, ?_⟩,
        Visits.here (Thread.done _), rfl, rfl, ?_,
        fun j msg hj => (ofList_nil_event_false hj).elim⟩
      · intro i _ hi
        rcases hi with hh | ⟨c₀, hs, shp, hh⟩ <;> rw [hempty i] at hh <;> cases hh
      · intro i e hi _
        rw [hempty i] at hi
        cases hi
      · intro q hq
        cases hq
      · exact List.Pairwise.nil
      · refine ⟨⟨0, 0, 0, 0⟩, by
          show (⟨0, 0, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
          rw [ho]
          exact List.mem_singleton_self _, rfl, rfl, rfl⟩
    · refine ⟨?_, (0, 0), by
        show (0, 0) ∈ [(0, 0), (1, 0)]
        exact List.mem_cons_self, ?_⟩
      · show (1 : Nat) < 2
        omega
      refine ⟨[], TCtl.init _ 0, 0, 0, Or.inl rfl, ?_, ⟨?_, ?_, ?_⟩,
        Visits.here (Thread.done _), rfl, rfl, ?_,
        fun j msg hj => (ofList_nil_event_false hj).elim⟩
      · intro i _ hi
        rcases hi with hh | ⟨c₀, hs, shp, hh⟩ <;> rw [hempty i] at hh <;> cases hh
      · intro i e hi _
        rw [hempty i] at hi
        cases hi
      · intro q hq
        cases hq
      · exact List.Pairwise.nil
      · refine ⟨⟨0, 1, 0, 0⟩, by
          show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
          rw [ho]
          exact List.mem_singleton_self _, rfl, rfl, rfl⟩

/-- Satisfiable: a waiting group on S — accepted linked programs (dual links, caller below),
    empty crash-free system traces, both first threads at the blocking input call of the fed
    channel with every peer send (none) delivered. -/
theorem waitsGroupWitnessS_erfuellbar : ∃ M : CodeModel, M.WaitsGroupWitnessS := by
  obtain ⟨h, hw, hkey⟩ := waitModel_witness_hw
  have hos : ∀ p, p = waitTextA ∨ p = waitTextB →
      S.OsOk (waitModel.scontract p) S.genericOs := by
    intro p hp
    have hg := S.osOk_genericOs.1
    rcases hp with rfl | rfl <;>
      exact ⟨hg.total, hg.answerWord, hg.inputsFree, hg.readsOnly, hg.stores, hg.spawns,
        hg.exits, hg.stops, hg.spawnAnswers, hg.spawnFails, hg.stopAnswer, hg.mapsFixed,
        fun x => rfl, hg.blindAnswers, hg.revokeAnswer, hg.keepsRegs, hg.keepsFlags,
        hg.mapsAgree, hg.fixedAgree, hg.blocksAgree, hg.disjointMaps,
        fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide), hg.blindPayload⟩
  have hcode : ∀ p a, (waitModel.simage p).code a =
      (if a = 0 then some S.SInstr.syscall else none) := by
    intro p a
    cases a with
    | zero => rfl
    | succ a => rfl
  have hwaits : ∀ k k' : Nat, (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) →
      S.WaitsOnS (fun k => waitModel.simage ([waitTextA, waitTextB].getD k ""))
        (fun _ => S.genericOs) (fun _ => hw) [⟨0, 0, 1, 0, 0, 0⟩] (fun _ => []) (fun _ _ => none)
        k k' 0 := by
    intro k k' hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags, 0,
        ⟨S.SState.start S.genericOs, S.SRun.nil _, rfl⟩, rfl, ?_, ?_, ?_⟩
      · show (waitModel.simage waitTextA).code 0 = some S.SInstr.syscall
        rw [hcode]
        rfl
      · show ((waitModel.simage waitTextA).io.input 0 [0, 0, 0, 0, 0, 0]) = some 0
        rfl
      · refine ⟨⟨0, 0, 1, 0, 0, 0⟩, List.mem_singleton_self _, ⟨0, 0, 1, 0⟩, by
          show (⟨0, 0, 1, 0⟩ : Nat × Nat × Nat × Nat) ∈
            [(0, 0, 1, 0), (1, 0, 0, 0)]
          exact List.mem_cons_self, rfl, rfl, rfl, fun i v hs =>
          absurd hs (waitsGroup_noSendsOn _ i 0 v)⟩
    · refine ⟨S.Thread.start S.genericOs.startRegs S.genericOs.startFlags, 0,
        ⟨S.SState.start S.genericOs, S.SRun.nil _, rfl⟩, rfl, ?_, ?_, ?_⟩
      · show (waitModel.simage waitTextB).code 0 = some S.SInstr.syscall
        rw [hcode]
        rfl
      · show ((waitModel.simage waitTextB).io.input 0 [0, 0, 0, 0, 0, 0]) = some 0
        rfl
      · refine ⟨⟨0, 0, 1, 0, 0, 0⟩, List.mem_singleton_self _, ⟨1, 0, 0, 0⟩, by
          show (⟨1, 0, 0, 0⟩ : Nat × Nat × Nat × Nat) ∈
            [(0, 0, 1, 0), (1, 0, 0, 0)]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl, rfl,
          fun i v hs => absurd hs (waitsGroup_noSendsOn _ i 0 v)⟩
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => S.genericOs, fun _ => hw,
    [⟨0, 0, 1, 0, 0, 0⟩], fun _ => [], fun _ _ => none, [(0, 0), (1, 0)],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> rfl
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨(hkey waitTextA (Or.inl rfl)).2, hos waitTextA (Or.inl rfl)⟩
    · exact ⟨(hkey waitTextB (Or.inr rfl)).2, hos waitTextB (Or.inr rfl)⟩
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    exact ⟨0, 0, false, [(0, false, 0, 1)], rfl, rfl, rfl, rfl⟩
  · refine ⟨fun k _ => ⟨⟨S.SState.start S.genericOs, S.SRun.nil _⟩, ?_, ?_⟩,
      fun k _ => ⟨rfl, fun i => rfl⟩, fun l _ e _ => ?_,
      ⟨fun k i => i, fun k i j _ _ hj => (Nat.not_lt_zero j hj).elim, ?_⟩⟩
    · intro i s party a v hi
      simp only [List.getElem?_nil] at hi
      cases hi
    · intro i s party a hi
      simp only [List.getElem?_nil] at hi
      cases hi
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j v hj
        cases hj
      · intro i i' j' v v' _ hs _
        exact absurd hs (waitsGroup_noSendsOn _ i _ v)
      · intro j v hrec
        exact absurd hrec (waitsGroup_noRecvsOn _ j _ v)
      · intro l' _ e' _ _ _ _ i i' j hj
        cases hj
    · intro l _ e _ i j v hj _
      cases hj
  · intro k i s
    constructor <;> intro hi <;> simp only [List.getElem?_nil] at hi <;> cases hi
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨?_, 0, 0, [(0, false, 0, 1)], rfl, rfl⟩
    show (0 : Nat) < 1
    omega
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, ?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _),
        hwaits 0 1 (Or.inl ⟨rfl, rfl⟩)⟩
      · show (0 : Nat) < 2
        omega
      · rintro ⟨s, hs, hmem⟩
        cases hs
        cases hmem
    · refine ⟨?_, ?_, (0, 0), by
        show (0, 0) ∈ [(0, 0), (1, 0)]
        exact List.mem_cons_self, hwaits 1 0 (Or.inr ⟨rfl, rfl⟩)⟩
      · show (1 : Nat) < 2
        omega
      · rintro ⟨s, hs, hmem⟩
        cases hs
        cases hmem

end Gabbro.Core.Goal
