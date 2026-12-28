module

public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.AB.Run.Theorem
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremMain
public import Core.Trusted.Proofs.Goal.WaitsGroupNil
public import Core.Trusted.Proofs.Code.Compose.Cuts
public import Core.Trusted.Proofs.Platform.Hardware
public import Core.Trusted.Proofs.Platform.S.Contract
import Core.Trusted.Proofs.Platform.S.Whole.Pages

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

/-- The model with other code: `ins`, a list of asks and looks for question `0`. -/
def waitModelOf (ins : Nat → Instr) : CodeModel := {
  elaborate := fun _ => ⟨fun pc => some (ins pc), fun _ => 0⟩,
  accepts := fun p => p == waitTextA || p == waitTextB,
  siteOf := fun _ _ => none,
  srules := ⟨fun p => [p], fun _ => [(S.SInstr.syscall, none)]⟩ }

/-- Its code is the list, for the texts declare no device. -/
theorem waitModelOf_code {ins : Nat → Instr} {p : String} (hp : p = waitTextA ∨ p = waitTextB)
    (pc : Nat) : ((waitModelOf ins).code p).instr pc = some (ins pc) := by
  rcases hp with rfl | rfl <;> rfl

/-- Its code has no keyed instruction and allocates no key cell. -/
theorem waitModelOf_unkeyed {ins : Nat → Instr} (hins : ∀ pc, ins pc = .take 0 0 ∨ ins pc = .ask 0)
    {p : String} (hp : p = waitTextA ∨ p = waitTextB) :
    ¬ ((∃ pc r k d pu, ((waitModelOf ins).code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, ((waitModelOf ins).code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, ((waitModelOf ins).code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, ((waitModelOf ins).code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, ((waitModelOf ins).code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
  rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
    ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
    rw [waitModelOf_code hp] at hpc <;> rcases hins pc with h | h <;> rw [h] at hpc <;> cases hpc

/-- Its code compares nothing in constant time. -/
theorem waitModelOf_noCtEq {ins : Nat → Instr} (hins : ∀ pc, ins pc = .take 0 0 ∨ ins pc = .ask 0)
    {p : String} (hp : p = waitTextA ∨ p = waitTextB) :
    ¬ ∃ pc r a b, ((waitModelOf ins).code p).instr pc = some (.ctEq r a b) := by
  rintro ⟨pc, r, a, b, hpc⟩
  rw [waitModelOf_code hp] at hpc
  rcases hins pc with h | h <;> rw [h] at hpc <;> cases hpc

/-- Satisfiable: for the two session texts of the waiting group, `rowsHold` and `hwOkS` hold
    jointly at one hardware choice (rows 3 and 7 selected, a 4096-byte page, no fault). -/
theorem waitModelOf_witness_hw {ins : Nat → Instr} (hins : ∀ pc, ins pc = .take 0 0 ∨ ins pc = .ask 0) :
    ∃ h hw, (∀ p, p = waitTextA ∨ p = waitTextB →
    (waitModelOf ins).rowsHold p h ∧ (waitModelOf ins).hwOkS p hw) ∧
    h.faults = false ∧ h.cpuFaults = false ∧ hw.faults = false ∧ hw.cpuFaults = false ∧
    h.dmaCoherent = true ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pool := none,
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, clock := fun _ _ => 0,
    storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true,
    divStaleSafe := true, cpuFaults := false,
    faults := false, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, domLevel := fun _ => 0, reveals := fun _ => 0, freeTold := false, specWindow := 0, stableHw := true, noPartialReset := true } with hhdef
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true, divStaleSafe := true,
    sampling := false, bufLimit := some 0,
    stableHw := true, monotonicClock := true, noPartialReset := true, storeBypass := false,
    pageBytes := 4096, confined := fun _ => false, persistAtomic8 := true } with hwdef
  refine ⟨h, hw, fun p hp => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htext : rowsOfText p = [29, 30] := by rcases hp with rfl | rfl <;> rfl
  have hfault : ((waitModelOf ins).decl p).faults = none := by rcases hp with rfl | rfl <;> rfl
  have hblind : ¬ ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false = true := by
    intro hh
    rcases hp with rfl | rfl <;> change (false = true) at hh <;> cases hh
  have hmac := waitModelOf_unkeyed hins hp
  have hct := waitModelOf_noCtEq hins hp
  have hrows : (waitModelOf ins).rowsOf p = [29, 30] := by
    simp only [CodeModel.rowsOf, htext]
  have hrowsS : (waitModelOf ins).rowsOfS p = [29, 30] := by
    simp only [CodeModel.rowsOfS, hrows]
  have hplat : h.PlatformOk := ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩
  have hcodeN : ∀ a, 1 ≤ a → ((waitModelOf ins).simage p).code a = none := by
    intro a ha
    show (([(S.SInstr.syscall, none)] : List (S.SInstr × Option S.SOp))[a]?).map Prod.fst = none
    rw [List.getElem?_eq_none_iff.mpr (by exact ha)]
    rfl
  have hblindEq : h.blindHost =
      ((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false := by
    rcases hp with rfl | rfl <;> rfl
  have hlevEq : h.domLevel = ((waitModelOf ins).decl p).level := by
    rcases hp with rfl | rfl <;> rfl
  have hrevEq : h.reveals = ((waitModelOf ins).decl p).reveal := by
    rcases hp with rfl | rfl <;> rfl
  have hpart : ∀ d, (∃ i ∈ (waitModelOf ins).rowsOfS p,
      (i % 32 = 1 ∨ i % 32 = 2) ∧ i / 32 = d) → hw.memPartitioned d = true := by
    intro d hcon
    obtain ⟨i, hi, hm, -⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact absurd hm (by decide)
  refine ⟨⟨fun i hi => ?_, hplat, hblindEq, hlevEq, hrevEq, rfl, rfl⟩, ⟨h, ?_, hplat, rfl, rfl, rfl, rfl, rfl,
      (contractOf_page p).symm, ?_, ?_, ?_,
    fun i => by show i % 2 ^ 32 < 2 ^ 32; exact Nat.mod_lt i (by omega), ?_,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩, (fun _ => rfl),
    fun hcon => ?_, fun hcon => ?_, (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (by first | (exact hpart) | (intro hcon; obtain ⟨i, hi, hm⟩ := hcon; rw [hrowsS] at hi; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> cases hm <;> done) | (intro _; rfl)), (fun _ => rfl), ⟨0, rfl⟩, ?_,
    ⟨rfl, ?_⟩⟩⟩
  · rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · intro i hi
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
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
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> cases hm
  · exact absurd hcon (by
      rw [hrowsS]
      intro hcon2
      obtain ⟨i, hi, hm⟩ := hcon2
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> cases hm)
  · intro c
    constructor
    · intro hc
      change (false = true) at hc
      cases hc
    · intro hc
      obtain ⟨i, hi, hm, -⟩ := hc
      rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> cases hm
  · intro d hcon
    obtain ⟨i, hi, hm, -⟩ := hcon
    rw [hrowsS] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> exact absurd hm (by decide)

/-- The same for the model whose every instruction is the look. -/
theorem waitModel_witness_hw : ∃ h hw, (∀ p, p = waitTextA ∨ p = waitTextB →
    waitModel.rowsHold p h ∧ waitModel.hwOkS p hw) ∧
    h.faults = false ∧ h.cpuFaults = false ∧ hw.faults = false ∧ hw.cpuFaults = false ∧
    h.dmaCoherent = true ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes :=
  waitModelOf_witness_hw (ins := fun _ => .take 0 0) fun _ => .inl rfl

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
  obtain ⟨h, _, hkey, hfaults, hcpufaults, -, -, -⟩ := waitModel_witness_hw
  refine ⟨waitModel, [waitTextA, waitTextB], fun _ => h, [⟨0, 1, 0, 0, 0, 0, 0, 0⟩],
    fun _ => ((fun k => waitModel.init ([waitTextA, waitTextB].getD k "")), []),
    fun _ _ => none, 0,
    [(0, 0), (1, 0)], ?_, ⟨fun k => k, fun l hl => ?_⟩, ?_, ?_, ?_,
    waitsGroup_dual, rfl, fun _ => SysStep.wait, ?_, ?_, ?_⟩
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
  · intro k _
    exact ⟨hfaults, hcpufaults⟩
  · intro l _
    exact sessionWhole_noCrash fun s hs => absurd hs (Nat.not_lt_zero s)
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, (1, 0), List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
      · show (0 : Nat) < 2
        omega
      · exact ⟨0, 0, rfl, rfl, rfl, Or.inl (shown_none_iff.mpr (.inr rfl)),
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
      · exact ⟨0, 0, rfl, rfl, rfl, Or.inl (shown_none_iff.mpr (.inr rfl)),
          ⟨0, 1, 0, 0⟩, by
            show (⟨0, 1, 0, 0⟩ : Wire) ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0
            have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
            rw [ho]
            exact List.mem_singleton_self _, rfl, rfl, rfl⟩

end Gabbro.Core.Goal
