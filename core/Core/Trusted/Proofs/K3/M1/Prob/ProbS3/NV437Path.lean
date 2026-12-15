module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.NV437Late3
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The schedule path invariant along the whole draw path of `p_ends` (assignment
  K3-W9, for NV:437), its draw at each stage, and the nonvacuous witness: the
  schedule reaches a history that has not ended within `100` steps with positive
  probability, and the ending bound keeps that probability below `1`.
-/

/-- The schedule path invariant at every stage. -/
theorem endsSchedPath_inv {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) (k : Nat) :
    endsSchedPathInv M os hw hos k := by
  induction k with
  | zero =>
      refine ⟨ReachedG.nil, endsInv_start os, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show S.stepsOfS (M.simage p_ends) os 0 [] = 0 - (if 4 ≤ 0 then 1 else 0)
        simp only [S.stepsOfS, List.range_zero, List.filter_nil, List.length_nil,
          show ¬ (4 : Nat) ≤ 0 from by decide, ↓reduceIte, Nat.sub_self]
      · intro _
        rfl
      · intro hh; exact absurd hh (by decide)
      · intro ch hch
        simp only [endsSchedPath, fillPath_zero, List.not_mem_nil] at hch
      · intro t ht0
        have ht0' : (S.SState.start os).threads 0 = some t := ht0
        have htt : t = S.Thread.start os.startRegs os.startFlags := by
          injection ht0' with h'
          exact h'.symm
        subst htt
        refine ⟨rfl, rfl, ?_, ?_⟩
        · intro hh; exact absurd hh (by decide)
        · intro hh; rcases hh with hh | hh <;> exact absurd hh (by decide)
      · show (S.SState.start os).offer = if 0 = 4 then [(0, 0)] else []
        simp only [S.SState.start, show ¬ (0 : Nat) = 4 from by decide, ↓reduceIte]
  | succ k ih =>
      have hkstage : k ≤ 4 ∨ (5 ≤ k ∧ k ≤ 8) ∨ (9 ≤ k ∧ k ≤ 12) ∨ (13 ≤ k ∧ k ≤ 16) ∨
          17 ≤ k := by omega
      rcases hkstage with hk | hk | hk | hk | hk
      · exact endsSchedPath_succ_early1 hE hf ht hos hos0 hhw hk ih
      · exact endsSchedPath_succ_early2 hE hf ht hos hos0 hhw hk.1 hk.2 ih
      · exact endsSchedPath_succ_late1a hE hf ht hos hos0 hhw hk.1 hk.2 ih
      · exact endsSchedPath_succ_late1b hE hf ht hos hos0 hhw hk.1 hk.2 ih
      · exact endsSchedPath_succ_late2 hE hf ht hos hos0 hhw hk ih

/-- The draw of the schedule at stage `k` of its path for `p_ends`: the fair coin at
    the input call (stage `4`), nothing elsewhere. -/
theorem endsSchedPath_draw {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) (k : Nat) :
    S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) os hw hos 999 0 (endsSchedPath M os hw hos k)) =
      if k = 4 then some [1, 1] else none := by
  obtain ⟨hreached, hinv, -, -, -, -, hthreadk, hofferk⟩ :=
    endsSchedPath_inv hE hf ht hos hos0 hhw k
  obtain ⟨honly, ⟨t, ht0⟩, hinvt⟩ := hinv
  obtain ⟨hentryt, hbuft, hrip16, hblockedc, hdonec, hrdi, hrax2c, hrax8c, hrax15c, hr12c,
    hraxltc, hrbxc, hflags6c, hloopc⟩ := hinvt t ht0
  obtain ⟨hdonef, hripk, hblocked2, hblocked34⟩ := hthreadk t ht0
  have hio : (M.simage p_ends).io = S.genericContract.io :=
    (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
  have hrandom0 : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
  have hripdisj : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨
      t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨
      t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
  by_cases hk4 : k = 4
  · subst hk4
    rw [if_pos rfl]
    have hrip2 : t.rip = 2 := hripk
    have hcode : (M.simage p_ends).code t.rip = some .syscall := by
      rw [ends_code_table hf ht, hrip2]; rfl
    have hrax0 : t.reg .rax = 0 := hrax2c hrip2
    have hblockedtrue : t.blocked = true := hblocked34 (Or.inr rfl)
    have hblockedf : ¬ t.blocked = false := fun hh => by rw [hblockedtrue] at hh; cases hh
    have hofferk4 : (S.lastS os (endsSchedPath M os hw hos 4)).offer = [(0, 0)] := by
      rw [hofferk]; exact if_pos rfl
    have hoffer : (0, t.reg .rax) ∈ (S.lastS os (endsSchedPath M os hw hos 4)).offer := by
      rw [hofferk4, hrax0]; exact List.mem_cons_self
    have hpickA := schedPick_call_input (privQ := 999) (privA := 0) (hw := hw) hos ht0
      hdonef hcode hrax0 hblockedf hoffer
    have hinput0 : (M.simage p_ends).io.input 0 t.args = some 0 := by
      rw [hio]
      exact congrArg some (show t.args.getD 0 0 = 0 from
        hrdi (by rw [hrip2]; exact Nat.le_succ_of_le (Nat.le_refl 1)))
    rw [hpickA]
    show (match (M.simage p_ends).io.input 0 t.args with
      | some q => if (M.simage p_ends).decl.random q = [] then none
        else some ((M.simage p_ends).decl.random q)
      | none => none) = some [1, 1]
    rw [hinput0]
    show (if (M.simage p_ends).decl.random 0 = [] then none
      else some ((M.simage p_ends).decl.random 0)) = some [1, 1]
    rw [hrandom0]; rfl
  · rw [if_neg hk4]
    rcases hripdisj with hripL | hripL | hripL | hripL | hripL | hripL | hripL | hripL |
      hripL | hripL | hripL | hripL | hripL | hripL | hripL | hripL | hripL
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hrax0 : t.reg .rax = 0 := hrax2c hripL
      by_cases hblockedf : t.blocked = false
      · have hpickA := schedPick_wait (privQ := 999) (privA := 0) (hw := hw) hos ht0
          hdonef hcode hrax0 hblockedf
        rw [hpickA]; rfl
      · have hblockedtrue : t.blocked = true := by
          cases hb : t.blocked with
          | false => exact absurd hb hblockedf
          | true => rfl
        by_cases hoffer : (0, t.reg .rax) ∈ (S.lastS os (endsSchedPath M os hw hos k)).offer
        · exfalso
          have hk4' : k = 4 := by
            have hoff0 : (S.lastS os (endsSchedPath M os hw hos k)).offer = [] := by
              rw [hofferk, if_neg hk4]
            rw [hoff0] at hoffer
            cases hoffer
          exact hk4 hk4'
        · have hpickA := schedPick_offer (privQ := 999) (privA := 0) (hw := hw) hos ht0
            hdonef hcode hrax0 hblockedf hoffer
          rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRR .r12 .rax) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRR (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rbx 1) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.cmp .rax .rbx) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_cmp (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hk8 : k = 8 := by
        have hkgt : 4 < k := by
          by_contra hle
          push_neg at hle
          have hkcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
          rcases hkcases with hk | hk | hk | hk | hk <;> subst hk <;>
            rw [hripk] at hripL <;> simp only [stageRip] at hripL <;>
            exact absurd hripL (by decide)
        have hkcases : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k := by omega
        rcases hkcases with hk | hk | hk | hk | hk9le
        · subst hk; rw [hripk] at hripL; simp only [stageRip] at hripL
          exact absurd hripL (by decide)
        · subst hk; rw [hripk] at hripL; simp only [stageRip] at hripL
          exact absurd hripL (by decide)
        · subst hk; rw [hripk] at hripL; simp only [stageRip] at hripL
          exact absurd hripL (by decide)
        · exact hk
        · exfalso
          have hstagek : stageRip k = 9 + (k - 17) % 8 ∨ stageRip k = k := by
            by_cases hk16 : k ≤ 16
            · right
              have hkcases : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨
                  k = 15 ∨ k = 16 := by omega
              rcases hkcases with hk | hk | hk | hk | hk | hk | hk | hk <;> subst hk <;> rfl
            · left
              have hk17eq : k = (k - 17) + 17 :=
                (Nat.sub_add_cancel (show 17 ≤ k from Nat.lt_of_not_le hk16)).symm
              have htmp : stageRip ((k - 17) + 17) = 9 + (k - 17) % 8 := rfl
              rwa [← hk17eq] at htmp
          rw [hripk] at hripL
          rcases hstagek with hstagek | hstagek <;> rw [hstagek] at hripL
          · exact absurd (Nat.le_trans (Nat.le_add_right 9 ((k - 17) % 8))
              (Nat.le_of_eq hripL)) (by decide)
          · exact absurd (Nat.le_trans hk9le (Nat.le_of_eq hripL)) (by decide)
      subst hk8
      have hcode : (M.simage p_ends).code t.rip = some (.jcc .e 9) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hbefore : S.beforeHwS (endsSchedPath M os hw hos 8) =
          endsSchedPath M os hw hos 8 :=
        beforeHwS_of_not_bad (by
          have hinv8 := endsSchedPath_inv hE hf ht hos hos0 hhw 8
          exact hinv8.2.2.2.2.2.1)
      have hvalid : S.ValidS (M.simage p_ends) os hw
          (schedPick (M.simage p_ends) os hw hos 999 0) :=
        sched_valid_ends hE hf ht hos hos0 hhw 0 (by
          have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22; omega)
      obtain ⟨-, -, hcompk, -⟩ := endsHistInv_of_reached hE hf ht hos hos0 hhw hvalid
        (endsSchedPath_inv hE hf ht hos hos0 hhw 8).1
      have ht0b : (S.lastS os (S.beforeHwS (endsSchedPath M os hw hos 8))).threads 0 =
          some t := by
        rw [hbefore]; exact ht0
      obtain ⟨haiff, hav, harax, har12, haloop, hstepsb⟩ := hcompk t ht0b
      rw [hbefore] at haiff hav harax har12 haloop hstepsb
      have hfa1 : S.firstAnswerS (M.simage p_ends) 0 (endsSchedPath M os hw hos 8) =
          some 1 := (endsSchedPath_inv hE hf ht hos hos0 hhw 8).2.2.2.2.1 (by decide)
      have hrax1 : t.reg .rax = 1 :=
        (hr12c (by rw [hripL]; decide) (by rw [hripL]; decide)).symm.trans
          (har12 1 hfa1 (by rw [hripL]; decide))
      have hrbx1 : t.reg .rbx = 1 := hrbxc (by rw [hripL]; decide)
      have hcc : S.Cond.e.holds t.flags = true := by
        rw [hflags6c hripL, hrax1, hrbx1]; rfl
      have hpickA := schedPick_exec_jcc_taken (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcc hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 4) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hrax4 : t.reg .rax = 4 := hrax8c hripL
      have hraxne : ¬ t.reg .rax = 0 := by rw [hrax4]; decide
      have hinput4 : (M.simage p_ends).io.input 4 t.args = none := by
        rw [hio]; rfl
      have hpickA := schedPick_call_other (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hraxne
      rw [hpickA]; simp only [S.drawS, hrax4, hinput4]
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdi 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rsi 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rdx 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .r10 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .r8 0) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some (.movRI .rax 1) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_movRI (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl
    · have hcode : (M.simage p_ends).code t.rip = some .syscall := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hrax1 : t.reg .rax = 1 := hrax15c hripL
      have hraxne : ¬ t.reg .rax = 0 := by rw [hrax1]; decide
      have hinput1 : (M.simage p_ends).io.input 1 t.args = none := by
        rw [hio]; rfl
      have hpickA := schedPick_call_other (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hraxne
      rw [hpickA]; simp only [S.drawS, hrax1, hinput1]
    · have hcode : (M.simage p_ends).code t.rip = some (.jmp 9) := by
        rw [ends_code_table hf ht, hripL]; rfl
      have hcode_ne : ¬ (M.simage p_ends).code t.rip = some .syscall := by
        rw [hcode]; intro hh; cases Option.some.inj hh
      have hpickA := schedPick_exec_jmp (privQ := 999) (privA := 0) (hw := hw) hos ht0
        hdonef hcode hcode_ne
      rw [hpickA]; rfl

/-- NV:437 for `p_ends` on S: the schedule adversary reaches a non-ending history
    within `100` steps with positive probability, and its ending probability is
    below `1`. -/
theorem k3m1_nv437 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hacc : M.accepts p_ends) :
    ∃ p os hw c n pr r, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧
      S.OsOk (M.scontract p) os ∧
      (c, n, pr, r) ∈ (M.simage p).decl.ends ∧ 0 < pr ∧ (pr : ℚ) < (r : ℚ) ∧
      S.ValidS (M.simage p) os hw A ∧
      ∃ m, 0 < S.probS (M.simage p) os hw A
          (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m ∧
        S.probS (M.simage p) os hw A
          (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m < 1 := by
  obtain ⟨hw, hhw, -, -, -⟩ := ends_hwOkS_exists hE hf ht
  have hos : S.OsOk S.genericContract S.genericOs := Gabbro.Core.S.osOk_genericOs.1
  have hos0 : S.OsOk (M.scontract p_ends) S.genericOs := by
    rw [scontract_eq_generic pEnds_text.2.2.1 pEnds_text.2.2.2.2]
    exact hos
  have hpriv0 : (0 : Nat) < 2 ^ 64 := by
    have h22 := Gabbro.Core.Goal.M1.RefAB.pow64_ge_22
    omega
  have hvalid : S.ValidS (M.simage p_ends) S.genericOs hw
      (schedPick (M.simage p_ends) S.genericOs hw hos 999 0) :=
    sched_valid_ends hE hf ht hos hos0 hhw 0 hpriv0
  have hends : (M.simage p_ends).decl.ends = [(0, 100, 1, 2)] := pEnds_decl.1
  refine ⟨p_ends, S.genericOs, hw, 0, 100, 1, 2,
    schedPick (M.simage p_ends) S.genericOs hw hos 999 0,
    hacc, hhw, hos0, ?_, Nat.one_pos, ?_, hvalid, 120, ?_, ?_⟩
  · rw [hends]; exact List.mem_cons_self
  · simp only [Nat.cast_ofNat]; exact one_lt_two
  · classical
    have hpath := endsSchedPath_inv hE hf ht hos hos0 hhw 120
    obtain ⟨hreached, hinv120, hsteps120, -, -, hnotbad120, hthread120, -⟩ := hpath
    have hbefore120 : S.beforeHwS (endsSchedPath M S.genericOs hw hos 120) =
        endsSchedPath M S.genericOs hw hos 120 :=
      beforeHwS_of_not_bad hnotbad120
    have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
      rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
      simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
    obtain ⟨-, ⟨t120, ht120⟩, hinvt120⟩ := hinv120
    obtain ⟨hentry120, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hinvt120 t120 ht120
    obtain ⟨hdone120, -, -, -⟩ := hthread120 t120 ht120
    have hwithout : S.WithoutEndS (M.simage p_ends) S.genericOs 0 100
        (S.beforeHwS (endsSchedPath M S.genericOs hw hos 120)) := by
      rw [hbefore120]
      refine ⟨Or.inl ?_, Or.inl ⟨0, t120, ht120, hdone120, ?_⟩⟩
      · rw [hsteps120]
        decide
      · rw [hentry120]; exact hctx0
    have hf0 : ∀ h, S.ReachedS (M.simage p_ends) S.genericOs hw
        (schedPick (M.simage p_ends) S.genericOs hw hos 999 0) h →
        0 ≤ (if S.WithoutEndS (M.simage p_ends) S.genericOs 0 100 (S.beforeHwS h)
          then 1 else 0 : ℚ) := by
      intro h _
      by_cases hh : S.WithoutEndS (M.simage p_ends) S.genericOs 0 100 (S.beforeHwS h)
      · rw [if_pos hh]; exact zero_le_one
      · rw [if_neg hh]
    have hpos : ∀ h ws, S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h) = some ws →
        0 < (ws.sum : ℚ) := by
      intro h ws hdraw
      cases hA1 : (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h).1 with
      | none =>
          have hdraw0 : S.drawS (M.simage p_ends)
              (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h) = none := by
            show (match (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h).1 with
              | some (.call _ n args _ _) => match (M.simage p_ends).io.input n args with
                | some q => if (M.simage p_ends).decl.random q = [] then none
                  else some ((M.simage p_ends).decl.random q)
                | none => none
              | _ => none) = none
            rw [hA1]
          rw [hdraw0] at hdraw
          cases hdraw
      | some ev =>
          cases ev with
          | call k0 n0 args0 r0 ps0 =>
              by_cases hq : (M.simage p_ends).io.input n0 args0 = some 0
              · have hinput : (M.simage p_ends).io.input n0 args0 = some 0 := hq
                have hrq : (M.simage p_ends).decl.random 0 = [1, 1] := pEnds_decl.2
                have hdraw2 : S.drawS (M.simage p_ends)
                    (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h) = some [1, 1] := by
                  show (match (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h).1 with
                    | some (.call _ n args _ _) => match (M.simage p_ends).io.input n args with
                      | some q => if (M.simage p_ends).decl.random q = [] then none
                        else some ((M.simage p_ends).decl.random q)
                      | none => none
                    | _ => none) = some [1, 1]
                  simp only [hA1, hinput, hrq, ↓reduceIte]
                rw [hdraw2] at hdraw
                injection hdraw with hws'
                subst hws'
                exact_mod_cast (show (0 : Nat) < 2 by decide)
              · by_cases hinput : (M.simage p_ends).io.input n0 args0 = none
                · have hdraw0 : S.drawS (M.simage p_ends)
                      (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h) = none := by
                    show (match (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h).1 with
                      | some (.call _ n args _ _) => match (M.simage p_ends).io.input n args with
                        | some q => if (M.simage p_ends).decl.random q = [] then none
                          else some ((M.simage p_ends).decl.random q)
                        | none => none
                      | _ => none) = none
                    simp only [hA1, hinput]
                  rw [hdraw0] at hdraw
                  cases hdraw
                · have hinput' : ∃ q, (M.simage p_ends).io.input n0 args0 = some q := by
                    cases hio2 : (M.simage p_ends).io.input n0 args0 with
                    | none => exact absurd hio2 hinput
                    | some q => exact ⟨q, rfl⟩
                  obtain ⟨q, hq2⟩ := hinput'
                  have hrq : (M.simage p_ends).decl.random q = if q = 0 then [1, 1] else [] :=
                    ends_random_decl hf q
                  by_cases hq0 : q = 0
                  · subst hq0
                    have hdraw2 : S.drawS (M.simage p_ends)
                        (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h) =
                        some [1, 1] := by
                      show (match (schedPick (M.simage p_ends) S.genericOs hw hos 999 0 h).1 with
                        | some (.call _ n args _ _) => match (M.simage p_ends).io.input n args with
                          | some q => if (M.simage p_ends).decl.random q = [] then none
                            else some ((M.simage p_ends).decl.random q)
                          | none => none
                        | _ => none) = some [1, 1]
                      simp only [hA1, hq2, pEnds_decl.2, ↓reduceIte]
                    rw [hdraw2] at hdraw
                    injection hdraw with hws'
                    subst hws'
                    exact_mod_cast (show (0 : Nat) < 2 by decide)
                  · simp only [S.drawS, hA1, hq2, hrq, hq0, ↓reduceIte] at hdraw
          | _ => simp only [S.drawS, hA1] at hdraw
    have hfH : (0 : ℚ) < (if S.WithoutEndS (M.simage p_ends) S.genericOs 0 100
        (S.beforeHwS (endsSchedPath M S.genericOs hw hos 120)) then 1 else 0) := by
      rw [if_pos hwithout]
      exact zero_lt_one
    have hreached120 : ∀ k, k ≤ 120 → S.ReachedS (M.simage p_ends) S.genericOs hw
        (schedPick (M.simage p_ends) S.genericOs hw hos 999 0)
        (endsSchedPath M S.genericOs hw hos k) :=
      fun k _ => (endsSchedPath_inv hE hf ht hos hos0 hhw k).1
    have hdrawable120 : ∀ k, k < 120 → Ref.Drawable (S.drawS (M.simage p_ends)
        (schedPick (M.simage p_ends) S.genericOs hw hos 999 0
          (endsSchedPath M S.genericOs hw hos k)))
        ((fun j => if j = 4 then 1 else 0) k) := by
      intro k _
      have hdrawk := endsSchedPath_draw hE hf ht hos hos0 hhw k
      by_cases hk4 : k = 4
      · subst hk4
        rw [hdrawk, if_pos rfl]
        intro ws hws
        injection hws with hws'
        subst hws'
        exact ⟨by decide, by decide⟩
      · rw [hdrawk, if_neg hk4]
        intro ws hws
        cases hws
    show 0 < expOfG (fun _ ch => S.drawS (M.simage p_ends) ch) (S.fillS S.genericOs hw)
      (schedPick (M.simage p_ends) S.genericOs hw hos 999 0)
      (fun h => if S.WithoutEndS (M.simage p_ends) S.genericOs 0 100 (S.beforeHwS h)
        then 1 else 0) 120 []
    exact expOfG_pos_path hf0 hpos 120 (fun j => if j = 4 then 1 else 0)
      hreached120 hdrawable120 hfH
  · have hG := k3m1_ends_probGuaranteesS hE hf ht hos hos0 hhw
    have hle := hG.1 0 100 1 2 (by rw [hends]; exact List.mem_cons_self) 120
    simp only [Nat.cast_one, Nat.cast_ofNat] at hle
    exact lt_of_le_of_lt hle (sub_lt_self 1 (div_pos zero_lt_one zero_lt_two))

end Gabbro.Core.Goal.M1