module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Site327Text
public import Core.Trusted.Proofs.K3.M1.LineSites
public import Core.Trusted.Proofs.K3.A.StepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-! The site-reached refuter (NV:327) over A and B: the invariant of reached states and the main statement. -/

/-- The invariant of the reached states of `r327`: every context stands at the head
    jump, at the tail send, or at the tail jump. -/
def Inv327 (u : CSys) : Prop :=
  ∀ c, (u.ctl c).pc = 0 ∨ (u.ctl c).pc = 2 ∨ (u.ctl c).pc = 3

theorem inv327_init {M : CodeModel} (hE : M.elaborate = elaborateText) :
    Inv327 (M.init r327) := by
  intro c
  refine Or.inl ?_
  show (Ctl.init (M.code r327) c).pc = 0
  simp only [Ctl.init, r327_entry_all hE c]

/-- One step of `r327` keeps the jump-over-send invariant. -/
theorem inv327_step {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    {s t : CSys} {e : Option CEv} (hs : Inv327 s) (hstep : M.step r327 h s e t) :
    Inv327 t := by
  intro c'
  simp only [CodeModel.step] at hstep
  cases hstep with
  | @act c _ _ _ _ _ _ _ hinstr hexec =>
    by_cases hc' : c' = c
    · subst hc'
      simp only [upd, ↓reduceIte]
      obtain (hpc0 | hpc2 | hpc3) := hs c'
      · rw [hpc0] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · subst hins
          cases hexec with
          | jump k => exact Or.inr (Or.inl rfl)
        · omega
        · omega
        · omega
      · rw [hpc2] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · omega
        · omega
        · subst hins
          cases hexec with
          | send _ _ _ _ _ _ => exact Or.inr (Or.inr (by
              simp only [Ctl.next, Ctl.atJoin, hpc2]))
        · omega
      · rw [hpc3] at hinstr
        obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
          r327_code_cases hE hinstr
        · omega
        · omega
        · omega
        · subst hins
          cases hexec with
          | jump k => exact Or.inr (Or.inl rfl)
    · simp only [upd, hc', ↓reduceIte]
      exact hs c'
  | @env r _ _ =>
    by_cases hr : r = .crash
    · subst hr
      refine Or.inl ?_
      show ((afterOutside (M.code r327) .crash s.ctl) c').pc = 0
      simp only [afterOutside, Ctl.init, r327_entry_all hE c']
    · have heq : afterOutside (M.code r327) r s.ctl = s.ctl := by
        cases r <;> simp only [afterOutside] <;> exact absurd rfl hr
      rw [heq]
      exact hs c'
  | @spec _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hs c'
  | @noise _ _ _ _ => exact hs c'
  | @glitch c _ _ _ _ _ _ _ _ =>
    by_cases hc' : c' = c
    · subst hc'
      simp only [upd, ↓reduceIte, Ctl.set]
      exact hs c'
    · simp only [upd, hc', ↓reduceIte]
      exact hs c'

/-- The invariant holds before every step of a trace from an invariant state. -/
theorem inv327_preState {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw} :
    ∀ {u : CSys} {tr : List (Option CEv × CSys)}, Inv327 u →
      Trace (M.step r327 h) u tr → ∀ k, Inv327 (preState u tr k) := by
  intro u tr hu htr
  induction htr with
  | nil s =>
    intro k
    cases k with
    | zero => exact hu
    | succ j =>
      simp only [preState, List.getLast?_nil, List.getElem?_nil, Option.map_none,
        Option.getD_none]
      exact hu
  | cons hstep _ ih =>
    rename_i s0 v0 e0 tr' htr'
    intro k
    cases k with
    | zero => exact hu
    | succ j =>
      rw [preState_cons_succ]
      exact ih (inv327_step hE hu hstep) j

/-- Every control a context of `r327` comes to over B stands at the head jump, the
    tail send, or the tail jump. -/
theorem visits327_pc {M : CodeModel} (hE : M.elaborate = elaborateText) {x : Execution}
    {hw : Hw} {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)} {u : TCtl} {rest : List (Nat × Ev)},
      Visits x (M.code r327) hw c t evs u rest →
      (t.pc = 0 ∨ t.pc = 2 ∨ t.pc = 3) → (u.pc = 0 ∨ u.pc = 2 ∨ u.pc = 3) := by
  intro t evs u rest hv
  induction hv with
  | @here t evs _ =>
    intro hpc
    exact hpc
  | @silent t t' u ins evs rest dm w hown hinstr hsilent hdom _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hsilent with
        | jump k => exact ih (Or.inr (Or.inl (by simp only [])))
      · omega
      · omega
      · omega
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent
      · omega
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent
      · subst hins
        cases hsilent with
        | jump k => exact ih (Or.inr (Or.inl (by simp only [])))
  | @emit t t' u ins i e evs rest dm w hown hinstr hemits hdom _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hemits
      · omega
      · omega
      · omega
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · omega
      · subst hins
        cases hemits with
        | send _ _ _ _ _ _ => exact ih (Or.inr (Or.inr (by
            simp only [TCtl.next, hpc2])))
      · subst hins
        cases hemits with
        | send _ _ _ _ _ _ => exact ih (Or.inr (Or.inr (by
            simp only [TCtl.next, hpc2])))
      · omega
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr
      · subst hins
        cases hemits
      · omega
      · omega
      · subst hins
        cases hemits
  | @tick t u p i evs rest hown htk hu _ ih =>
    intro hpc
    exact ih hpc
  | @touch t u p i evs rest hown htk _ ih =>
    intro hpc
    exact ih hpc
  | @spec t u i pc n w ds sc evs rest dm hown hdom hpcEq hn htr _ ih =>
    intro hpc
    exact ih hpc
  | @answer t u i m evs rest _ ih =>
    intro hpc
    exact ih hpc
  | @crash t u i evs rest _ ih =>
    intro _hpc
    exact ih (Or.inl (by simp only [TCtl.init, r327_entry_all hE c]))
  | @glitch t u i r v hh evs rest hg hown _ ih =>
    intro hpc
    exact ih hpc
  | @stopCrash t u i k evs rest rest' dm hown hinstr hdom htail _ ih =>
    intro hpc
    obtain (hpc0 | hpc2 | hpc3) := hpc
    · rw [hpc0] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins
    · rw [hpc2] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins
    · rw [hpc3] at hinstr
      obtain (⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩ | ⟨hcontra, hins⟩) :=
        r327_code_cases hE hinstr <;> cases hins

/-- NV:327: a refused well-formed text whose skipped send site is reached by no run. -/
theorem k3m1_nv327 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hSi : M.siteOf = siteOfAddr) (hacc : M.accepts r327 = false) :
    ∃ p s, ¬ M.accepts p ∧ WellFormedText p ∧ s < (sitesOf p).length ∧
      (∃ h, M.rowsHold p h) ∧ ∀ h, M.rowsHold p h →
      ¬ SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
      ¬ SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
        (deviceCtx p) s := by
  refine ⟨r327, 0, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r327_wellFormed, ?_, r327_rowsHold hE, ?_⟩
  · rw [r327_sitesOf]
    simp only [List.length_cons, List.length_nil]
    omega
  · intro h _
    constructor
    · intro hSR
      obtain ⟨tr, k, c, -, -, -, -, -, -, htr, -, -, hsite⟩ := hSR
      have hpc1 : ((preState (M.init r327) tr k).ctl c).pc = 1 := by
        apply r327_siteOfAddr
        rw [← hSi]
        exact hsite
      have hinv := inv327_preState hE (inv327_init hE) htr k c
      omega
    · intro hSR
      obtain ⟨x, c, evsB, u, iB, eB, restB, -, -, -, -, -, -, -, -, hvisits, hsiteB, -, -, -⟩ := hSR
      have hpc1 : u.pc = 1 := by
        apply r327_siteOfAddr
        rw [← hSi]
        exact hsiteB
      have hinit : (TCtl.init (M.code r327) c).pc = 0 := by
        simp only [TCtl.init, r327_entry_all hE c]
      have hpcases := visits327_pc hE hvisits (Or.inl hinit)
      omega

end Gabbro.Core.Goal.M1.RefNamed
