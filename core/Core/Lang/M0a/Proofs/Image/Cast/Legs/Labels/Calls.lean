module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Blank
public import Core.Lang.M0a.Proofs.Image.Several.Sight

/-
  Labels at the calls of a thread next to others: a call of a thread without labels leaves none, and the thread it
  starts begins without one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {img : S.SImage} {t : S.Thread} {s : S.SState} {k j : Nat} {e : S.SEv}

/-- An answered call. -/
theorem Spotless.called (h : Spotless τ k) (M : Stainless τ) (hl : ∀ q, img.decl.qlabel q = 0)
    (ht : s.threads k = some t) (n r : Nat) (args : List Nat) :
    Stainless (S.Taint.step0 img τ (s, .call k n args r [])) ∧
      ∀ j, (j = k ∨ s.threads j = none) → Spotless (S.Taint.step0 img τ (s, .call k n args r [])) j := by
  have hz : ∀ q ∈ t.buf.zip (τ.buf k), q.2 = 0 := fun q hq => M.buf k _ (List.of_mem_zip hq).2
  have hq : ((img.io.input n args).map img.decl.qlabel).getD 0 = 0 := by
    cases img.io.input n args with
    | none => rfl
    | some q => exact hl q
  have hb : (match (some t : Option S.Thread), img.io.reads n args with
      | some t, some (a, len) => τ.range t k a len
      | _, _ => 0) = 0 := by
    split
    · exact M.range _ _
    · rfl
  have hs := M.shape
  have hp := pc_spotless h.pcs
  have ha := h.args
  have hw := h.whole
  have hf := h.flag
  have hlab : ∀ {c : Prop} {_ : Decidable c}, (((img.io.input n args).map img.decl.qlabel).getD 0 ||| τ.args k |||
      (match (some t : Option S.Thread), img.io.reads n args with
      | some t, some (a, len) => τ.range t k a len
      | _, _ => 0)) ||| (if c then τ.shape else 0) = 0 := fun {c} _ =>
    or_zero (or_zero (or_zero hq ha) hb) (ite_blank hs rfl)
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [S.Taint.step0, ht]
    refine ⟨fun k' => ?_, fun x => ?_, M.dur, ?_⟩
    · dsimp only
      split
      · split
        · exact nofun
        · rw [show S.wordPendings [] = [] from rfl, List.map_nil, List.append_nil]
          exact M.buf k
      · exact M.buf k'
    · dsimp only
      cases img.io.maps n args r with
      | some x' =>
        dsimp only
        split
        · rfl
        · exact laid_blank hz M.mem x
      | none =>
        dsimp only
        split
        · exact laid_blank hz M.mem x
        · exact M.mem x
    · exact or_zero (or_zero hs (ite_blank (or_zero ha hp) rfl)) (ite_blank ha rfl)
  · have hr : j = k → ∀ q, τ.reg j q = 0 := fun hj => hj ▸ h.reg
    simp only [S.Taint.step0, ht]
    refine ⟨?_, fun q => ?_, ?_⟩
    · dsimp only
      split
      · exact fun e he => List.mem_singleton.mp he ▸ hlab
      · next h1 =>
        obtain rfl : j = k := hj.resolve_right fun h2 => h1 (by rw [h2]; rfl)
        exact h.pcs
    · refine ite_blank (ite_blank hlab (ite_blank ha hw)) (ite_blank hp (ite_blank (or_zero hf hp) ?_))
      split
      · exact hw
      · next h1 => exact hr (hj.resolve_right fun h2 => h1 (.inr (by rw [h2]; rfl))) q
    · dsimp only
      split
      · exact hw
      · next h1 =>
        obtain rfl : j = k := hj.resolve_right fun h2 => h1 (.inr (by rw [h2]; rfl))
        exact hf

/-- A call leaves the labels of the threads there are but its own. -/
theorem call_unstirred {n r : Nat} {args : List Nat} {ps : List S.Pending} (hj : j ≠ k) (h : s.threads j ≠ none) :
    Unstirred τ (S.Taint.step0 img τ (s, .call k n args r ps)) j := by
  have h1 : ¬ (s.threads j).isNone = true := fun h1 => h (Option.isNone_iff_eq_none.mp h1)
  have h2 : ∀ {c : Prop}, ¬ ((j = k ∧ c) ∨ (s.threads j).isNone = true) := fun h2 => h2.elim (fun h => hj h.1) h1
  refine ⟨if_neg h1, fun q => ?_, if_neg h2⟩
  exact (else_and hj).trans ((else_and hj).trans ((else_and hj).trans (if_neg h2)))

/-- A look that finds nothing. -/
theorem Spotless.missed (h : Spotless τ k) : Spotless (S.Taint.step0 img τ (s, .miss k)) k :=
  ⟨h.pcs, fun q => ite_blank h.args (ite_blank (pc_spotless h.pcs)
    (ite_blank (or_zero h.flag (pc_spotless h.pcs)) (h.reg q))), h.flag⟩

/-- A signal that ends a wait. -/
theorem Spotless.broken (h : Spotless τ k) (ht : s.threads k = some t) :
    Spotless (S.Taint.step0 img τ (s, .intr k)) k := by
  simp only [S.Taint.step0, ht]
  exact ⟨h.pcs, fun q => ite_blank h.args (ite_blank (pc_spotless h.pcs)
    (ite_blank (or_zero h.flag (pc_spotless h.pcs)) (h.reg q))), h.flag⟩

theorem miss_unstirred (hj : j ≠ k) : Unstirred τ (S.Taint.step0 img τ (s, .miss k)) j :=
  ⟨rfl, fun _ => (else_and hj).trans ((else_and hj).trans (else_and hj)), rfl⟩

theorem intr_unstirred (hj : j ≠ k) : Unstirred τ (S.Taint.step0 img τ (s, .intr k)) j :=
  ⟨rfl, fun _ => (else_and hj).trans ((else_and hj).trans (else_and hj)), rfl⟩

/-- The steps that are of no instruction and of no call. -/
def Faint : S.SEv → Prop
  | .exec .. | .call .. | .miss _ | .intr _ | .crash => False
  | e => S.Ledger.Tame e

/-- A step of no instruction and of no call changes no label of a thread, and gives none. -/
theorem Stainless.faint (M : Stainless τ) (he : Faint e) : Stainless (S.Taint.step0 img τ (s, e)) ∧
    ∀ j, Unstirred τ (S.Taint.step0 img τ (s, e)) j := by
  cases e <;> first | cases he; done | skip
  case drain k p =>
    refine ⟨⟨fun k' => ?_, fun x => ite_blank ?_ (M.mem x), M.dur, M.shape⟩, fun _ => ⟨rfl, fun _ => rfl, rfl⟩⟩
    · simp only [S.Taint.step0]
      split
      · exact fun l hl => M.buf k l (List.mem_of_mem_tail hl)
      · exact M.buf k'
    · cases hb : τ.buf k with
      | nil => rfl
      | cons a l => exact M.buf k a (hb ▸ List.mem_cons_self)
  case spec k sc obs =>
    simp only [S.Taint.step0]
    split
    · exact ⟨⟨M.buf, M.mem, M.dur, M.shape⟩, fun _ => ⟨rfl, fun _ => rfl, rfl⟩⟩
    · exact ⟨M, fun _ => .refl⟩
  all_goals first
    | exact ⟨M, fun _ => .refl⟩
    | exact ⟨⟨M.buf, M.mem, fun x => ite_blank (M.mem x) (M.dur x), M.shape⟩, fun _ => ⟨rfl, fun _ => rfl, rfl⟩⟩

end Gabbro.Core.Lang.M0a.OnS
