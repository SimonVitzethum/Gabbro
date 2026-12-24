module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Alloc

/-
  A thread at a line does this line, whatever it is, and stands at the next one (`strides`): the theorems of the forms
  together. What the host answers is open, the place of a room too.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u v w : Mid} {d : Due} {p : Pt}
  {e e' : Option Deed}

/-- A thread at a line does the line. -/
theorem strides (hy : I.yard = none) (h : Rel P M u d p) : Stride P M u d p := by
  obtain ⟨R, B, L, k, K, o⟩ := u
  have ho : o = false := h.over
  subst ho
  cases k with
  | set => exact set_form h
  | cond => exact cond_form h
  | alt => exact alt_form h
  | loop => exact loop_form h
  | done =>
    obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
    cases K with
    | nil => exact hF.2.elim
    | cons m K =>
      obtain ⟨_, l', hj, hF⟩ := hF
      rcases hj with hj | hj
      · exact close (o' := .no) .pop trivial hf (by rw [show p.rip = l' from hj]; exact hF) trivial hH
      · refine .take (.go (i := .jmp l') hj rfl trivial fun _ => ?_)
        exact close (o' := .no) .pop trivial hf hF trivial (hH.frame (.of (fun _ _ => rfl) rfl rfl))
  | atom a k =>
    cases a with
    | more x on => exact (h.fine.here.2.2 hy).elim
    | load => exact load_form (Img.cell_none hy _) h
    | store => exact store_form (Img.cell_none hy _) h
    | allocS => exact alloc_form h
    | free => exact free_form (Img.cell_none hy _) h
    | send => exact send_form h
    | ask => exact let ⟨e, h1, h2, h3⟩ := ask_form h; .here (.inl ⟨e, _, h1, h2, h3⟩)
    | take => exact take_form h
    | present => exact present_form h
    | payload => exact payload_form h
    | assert => exact assert_form h
    | stop => exact stop_form hy h

end Gabbro.Core.Lang.M0a.OnS.Forward
