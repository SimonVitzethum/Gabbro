module

public import Core.Lang.M0a.Proofs.Goal.MachineS
public import Core.Lang.M0a.Proofs.Goal.Static
public import Core.Trusted.Proofs.Platform.Unwired

/-
  The conjunct of the goal on S about programs together (`goal_system`): no text of the stage declares a session, nor
  does the empty text, which stands behind an index outside the system, so no link connects two of them, and the image
  of each goes on alone (`image_onward`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

theorem declLines_empty : declLines "" = [] := by rfl

theorem session_empty (ch : Nat) : (Decl.ofText "").session ch = none :=
  Headed.session (limit := 0) (parties := 0) (links := []) (questions := []) (es := [])
    (fun d hd => by rw [declLines_empty] at hd; cases hd) ch

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
include ha

/-- No text of the system declares a session, and none stands behind an index outside it. -/
theorem simage_session {ps : List String} (hp : ∀ p ∈ ps, M.accepts p) (k ch : Nat) :
    (M.simage (ps.getD k "")).decl.session ch = none := by
  show (Decl.ofText (ps.getD k "")).session ch = none
  rw [List.getD_eq_getElem?_getD]
  cases h : ps[k]? with
  | none => exact session_empty ch
  | some p =>
    obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha (hp p (List.mem_of_getElem? h))
    exact hc.session ch

variable (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)
include hr ho

/-- Every run of the image of an accepted text goes on to an advance of its thread, a wait for an answer included. -/
theorem image_onward {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) : S.GoesOn (M.simage t) os hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  cases hc : p.code.alone with
  | false => exact OnS.Prog.Ok.crew_onward hp hc M hr ho hos hh
  | true =>
  replace hp : p.Lone := ⟨hp, hc⟩
  have H := OnS.prog_host M hr ho hp hos hh
  have R := OnS.prog_ends hp
  intro tr s k th hrun h1 hk hd _
  obtain ⟨u, d, t', hb, _⟩ := (OnS.tells_run R.toRuns H h1 (OnS.tells_start R.toRuns H) hrun.2).1.on
  obtain ⟨rfl, rfl⟩ := hb.unique hk
  obtain ⟨a, s₁, e, s', h2, h3, m, args, r, qs, rfl, h4⟩ := OnS.Alive.speaks R H (hb.on hd) hb hd rfl
  have own := (OnS.prog_seen M hr ho hp hos hh h1 hrun.2).own
  refine ⟨_, ⟨⟨s', h1.append h2⟩, OnS.own_keeps fun q hq => (List.mem_append.mp hq).elim (own q) fun hq =>
    (h3 q hq).own⟩, fun q hq => (h3 q hq).sound, tr.length + a.length, Nat.le_add_right _ _,
    .inl ⟨s₁, m, args, r, qs, ?_, h4.imp id fun h => h.imp id .inr⟩⟩
  rw [← List.append_assoc, ← List.length_append, List.getElem?_concat_length]

theorem goal_system : SystemLeg M := by
  intro ps oss hws w hp hk _
  refine S.systemKept_unlinked (simage_session M ha hp) (fun k h => ?_) w
  refine image_onward M ha hr ho ?_ (hk k h).2 (hk k h).1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact hp _ (List.getElem_mem h)

end Gabbro.Core.Lang.M0a
