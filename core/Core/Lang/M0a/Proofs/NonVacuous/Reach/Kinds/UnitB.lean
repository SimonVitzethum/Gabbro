module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.After
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Store
public import Core.Trusted.Proofs.Runs.SecureAEndObs

/-
  A run of B through a whole unit, to the end of all contexts (`open_unitB`): the end of the one context of the text is
  visible, its tick is hidden, and after its touch nothing of a context follows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- An end reads no arrival. -/
theorem end_quiet {code : Code} {decl : Decl} {hw : Hw} {s t : CSys} {c : Ctx} {sh d cell x : Nat} {v rd : Bool}
    (h : CStep code decl hw s (some (.act c (some (.endCtx c sh)) v d cell x rd)) t) : rd = false := by
  generalize hr : some (Step.endCtx c sh) = r at h
  cases h with
  | act _ _ _ _ _ hE => cases hE <;> first | rfl | cases hr

theorem untimed_end {o : Option Axiomatic.Ev} {c : Ctx} {sh : Nat}
    (h : o.map Ev.untimed = some (Ev.endCtx c sh).untimed) : o = some (.endCtx c sh) := by
  cases o with
  | none => cases h
  | some e => cases e <;> first | exact congrArg some (Option.some.inj h) | cases Option.some.inj h

theorem untimed_tick {o : Option Axiomatic.Ev} {c : Ctx} {d : Nat} {r : Bool}
    (h : o.map Ev.untimed = some (Ev.tick c d r).untimed) : ∃ d, o = some (.tick c d r) := by
  cases o with
  | none => cases h
  | some e => cases e <;> cases Option.some.inj h; exact ⟨_, rfl⟩

theorem untimed_touch {o : Option Axiomatic.Ev} {c : Ctx} {a b : Nat}
    (h : o.map Ev.untimed = some (Ev.touch c a b).untimed) : o = some (.touch c a b) := by
  cases o with
  | none => cases h
  | some e => cases e <;> first | exact congrArg some (Option.some.inj h) | cases Option.some.inj h

theorem untimed_env (e : Axiomatic.Ev) (out : Ctx → Bool) : e.untimed.ofEnv out = e.ofEnv out := by cases e <;> rfl

/-- After the end of the one context of a text, its tick and its touch every context is at the end of a unit. -/
theorem done_after {p : Prog} {hw : Hw} (hp : p.Lone) (hs : Selected p.text hw) {E : Execution → Prop}
    (hE : ∀ x, E x → ∃ t0, Ran p hw t0 x) {dur : Option (Nat × Nat)} {P : List Axiomatic.Ev} {sh d cell w : Nat}
    (c : Ctx) : IdealRun.Done (implB E (Decl.ofText p.text).outside dur) c
      (P ++ [Ev.endCtx 0 sh] ++ [.tick 0 d false] ++ [.touch 0 cell w]) := by
  intro l u hs' hc
  obtain ⟨e, y, hy, h2, -, rfl⟩ := hs'
  obtain ⟨_, R⟩ := hE y hy
  have at' : ∀ i e', i < P.length + 4 → (P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w, e])[i]? = some e' →
      (y.event i).map Ev.untimed = some e'.untimed := fun i e' hi he => by
    have hq : P ++ [Ev.endCtx 0 sh] ++ [.tick 0 d false] ++ [.touch 0 cell w] ++ [e] =
        P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w, e] := by
      rw [List.append_assoc, List.append_assoc, List.append_assoc]; rfl
    have h3 : y.StartsWithUntimed (P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w, e]) := by
      rw [← hq]; exact h2
    rw [h3 i (by rw [List.length_append]; exact hi), he]; rfl
  have get : ∀ j, (P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w, e])[P.length + j]? =
      [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w, e][j]? := fun j => by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  obtain ⟨d', h4⟩ := untimed_tick (at' (P.length + 1) _ (by omega) (get 1))
  have h6 := at' (P.length + 3) e (by omega) (get 3)
  cases h7 : y.event (P.length + 3) with
  | none => rw [h7] at h6; cases h6
  | some e' =>
      have h8 := R.over hp hs (untimed_end (at' (P.length + 0) _ (by omega) (get 0))) h4
        (untimed_touch (at' (P.length + 2) _ (by omega) (get 2))) h7
      rw [h7] at h6
      rw [← untimed_env, Option.some.inj h6, untimed_env] at h8
      cases (if_pos h8).symm.trans hc

theorem actor_own {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)} {e : Axiomatic.Ev} {b : Bool}
    (h : e.ofEnv out = false) : (implB E out dur).actor (some (e, b)) = some e.ctx :=
  if_neg (by rw [h]; exact nofun)

/-- An execution whose last three events are a visible one and a hidden one of a context and one after which every
    context is at the end of a unit runs through a whole unit. -/
theorem unit_three {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)} {x : Execution} (hx : E x)
    {P : List Axiomatic.Ev} {e₁ e₂ e₃ : Axiomatic.Ev} (h : ∀ i, x.event i = (P ++ [e₁, e₂, e₃])[i]?)
    (h1 : e₁.ofEnv out = false) (h2 : e₂.ofEnv out = false) (hc : e₂.ctx = e₁.ctx)
    (v1 : ∀ b, (implB E out dur).visible (some (e₁, b)) = b) (v2 : ∀ b, (implB E out dur).visible (some (e₂, b)) = b)
    (s1 : e₁.shown out dur P = true) (s2 : e₂.shown out dur (P ++ [e₁]) = false)
    (hd : ∀ c, IdealRun.Done (implB E out dur) c (P ++ [e₁] ++ [e₂] ++ [e₃])) :
    IdealRun.RunWithUnit (implB E out dur) [] := by
  obtain ⟨tr, h3⟩ := listed (out := out) (dur := dur) hx P [] fun i hi => by
    rw [h]; exact List.getElem?_append_left hi
  have step : ∀ (A : List Axiomatic.Ev) e B, P ++ [e₁, e₂, e₃] = A ++ e :: B →
      (implB E out dur).step A (some (e, e.shown out dur A)) (A ++ [e]) := fun A e B hA =>
    ⟨e, x, hx, fun i hi => by
      rw [h, hA, show A ++ e :: B = (A ++ [e]) ++ B by rw [List.append_assoc]; rfl, List.getElem?_append_left hi],
      rfl, rfl⟩
  have t1 := step P e₁ _ rfl
  have t2 := step (P ++ [e₁]) e₂ [e₃] (by rw [List.append_assoc]; rfl)
  have t3 := step (P ++ [e₁] ++ [e₂]) e₃ [] (by rw [List.append_assoc, List.append_assoc]; rfl)
  have w2 := (v2 (e₂.shown out dur (P ++ [e₁]))).trans s2
  have a2 := (actor_own (E := E) (dur := dur) (b := e₂.shown out dur (P ++ [e₁])) h2).trans (congrArg some hc)
  exact ⟨tr, _, _, _, _, e₁.ctx, path_append h3 (.cons t1 (.cons t2 (.cons t3 (.nil _)))), actor_own h1,
    (v1 _).trans s1, fun hd => Bool.noConfusion ((hd _ _ t2 a2).symm.trans w2), a2, w2, hd⟩

theorem unit_end {E : Execution → Prop} {out : Ctx → Bool} {dur : Option (Nat × Nat)} (h0 : out 0 = false)
    {x : Execution} (hx : E x) {P : List Axiomatic.Ev} {sh d cell w : Nat}
    (h : ∀ i, x.event i = (P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w])[i]?)
    (hd : ∀ c, IdealRun.Done (implB E out dur) c (P ++ [Ev.endCtx 0 sh] ++ [.tick 0 d false] ++ [.touch 0 cell w])) :
    IdealRun.RunWithUnit (implB E out dur) [] :=
  unit_three hx h h0 h0 rfl (fun _ => rfl) (fun _ => rfl) (Bool.or_true _)
    (by show (out 0 || false) = false; rw [h0]; rfl) hd

/-- **An execution that ends with the end of the one context of a text runs through a whole unit.** -/
theorem unitB_of {p : Prog} {hw : Hw} (hp : p.Lone) (hs : Selected p.text hw) {E : Execution → Prop}
    (hE : ∀ x, E x → ∃ t0, Ran p hw t0 x) {dur : Option (Nat × Nat)} {x : Execution} (hx : E x)
    {P : List Axiomatic.Ev} {sh d cell w : Nat}
    (h : ∀ i, x.event i = (P ++ [Ev.endCtx 0 sh, .tick 0 d false, .touch 0 cell w])[i]?) :
    IdealRun.RunWithUnit (implB E (Decl.ofText p.text).outside dur) [] :=
  unit_end hp.home_inside hx h (done_after hp hs hE)

/-- **An accepted text runs through a whole unit on B.** -/
theorem open_unitB : ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧
    IdealRun.RunWithUnit (implB (stage.execsB p h) (stage.decl p).outside (durableOfText p)) [] := by
  have hp := Prog.storer_ok
  obtain ⟨h, hr, H⟩ := accepted_calm hp.accepts
  obtain ⟨es, w, sh, v, d, cell, x, rd, u, h1, h2, -, h3⟩ := ending_run hp.accepts hr
  cases end_quiet h2
  have hx := asked_execB hp.accepts hr H.dma h1 h3
  refine ⟨_, h, hp.accepts, hr, unitB_of (P := AB.readRun (stage.start Prog.storer.text) [] (emitted CEv.emit es))
    (sh := sh) (d := d) (cell := cell) (w := x) hp ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩
    (fun y hy => ⟨_, Prog.Ok.ranInit stage (fun _ => ⟨rfl, rfl⟩) hp hr hy⟩) hx fun i => congrArg (·[i]?) ?_⟩
  rw [show emitted CEv.emit (es ++ [some (.act 0 (some (.endCtx 0 sh)) v d cell x false)]) =
    emitted CEv.emit es ++ [.endCtx 0 sh, .tick 0 d false, .touch 0 cell x] from List.flatMap_append.trans rfl,
    Ref.readRun_append]
  show _ ++ [_] ++ [_] ++ [_] = _
  rw [List.append_assoc, List.append_assoc]
  rfl

end Gabbro.Core.Lang.M0a
