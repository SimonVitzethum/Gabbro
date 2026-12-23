module

public import Core.Lang.M0a.Proofs.Image.Sim.Ready

/-
  The forms of a tree once more, with a stronger end: a thread at a line comes to do this line, once, and is at the next
  one after instructions that are no line. `Next` in `Sim.Rel` says of the end only that the next instruction is another
  one, which does not say that the program came on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M l n : Nat} {T : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p q : Pt} {R V : Regs}
  {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {k m x : KCode} {K : List KCode} {o o' : Owed} {e : Option Deed}
  {a : Atom} {t : Nat}

/-- The state `u` as one that makes no step: what leads on from it is instructions only. -/
abbrev dead (u : Mid) : Mid := ⟨u.regs, u.base, u.rooms, u.now, u.rest, true⟩

/-- Instructions only lead to the line `v`. -/
abbrev Arrives (P : Plan I) (M : Nat) (v : Mid) (d : Due) (p : Pt) : Prop :=
  Leads I (fun _ d p => Rel P M v d p) (dead v) d p

/-- A step of the lines leads from `u` to `v`, and instructions only lead on to `v`. -/
def Comes (P : Plan I) (M : Nat) (u v : Mid) (d : Due) (p : Pt) : Prop := (∃ e, u.Step e v) ∧ Arrives P M v d p

/-- The thread does the line `u` here: a step no instruction shows, and it is at the next line; or an instruction or
    an answer that is the step, and instructions behind it. -/
def Act (P : Plan I) (M : Nat) (u : Mid) (d : Due) (p : Pt) : Prop :=
  (∃ e v, u.Step e v ∧ Quiet e ∧ Rel P M v d p) ∨ Takes I (Comes P M u) u d p

/-- The thread comes to do the line `u`, once. -/
abbrev Stride (P : Plan I) (M : Nat) (u : Mid) (d : Due) (p : Pt) : Prop :=
  Leads I (fun _ => Act P M u) (dead u) d p

/-- The line is done: an instruction already was the step. -/
theorem close' {u₀ : Mid} (hs : u₀.Step e ⟨V, B', L', k, K, false⟩) (hf : FineOn (Sound M) u₀.rest u₀.regs u₀.now)
    (hF : Follow P K o' k q.rip) (hO : Owes P V q o') (hH : Holds P V B' L' q) :
    Arrives P M ⟨V, B', L', k, K, false⟩ .no q :=
  .here ⟨rfl, rfl, hs.fine hf rfl, ⟨o', hF, hO⟩, hH⟩

/-- The same with a step no instruction shows. -/
theorem close {u₀ : Mid} (hs : u₀.Step e ⟨V, B', L', k, K, false⟩) (hq : Quiet e)
    (hf : FineOn (Sound M) u₀.rest u₀.regs u₀.now) (hF : Follow P K o' k q.rip) (hO : Owes P V q o')
    (hH : Holds P V B' L' q) : Stride P M u₀ .no q :=
  .here (.inl ⟨e, _, hs, hq, rfl, rfl, hs.fine hf rfl, ⟨o', hF, hO⟩, hH⟩)

/-- *set r e*. -/
theorem set_form {r : Nat} {e : KExpr} {d : Due} (h : Rel P M ⟨R, B, L, .set r e k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .set r e k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hX, o', hro, ht⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h2⟩ := stand_app.mp hs
  obtain ⟨h3, h4⟩ := stand_plain.mp h1
  have hv := val_lt hH.words.num e
  have hlen : (plain (e.evalI P.tmp ++ [putI r .rax])).length = (e.evalI P.tmp).length + 1 := by
    rw [length_plain, List.length_append]; rfl
  have hP : Placed I r := hro.elim (fun h => h.2.placed) fun h => h.2.placed
  have hstep : (⟨R, B, L, .set r e k, K, false⟩ : Mid).Step none ⟨R.set r (e.val R), B, L, k, K, false⟩ := .set
  refine eval_leads hH.words.num e hH.fixed (hH.kept hX) (Nat.le_trans (Nat.add_le_add_left hX.2 _) P.room) h3
    fun q hq hr he => ?_
  have hH' := hH.frame hq
  refine put_leads hH'.fixed hP (by rw [hr]; exact h4.1) ?_
  rw [he]
  have hrip : (q.put r (e.val R)).next.rip = p.rip + (plain (e.evalI P.tmp ++ [putI r .rax])).length := by
    show (q.put r (e.val R)).rip + 1 = _
    rw [put_rip, hr, hlen]; rfl
  have hF' : Follow P K o' k (q.put r (e.val R)).next.rip := by
    rw [hrip]
    refine Follow.past (m := .set r e k) ⟨h2, ht⟩ ?_ (fun h => h) hF
    rw [Plan.tree, Plan.tree, KCode.image, List.length_append, Nat.add_assoc]
  refine close hstep trivial hf hF' ?_ ?_
  · rcases hro with ⟨rfl, _⟩ | ⟨rfl, hr⟩
    · exact True.intro
    · exact ⟨hr, (seat_put hv).trans (set_val r hv).symm⟩
  · refine Holds.frame ?_ frame_next
    rcases hro with ⟨_, hr⟩ | ⟨rfl, hr⟩
    · exact hH'.setNum hr hv
    · obtain ⟨s, k', rfl, _⟩ := owed_size ht
      exact hH'.setSize hr hv (hstep.fine hf rfl).here.2.1

/-- `if` without an `else`. -/
theorem cond_form {r : Nat} {d : Due} (h : Rel P M ⟨R, B, L, .cond r x k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .cond r x k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h4⟩ := stand_app.mp hs
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  have hlen : p.rip + 3 + (P.tree x (p.rip + 3)).length +
      (P.tree k (p.rip + 3 + (P.tree x (p.rip + 3)).length)).length =
      p.rip + (P.tree (.cond r x k) p.rip).length := by
    have := length_cond (size := I.size) (m := ownEnd I.own) (tmp := P.tmp) r x k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    dsimp only [Plan.tree]
    omega
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine close (o' := .no) (.skip h0) trivial hf ?_ trivial hq
    rw [hrq]
    exact hF.past ⟨h4, htk⟩ hlen fun h => h
  · refine close (o' := .no) (.enter h0) trivial hf
      ?_ trivial hq
    rw [hrq]
    exact hF.block ⟨h3, htx⟩ (.inl rfl) ⟨h4, htk⟩ hlen fun h => h

/-- `if` and `else`. -/
theorem alt_form {r : Nat} {y : KCode} {d : Due} (h : Rel P M ⟨R, B, L, .alt r x y k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .alt r x y k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, hty, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h6⟩ := stand_app.mp hs
  obtain ⟨h1, h5⟩ := stand_app.mp h1
  obtain ⟨h1, h4⟩ := stand_app.mp h1
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  have hj : ∀ c t, (c ++ plain [.jmp t]).length = c.length + 1 := fun c t => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  rw [hj, hl, ← Nat.add_assoc, ← Nat.add_assoc] at h5
  rw [List.length_append, hj, hl, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at h6
  obtain ⟨j, hj'⟩ : ∃ j, j = p.rip + 3 + (P.tree x (p.rip + 3)).length + 1 := ⟨_, rfl⟩
  have hlen : j + (P.tree y j).length + (P.tree k (j + (P.tree y j).length)).length =
      p.rip + (P.tree (.alt r x y k) p.rip).length := by
    have := length_alt (size := I.size) (m := ownEnd I.own) (tmp := P.tmp) r x y k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    rw [hj']
    dsimp only [Plan.tree]
    omega
  rw [← hj'] at h2 h4 h5 h6
  have hk : Here P .no k (j + (P.tree y j).length) := ⟨h6, htk⟩
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine close (o' := .no) (.other h0) trivial hf ?_ trivial hq
    rw [hrq]
    exact hF.block ⟨h5, hty⟩ (.inl rfl) hk hlen fun h => h
  · refine close (o' := .no) (.one h0) trivial hf
      ?_ trivial hq
    rw [hrq]
    exact hF.block ⟨h3, htx⟩ (.inr h4.1) hk hlen fun h => h

/-- `while`. -/
theorem loop_form {r : Nat} {d : Due} (h : Rel P M ⟨R, B, L, .loop r x k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .loop r x k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h5⟩ := stand_app.mp hs
  obtain ⟨h1, h4⟩ := stand_app.mp h1
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  have hj : ∀ c t, (c ++ plain [.jmp t]).length = c.length + 1 := fun c t => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  rw [hj, hl, ← Nat.add_assoc, ← Nat.add_assoc] at h5
  obtain ⟨j, hj'⟩ : ∃ j, j = p.rip + 3 + (P.tree x (p.rip + 3)).length + 1 := ⟨_, rfl⟩
  have hlen : j + (P.tree k j).length = p.rip + (P.tree (.loop r x k) p.rip).length := by
    have := length_loop (size := I.size) (m := ownEnd I.own) (tmp := P.tmp) r x k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    rw [hj']
    dsimp only [Plan.tree]
    omega
  rw [← hj'] at h2 h5
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine close (o' := .no) (.leave h0) trivial hf ?_ trivial hq
    rw [hrq]
    exact hF.past ⟨h5, htk⟩ hlen fun h => h
  · refine close (o' := .no) (.again h0) trivial hf
      ?_ trivial hq
    rw [hrq]
    exact ⟨⟨h3, htx⟩, p.rip, .inr h4.1, hF⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
