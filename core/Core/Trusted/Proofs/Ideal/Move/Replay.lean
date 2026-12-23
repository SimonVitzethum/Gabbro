module

public import Core.Trusted.Proofs.Ideal.Move.RunA

/-
  A step of A can be replayed in every state that agrees with its own on the words it acts on and on the controls it
  reads (`replay`): every step of a program and of the outside, a crash and a restore included.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

/-- The step of an instruction of `d` passes every other context `c` it does not force out or start. -/
theorem exec_passes {hw : Hw} {s : State} {c d : Ctx} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Step} (h : Exec hw s d l n tl i (some r) l') (hd : d ≠ c)
    (hv : ∀ a b shp, r = .preempt a b shp → b ≠ c) (hs : ∀ a b dm, r = .spawn a b dm → b ≠ c) : r.Passes c := by
  cases h with
  | fence order => exact hd
  | stop => exact hd
  | switchDomain dm => exact hd
  | spawn st r dm => exact hs _ _ _ rfl
  | preempt r h1 => exact hv _ _ _ rfl
  | _ => exact True.intro

/-- The step an instruction makes is no crash and no restore. -/
theorem exec_keeps {hw : Hw} {s : State} {d : Ctx} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr}
    {r : Step} (h : Exec hw s d l n tl i (some r) l') : r ≠ .crash ∧ r ≠ .crashWarm ∧ ∀ snap, r ≠ .restore snap := by
  cases h <;> exact ⟨fun h => (by cases h), fun h => (by cases h), fun _ h => (by cases h)⟩

theorem upd_same {β : Type} (f : Ctx → β) (d : Ctx) (b : β) : upd f d b d = b := if_pos rfl
theorem upd_other {β : Type} (f : Ctx → β) {d e : Ctx} (b : β) (h : e ≠ d) : upd f d b e = f e := if_neg h

/-- A context the step leaves running where it was: it is not the step's own, the step does not end it, it runs. -/
def Spared (code : Code) (decl : Decl) (hw : Hw) (C : Option Ctx) (u : CSys) (x : Option (CEv × Bool)) : Prop :=
  ∀ c, C = some c → ¬ Mine (implOpen code decl hw) c (u, x) ∧ (implOpen code decl hw).ends x c = false ∧
    u.ref.started c = true

/-- What a replayed step does, apart from the control of the spared context `C`. -/
def Replays (code : Code) (decl : Decl) (hw : Hw) (C : Option Ctx) (u : CSys) (x : Option (CEv × Bool)) (v : CSys)
    (rx : Option Step) : Prop :=
  Alike (applyOpt u.ref rx) v.ref ∧
  (∀ r, rx = some r → r.Inside u.ref ∧ (∀ c, C = some c → r.Passes c) ∧
    ∀ a, (implOpen code decl hw).touches u x a = Step.marks u.ref r a) ∧
  (∀ c, C = some c → v.ctl c = u.ctl c) ∧
  ∀ u' : CSys, Agree u.ref u'.ref (stepOf rx) → (∀ d, C ≠ some d → u'.ctl d = u.ctl d) →
    ∃ x' v', (implOpen code decl hw).step u' x' v' ∧ Alike (applyOpt u'.ref rx) v'.ref ∧
      (∀ d, C ≠ some d → v'.ctl d = v.ctl d) ∧ (∀ d, C = some d → v'.ctl d = u'.ctl d) ∧
      SameStep code decl hw (u, x) (u', x')

/-- A step that changes only the control of its own context `d`, if any. -/
theorem replays_ctl {C : Option Ctx} {u : CSys} {e : CEv} {v : CSys} (d : Ctx) (hd : C ≠ some d)
    (hv : Alike u.ref v.ref) (hcv : ∀ d', d' ≠ d → v.ctl d' = u.ctl d')
    (h : ∀ u' : CSys, Framed u.ref u'.ref → u'.ctl d = u.ctl d → ∃ e' v' w, CStep code decl (hw.under w) u' (some e')
        v' ∧
      Alike u'.ref v'.ref ∧ v'.ctl d = v.ctl d ∧ (∀ d', d' ≠ d → v'.ctl d' = u'.ctl d') ∧
      SameStep code decl hw (u, some (e, readsOthers code u e)) (u', some (e', readsOthers code u' e'))) :
    Replays code decl hw C u (some (e, readsOthers code u e)) v none := by
  refine ⟨hv, fun r hr => (by cases hr), fun c hc => hcv c fun h1 => hd (h1 ▸ hc), fun u' ha hc => ?_⟩
  obtain ⟨e', v', w, h1, h2, h3, h4, h5⟩ := h u' ha.frame (hc d hd)
  refine ⟨_, v', ⟨some e', w, h1, rfl⟩, h2, fun d' hd' => ?_, fun d' hd' => h4 d' fun h6 => hd (h6 ▸ hd'), h5⟩
  by_cases h6 : d' = d
  · cases h6; exact h3
  · exact (h4 d' h6).trans ((hc d' hd').trans (hcv d' h6).symm)

theorem alike_spec (s : State) (c : Ctx) (pc n cell w d : Nat) (sc : List TChoice) :
    Alike s (Step.apply s (.spec c pc n cell w sc d)) :=
  ⟨.mk .., rfl, rfl, ⟨.refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _, .refl _⟩⟩

/-- What an instruction's step acts on and needs does not depend on the time and the timing cell of its label. -/
theorem touches_act (u : CSys) (c : Ctx) (r : Option Step) (v v' b b' rd rd' : Bool) (d d' cell cell' w w' : Nat) :
    (implOpen code decl hw).touches u (some (.act c r v d cell w rd, b)) =
      (implOpen code decl hw).touches u (some (.act c r v' d' cell' w' rd', b')) := by cases r <;> rfl

theorem stays_act (u : CSys) (c : Ctx) (r : Option Step) (v v' b b' rd rd' : Bool) (d d' cell cell' w w' : Nat) :
    Stays (u, some (.act c r v d cell w rd, b)) ↔ Stays (u, some (.act c r v' d' cell' w' rd', b')) := by
  cases r <;> exact Iff.rfl

/-- Every step can be replayed. -/
theorem replay (C : Option Ctx) {u v : CSys} {x : Option (CEv × Bool)} (hs : (implOpen code decl hw).step u x v)
    (ho : Stays (u, x)) (hC : Spared code decl hw C u x) : ∃ rx, Replays code decl hw C u x v rx := by
  obtain ⟨e, w, hs, rfl⟩ := hs
  cases hs with
  | @act d i r l hnf hout hst hen hcode hexec =>
      have hd : C ≠ some d := fun h => (hC d h).1 (Or.inl rfl)
      refine ⟨r, alike_tick _ d _ i.readsArrival, fun r' hr => ?_, fun c hc => upd_other _ _ fun h => hd (h ▸ hc),
          fun u' ha hc => ?_⟩
      · cases hr
        refine ⟨ho, fun c hc => exec_passes hexec (fun h => hd (h ▸ hc)) (fun a b shp hr h => ?_)
          (fun a b dm hr h => ?_), fun a => rfl⟩
        · cases hr
          have h1 := (hC _ hc).2.1
          change (b == c) = false at h1
          rw [h, beq_self_eq_true] at h1
          cases h1
        · cases hr
          have h1 : u.ref.started b = false := ho
          rw [h] at h1
          exact Bool.false_ne_true (h1.symm.trans (hC _ hc).2.2)
      · have hcd := hc d hd
        have hf := ha.frame
        have hdom : u'.ref.dom = u.ref.dom := by
          generalize u.ref = s at hf
          generalize u'.ref = s' at hf
          cases hf; rfl
        have hst' : u'.ref.started = u.ref.started := by
          generalize u.ref = s at hf
          generalize u'.ref = s' at hf
          cases hf; rfl
        have hen' : u'.ref.ended = u.ref.ended := by
          generalize u.ref = s at hf
          generalize u'.ref = s' at hf
          cases hf; rfl
        obtain ⟨w', r', hexec', hr⟩ := hexec.near (hw.dur i (u'.uarch (hw.timingCell (u'.ref.dom d)))
          (ctlView u'.ref (u'.ctl d) i)) u'.wallTimeline ha
        rw [← hcd] at hexec' hcode
        have hstep := CStep.act (code := code) (decl := decl) (hw := hw.under w') (u := u') (c := d)
          (fun h => hnf fun c' h1 h2 => by rw [← hen']; exact h c' (by rw [hst']; exact h1) h2) hout
          (by rw [hst']; exact hst) (by rw [hen']; exact hen) hcode hexec'
        refine ⟨_, _, ⟨_, w', hstep, rfl⟩, ?_, fun d' hd' => ?_, fun d' hd' => upd_other _ _ fun h => hd (h ▸ hd'), ?_⟩
        · exact (alike_opt (.refl _) hr).trans (alike_tick _ d _ i.readsArrival)
        · by_cases h1 : d' = d
          · cases h1; exact (upd_same _ _ _).trans (upd_same _ _ _).symm
          · exact (upd_other _ _ h1).trans ((hc d' hd').trans (upd_other _ _ h1).symm)
        · have h1 := same_act (code := code) (decl := decl) (hw := hw) hf hcd hr
            (d := hw.dur i (u.uarch (hw.timingCell (u.ref.dom d))) (ctlView u.ref (u.ctl d) i))
            (d' := hw.dur i (u'.uarch (hw.timingCell (u'.ref.dom d))) (ctlView u'.ref (u'.ctl d) i))
            (cell := hw.timingCell (u.ref.dom d))
            (w := hw.touch (u.uarch (hw.timingCell (u.ref.dom d))) i (touchOf u.ref (u.ctl d) l i))
            (w' := hw.touch (u'.uarch (hw.timingCell (u'.ref.dom d))) i (touchOf u'.ref (u'.ctl d) l i))
            (rd := i.readsArrival)
          have h2 : hw.timingCell (u'.ref.dom d) = hw.timingCell (u.ref.dom d) := by rw [hdom]
          refine ⟨h1.label.trans ?_, h1.touches.trans (touches_act ..), fun h => (stays_act ..).mp (h1.stays h)⟩
          change plainLabel (some (.act d r' _ _ (hw.timingCell (u.ref.dom d)) _ _, _)) =
            plainLabel (some (.act d r' _ _ (hw.timingCell (u'.ref.dom d)) _ _, _))
          rw [h2]
  | @env r ctl' hout hctl =>
      have hpass : ∀ c, C = some c → r.Passes c := fun c hc => by
        have h1 := (hC c hc).2.1
        cases r with
        | crash => cases h1
        | crashWarm => cases h1
        | restore snap => exact hout.elim
        | spawn a b dm => exact hout.elim
        | endCtx a shp => exact hout.elim
        | switchDomain a dm shp => exact hout.elim
        | fence a order => exact hout.elim
        | preempt a b shp =>
            intro h
            change (b == c) = false at h1
            rw [h, beq_self_eq_true] at h1; cases h1
        | resetDev b =>
            intro h
            change (b == c) = false at h1
            rw [h, beq_self_eq_true] at h1; cases h1
        | _ => exact True.intro
      have hafter : ∀ (c0 c1 : Ctx → Ctl) (d : Ctx), (r ≠ .crash ∧ r ≠ .crashWarm) →
          (∀ c, r = .resetDev c → c ≠ d) → afterOutside code r c0 d = c0 d := fun c0 c1 d h1 h2 => by
        cases r with
        | crash => exact absurd rfl h1.1
        | crashWarm => exact absurd rfl h1.2
        | resetDev c => exact if_neg fun h => h2 c rfl h.symm
        | _ => rfl
      have hcrash : C.isSome = true → r ≠ .crash ∧ r ≠ .crashWarm := fun h => by
        obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
        exact ⟨fun h1 => by have h2 := hpass c hc; rw [h1] at h2; exact h2,
          fun h1 => by have h2 := hpass c hc; rw [h1] at h2; exact h2⟩
      have hreset : ∀ c, C = some c → ∀ c', r = .resetDev c' → c' ≠ c := fun c hc c' h1 => by
        have h2 := hpass c hc; rw [h1] at h2; exact h2
      refine ⟨some r, .refl _, fun r' hr => by cases hr; exact ⟨ho, hpass, fun _ => rfl⟩, fun c hc => ?_,
          fun u' ha hc => ?_⟩
      · have h1 := hcrash (by rw [hc]; rfl)
        rw [hctl.2 h1]
        exact hafter u.ctl u.ctl c h1 (hreset c hc)
      · by_cases hcr : r = .crash ∨ r = .crashWarm
        · have hCn : ∀ d, C ≠ some d := fun d h => by
            have h1 := hcrash (by rw [h]; rfl)
            exact hcr.elim h1.1 h1.2
          refine ⟨_, _, ⟨_, w, .env (u := u') (hout.near ha) ⟨hctl.1, fun h => (hcr.elim h.1 h.2).elim⟩, rfl⟩, .refl _,
            fun _ _ => rfl, fun d h => absurd h (hCn d), ⟨rfl, (marks_congr (ha.frame.acts r) rfl).symm,
              fun h => (framed_inside ha.frame r).mpr h⟩⟩
        · have h1 : r ≠ .crash ∧ r ≠ .crashWarm := ⟨fun h => hcr (Or.inl h), fun h => hcr (Or.inr h)⟩
          refine ⟨_, _, ⟨_, w, .env (u := u') (ctl' := afterOutside code r u'.ctl) (hout.near ha)
            ⟨fun h => absurd h hcr, fun _ => rfl⟩, rfl⟩, .refl _, fun d hd => ?_, fun d hd => ?_,
            ⟨rfl, (marks_congr (ha.frame.acts r) rfl).symm, fun h => (framed_inside ha.frame r).mpr h⟩⟩
          · change afterOutside code r u'.ctl d = ctl' d
            rw [hctl.2 h1]
            by_cases h2 : ∃ c, r = .resetDev c ∧ c = d
            · obtain ⟨c, h3, h4⟩ := h2
              rw [h3, h4]
              exact (upd_same _ _ _).trans (upd_same _ _ _).symm
            · have h3 : ∀ c, r = .resetDev c → c ≠ d := fun c h4 h5 => h2 ⟨c, h4, h5⟩
              exact (hafter _ u.ctl d h1 h3).trans ((hc d hd).trans (hafter _ u.ctl d h1 h3).symm)
          · exact hafter _ u.ctl d h1 (hreset d hd)
  | @spec d pc n w₁ ds sc hnf hout hst hen hpc hn ht =>
      have hd : C ≠ some d := fun h => (hC d h).1 (Or.inr rfl)
      refine ⟨none, replays_ctl d hd (alike_spec _ d pc n (hw.timingCell (u.ref.dom d)) w₁ ds sc)
        (fun _ _ => rfl) fun u' hf hcd => ?_⟩
      obtain ⟨ref, ctl, ua, tl⟩ := u
      obtain ⟨ref', ctl', ua', tl'⟩ := u'
      cases hf
      exact ⟨_, _, w, .spec (n := 0) (sc := []) (ds := 0) hnf hout hst hen (hpc.trans (congrArg Ctl.pc hcd).symm)
        (Nat.zero_le _) (Or.inl .stop),
        alike_spec _ d pc 0 (hw.timingCell (ref.dom d)) (ua' (hw.timingCell (ref.dom d))) 0 [], hcd, fun _ _ => rfl,
            ⟨rfl, rfl, fun h => h⟩⟩
  | @noise cell w₁ h1 =>
      refine ⟨none, .refl _, fun r hr => (by cases hr), fun _ _ => rfl, fun u' ha hc => ?_⟩
      exact ⟨_, _, ⟨_, w, .noise (u := u') (w := w₁) h1, rfl⟩, .refl _, hc, fun _ _ => rfl, ⟨rfl, rfl, fun h => h⟩⟩
  | @glitch d r n cap hnf h1 hout hst hen =>
      have hd : C ≠ some d := fun h => (hC d h).1 (Or.inr rfl)
      refine ⟨none, replays_ctl d hd (.refl _) (fun _ h => upd_other _ _ h) fun u' hf hcd => ?_⟩
      obtain ⟨ref, ctl, ua, tl⟩ := u
      obtain ⟨ref', ctl', ua', tl'⟩ := u'
      cases hf
      refine ⟨_, _, w, .glitch (r := r) (v := n) (cap := cap) hnf h1 hout hst hen, .refl _, ?_,
        fun _ h => upd_other _ _ h, ⟨?_, rfl, fun h => h⟩⟩
      · refine (upd_same _ _ _).trans (.trans ?_ (upd_same _ _ _).symm)
        dsimp only at hcd ⊢
        rw [hcd]
      · dsimp only at hcd ⊢
        rw [hcd]; rfl
  | @glitchPc d r n cap npc hnf h1 hout hst hen h2 =>
      have hd : C ≠ some d := fun h => (hC d h).1 (Or.inr rfl)
      refine ⟨none, replays_ctl d hd (.refl _) (fun _ h => upd_other _ _ h) fun u' hf hcd => ?_⟩
      obtain ⟨ref, ctl, ua, tl⟩ := u
      obtain ⟨ref', ctl', ua', tl'⟩ := u'
      cases hf
      refine ⟨_, _, w, .glitchPc (r := r) (v := n) (cap := cap) hnf h1 hout hst hen h2, .refl _, ?_,
        fun _ h => upd_other _ _ h, ⟨?_, rfl, fun h => h⟩⟩
      · refine (upd_same _ _ _).trans (.trans ?_ (upd_same _ _ _).symm)
        dsimp only at hcd ⊢
        rw [hcd]
      · dsimp only at hcd ⊢
        rw [hcd]; rfl
  | undSet => exact ho.elim
  | undRegRead => exact ho.elim
  | physObsCF => exact ho.elim
  | @restore snap h1 =>
      have hCn : ∀ d, C ≠ some d := fun d h => by cases (hC d h).2.1
      refine ⟨some (.restore snap), .refl _, fun r hr => ?_, fun c hc => absurd hc (hCn c), fun u' ha hc => ?_⟩
      · cases hr
        exact ⟨True.intro, fun c hc => absurd hc (hCn c), fun _ => rfl⟩
      · exact ⟨_, _, ⟨_, w, .restore (u := u') h1, rfl⟩, .refl _, fun _ _ => rfl, fun d h => absurd h (hCn d),
          ⟨rfl, rfl, fun h => h⟩⟩
  | @clockJump d n h1 =>
      refine ⟨none, .refl _, fun r hr => (by cases hr), fun _ _ => rfl, fun u' ha hc => ?_⟩
      have h2 : u'.wallTimeline.length ≠ (u'.wallTimeline ++ [(d, n)]).length := by
        rw [List.length_append]
        exact Nat.ne_of_lt (Nat.lt_succ_self _)
      refine ⟨_, _, ⟨_, fun t => if t.length = u'.wallTimeline.length then w u.wallTimeline
        else w (u.wallTimeline ++ [(d, n)]), .clockJump (u := u') (c := d) (d := n) ?_, rfl⟩, .refl _, hc,
        fun _ _ => rfl, ⟨rfl, rfl, fun h => h⟩⟩
      change (if _ then _ else _) < (if _ then _ else _) + n
      rw [if_pos rfl, if_neg (Ne.symm h2)]
      exact h1

end Gabbro.Core.Goal
