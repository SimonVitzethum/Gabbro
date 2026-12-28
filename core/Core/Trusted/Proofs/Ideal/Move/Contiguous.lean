module

public import Core.Trusted.Proofs.Ideal.Move.Replay
public import Core.Trusted.Proofs.Ideal.WholeRuns

/-
  The steps of machine A rearrange (`implOpen_movable`): a step of a context moves back past a step of somebody else
  that acts on none of its words, as `Rearrange` asks for it. What it means for the runs of A is in `Rearranged`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

theorem visible_label : ∀ l : Option (CEv × Bool),
    (implOpen code decl hw).visible (plainLabel l) = (implOpen code decl hw).visible l
  | none => rfl
  | some (e, b) => by
      cases e with
      | act c r v d cell w rd =>
          cases r with
          | none => rfl
          | some r => cases r <;> rfl
      | _ => rfl

theorem ends_label (c : Ctx) : ∀ l : Option (CEv × Bool),
    (implOpen code decl hw).ends (plainLabel l) c = (implOpen code decl hw).ends l c
  | none => rfl
  | some (e, b) => by
      cases e with
      | act c r v d cell w rd =>
          cases r with
          | none => rfl
          | some r => cases r <;> rfl
      | _ => rfl

theorem actor_label : ∀ l : Option (CEv × Bool),
    (implOpen code decl hw).actor (plainLabel l) = (implOpen code decl hw).actor l
  | none => rfl
  | some (e, b) => by cases e <;> rfl

theorem completes_label : ∀ l : Option (CEv × Bool),
    (implOpen code decl hw).completes (plainLabel l) = (implOpen code decl hw).completes l
  | none => rfl
  | some (e, b) => by cases e <;> rfl

/-- What is hidden after a step of somebody else is hidden before it: a cell not shared yet was not shared
    before. -/
theorem visible_before {s v : State} {r : Option Step} (hh : Hides r)
    (hs : ∀ a, v.sharedCells.contains a = false → s.sharedCells.contains a = false) (hd : v.durRegion = s.durRegion)
    (h : visibleTo v r = false) : visibleTo s r = false := by
  cases r with
  | none => rfl
  | some r =>
      cases r with
      | access c via ev auth dur =>
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
          obtain ⟨h3, h4⟩ := Bool.or_eq_false_iff.mp h1
          refine Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨h3, hs _ h4⟩, ?_⟩
          unfold State.inDurable at h2 ⊢
          rw [← hd]; exact h2
      | erase c via => exact hs _ h
      | wrap c key dest =>
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
          exact Bool.or_eq_false_iff.mpr ⟨hs _ h1, hs _ h2⟩
      | ctEq c a b dur told =>
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
          exact Bool.or_eq_false_iff.mpr ⟨hs _ h1, hs _ h2⟩
      | crypto c key nonce purpose auth dur =>
          obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
          refine Bool.or_eq_false_iff.mpr ⟨hs _ h1, ?_⟩
          cases nonce with
          | none => rfl
          | some n => exact hs _ h2
      | clause c b => rfl
      | _ => exact hh.elim

theorem reads_before {u v : CSys} {c : Ctx} {r r' : Option Step} (hh : Hides r)
    (hd : v.ref.durRegion = u.ref.durRegion)
    (hv : ∀ p, v.ref.revoked.contains p = false → u.ref.revoked.contains p = false)
    (hc : v.ctl c = u.ctl c) (hr : r.map Step.plain = r'.map Step.plain)
    {vis vis' rd rd' : Bool} {d d' cell cell' w w' : Nat}
    (h : readsOthers code v (.act c r vis d cell w rd) = false) :
    readsOthers code u (.act c r' vis' d' cell' w' rd') = false := by
  rw [← reads_plain code u c r' vis' vis' rd' rd' d' d' cell' cell' w' w', ← hr, reads_plain code u c r vis' vis rd' rd
    d' d cell' cell w' w]
  cases r with
  | none =>
      change (match code.instr (v.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false) = false at h
      change (match code.instr (u.ctl c).pc with | some (.take ..) | some (.pick ..) => true | _ => false) = false
      rw [← hc]; exact h
  | some r =>
      cases r with
      | access c via ev auth dur =>
          cases auth with
          | some q => cases h
          | none =>
              change (ev.kind.writes && v.ref.inDurable ev.loc) = false at h
              change (ev.kind.writes && u.ref.inDurable ev.loc) = false
              unfold State.inDurable at h ⊢
              rw [← hd]; exact h
      | crypto c key nonce purpose auth dur =>
          cases auth with
          | some q => cases h
          | none => rfl
      | erase c via => exact hv _ h
      | _ => first | rfl | exact hh.elim

theorem implOpen_tame : Tame (implOpen code decl hw) where
  completes l c h := by
    rcases l with _ | ⟨e, b⟩
    · cases h
    · cases e <;> first | rfl | (cases h; done)
  ends l c h := (implOf_tame code decl hw).ends l c h

/-- A step whose edit writes a word stores. -/
theorem editOf_stores {s : State} {r : Option Step} {l : Loc} (h : (editOf s r).at_ l = true) :
    Step.stores? (stepOf r) = true := by
  cases r with
  | none => cases h
  | some r =>
      cases r with
      | access d via ev auth dur =>
          change Edit.at_ (if ev.kind.writes = true then _ else Edit.none) l = true at h
          split at h
          · assumption
          · cases h
      | erase d via => rfl
      | _ => cases h

/-- A step moves back past the step of somebody else that acts on none of its words. A write-back of a word it reads is
    none: it changes the durable image only. -/
theorem open_back (hpos : ∀ ins w v, 0 < hw.dur ins w v)
    {u v w : CSys} {x e : Option (CEv × Bool)} {c : Ctx} (hx : (implOpen code decl hw).step u x v)
    (he : (implOpen code decl hw).step v e w) (hox : Stays (u, x)) (hoe : Stays (v, e))
    (hac : (implOpen code decl hw).actor e = some c) (hv : (implOpen code decl hw).visible e = false)
    (hm : ¬ Mine (implOpen code decl hw) c (u, x)) (hen : (implOpen code decl hw).ends x c = false)
    (hap : Apart (implOpen code decl hw) (v, e) (u, x)) (hl : u.ref.started c = true) :
    ∃ e' v' x' w', (implOpen code decl hw).step u e' v' ∧ (implOpen code decl hw).step v' x' w' ∧ SameButTime w w' ∧
      SameStep code decl hw (v, e) (u, e') ∧ SameStep code decl hw (u, x) (v', x') := by
  obtain ⟨rx, hrx, hpass, hctl, hre⟩ := replay hpos (some c) hx hox (by
    intro c' h; cases h; exact ⟨hm, hen, hl⟩)
  obtain ⟨e, wl, hs, rfl⟩ := he
  cases hs with
  | @act d i r l hnf hout hst hend hcode hexec =>
      cases hac
      have hvis : visibleTo v.ref r = false ∧ readsOthers code v (.act c r (visibleTo v.ref r)
          (hw.dur i (v.uarch (hw.timingCell (v.ref.dom c))) (ctlView v.ref (v.ctl c) i)) (hw.timingCell (v.ref.dom c))
          (hw.touch (v.uarch (hw.timingCell (v.ref.dom c))) i (touchOf v.ref (v.ctl c) l i))
          i.readsArrival) = false := by
        cases r with
        | none => exact Bool.or_eq_false_iff.mp hv
        | some r => cases r <;> first | exact Bool.or_eq_false_iff.mp hv | (cases hv; done)
      have hcc : v.ctl c = u.ctl c := hctl c rfl
      -- the state before and after the step of somebody else
      have hwb : ∀ l, stepOf r ≠ .writeBack l := by
        cases r with
        | none => exact fun l h => by cases h
        | some r => exact fun l h => by cases hexec <;> cases h
      have hap' : ∀ a, Step.marks v.ref (stepOf r) a = true → Step.marks u.ref (stepOf rx) a = true → False := by
        intro a h1 h2
        cases r with
        | none => cases h1
        | some r =>
            cases rx with
            | none => cases h2
            | some rx => exact hap a h1 (((hpass rx rfl).2.2 a).trans h2)
      have hoff : (∀ l, stepOf rx ≠ .writeBack l) → ∀ a, (stepOf r).actsAt v.ref a = true →
          (stepOf rx).actsAt u.ref a = false := fun h a h1 => Bool.eq_false_iff.mpr fun h2 =>
        hap' (2 * a) ((marks_word hwb a).trans h1) ((marks_word h a).trans h2)
      have hin : (stepOf r).Inside v.ref := by
        cases r with
        | none => exact True.intro
        | some r => exact hoe
      have hinx : (stepOf rx).Inside u.ref ∧ (stepOf rx).Passes c := by
        cases rx with
        | none => exact ⟨True.intro, True.intro⟩
        | some rx => exact ⟨(hpass rx rfl).1, (hpass rx rfl).2.1 c rfl⟩
      have hopt : applyOpt u.ref rx = (stepOf rx).apply u.ref := by
        cases rx with
        | none => rfl
        | some rx => rfl
      rw [hopt] at hrx
      have hframe : ∀ {β : Type} (f : State → β), (∀ s s', Framed s s' → f s' = f s) →
          f v.ref = f ((stepOf rx).apply u.ref) := fun f hf => hf _ _ hrx.frame
      have hdom : v.ref.dom = ((stepOf rx).apply u.ref).dom := hframe State.dom fun _ _ h => by cases h; rfl
      have hcells : v.ref.cells = ((stepOf rx).apply u.ref).cells := hframe State.cells fun _ _ h => by cases h; rfl
      have hended : v.ref.ended = ((stepOf rx).apply u.ref).ended := hframe State.ended fun _ _ h => by cases h; rfl
      have hshared : v.ref.sharedCells = ((stepOf rx).apply u.ref).sharedCells :=
        hframe State.sharedCells fun _ _ h => by cases h; rfl
      have hrev : v.ref.revoked = ((stepOf rx).apply u.ref).revoked :=
        hframe State.revoked fun _ _ h => by cases h; rfl
      have hdur : v.ref.durRegion = ((stepOf rx).apply u.ref).durRegion :=
        hframe State.durRegion fun _ _ h => by cases h; rfl
      obtain ⟨p1, p2, p3, p4, p5⟩ := Step.passes_ctx (s := u.ref) hinx.2
      have hdc : v.ref.dom c = u.ref.dom c := (congrFun hdom c).trans p1
      have hb : Before u.ref v.ref (stepOf r) := by
        by_cases hwbx : ∃ l, stepOf rx = .writeBack l
        · obtain ⟨l, h1⟩ := hwbx
          rw [h1] at hrx hcells
          exact ⟨fun a _ => ⟨congrFun hrx.word a, hrx.books.freshFree.mem_iff⟩, fun b cell hc => Or.inl (hcells ▸ hc)⟩
        have hoff := hoff fun l h => hwbx ⟨l, h⟩
        refine ⟨fun a ha => ?_, fun b cell hc => ?_⟩
        · obtain ⟨h1, h2⟩ := Step.word_off hinx.2 hinx.1 (hoff a ha)
          exact ⟨h1.symm.trans (congrFun hrx.word a), h2.symm.trans hrx.books.freshFree.mem_iff⟩
        · rw [hcells] at hc
          rcases Step.cells_off hinx.2 hinx.1 hc with h1 | ⟨h0, h1⟩ | h1
          · exact Or.inl h1
          · refine Or.inr (Or.inl ⟨h0, fun a ha => Bool.eq_false_iff.mpr fun h2 => ?_⟩)
            exact Bool.false_ne_true ((hoff a h2).symm.trans (h1 a ha))
          · exact Or.inr (Or.inr h1)
      obtain ⟨hh, r', hexec', hr⟩ := hexec.earlier (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c)))
        (ctlView u.ref (u.ctl c) i)) (u.ref.clockTicks hw.isolated c) hcode hvis.1 hvis.2 hin hb
      rw [hcc] at hexec' hcode
      have hendu : u.ref.ended c = false := by rw [← p2, ← hended]; exact hend
      have hstep := CStep.act (code := code) (decl := decl) (hw := hw.under wl) (u := u) (c := c)
        (fun h => Bool.false_ne_true (hendu.symm.trans (h c hl hout))) hout hl hendu hcode hexec'
      have hh' : Hides r' := by
        cases r with
        | none =>
            cases r' with
            | none => exact True.intro
            | some r' => cases hr
        | some r =>
            cases r' with
            | none => cases hr
            | some r' =>
                have h1 : r.plain = r'.plain := Option.some.inj hr
                cases r <;> first | (exact hh.elim) | (cases r' <;> first | exact True.intro | (cases h1; done))
      -- the edit is the same in both places
      have hctx : ∀ r₀, r = some r₀ → r₀.ctx = c := by
        intro r₀ h1; cases h1
        cases hexec <;> first | rfl | exact hh.elim
      have hedit : editOf u.ref r' = editOf v.ref r := by
        rw [← editOf_plain u.ref r', ← hr, editOf_plain]
        exact hb.edit hh hin fun r₀ h1 => by rw [hctx r₀ h1]; exact hdc.symm
      have hof : (editOf v.ref r).Of c := editOf_of v.ref r hctx
      have hclear : ∀ a, (stepOf rx).actsAt u.ref a = true → (editOf v.ref r).at_ a = false := fun a h1 => by
        refine Bool.eq_false_iff.mpr fun h2 => ?_
        by_cases hwbx : ∃ l, stepOf rx = .writeBack l
        · obtain ⟨l, h3⟩ := hwbx
          rw [h3] at h1 hap'
          have h4 : l = a := eq_of_beq ((Bool.false_or _).symm.trans h1)
          refine hap' (2 * a + 1) (marks_image (editOf_acts hin h2) (editOf_stores h2)) ?_
          rw [← h4]
          exact beq_self_eq_true (2 * l + 1)
        · exact Bool.false_ne_true ((hoff (fun l h => hwbx ⟨l, h⟩) a (editOf_acts hin h2)).symm.trans h1)
      have hu : Alike ((editOf v.ref r).on u.ref) (Step.apply (applyOpt u.ref r') (.tick c (hw.dur i
          (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival)) := by
        rw [← hedit]
        exact (editOf_alike u.ref hh').symm.trans (alike_tick _ c _ i.readsArrival)
      have hc := hof.clear hclear
      have hagree : Agree u.ref (Step.apply (applyOpt u.ref r') (.tick c (hw.dur i
          (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival)) (stepOf rx) := by
        refine ⟨(Edit.frame _ _).trans hu.frame, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
        · rw [← hu.word]
          change (if (editOf v.ref r).at_ a = true then _ else u.ref.word a) = u.ref.word a
          rw [hc.at_ a ha]; rfl
        · rw [← hu.durable]
          change (if (editOf v.ref r).gone a = true then 0 else u.ref.durable a) = u.ref.durable a
          rw [hc.gone a ha]; rfl
        · refine hu.books.freshFree.mem_iff.symm.trans (mem_drop ?_)
          rw [hc.at_ a ha]; rfl
      obtain ⟨x', w', hx', halike, hc1, hc2, hsame⟩ := hre
        ⟨_, upd u.ctl c l, upd u.uarch (hw.timingCell (u.ref.dom c)) (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i
          (touchOf u.ref (u.ctl c) l i)), u.timeline ++ [(c, (applyOpt u.ref r').dom c, hw.dur i
          (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))]⟩ hagree
              fun d hd => upd_other _ _ fun h =>
              hd (congrArg some h.symm)
      refine ⟨_, _, x', w', ⟨_, wl, hstep, rfl⟩, hx', ⟨?_, ?_⟩, ?_, hsame⟩
      · -- the memory
        have hopt' : ∀ s, applyOpt s rx = (stepOf rx).apply s := by
          intro s
          cases rx with
          | none => rfl
          | some rx => rfl
        rw [hopt'] at halike
        have h1 : Alike (Step.apply (applyOpt v.ref r) (.tick c (hw.dur i (v.uarch (hw.timingCell (v.ref.dom c)))
            (ctlView v.ref (v.ctl c) i)) i.readsArrival)) ((editOf v.ref r).on v.ref) :=
          (alike_tick _ c _ i.readsArrival).symm.trans (editOf_alike v.ref hh)
        have h2 := (Edit.alike (editOf v.ref r) hrx).symm.trans (Edit.comm hof hinx.2 hinx.1 hclear)
        exact h1.trans (h2.trans ((hu.apply _).trans halike))
      · funext d
        by_cases hd : d = c
        · cases hd
          exact (upd_same _ _ _).trans ((hc2 _ rfl).trans (upd_same _ _ _)).symm
        · exact (upd_other _ _ hd).trans (hc1 d fun h => hd (Option.some.inj h).symm).symm
      · -- the label
        have hvis' : visibleTo u.ref r' = false := by
          rw [← visible_plain u.ref r', ← hr, visible_plain]
          have hs : ∀ a, v.ref.sharedCells.contains a = false → u.ref.sharedCells.contains a = false := fun a h => by
            rw [hshared] at h; exact p4 a h
          have hd : v.ref.durRegion = u.ref.durRegion := hdur.trans p3
          exact visible_before hh hs hd hvis.1
        have hread' : readsOthers code u (.act c r' (visibleTo u.ref r') (hw.dur i
            (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) (hw.timingCell (u.ref.dom c))
            (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i))
            i.readsArrival) = false := by
          exact reads_before hh (hdur.trans p3) (fun p h => p5 p (hrev ▸ h)) hcc hr hvis.2
        refine ⟨?_, ?_, ?_⟩
        · change some (CEv.act c (r.map Step.plain) (visibleTo v.ref r) 0 (hw.timingCell (v.ref.dom c)) 0 _,
              readsOthers code v _) = some (CEv.act c (r'.map Step.plain) (visibleTo u.ref r') 0
              (hw.timingCell (u.ref.dom c)) 0 _, readsOthers code u _)
          rw [hr, hdc, hvis.1, hvis']
          rw [hdc, hvis.1] at hvis
          rw [hvis'] at hread'
          rw [hvis.2, hread']
        · have h1 := hb.acts hh hin
          cases r with
          | none =>
              cases r' with
              | none => rfl
              | some r' => cases hr
          | some r =>
              cases r' with
              | none => cases hr
              | some r' =>
                  have h3 : r.plain = r'.plain := Option.some.inj hr
                  exact marks_congr (h1.symm.trans (by
                    change r.actsAt u.ref = r'.actsAt u.ref
                    rw [← acts_plain u.ref r', ← h3, acts_plain])) h3
        · intro _
          have h1 := hb.inside hh hin
          cases r with
          | none =>
              cases r' with
              | none => exact True.intro
              | some r' => cases hr
          | some r =>
              cases r' with
              | none => cases hr
              | some r' =>
                  have h3 : r.plain = r'.plain := Option.some.inj hr
                  change r'.Inside u.ref
                  rw [← inside_plain u.ref r', ← h3, inside_plain]
                  exact h1
  | _ => cases hac

theorem open_lives {u v : CSys} {x : Option (CEv × Bool)} {c : Ctx} (hs : (implOpen code decl hw).step u x v)
    (ho : Stays (u, x)) (hen : (implOpen code decl hw).ends x c = false)
    (hc : Mine (implOpen code decl hw) c (u, x) ∨ u.ref.started c = true) : v.ref.started c = true := by
  obtain ⟨e, w, hs, rfl⟩ := hs
  cases hs with
  | @act d i r l hnf hout hst hend hcode hexec =>
      have h1 : u.ref.started c = true := by
        rcases hc with (h1 | h1) | h1
        · cases h1; exact hst
        · cases h1
        · exact h1
      change (applyOpt u.ref r).started c = true
      cases r with
      | none => exact h1
      | some r =>
          obtain ⟨g1, g2, g3⟩ := exec_keeps hexec
          exact Step.started_mono g1 g2 g3 h1
  | @env r ctl' hout hctl =>
      have h1 : u.ref.started c = true := hc.elim (fun h => h.elim (fun h => by cases h) fun h => by cases h) id
      exact Step.started_mono (fun h => by cases h; cases hen) (fun h => by cases h; cases hen)
        (fun snap h => by cases h; exact hout.elim) h1
  | spec hnf hout hst hend =>
      rcases hc with (h1 | h1) | h1
      · cases h1
      · cases h1; exact hst
      · exact h1
  | noise => exact hc.elim (fun h => h.elim (fun h => by cases h) fun h => by cases h) id
  | glitch hnf h2 hout hst hend =>
      rcases hc with (h1 | h1) | h1
      · cases h1
      · cases h1; exact hst
      · exact h1
  | glitchPc hnf h2 hout hst hend =>
      rcases hc with (h1 | h1) | h1
      · cases h1
      · cases h1; exact hst
      · exact h1
  | undSet => exact ho.elim
  | undRegRead => exact ho.elim
  | physObsCF => exact ho.elim
  | restore => cases hen
  | clockJump => exact hc.elim (fun h => h.elim (fun h => by cases h) fun h => by cases h) id

theorem implOpen_movable (code : Code) (decl : Decl) (hw : Hw)
    (hpos : ∀ ins w v, 0 < hw.dur ins w v) : Movable (implOpen code decl hw) SameButTime
    (SameStep code decl hw) Stays (fun u c => u.ref.started c = true) where
  likeRefl u := ⟨.refl _, rfl⟩
  likeTrans h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  sameRefl _ := ⟨rfl, rfl, id⟩
  sameTrans h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2, fun h => h2.3 (h1.3 h)⟩
  sameOk h := h.3
  actor {x y} h := by rw [← actor_label x.2, h.label, actor_label]
  visible {x y} h := by rw [← visible_label x.2, h.label, visible_label]
  completes {x y} h := by rw [← completes_label x.2, h.label, completes_label]
  ends {x y} h c := by rw [← ends_label c x.2, h.label, ends_label]
  touches h a := congrFun h.2 a
  lives := open_lives
  follow {u u' x v} h ho hs := by
    obtain ⟨rx, h1, -, -, h2⟩ := replay hpos none hs ho (fun c hc => by cases hc)
    obtain ⟨x', v', h3, h4, h5, -, h6⟩ := h2 u' (h.1.agree _) fun d _ => (congrFun h.2 d).symm
    exact ⟨x', v', h3, ⟨h1.symm.trans ((alike_opt h.1 rfl).trans h4), funext fun d => (h5 d fun h => by cases h).symm⟩,
      h6⟩
  back := open_back hpos

end Gabbro.Core.Goal
