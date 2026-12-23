module

public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.A.Done
public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.A.Outside
public import Core.Lang.M0a.Proofs.A.Said
public import Core.Lang.M0a.Proofs.Flow.Check
public import Core.Trusted.Proofs.AB.Read.Facts

/-
  The invariant of the runs of an accepted text on machine A, with everything the outside may do, the crashes included:
  `Alive` holds at every start and is kept by every step, and every step from such a state is one of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.AB (allSteps_cons)

/-- The state `u` of a run of the text of `p`. `seg`: since the last start `w` the program has done the exchanges `tr`;
    where it stands in its lines, with which registers and cells, is `Prog.Ok.stands`, and that `tr` belongs to a run of
    the source is `Prog.Ok.backNew`. `tidy`: what holds of the memory. `blank`: which labels its registers carry. -/
structure Alive (p : Prog) (hw : Hw) (u : CSys) : Prop where
  seg : ∃ w n tr, Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧
    Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr u ∧ u.ref.askedBy = (asksOf tr).map (0, ·)
  tidy : Tidy (Decl.ofText p.text).outside u.ref
  dom : u.ref.dom = domainsOfText p.text
  blank : Blank (elaborateText p.text) (u.ctl 0)

variable {p : Prog} {hw : Hw} {u v : CSys}

/-- A property of the steps of one run and of the next holds of both together. -/
theorem allSteps_app {P : State → Step → Prop} : ∀ {s : State} {rs qs : Ref.Run}, AllSteps s rs P → AllSteps
    (s.after rs) qs P →
    AllSteps s (rs ++ qs) P
  | _, [], _, _, h => h
  | s, r :: rs, _, h, h' => by
    rw [allSteps_cons] at h
    rw [List.cons_append, allSteps_cons]
    exact ⟨h.1, allSteps_app h.2 h'⟩

theorem allSteps_none {P : State → Step → Prop} (s : State) : AllSteps s [] P := fun k _ hk => by cases k <;> cases hk

theorem allSteps_one {P : State → Step → Prop} {s : State} {r : Step} (h : P s r) : AllSteps s [r] P :=
  (allSteps_cons s r []).mpr ⟨h, allSteps_none _⟩

theorem live_same {s t : State} {d : Domain} {n : Nat} (h : LiveWithin s d n) (h1 : t.cells = s.cells)
    (h2 : t.sinceStart = s.sinceStart) : LiveWithin t d n := by
  rw [LiveWithin, h1, h2]
  exact h

theorem Mild.dom {outside : Ctx → Bool} {cs qs : List Nat} {s : State} {r : Step} (ht : Tidy outside s)
    (hm : Mild outside cs qs s r) : (r.apply s).dom = s.dom := by
  cases r with
  | crash => exact ht.dom
  | alloc | access | free | send | ask | grant | share | endCtx | clause | recv | allocFail | tick | touch | flushDev
  | writeBack
    | spec | noise | clockJump => rfl
  | _ => exact hm.elim

/-- What a step of a run says of the reference steps it emits. -/
structure Emits (p : Prog) (u : CSys) (e : Option CEv) (v : CSys) : Prop where
  after : v.ref = u.ref.after (CEv.emit e)
  mild : AllSteps u.ref (CEv.emit e) (Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers)
  cells : AllSteps u.ref (CEv.emit e) fun s r =>
    (r.apply s).cells = v.ref.cells ∧ (r.apply s).sinceStart = v.ref.sinceStart

theorem after_append (s : State) (rs qs : Ref.Run) : s.after (rs ++ qs) = (s.after rs).after qs := List.foldl_append

section alive

variable (hp : p.Ok) (hw' : Selected p.text hw)

include hp hw'

/-- Where the program stands. -/
theorem Alive.stand (h : Alive p hw u) : ∃ w tr, Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧
    u.ref.askedBy = (asksOf tr).map (0, ·) ∧
      Stand (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) p.code.regs p.decls.memory (p.found w)
      p.code tr
        u := by
  obtain ⟨w, n, tr, h1, h2, h3⟩ := h.seg
  exact ⟨w, tr, h1, h3, hp.stands hw' h1 h2⟩

theorem Alive.world (h : Alive p hw u) : World (Decl.ofText p.text) hw.pageWords u.ref := by
  obtain ⟨_, _, _, _, ⟨_, h, _⟩ | ⟨_, h, _⟩⟩ := h.stand hp hw'
  · exact h
  · exact h.1.world

/-- The program keeps its declared memory limit. -/
theorem Alive.within (h : Alive p hw u) : LiveWithin u.ref 0 p.limit := by
  intro bs hn hb
  have mine : ∀ b ∈ bs, ∃ x, Mine u.ref b x := fun b hm => by
    obtain ⟨_, x, h1, h2, h3⟩ := hb b hm
    refine ⟨x, h1, h2, (h.tidy.maker b x h1).resolve_right fun ho => ?_⟩
    obtain ⟨h4, h5⟩ := hp.away ho
    rw [h.tidy.owner b x h1, h.dom, h4] at h3
    exact h5 h3
  refine Nat.le_trans ?_ (show p.decls.memory ≤ p.limit by rw [Prog.limit, Nat.add_assoc]; exact Nat.le_add_right _ _)
  obtain ⟨_, _, _, _, ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩⟩ := h.stand hp hw'
  · cases bs with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      obtain ⟨x, hx⟩ := mine b List.mem_cons_self
      exact (h1 b x hx).elim
  · exact h1.2.room bs hn mine

/-- What the program does is a step of the stage. -/
theorem Alive.acts (h : Alive p hw u) {i : Instr} {r : Step} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    (he : u.ref.ended 0 = false) (hi : (elaborateText p.text).instr (u.ctl 0).pc = some i)
    (hx : Exec hw u.ref 0 ((u.ctl 0).atJoin (elaborateText p.text)) d tl i (some r) l) :
    Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u.ref r := by
  obtain ⟨w, tr, h1, h2, ⟨h3, _⟩ | ⟨S, h3, ⟨⟨j, h4, h5⟩, _⟩ | ⟨a, h4, h5⟩⟩⟩ := h.stand hp hw'
  · rw [he] at h3
    cases h3
  · rw [hi] at h4
    cases h4
    cases silent_none h5 hx
  · have hnew := h1.new (wordReg p.text)
    obtain ⟨h6, h7⟩ := hp.spot hnew h4
    have hs := h.blank.seen_ hp.writesFirst hi
    rw [hi] at h5
    cases h5
    have cut : ∀ {ev T}, a.Does S ev T → ∃ o, p.Runs p.number (tr ++ ev) o := fun hd => hp.traceNew hnew (h4.cut hd)
    refine did_mild (hp.calm hw') h4.regs h3 h6 h7 h.tidy hs (fun z x c ha => ?_) (fun z ha => ?_) hx
    · subst ha
      obtain ⟨o, ho⟩ := cut (.send (Decidable.not_not.mp h6))
      refine (hp.links_of ho).1 c ?_
      rw [sentTo_append]
      exact List.mem_append_right _ (.head _)
    · subst ha
      obtain ⟨o, ho⟩ := cut .ask
      obtain ⟨_, h8, h9⟩ := hp.links_of ho
      rw [asksOf_append] at h8 h9
      refine ⟨(h8 _ (List.mem_append_right _ (.head _))).1, fun hm => ?_⟩
      rw [h2] at hm
      obtain ⟨q, hq, h10⟩ := List.mem_map.mp hm
      cases h10
      exact (List.nodup_append.mp h9).2.2 _ hq _ (.head _) rfl

/-- Every step from such a state leads to one, and emits only steps of the stage. -/
theorem Alive.step (h : Alive p hw u) {e : Option CEv}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u e v) : Alive p hw v ∧ Emits p u e v := by
  have hc := hp.calm hw'
  have hu := h.world hp hw'
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have hseg : ∃ w n tr, Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧
      Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr v ∧ v.ref.askedBy = (asksOf tr).map (0, ·) := by
    by_cases hn : Crash e
    · rcases hn with rfl | rfl
      · cases hs with
        | env h1 h2 => exact ⟨_, 0, [], .crash hu (h2.1 (.inl rfl)), .refl _, rfl⟩
      · cases hs with
        | env h1 h2 => exact (ff hc.reset h1.2).elim
    · obtain ⟨w, n, tr, h1, h2, h3⟩ := h.seg
      obtain ⟨k, h4⟩ := h2.trans (.step hs hn (.refl v))
      refine ⟨w, k, _, h1, h4, ?_⟩
      rw [asked_step (fun i => hp.instrForm) hu hc hs hn, h3, List.append_nil, asksOf_append, List.map_append]
  -- an event that emits one step
  have one : ∀ {r : Step}, CEv.emit e = [r] → v.ref = r.apply u.ref →
      Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u.ref r → Blank (elaborateText p.text) (v.ctl
      0) →
      Alive p hw v ∧ Emits p u e v := fun he hv hm hb => by
    refine ⟨⟨hseg, by rw [hv]; exact hm.tidy h.tidy, by rw [hv, hm.dom h.tidy]; exact h.dom, hb⟩, ?_, ?_, ?_⟩
    · rw [he]; exact hv
    · rw [he]; exact allSteps_one hm
    · rw [he]; exact allSteps_one ⟨by rw [hv], by rw [hv]⟩
  cases hs with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    have hm : ∀ r', r = some r' → Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u.ref r' :=
      fun r' hr => h.acts hp hw' h4 h5 (hr ▸ h6)
    have hlab : ∀ x k o w t wd, i = .load x k o w t wd →
        u.ref.wordLabel ((u.ctl 0).cap k) ((u.ctl 0).addr k o) = 0 := by
      rintro x k o w t wd rfl
      cases h6
      rw [State.wordLabel, h.tidy.fresh, if_neg List.not_mem_nil]
      exact usable_label h.tidy (hm _ rfl).1
    have hb := h.blank.exec hp.writesFirst h5 (hp.instrForm h5) h.tidy.shape h.tidy.told hlab h6
    have ht : Tidy (Decl.ofText p.text).outside (applyOpt u.ref r) ∧ (applyOpt u.ref r).dom = u.ref.dom := by
      cases r with
      | none => exact ⟨h.tidy, rfl⟩
      | some r => exact ⟨(hm r rfl).tidy h.tidy, (hm r rfl).dom h.tidy⟩
    refine ⟨⟨hseg, Mild.tidy (cs := []) (qs := []) (r := .tick 0 _ i.readsArrival) ht.1 trivial, ht.2.trans h.dom, by
      show Blank _ (upd u.ctl 0 l 0)
      rw [upd_self]
      exact hb⟩, ?_, ?_, ?_⟩
    · cases r <;> rfl
    · cases r with
      | none => exact (allSteps_cons ..).mpr ⟨trivial, allSteps_one trivial⟩
      | some r => exact (allSteps_cons ..).mpr ⟨hm r rfl, (allSteps_cons ..).mpr ⟨trivial, allSteps_one trivial⟩⟩
    · cases r with
      | none => exact (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, allSteps_one ⟨rfl, rfl⟩⟩
      | some r =>
        exact (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, allSteps_one ⟨rfl, rfl⟩⟩⟩
  | @env r ctl' h1 h2 =>
    refine one rfl rfl (outside_mild hc hp.headed.clearance hp.headed.label hu h.tidy h1) ?_
    by_cases hr : r = .crash ∨ r = .crashWarm
    · exact .entry (h2.1 hr 0)
    · have hr := not_or.mp hr
      rw [show ctl' = u.ctl from (h2.2 hr).trans (afterOutside_main hr.1 hr.2 fun d hd => by
        rw [hd] at h1
        exact ff hc.reset h1.1)]
      exact h.blank
  | spec => exact one rfl rfl trivial h.blank
  | noise | clockJump => exact one rfl rfl trivial h.blank
  | undRegRead h1 => exact (ff hc.undeclared h1).elim
  | physObsCF h1 => exact (ff hc.physical h1).elim
  | glitch _ h1 | glitchPc _ h1 =>
    rcases h1 with h1 | h1
    · exact (ff h1 hc.cpuFaults).elim
    · exact (ff hc.stable h1).elim
  | undSet _ h1 => exact (ff hc.undeclared h1).elim
  | restore h1 => exact (ff hc.restore h1).elim

/-- Every run from such a state ends in one, and its reference steps are those of the stage, within the memory limit. -/
theorem Alive.run (h : Alive p hw u) {es : List (Option CEv)}
    (hr : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) :
    Alive p hw v ∧ v.ref = u.ref.after (emitted CEv.emit es) ∧
      AllSteps u.ref (emitted CEv.emit es) (Mild (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers) ∧
        AllSteps u.ref (emitted CEv.emit es) fun s r => LiveWithin (r.apply s) 0 p.limit := by
  induction hr with
  | refl => exact ⟨h, rfl, allSteps_none _, allSteps_none _⟩
  | cons e hs _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := h.step hp hw' hs
    obtain ⟨h5, h6, h7, h8⟩ := ih h1
    have h9 := h1.within hp hw'
    rw [h2] at h6 h7 h8
    exact ⟨h5, h6.trans (after_append ..).symm, allSteps_app h3 h7,
      allSteps_app (fun k r hk => live_same h9 (h4 k r hk).1 (h4 k r hk).2) h8⟩

end alive

end Gabbro.Core.Lang.M0a
