module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.Crew.Order
public import Core.Lang.M0a.Proofs.A.Begin
public import Core.Lang.M0a.Proofs.A.Done
public import Core.Lang.M0a.Proofs.A.Links
public import Core.Lang.M0a.Proofs.A.Outside
public import Core.Lang.M0a.Proofs.Crew.Alive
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
    where it stands in its lines, with which registers and cells, is `Prog.Lone.stands`, and that `tr` belongs to a
    run of the source is `Prog.Lone.backNew`. `tidy`: what holds of the memory. `blank`: which labels its registers
    carry. -/
structure Alive (p : Prog) (hw : Hw) (u : CSys) : Prop where
  seg : ∃ w n tr, Begins (elaborateText p.text) (Decl.ofText p.text) hw w ∧
    Goes (elaborateText p.text) (Decl.ofText p.text) hw n w tr u ∧ u.ref.askedBy = (asksOf tr).map (0, ·)
  tidy : Tidy (Decl.ofText p.text).outside u.ref
  dom : u.ref.dom = domainsOfText p.text
  free : Unlocked u.ref
  blank : Blank (elaborateText p.text) (u.ctl 0)

variable {p : Prog} {hw : Hw} {u v : CSys}

/-- What the lines of a text of one context need of the crowd. -/
theorem Atom.Fit.form {decl : Decl} {me : Ctx} {S : Regs} {ρ : Nat → Reg} {a : Atom} (h : InstrForm (a.instr ρ)) :
    a.Fit decl .alone me S := by
  cases a with
  | more x on => exact (Extra.not_form on ρ h).elim
  | allocS | free => exact nofun
  | _ => trivial

section alive

variable (hp : p.Lone) (hw' : Selected p.text hw)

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
    obtain ⟨h6, h7⟩ := hp.spotEntry hp.no_locks hnew h4
    have hs := h.blank.seen_ hp.writesFirst hi
    rw [hi] at h5
    cases h5
    have cut : ∀ {ev T}, a.Does S ev T → Lines (p.found w) p.code (tr ++ ev) .cut := fun hd => h4.cut hd
    refine did_mild (hp.calm hw') h4.regs h3 h6 h7 h.tidy hs (.form (hp.instrForm hi)) (.inr h.free)
      ?_ (hp.calm hw').main
      ((h.world hp hw').started 0) hx
    cases a with
    | send z x c =>
      refine (hp.usesEntry hnew (cut (.send (Decidable.not_not.mp h6)))).1 c ?_
      rw [sentTo_append]
      exact List.mem_append_right _ (.head _)
    | ask z =>
      obtain ⟨_, h8, h9⟩ := hp.usesEntry hnew (cut .ask)
      rw [asksOf_append] at h8 h9
      refine ⟨h8 _ (List.mem_append_right _ (.head _)), fun hm => ?_⟩
      rw [h2] at hm
      obtain ⟨q, hq, h10⟩ := List.mem_map.mp hm
      cases h10
      exact (List.nodup_append.mp h9).2.2 _ hq _ (.head _) rfl
    | stop =>
      refine ⟨fun l r => by rw [h.free.1]; exact nofun, h.free.2.1 0, fun _ => h.free.2.2, fun cap hc => ?_⟩
      obtain ⟨_, _, _, h8⟩ := h.tidy.known 0 cap hc
      exact h8.elim .inl fun h8 => h8.symm
    | more x on => exact (Extra.not_form on _ (hp.instrForm hi)).elim
    | _ => trivial

/-- Every step from such a state leads to one, and emits only steps of the stage. -/
theorem Alive.step (h : Alive p hw u) {e : Option CEv}
    (hs : CStep (elaborateText p.text) (Decl.ofText p.text) hw u e v) : Alive p hw v ∧ Emits
        (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u e v := by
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
      0) → r.Lockless →
      Alive p hw v ∧ Emits (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u e v := fun he hv hm hb hk =>
        by
    refine ⟨⟨hseg, by rw [hv]; exact hm.tidy h.tidy, by rw [hv, hm.dom h.tidy]; exact h.dom,
      by rw [hv]; exact h.free.step hm hk, hb⟩, ?_, ?_, ?_⟩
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
    have hb := h.blank.exec hp.writesFirst h5 (hp.instrForm h5).crew.team h.tidy.shape hw'.2.2
      h.tidy.told hlab h6
    have ht : Tidy (Decl.ofText p.text).outside (applyOpt u.ref r) ∧ (applyOpt u.ref r).dom = u.ref.dom := by
      cases r with
      | none => exact ⟨h.tidy, rfl⟩
      | some r => exact ⟨(hm r rfl).tidy h.tidy, (hm r rfl).dom h.tidy⟩
    have hfr : Unlocked (applyOpt u.ref r) := by
      cases r with
      | none => exact h.free
      | some r => exact h.free.step (hm r rfl) (exec_lockless (hp.instrForm h5).crew h6)
    refine ⟨⟨hseg, Mild.tidy (cs := []) (qs := []) (r := .tick 0 _ i.readsArrival) ht.1 trivial, ht.2.trans h.dom,
      hfr.step (outside := (Decl.ofText p.text).outside) (cs := []) (qs := []) (r := .tick 0 _ i.readsArrival) trivial
        trivial, by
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
    refine one rfl rfl (outside_mild hc hp.headed.clearance hp.headed.label hu h.tidy h1)
      ?_ (by cases r <;> first | exact h1.elim | trivial)
    by_cases hr : r = .crash ∨ r = .crashWarm
    · exact .entry (h2.1 hr 0)
    · have hr := not_or.mp hr
      rw [show ctl' = u.ctl from (h2.2 hr).trans (afterOutside_main hr.1 hr.2 fun d hd => by
        rw [hd] at h1
        exact ff hc.reset h1.1)]
      exact h.blank
  | spec => exact one rfl rfl trivial h.blank trivial
  | noise | clockJump => exact one rfl rfl trivial h.blank trivial
  | undRegRead h1 => exact (ff hc.undeclared h1).elim
  | physObsCF h1 => exact (ff hc.physical h1).elim
  | glitch _ h1 | glitchPc _ h1 =>
    rcases h1 with h1 | h1
    · exact (ff h1 hc.cpuFaults).elim
    · exact (ff hc.stable h1).elim
  | undSet _ h1 => exact (ff hc.undeclared h1).elim
  | restore h1 => exact (ff hc.restore h1).elim

end alive

end Gabbro.Core.Lang.M0a
