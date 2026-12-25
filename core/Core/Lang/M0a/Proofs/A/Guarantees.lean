module

public import Core.Lang.M0a.Proofs.A.Alive
public import Core.Lang.M0a.Proofs.A.Legs
public import Core.Lang.M0a.Proofs.A.Races
public import Core.Lang.M0a.Proofs.A.Rig
public import Core.Lang.M0a.Proofs.Crew.Log

/-
  Machine A keeps the guarantees of the goal for every accepted text, from the start of the text and from every free
  start, with everything the outside may do.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} {hw : Hw} {u v w : CSys}

theorem question_in {q : Nat} (h : q ∈ p.questionNumbers) : q ∈ p.linkNumbers := by
  obtain ⟨⟨n, l⟩, h1, h2⟩ := List.mem_filterMap.mp h
  split at h2
  · cases h2
    exact (List.of_mem_zip h1).1
  · cases h2

/-- All guarantees of A for a run of the stage; `recoverFrom` is how a free start reads the recovery invariant. -/
theorem Mildly.kept {decl : Decl} {cs qs : List Nat} {lim : Nat} {init : State} {run : Ref.Run}
    {dur : Option (Nat × Nat)}
    (hd : Meek decl cs qs lim) (h : Mildly decl.outside cs qs init run)
    (hl : AllSteps init run fun s r => LiveWithin (r.apply s) 0 lim) (hr : RaceFree init run) (o : Ctx → Bool)
    (ho : ∀ c, decl.outside c = false → o c = false)
    (hq : RequiredOrdered run) (hs : ∀ (k c c' d : Nat), run[k]? = some (.spawn c c' d) → decl.reach c' = decl.reach c)
    (hn : dur = none) :
    (∀ img, RunGuarantees (decl.recoverFrom img) init run hw) ∧ RunGuarantees decl init run hw ∧
      RunGuaranteesExtra init run ∧ ReleasesDeclared decl init run ∧ Axiomatic.ProtocolsKept decl.protocol run ∧
        ReachKept { decl with outside := o } init run ∧ CrashScoped dur decl.outside init run ∧
          SwitchesDeclared decl init run ∧
            ∀ device : Ctx → Bool, (∀ c, device c = false) → RegistersKept device decl.outside init run := by
  subst hn
  exact ⟨fun img => Mildly.guarantees (hd.recoverFrom img) h hl hr hq, h.guarantees hd hl hr hq, h.extra,
      h.releases,
    Mildly.protocols hd, h.reaches hd o ho hs, h.scoped, h.switches, fun _ => h.registers⟩

theorem Prog.Ok.home_inside (hp : p.Ok) : (Decl.ofText p.text).outside 0 = false := by
  cases h : (Decl.ofText p.text).outside 0 with
  | false => rfl
  | true => exact absurd (hp.headed.outside h).1 (Nat.not_succ_le_zero 0)

/-- What the guarantees read of the declarations of an accepted text. -/
theorem Prog.Ok.meek (hp : p.Ok) : Meek (Decl.ofText p.text) p.linkNumbers p.questionNumbers p.limit where
  main := hp.home_inside
  budget := hp.headed.budget
  hold := hp.headed.holdLimit
  recover := hp.headed.recovers
  limit _ _ := hp.headed.limits
  protocol := hp.headed.noProtocol
  channel _ h := hp.channel (h.elim id question_in)
  reach c r h := by
    have hc := hp.reaches h
    rw [hp.reachOf hc] at h
    cases h
    exact ⟨hp.inside hc, rfl⟩
  device := hp.headed.device

/-- A free start is in order. -/
theorem free_tidy {s : State} {outside : Ctx → Bool} (h0 : outside 0 = false) (h : AdmissibleStart s)
    (hd : s.durRegion = none) :
    Tidy outside s := by
  have h13 := h.2.2.1
  obtain ⟨h1, _, _, _, _, _, _, _, _, _, h2, _, _, _, _, h3, _, _, _, h4, _, h5, _, _, _, h6, _, _, h7, _, _,
    h8, _, _, _, h9, _, _, h10, _, h11, h12, _⟩ := h
  have no : ∀ b x, s.cells b ≠ some x := fun b x h => by rw [h1] at h; cases h
  refine ⟨fun b x h => (no b x h).elim, fun b x h => (no b x h).elim, fun b x h => (no b x h).elim,
    fun b _ x _ h => (no b x h).elim, fun b x h => (no b x h).elim, by rw [h5]; rfl, fun c hc => ?_, ⟨s.dom, ?_⟩,
    fun m h => (by rw [h3] at h; cases h), fun c cap h => (by rw [h13] at h; cases h)⟩
  · rw [h5] at hc
    rw [decide_eq_true_eq.mp hc]
    exact h0
  rw [rigid, h6, hd, h12, h10, h8, h4, h11, h9]

theorem empty_tidy {outside : Ctx → Bool} (h0 : outside 0 = false) (dom : Ctx → Domain) : Tidy outside
    (State.empty dom none) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ _ h => (by cases h),
    fun _ _ h => (by cases h), rfl,
    fun c hc => by rw [decide_eq_true_eq.mp hc]; exact h0, ⟨dom, rfl⟩, fun _ h => (by cases h), fun _ _ h =>
      (by cases h)⟩

theorem empty_dom (dom : Ctx → Domain) (dur : Option (Nat × Nat)) : (State.empty dom dur).dom = dom := rfl

/-- Every start of the text satisfies the invariant. -/
theorem Alive.begins (hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw u)
    (ht : Tidy (Decl.ofText p.text).outside u.ref) (hd : u.ref.dom = domainsOfText p.text)
    (hu : Unlocked u.ref) : Alive p hw u :=
  ⟨⟨u, 0, [], hb, .refl u, hb.asked⟩, ht, hd, hu, .entry (hb.ctl 0)⟩

/-- A start of the text: no cell, no handle, the declared domains. -/
structure Starts (p : Prog) (hw : Hw) (u : CSys) : Prop where
  alive : Alive p hw u
  begins : Begins (elaborateText p.text) (Decl.ofText p.text) hw u
  cells : ∀ b, u.ref.cells b = none
  held : ∀ c, u.ref.held c = []
  ranks : ∀ l, u.ref.lockRank l = none
  queue : u.ref.serving = u.ref.nextTicket

theorem unlocked_empty {s : State} (h1 : ∀ l, s.locks l = none) (h2 : ∀ c l, s.ticket c l = none)
    (h3 : ∀ b, s.cells b = none) : Unlocked s :=
  ⟨h1, h2, fun _ b _ h => by cases h.1.symm.trans (h3 b)⟩

/-- Every start is one of the rig. -/
theorem Starts.rig (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u) :
    p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) hw (fun _ => []) u :=
  hp.starts_rig hw' h.begins h.alive.tidy h.alive.dom h.alive.free h.ranks h.held h.queue

theorem Prog.Ok.init (hp : p.Ok) (hw : Hw) :
    Starts p hw (codeInit (elaborateText p.text) (domainsOfText p.text) (durableOfText p.text)) := by
  rw [hp.headed.durable]
  have hb := Begins.init (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) hp.meek.main
  generalize hu : codeInit (elaborateText p.text) (domainsOfText p.text) none = u at hb ⊢
  have hs : u.ref = State.empty (domainsOfText p.text) none := by rw [← hu]; rfl
  exact ⟨.begins hb (by rw [hs]; exact empty_tidy hp.meek.main _) (by rw [hs, empty_dom])
    (by rw [hs]; exact unlocked_empty (fun _ => rfl) (fun _ _ => rfl) fun _ => rfl), hb, fun _ => by rw [hs]; rfl,
    fun _ => by rw [hs]; rfl, fun _ => by rw [hs]; rfl, by rw [hs]; rfl⟩

theorem Prog.Ok.free (hp : p.Ok) (hw : Hw) {s : State} {ctl : Ctx → Ctl} {ua : Nat → Nat} (h : AdmissibleStart s)
    (h1 : s.dom = domainsOfText p.text) (h2 : s.durRegion = durableOfText p.text)
    (h3 : AdmissibleCtl (elaborateText p.text) ctl) : Starts p hw ⟨s, ctl, ua, []⟩ := by
  rw [hp.headed.durable] at h2
  have hb := Begins.free (code := elaborateText p.text) (decl := Decl.ofText p.text) (hw := hw) (ua := ua) h h2
    hp.meek.main h3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk, _, _, _, _, _, _, _, hx, hv, ht, _⟩ := id h
  exact ⟨.begins hb (free_tidy hp.meek.main h h2) h1 (unlocked_empty hb.locks (fun _ _ =>
    by rw [show s.ticket = _ from ht])
    fun b => by rw [show s.cells = _ from h.1]), hb, fun b => by rw [show s.cells = _ from h.1],
    fun c => by rw [show s.held = _ from h.2.2.1], fun _ => by rw [show s.lockRank = _ from hk],
    hv.trans hx.symm⟩

/-- All guarantees of A for a run from any start; the declarations read the recovery invariant as the goal does from the
    canonical start and from a free one. -/
theorem Starts.guarantees (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u) {es : List (Option CEv)}
    (hr : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) :
    (∀ img, RunGuarantees ((Decl.ofText p.text).recoverFrom img) u.ref (emitted CEv.emit es) hw) ∧
      RunGuarantees (Decl.ofText p.text) u.ref (emitted CEv.emit es) hw ∧
        RunGuaranteesExtra u.ref (emitted CEv.emit es) ∧
        ReleasesDeclared (Decl.ofText p.text) u.ref (emitted CEv.emit es) ∧
        Axiomatic.ProtocolsKept (Decl.ofText p.text).protocol (emitted CEv.emit es) ∧
        ReachKept { Decl.ofText p.text with outside :=
          fun c => (Decl.ofText p.text).outside c || deviceCtx p.text c } u.ref
          (emitted CEv.emit es) ∧
        CrashScoped (durableOfText p.text) (Decl.ofText p.text).outside u.ref (emitted CEv.emit es) ∧
        SwitchesDeclared (Decl.ofText p.text) u.ref (emitted CEv.emit es) ∧
        RegistersKept (deviceCtx p.text) (Decl.ofText p.text).outside u.ref (emitted CEv.emit es) := by
  have hG := hp.rig hw'
  obtain ⟨_, _, h1, h2, h3, h4⟩ := Rig.Alive.run hG hr (h.rig hp hw')
  have hm : Mildly (Decl.ofText p.text).outside p.linkNumbers p.questionNumbers u.ref (emitted CEv.emit es) :=
    ⟨h.alive.tidy, h1⟩
  have hf : RaceFree u.ref (emitted CEv.emit es) := hm.raceFree h.cells h.held
  have hs : ∀ (k c c' d : Nat), (emitted CEv.emit es)[k]? = some (.spawn c c' d) →
      (Decl.ofText p.text).reach c' = (Decl.ofText p.text).reach c := fun k c c' d hk => by
    obtain ⟨h5, h6⟩ := h4 _ (List.mem_of_getElem? hk) c c' d rfl
    exact (hp.reachOf h6).trans (hp.reachOf h5).symm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hm.kept hp.meek h2 hf
    (fun c => (Decl.ofText p.text).outside c || deviceCtx p.text c) (fun c hc => by
      rw [hc, deviceCtx, hp.headed.devices]; rfl) (required_of_known h3) hs
    hp.headed.durable
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9 _ fun c => by rw [deviceCtx, hp.headed.devices]; rfl⟩

/-- The exchanges of a context up to now are those of its first lines, for the order and the places of the locks, and
    then those of a run of its body in the source, which does not go wrong. -/
def Prog.Sourced (p : Prog) (c : Ctx) (tr : List Exchange) : Prop :=
  tr = [] ∨ ∃ t t' o, tr = t ++ t' ∧ p.Lead c t o ∧
    (t' = [] ∨ o = .fin [] ∧ ∃ o', Run (p.numberAt c) [] (p.bodyOf c) t' o' ∧ o' ≠ .wrong)

/-- **Each context runs as its body does in the source, and a lock shows the value last left in it**: the exchanges of
    all contexts have one order in which each lock is taken only while it is free, with the value the last who gave it
    back left there (`Shelf.Fits.shown`), and the memory has these values. -/
theorem Starts.sources (hp : p.Ok) (hw' : Selected p.text hw) (h : Starts p hw u) {es : List (Option CEv)}
    (hr : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) (hn : ∀ e ∈ es, ¬ Crash e) :
    ∃ G : List (Ctx × Exchange), (∀ c, p.Sourced c (ofCtx c G)) ∧ Shelf.new.Fits G ∧
      (Shelf.new.after G).Shows v.ref := by
  have hG := hp.rig hw'
  have hb := h.begins
  have h0 : Crew p.rig.toTeam (· ∈ p.rig.crew) (elaborateText p.text) (Decl.ofText p.text) hw u u (ofCtx · [])
      fun _ => [] :=
    .start (hb.world.many hG.calm.main) hb.world.started hG.ok (fun c _ => .of_ctl (hb.ended c) (hb.bare c) (hb.ctl c)
      (fun l r => by rw [hb.locks]; exact nofun) fun _ => hb.places) hb.asked
  obtain ⟨G, _, h1, h2, h3⟩ := h0.shelf hG.ok hG.calm hr trivial (.start h.alive.free.1 h.alive.free.2.2) hn
  refine ⟨G, fun c => ?_, h2, h3⟩
  by_cases hne : ofCtx c G = []
  · exact .inl hne
  · obtain ⟨_, hc, hR, o, h4⟩ := h1.lined hG.ok hG.calm hne
    obtain ⟨t, t', o', h5, h6, h7⟩ := hp.parts hc hR h4
    exact .inr ⟨t, t', o', h5, h6, h7.imp_right fun ⟨h8, o, h9, h10, _⟩ => ⟨h8, o, h9, h10⟩⟩

theorem reaches_last {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {es : List (Option Ev)}
    (h : ReachesBy step u es v) : es = [] ∧ v = u ∨ ∃ es' e w, es = es' ++ [e] ∧ ReachesBy step u es' w ∧
      step w e v := by
  induction h with
  | refl => exact .inl ⟨rfl, rfl⟩
  | @cons s t _ e _ h1 _ ih =>
    refine .inr ?_
    rcases ih with ⟨rfl, rfl⟩ | ⟨es', e', w, rfl, h3, h4⟩
    · exact ⟨[], e, s, rfl, .refl s, h1⟩
    · exact ⟨e :: es', e', w, rfl, .cons e h1 h3, h4⟩

/-- Preservation with crashes: from the start or from the last crash on, a run is a run of the source from its
    beginning. -/
theorem Starts.between (hp : p.Accepted) (hw' : Selected p.text hw) (h : Starts p hw u) {es es' : List (Option CEv)}
    (h1 : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) u es v) (h2 : ∀ e, es.getLast? = some e →
      Crash e)
    (h3 : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) hw) v es' w) (h4 : ∀ e ∈ es', ¬ Crash e) :
    ∃ tr o, Goes (elaborateText p.text) (Decl.ofText p.text) hw es'.length v tr w ∧ p.Runs p.number tr o ∧ o ≠ .wrong ∧
      (w.ref.ended 0 = true → o.over) := by
  have hb : Begins (elaborateText p.text) (Decl.ofText p.text) hw v := by
    rcases reaches_last h1 with ⟨_, rfl⟩ | ⟨es, e, x, rfl, h5, h6⟩
    · exact h.begins
    · obtain ⟨⟨_, ⟨_, _, h6', _⟩, _⟩, _⟩ := Rig.Alive.run (hp.rig hw') h5
        (h.rig hp hw')
      have hx := h6'.world.durable
      rcases h2 e List.getLast?_concat with rfl | rfl
      · cases h6 with
        | env h7 h8 => exact .again h6'.world.main hx (h8.1 (.inl rfl))
      · cases h6 with
        | env h7 h8 =>
          have := h7.2
          rw [(hp.calm hw').reset] at this
          cases this
  obtain ⟨tr, h5⟩ := goes_of_reaches h3 h4
  obtain ⟨o, h6⟩ := hp.backNew hw' hb h5
  exact ⟨tr, o, h5, h6⟩

end Gabbro.Core.Lang.M0a
