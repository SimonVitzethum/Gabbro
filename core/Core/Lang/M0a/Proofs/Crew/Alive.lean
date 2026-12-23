module

public import Core.Lang.M0a.Proofs.Crew.Rig

/-
  Every step of a run of several contexts leads from a state in order to one, and emits only steps of the stage; so does
  every run, with the crashes, and it requires only points of the order the context knows to be marked.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.AB (allSteps_cons)

/-- What a step of a run says of the reference steps it emits. -/
structure Emits (outside : Ctx → Bool) (cs qs : List Nat) (u : CSys) (e : Option CEv) (v : CSys) : Prop where
  after : v.ref = u.ref.after (CEv.emit e)
  mild : AllSteps u.ref (CEv.emit e) (Mild outside cs qs)
  cells : AllSteps u.ref (CEv.emit e) fun s r =>
    (r.apply s).cells = v.ref.cells ∧ (r.apply s).sinceStart = v.ref.sinceStart

/-- The step neither requires a point nor starts a context. -/
def _root_.Gabbro.Core.Ref.Step.Plain (r : Step) : Prop := (∀ c p, r ≠ .require c p) ∧
    (∀ d e m, r ≠ .spawn d e m) ∧ ∀ snap, r ≠ .restore snap

section alive

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v : CSys}

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- The start after a crash. -/
theorem Rig.Alive.crash (h : G.Alive code decl hw see u) {ctl : Ctx → Ctl} (hc : RestartCtlOk code ctl) :
    G.Alive code decl hw (fun _ => []) ⟨Step.apply u.ref .crash, ctl, u.uarch, u.timeline⟩ := by
  obtain ⟨w, tr, hs⟩ := h.seg
  obtain ⟨h1, _⟩ := bare_world (decl := decl) (s := Step.apply u.ref .crash) (fun _ => rfl) hs.world.durable
    (fun b x hx => by
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
      rfl) (fun _ => rfl) rfl rfl hw.pageWords
  refine ⟨⟨_, _, .start (h1.many hG.calm.main) (fun _ => rfl) hG.ok (fun c _ => ⟨rfl, fun b x hx => ?_, hc c⟩) rfl⟩,
    Mild.tidy (cs := []) (qs := []) (r := .crash) h.tidy trivial, h.tidy.dom.trans h.dom, fun c _ => .entry (hc c),
    fun _ _ hp => by cases hp⟩
  obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx.1
  cases hx.2.1

/-- A start of the program: only context 0 has started, and each context finds what a start leaves. -/
theorem Rig.Alive.start (h1 : World decl hw.pageWords u.ref) (h2 : ∀ c ∈ G.crew, Fresh code u c)
    (h3 : u.ref.askedBy = []) (h4 : Tidy decl.outside u.ref) (h5 : u.ref.dom = G.dom) :
    G.Alive code decl hw (fun _ => []) u :=
  ⟨⟨u, _, .start (h1.many hG.calm.main) h1.started hG.ok h2 h3⟩, h4, h5, fun c hc => .entry (h2 c hc).ctl,
    fun _ _ hp => by cases hp⟩

/-- Every step from a state in order leads to one, and emits only steps of the stage. -/
theorem Rig.Alive.step (h : G.Alive code decl hw see u) {e : Option CEv} (hs : CStep code decl hw u e v) :
    G.Alive code decl hw (knownAfter see (CEv.emit e)) v ∧ Emits decl.outside G.links G.questions u e v ∧
      Knows see (CEv.emit e) ∧ ∀ r ∈ CEv.emit e, ∀ d e m, r = .spawn d e m → d ∈ G.crew ∧ e ∈ G.crew := by
  have hc := hG.calm
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  obtain ⟨w, tr, hseg⟩ := h.seg
  have seg : ¬ Crash e → ∃ w tr, Crew G.toTeam (· ∈ G.crew) code decl hw w v tr (knownAfter see (CEv.emit e)) :=
    fun hn => let ⟨tr', h1, _⟩ := hseg.step hG.ok hc hs hn; ⟨w, tr', h1⟩
  -- an event that emits one step, and is no crash
  have one : ∀ {r : Step}, CEv.emit e = [r] → v.ref = r.apply u.ref → Mild decl.outside G.links G.questions u.ref r →
      r.Plain → ¬ Crash e → v.ctl = u.ctl → G.Alive code decl hw (knownAfter see (CEv.emit e)) v ∧
        Emits decl.outside G.links G.questions u e v ∧ Knows see (CEv.emit e) ∧
        ∀ r ∈ CEv.emit e, ∀ d e m, r = .spawn d e m → d ∈ G.crew ∧ e ∈ G.crew := fun {r} he hv hm hp hn hl => by
    refine ⟨⟨seg hn, by rw [hv]; exact hm.tidy h.tidy, by rw [hv, hm.dom h.tidy]; exact h.dom,
      by rw [hl]; exact h.blank, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [he, show v.ref = u.ref.after [r] from hv]
      exact knownAfter_mem h.marked fun q hq => by rw [List.mem_singleton.mp hq]; exact hp.2.2
    · rw [he]; exact hv
    · rw [he]; exact allSteps_one hm
    · rw [he]; exact allSteps_one ⟨by rw [hv], by rw [hv]⟩
    · rw [he]; exact .of_none fun q hq => by rw [List.mem_singleton.mp hq]; exact hp.1
    · rw [he]; exact fun q hq d e m hd => (hp.2.1 d e m ((List.mem_singleton.mp hq).symm.trans hd)).elim
  cases hs with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    have ha := fun r' (hr : r = some r') => h.acts hG h3 h4 h5 (hr ▸ h6)
    have hm := fun r' hr => (ha r' hr).1
    have hcm := (hseg.walk c h3).1
    have hlab : ∀ x k o w t wd, i = .load x k o w t wd →
        u.ref.wordLabel ((u.ctl c).cap k) ((u.ctl c).addr k o) = 0 := by
      rintro x k o w t wd rfl
      cases h6
      rw [State.wordLabel, h.tidy.fresh, if_neg List.not_mem_nil]
      exact usable_label h.tidy (hm _ rfl).1
    have hb := (h.blank c hcm).exec hG.reads h5 (hG.ok.form h5) h.tidy.shape h.tidy.told hlab h6
    have ht : Tidy decl.outside (applyOpt u.ref r) ∧ (applyOpt u.ref r).dom = u.ref.dom := by
      cases r with
      | none => exact ⟨h.tidy, rfl⟩
      | some r => exact ⟨(hm r rfl).tidy h.tidy, (hm r rfl).dom h.tidy⟩
    refine ⟨⟨seg (fun h => h.elim nofun nofun), Mild.tidy (cs := []) (qs := []) (r := .tick c _ i.readsArrival) ht.1
      trivial, ht.2.trans h.dom, fun d hd => ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · show Blank _ (upd u.ctl c l d)
      rw [upd]
      split
      · exact hb
      · exact h.blank d hd
    · refine fun d p hp => ?_
      have hk := knownAfter_mem h.marked (fun q hq => ?_) d p hp
      · cases r <;> exact hk
      · rcases List.mem_append.mp hq with hq | hq
        · intro snap hs
          have := hm q (Option.mem_toList.mp hq)
          rw [hs] at this
          exact this
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact nofun
          · rw [List.mem_singleton.mp hq]
            exact nofun
    · cases r <;> rfl
    · cases r with
      | none => exact (allSteps_cons ..).mpr ⟨trivial, allSteps_one trivial⟩
      | some r => exact (allSteps_cons ..).mpr ⟨hm r rfl, (allSteps_cons ..).mpr ⟨trivial, allSteps_one trivial⟩⟩
    · cases r with
      | none => exact (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, allSteps_one ⟨rfl, rfl⟩⟩
      | some r =>
        exact (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, (allSteps_cons ..).mpr ⟨⟨rfl, rfl⟩, allSteps_one ⟨rfl, rfl⟩⟩⟩
    · intro n d p hn
      cases r with
      | none => rcases n with _ | _ | _ <;> cases hn
      | some r =>
        rcases n with _ | _ | _ | _
        · exact (ha r rfl).2.1 d p (Option.some.inj hn)
        · cases hn
        · cases hn
        · cases hn
    · intro q hq d e m hd
      rcases List.mem_append.mp hq with hq | hq
      · exact (ha q (Option.mem_toList.mp hq)).2.2 d e m hd
      · rcases List.mem_cons.mp hq with rfl | hq
        · cases hd
        · rw [List.mem_singleton.mp hq] at hd
          cases hd
  | @env r ctl' h1 h2 =>
    have hm := outside_mild (cs := G.links) (qs := G.questions) hc hG.clear hG.plain hseg.world h.tidy h1
    have hp : r.Plain := by
      cases r <;> first | exact h1.elim | exact ⟨nofun, nofun, nofun⟩
    by_cases hr : r = .crash ∨ r = .crashWarm
    · rcases hr with rfl | rfl
      · exact ⟨h.crash hG (h2.1 (.inl rfl)), ⟨rfl, allSteps_one trivial, allSteps_one ⟨rfl, rfl⟩⟩,
          .of_none fun q hq => by rw [List.mem_singleton.mp hq]; exact hp.1,
          fun q hq d e m hd => (hp.2.1 d e m ((List.mem_singleton.mp hq).symm.trans hd)).elim⟩
      · exact (ff hc.reset h1.2).elim
    · refine one rfl rfl hm hp (fun hn => hr (hn.imp (fun h => ?_) fun h => ?_)) ?_
      · injection h with h; injection h
      · injection h with h; injection h
      · have hr := not_or.mp hr
        exact (h2.2 hr).trans (afterOutside_main hr.1 hr.2 fun d hd => by
          rw [hd] at h1
          exact ff hc.reset h1.1)
  | spec => exact one rfl rfl trivial ⟨nofun, nofun, nofun⟩ (fun h => h.elim nofun nofun) rfl
  | noise | clockJump => exact one rfl rfl trivial ⟨nofun, nofun, nofun⟩ (fun h => h.elim nofun nofun) rfl
  | undRegRead h1 => exact (ff hc.undeclared h1).elim
  | physObsCF h1 => exact (ff hc.physical h1).elim
  | glitch _ h1 | glitchPc _ h1 =>
    rcases h1 with h1 | h1
    · exact (ff h1 hc.cpuFaults).elim
    · exact (ff hc.stable h1).elim
  | undSet _ h1 => exact (ff hc.undeclared h1).elim
  | restore h1 => exact (ff hc.restore h1).elim

/-- Every run from a state in order ends in one; its reference steps are those of the stage, within the memory limit,
    each context requires only points it knows, and only contexts of the program start, or are started. -/
theorem Rig.Alive.run {es : List (Option CEv)} (hr : ReachesBy (CStep code decl hw) u es v) :
    ∀ {see}, G.Alive code decl hw see u → (∃ see', G.Alive code decl hw see' v) ∧
      v.ref = u.ref.after (emitted CEv.emit es) ∧
      AllSteps u.ref (emitted CEv.emit es) (Mild decl.outside G.links G.questions) ∧
      AllSteps u.ref (emitted CEv.emit es) (fun s r => LiveWithin (r.apply s) 0 G.limit) ∧
      Knows see (emitted CEv.emit es) ∧
      ∀ r ∈ emitted CEv.emit es, ∀ d e m, r = .spawn d e m → d ∈ G.crew ∧ e ∈ G.crew := by
  induction hr with
  | refl => exact fun h => ⟨⟨_, h⟩, rfl, allSteps_none _, allSteps_none _, .of_none fun _ hr => (by cases hr),
      fun _ hr => by cases hr⟩
  | cons e hs _ ih =>
    intro see h
    obtain ⟨h1, ⟨h2, h3, h4⟩, hk, hsp⟩ := h.step hG hs
    obtain ⟨h5, h6, h7, h8, h10, h11⟩ := ih h1
    have h9 := h1.within hG
    rw [h2] at h6 h7 h8
    exact ⟨h5, h6.trans (after_append ..).symm, allSteps_app h3 h7,
      allSteps_app (fun k r hk => live_same h9 (h4 k r hk).1 (h4 k r hk).2) h8, hk.append h10,
      fun r hr => (List.mem_append.mp hr).elim (hsp r) (h11 r)⟩

end alive

end Gabbro.Core.Lang.M0a
