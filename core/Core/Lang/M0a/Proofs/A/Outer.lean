module

public import Core.Lang.M0a.Proofs.Run.World

/-
  The steps of the outside around a program of the stage: each keeps the world, the cells of the program with their
  words, its handles and its locks.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {me : Ctx} {mo : Crowd}

section steps

variable {decl : Decl} {hw : Hw} {s : State}

/-- Every step of the outside but a crash keeps the world and the cells of the program. -/
theorem outside_world {r : Step} (h : World decl hw.pageWords s mo) (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    {me : Owner} (hme : ∀ c, me = .ctx c → decl.outside c = false := by
      first | assumption | exact ctx_out (by first | assumption | exact Calm.main (by assumption))) :
    World decl hw.pageWords (r.apply s) mo ∧ Kept s (r.apply s) me ∧ (r.apply s).ended = s.ended := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases r with
  | recv c m =>
    refine ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) fun x hx => ?_,
      Kept.same rfl rfl rfl, rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h.words x hx
    · rw [List.mem_singleton.mp hx]
      exact hr.2.2.1
  | access c cap ev a dur =>
    obtain ⟨ho, _, h3, _⟩ := hr
    obtain ⟨ht, hl⟩ := reach_theirs h hc ho (h3 (hc.confined c ho))
    refine ⟨h.wrote rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words fun l b x hx => ?_, ?_,
      rfl⟩
    · have hk : Kept s (Step.apply s (.access c cap ev a dur)) (owner s b x) := by
        cases hw : ev.kind.writes with
        | true => exact write_world h (h.place_in hx) ht hl rfl rfl (if_pos hw)
        | false => exact Kept.same rfl rfl (if_neg (by rw [hw]; exact Bool.false_ne_true))
      have := (hk b x hx.owned).2.1 0 (by rw [(h.small l b x hx).1]; exact Nat.one_pos)
      rw [Nat.add_zero] at this
      rw [this]
      exact (h.small l b x hx).2
    cases hw : ev.kind.writes with
    | true => exact write_world h hme ht hl rfl rfl (if_pos hw)
    | false => exact Kept.same rfl rfl (if_neg (by rw [hw]; exact Bool.false_ne_true))
  | alloc c b n lb kd pu d ly ex sh =>
    obtain ⟨ho, _, _, _, _, _, _, _, h3, h4, _, h5, h6, h7, _⟩ := hr
    obtain ⟨h8, h9⟩ := alloc_world (c := c) (lb := lb) (kd := kd) (pu := pu) (d := d) (ly := ly) (ex := ex) (sh := sh)
      h h3 h4 h7 (fun _ => ⟨Nat.dvd_of_mod_eq_zero h5, Nat.dvd_of_mod_eq_zero h6⟩)
      fun h0 => by rw [h0, h.main] at ho; cases ho
    exact ⟨h8, h9, rfl⟩
  | grant c d cap a sh =>
    obtain ⟨ho, _, hu, _⟩ := hr
    refine ⟨h.same rfl rfl rfl rfl (fun e x he hx => ?_) (fun e he hc' => ?_) h.words, Kept.same rfl rfl rfl, rfl⟩
    · replace hx : x ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (s.given c d cap) e := hx
      by_cases hed : e = d
      · rw [upd, if_pos hed] at hx
        exact given_theirs (d := d) h hc ho hu he (by rw [upd, if_pos hed]; exact hx)
      · rw [upd, if_neg hed, upd] at hx
        split at hx
        · rename_i hec
          exact h.held e x he (hec ▸ (List.mem_filter.mp hx).1)
        · exact h.held e x he hx
    · rcases List.mem_append.mp he with he | he
      · rw [State.loseEntries] at he
        split at he
        · split at he
          · rw [List.mem_singleton.mp he]
            exact h.held c cap ho hu.1
          · cases he
        · cases he
      · exact h.cache e he hc'
  | share c d cap sh =>
    obtain ⟨ho, _, hu, _⟩ := hr
    exact ⟨h.same rfl rfl rfl rfl (fun e x he hx => given_theirs (d := d) h hc ho hu he hx) (fun e => h.cache e)
      h.words,
      Kept.same rfl rfl rfl, rfl⟩
  | flushDev c l g =>
    exact ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e he => h.cache e (List.mem_filter.mp he).1) h.words,
      Kept.same rfl rfl rfl, rfl⟩
  | writeBack l =>
    exact ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words, Kept.same rfl rfl rfl, rfl⟩
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | devWrite c cap ev => exact (ff hc.coherent hr.2.1).elim
  | drainDev l => exact (ff hc.coherent hr.1).elim
  | drainDevTo c via ev v => exact (ff hc.coherent hr.1).elim
  | preempt c c' shp =>
    rcases hr.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases hr.1 with h3 | h3
    · exact (ff h3 hc.faults).elim
    · exact (ff hc.stable h3).elim
  | resetDev d => exact (ff hc.reset hr.1).elim
  | allocFresh c b n lb kd pu d ly ex sh ct => exact (ff hc.zeroes hr.2.2.2.1).elim
  | undRead l => exact (ff hc.undeclared hr.1).elim
  | undWrite l v => exact hr.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut l => exact (ff hc.resident hr.1).elim
  | aliasPage a b n => exact (ff hc.resident hr.1).elim
  | undRegRead c r v => exact (ff hc.undeclared hr.1).elim
  | physObsCF c a b => exact (ff hc.physical hr.1).elim
  | physObs l => exact (ff hc.physical hr.1).elim
  | hwFlip k v =>
    rcases hr with h3 | ⟨_, h3⟩
    · exact (ff hc.stable h3).elim
    · exact (ff hc.image h3).elim
  | fork n => exact (ff hc.restore hr).elim
  | _ => exact hr.elim

/-- No outside party is a started context. -/
theorem World.unstarted {pw : Nat} {c : Ctx} (h : World decl pw s mo) (hc : decl.outside c = true) :
    ¬ s.started c = true := fun hs => by
  have h1 := (h.started c).symm.trans hs
  cases mo with
  | alone =>
    have h1 := decide_eq_true_eq.mp h1
    rw [h1, h.main] at hc
    cases hc
  | many =>
    have h1 := (Bool.and_eq_true_iff.mp h1).2
    rw [hc] at h1
    cases h1

/-- Nor does a step of the outside create a cell for the program or take a handle from it. -/
theorem outside_firm {pw : Nat} {r : Step} (hw' : World decl pw s mo) (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    (hme : decl.outside me = false := by
      first | assumption | exact Calm.main (by assumption)) : Firm s (r.apply s) me := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have other : ∀ {c : Ctx}, decl.outside c = true → me ≠ c := fun h h' => by rw [← h', hme] at h; cases h
  cases r with
  | recv | flushDev | writeBack => exact .same rfl rfl rfl
  | access => exact .same rfl rfl rfl
  | alloc c b n lb kd pu d ly ex sh =>
    have ho := hr.1
    have hfree := hr.2.2.2.2.2.2.2.2.2.1
    refine ⟨fun e x hm => ?_, .app ⟨[], ?_⟩, rfl, fun _ _ l e x hx => place_old hfree hx, fun _ l e x hx => ?_,
      fun _ _ => Iff.rfl, id⟩
    · by_cases he : e = b
      · have h3 := (if_pos he).symm.trans hm.1
        cases h3
        have hcr : (Step.apply s (.alloc c b n lb kd pu d ly ex sh)).creator e
            ((s.cells b).elim 0 fun cell => cell.gen + 1) = c := if_pos ⟨he, rfl⟩
        have h4 := (owner_made (s := Step.apply s (.alloc c b n lb kd pu d ly ex sh)) (by
          rw [hcr]
          rintro rfl
          rw [hc.main] at ho
          cases ho)).symm.trans hm.2.2
        rw [hcr] at h4
        exact absurd (Owner.ctx.inj h4).symm (other ho)
      · exact ⟨(if_neg he).symm.trans hm.1, hm.2.1, (owner_new he).symm.trans hm.2.2⟩
    · show upd s.held c _ me = s.held me ++ []
      rw [upd, if_neg (other ho), List.append_nil]
    · refine (place_new hx).elim (fun h => ?_) And.right
      rw [h.2.1, hc.main] at ho
      cases ho
  | grant c d cap a sh =>
    have ho := hr.1
    refine ⟨fun _ _ => id, .app ?_, rfl, fun _ _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ => Iff.rfl, id⟩
    have h3 : upd s.held c ((s.held c).filter fun x => decide (x ≠ cap)) me = s.held me := by
      rw [upd, if_neg (other ho)]
    show ∃ l, upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (s.given c d cap) me = s.held me ++ l
    rw [upd]
    split
    · rename_i hd
      subst hd
      exact ⟨[cap], if_neg (hw'.unstarted ho)⟩
    · exact ⟨[], by rw [h3, List.append_nil]⟩
  | share c d cap sh =>
    refine ⟨fun _ _ => id, .app ?_, rfl, fun _ _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ => Iff.rfl, id⟩
    show ∃ l, upd s.held d (s.given c d cap) me = s.held me ++ l
    rw [upd]
    split
    · rename_i hd
      subst hd
      exact ⟨[cap], if_neg (hw'.unstarted hr.1)⟩
    · exact ⟨[], (List.append_nil _).symm⟩
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | devWrite c cap ev => exact (ff hc.coherent hr.2.1).elim
  | drainDev l => exact (ff hc.coherent hr.1).elim
  | drainDevTo c via ev v => exact (ff hc.coherent hr.1).elim
  | preempt c c' shp =>
    rcases hr.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases hr.1 with h3 | h3
    · exact (ff h3 hc.faults).elim
    · exact (ff hc.stable h3).elim
  | resetDev d => exact (ff hc.reset hr.1).elim
  | allocFresh c b n lb kd pu d ly ex sh ct => exact (ff hc.zeroes hr.2.2.2.1).elim
  | undRead l => exact (ff hc.undeclared hr.1).elim
  | undWrite l v => exact hr.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut l => exact (ff hc.resident hr.1).elim
  | aliasPage a b n => exact (ff hc.resident hr.1).elim
  | undRegRead c r v => exact (ff hc.undeclared hr.1).elim
  | physObsCF c a b => exact (ff hc.physical hr.1).elim
  | physObs l => exact (ff hc.physical hr.1).elim
  | hwFlip k v =>
    rcases hr with h3 | ⟨_, h3⟩
    · exact (ff hc.stable h3).elim
    · exact (ff hc.image h3).elim
  | fork n => exact (ff hc.restore hr).elim
  | _ => exact hr.elim

/-- No step of the outside but a crash starts a context or ends one. -/
theorem outside_started {r : Step} (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) :
    (r.apply s).started = s.started := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases r with
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | resetDev d => exact (ff hc.reset hr.1).elim
  | fork n => exact (ff hc.restore hr).elim
  | spawn | restore => exact hr.elim
  | _ => rfl

end steps

end Gabbro.Core.Lang.M0a
