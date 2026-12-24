module

public import Core.Lang.M0a.Proofs.A.Mild
public import Core.Lang.M0a.Proofs.A.Outer

/-
  Every step of the outside is one of the stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {mo : Crowd} {decl : Decl} {hw : Hw} {cs qs : List Nat} {s : State} {r : Step}

/-- An access of an outside party goes to a word of a cell it holds a handle of. -/
theorem outside_access {c : Ctx} {cap : Cap} {ev : Event} {a : Option Msg} {d : Nat} (hc : Calm decl hw)
    (h : World decl hw.pageWords s mo) (ht : Tidy decl.outside s)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s (.access c cap ev a d)) :
    Mild decl.outside cs qs s (.access c cap ev a d) := by
  obtain ⟨ho, _, h1, h2, h3, h4, h5, h6, hpt, ⟨_, hx⟩, rfl, _, _, h7⟩ := hr
  have h1 := h1 (hc.confined c ho)
  have hs := not_stale (cap := cap) (ev := ev) h hc ho
  rcases h1 with ⟨h1, h8, ⟨_, x, h9, h10, _, _, h11⟩ | h9⟩ | ⟨_, h9⟩
  · obtain ⟨⟨y, h12, h13, h14, _, _, h15⟩, h16⟩ :=
      reach_theirs h hc ho (.inl ⟨h1, h8, .inl ⟨‹_›, x, h9, h10, ‹_›, ‹_›, h11⟩⟩)
    obtain ⟨h17, h18⟩ := h16 x h9
    rw [h9] at h12
    cases h12
    have hslot := (ht.cell _ x h9).slot _ (Nat.sub_lt_left_of_lt_add h17 h18)
    have h19 : (0, 1) = (ev.ty, ev.width) := by
      rcases h11 h17 h18 with h | h
      · rw [hslot] at h
        cases h
      · rw [hslot] at h
        exact Option.some.inj h
    refine ⟨⟨h1, x, h9, h13, h14⟩, ⟨x, h9, h17, h18⟩, fun hw' => h8 ?_, (congrArg Prod.fst h19).symm,
      (congrArg Prod.snd h19).symm, h6, rfl, ⟨h2, fun i hi => ?_, fun _ hk => ?_, fun _ => by rw [hpt]; rfl⟩,
        ⟨hpt, fun _ hk => (by rw [hk] at h3; rcases h3 with h | h <;> cases h), hx⟩, .inr ⟨ho, h15, h4⟩⟩
    · rcases h3 with h3 | h3
      · exact h3
      · rw [h3] at hw'
        cases hw'
    · rw [h5] at hi
      cases hi
    · rw [hpt]
      exact (h7 hk).1 hc.coherent
  · exact absurd h9 hs
  · exact absurd h9 hs

/-- Every step of the outside is one of the stage, where what the text declares of the outside is public. -/
theorem outside_mild (hc : Calm decl hw) (h1 : ∀ c, decl.clearance c = 0) (h2 : ∀ q, decl.qlabel q = 0)
    (h : World decl hw.pageWords s mo) (ht : Tidy decl.outside s)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) : Mild decl.outside cs qs s r := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have theirs : ∀ {c cap}, decl.outside c = true → Usable s c cap → decl.outside (s.creator cap.loc cap.gen) = true :=
    fun ho hu => let ⟨_, _, _, _, _, _, h⟩ := h.held _ _ ho hu.1; h
  cases r with
  | recv c m => exact hr.2.1.trans (h2 _)
  | access => exact outside_access hc h ht hr
  | alloc c b n lb kd pu d ly ex sh =>
    obtain ⟨ho, _, h3, h4, h5, h6, h7, _, h8, h9, h10, _, _, h11, _⟩ := hr
    refine ⟨h8, h9, h5, h11, h7.trans (h1 c), h4, h6, fun o hlt => ?_, .inr ho, h3.trans (h7.trans (h1 c)), fun h0 =>
      absurd ho ?_⟩
    · rw [h10]
      exact if_pos hlt
    · rw [h0, hc.main]
      exact Bool.false_ne_true
  | grant c d cap a sh =>
    obtain ⟨ho, _, hu, h3, h4, _⟩ := hr
    exact ⟨hu, h3, h4.trans (h1 c), .inl ⟨ho, theirs ho hu⟩⟩
  | share c d cap sh =>
    obtain ⟨ho, _, hu, h4, _⟩ := hr
    exact ⟨hu, h4.trans (h1 c), .inl ⟨ho, theirs ho hu⟩⟩
  | flushDev | writeBack | crash => trivial
  | crashWarm => exact (ff hc.reset hr.2).elim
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

end Gabbro.Core.Lang.M0a
