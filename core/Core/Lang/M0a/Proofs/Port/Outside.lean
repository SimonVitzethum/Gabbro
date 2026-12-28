module

public import Core.Lang.M0a.Proofs.Port.Control
public import Core.Trusted.Proofs.Ideal.MoveB.ButTime

/-
  The events of a context in an execution at another time, and what an outside party does in it: the same, in no time.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- An event of a list of the first execution, as the second one has it. -/
def put (y : Execution) (f : Nat → Nat) (p : Nat × Ev) : Nat × Ev := (f p.1, (y.event (f p.1)).getD .crash)

theorem gone_of_ofHw {e : Ev} (h : e.ofHw = false) : gone e = false := by cases e <;> first | rfl | cases h

theorem Told.tick_of {r : Nat → Nat} {e e' : Ev} (h : Told r e e') {c : Ctx} (H : ∃ d b, e' = .tick c d b) :
    ∃ d b, e = .tick c d b := by
  obtain ⟨d, b, rfl⟩ := H
  cases h
  exact ⟨_, _, rfl⟩

theorem Told.touch_of {r : Nat → Nat} {e e' : Ev} (h : Told r e e') {c : Ctx} (H : ∃ a b, e' = .touch c a b) :
    ∃ a b, e = .touch c a b := by
  obtain ⟨a, b, rfl⟩ := H
  cases h
  exact ⟨_, _, rfl⟩

theorem Told.crash_iff {r : Nat → Nat} {e e' : Ev} (h : Told r e e') :
    (e' = .crash ∨ e' = .crashWarm) ↔ (e = .crash ∨ e = .crashWarm) := by
  cases h <;> first | exact Iff.rfl | exact ⟨nofun, nofun⟩

section
variable {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g)
include P

/-- The events of a context are the same ones at their new places. -/
theorem Ported.eventsOf {c : Ctx} {evs : List (Nat × Ev)} (H : x.EventsOf c evs) :
    y.EventsOf c (evs.map (put y f)) := by
  obtain ⟨h1, h2, h3⟩ := H
  have stays : ∀ p ∈ evs, x.event p.1 = some p.2 ∧ gone p.2 = false := fun p hp => by
    obtain ⟨h4, h5⟩ := h2 p hp
    refine ⟨h4, ?_⟩
    rcases h5 with h5 | h5 | h5
    · exact gone_of_ofHw h5.2
    · rw [h5]; rfl
    · rw [h5]; rfl
  refine ⟨fun i e he hc => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨e₀, h4, h5⟩ := P.of he
    refine List.mem_map.mpr ⟨(g i, e₀), h1 _ _ h4 ?_, ?_⟩
    · rcases hc with ⟨hc, hh⟩ | hc
      · exact .inl ⟨h5.ctx.symm.trans hc, h5.ofHw.symm.trans hh⟩
      · exact .inr (h5.crash_iff.mp hc)
    · show (f (g i), (y.event (f (g i))).getD .crash) = (i, e)
      rw [P.fg, he]
      rfl
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h4, h5⟩ := stays q hq
    obtain ⟨e', h6, h7⟩ := P.into h4 h5
    have h8 : put y f q = (f q.1, e') := by rw [put, h6]; rfl
    rw [h8]
    refine ⟨h6, ?_⟩
    rcases (h2 q hq).2 with ⟨hc, hh⟩ | hc
    · exact .inl ⟨h7.ctx.trans hc, h7.ofHw.trans hh⟩
    · exact .inr (h7.crash_iff.mpr hc)
  · refine List.pairwise_map.mpr (h3.imp_of_mem fun {p q} hp hq h => ?_)
    exact P.hb_to (P.back (stays p hp).1 (stays p hp).2) (P.back (stays q hq).1 (stays q hq).2) h

/-- An outside party does the same. -/
theorem Ported.outsideAct {hw hw' : Hw} (W : SameWorld hw hw') {outside device : Ctx → Bool}
    {clearance dom0 : Ctx → Nat} {c : Ctx} {i : Nat} {e : Ev} (hs : Simple e)
    (H : OutsideAct x hw outside device clearance dom0 c (g i, e)) :
    OutsideAct y hw' outside device clearance dom0 c (i, timed f 0 e) := by
  rcases H with ⟨m, rfl⟩ | ⟨h, a, rfl, h1, h2, h3, hp, hb, h4, -, hv, h6⟩ | ⟨_, _, rfl, -⟩ | rfl | rfl |
    ⟨base, size, gen, owner, label, kd, purpose, hd, rfl, -, -, h2, h3, h4, h5, h6, h7, h8, h9⟩ |
    ⟨_, _, _, _, _, _, _, _, -, rfl, -⟩ |
    ⟨d, h, shp, rfl, h1, h2, h3, h4, h5⟩ | ⟨d, h, shp, rfl, h1, h2, h3, h4, h5⟩ | ⟨_, _, _, rfl, -⟩ | ⟨l, gn, rfl⟩ |
    ⟨_, rfl⟩
  · exact .inl ⟨m, rfl⟩
  · refine .inr (.inl ⟨h, _, rfl, h1, h2, h3, hp, hb, fun hr => P.readValue (h4 hr), fun _ => W.there.dma, hv,
      fun hc => ?_⟩)
    obtain ⟨h7, h8, -, n, c', size, o, lb, k, pu, du, ly, shp, h9, h10, h11, h12⟩ := h6 (by rw [W.confined]; exact hc)
    have h9 := h9.resolve_right fun ⟨_, h⟩ => (P.simple _ _ h).elim
    obtain ⟨du', h13⟩ := P.alloc_to h9
    refine ⟨h7.imp P.holds (P.staleBefore W.here.flush), h8, .inl fun _ _ _ _ _ hr => (P.simple' _ _ hr).elim,
      f n, c', size, o, lb, k, pu, du', ly, shp, .inl h13, fun hk => P.staleBefore W.here.flush (h10 hk), ?_,
      fun he => h12 fun ⟨r, hr, hr'⟩ => he ?_⟩
    · rw [OnPages, ← W.page]; exact h11
    · obtain ⟨h14, h15⟩ := P.ends_to hr'
      exact ⟨f r, (P.lt_left h15).mpr hr, h14⟩
  · exact hs.elim
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact hs.elim
  · refine .inr (.inr (.inr (.inr (.inr (.inl ⟨base, size, gen, owner, label, kd, purpose, hd, rfl,
      fun _ _ h => (nomatch h.symm.trans P.dury), Hw.offPool_none W.there.pool, h2, ?_, ?_, h5, ?_, h7, h8, h9⟩)))))
    · rw [← W.page]; exact h3
    · rw [← W.page]; exact h4
    · rw [P.cells]; exact h6
  · exact hs.elim
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨d, h, shp, rfl, h1, h2, P.holds h3, P.liveAt h4, h5⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl ⟨d, h, shp, rfl, h1, h2, P.holds h3, P.liveAt h4, h5⟩))))))))
  · exact hs.elim
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨l, gn, rfl⟩))))))))))
  · exact hs.elim

end

end Gabbro.Core.Lang.M0a.Port
