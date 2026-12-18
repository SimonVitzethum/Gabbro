module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Thread3

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Execution classification for `p_big` over machine B (assignment K3-BB1,
  step 2): every event of every execution has the classified form
  `BEventFormBig`. An event of a hardware kind is a crash, a noise or a
  write-back (a fault is excluded by the rows); an event of context `0` is a
  thread event, classified by `thread_big_class` and converted here (an answer
  carries label `0` and a word payload, as `execsB` gives); an event of any
  other context would need a spawn before it, and no spawn occurs, since no
  instruction of `p_big` spawns and no context is an outside party. Every cell
  created in the execution has label `0`: a cell created by a thread has the
  label of its allocation instruction, and every allocation instruction of
  `p_big` has label `0`.
-/

/-- No allowed event of `p_big` is a spawn. -/
theorem allowed_ne_spawn {pw : Nat} {c : Ctx} {e : Ev}
    (hform : AllowedBEvBig pw c e) (c' d : Nat) : e ≠ .spawn c c' d := by
  intro hspawn
  subst hspawn
  unfold AllowedBEvBig at hform
  rcases hform with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, hh⟩ 
    | ⟨_, _, _, _,
    hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩ | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh | hh | hh |
    hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩ | hh | ⟨_, _, _, _, _, _, hh, _⟩
    | hh | ⟨_, hh, _⟩ <;> cases hh

/-- An allowed event of context `0` has the classified form of an execution,
    with the answer condition discharged by the caller. -/
theorem allowed_to_bevent {pw : Nat} {e : Ev} (hform : AllowedBEvBig pw 0 e)
    (hrecv : ∀ m, e = .recv 0 m → m.label = 0 ∧ m.payload < 2 ^ 64) :
    BEventFormBig pw e := by
  unfold AllowedBEvBig at hform
  unfold BEventFormBig
  rcases hform with ⟨b, gen, owner, d, ki, pu, shp, hh, hshp, hb, hd⟩ | ⟨b, gen, owner, d, shp, hh, hshp, hb⟩ 
    | ⟨sz, ki, pu, d, hh, hd⟩ |
    ⟨d, hh⟩ | ⟨b, g, w, d, hh, hb⟩ | ⟨b, g, w, rf, v, d, hh, hb⟩ | ⟨b, g, w, rf, d, hh, hb⟩ | ⟨h, d, shp, hh, hshp⟩ 
      | ⟨h, hh⟩ |
    ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨h, hh⟩ | ⟨k, l, v, d, nf, hh⟩ | ⟨k, d, hh⟩ | ⟨k, dest, hh⟩ | ⟨a, b, d, fa, fb, hh⟩
    | hh | hh | hh | hh | hh | hh | hh | ⟨d, hh, hd⟩ | hh | ⟨v, hh, hb⟩ | ⟨v, hh⟩ | ⟨d, rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m,
    hh⟩ | hh | ⟨pc, n, cell, w, sc, ds, hh, hr⟩ | hh | ⟨v, hh, hb⟩
  · exact Or.inl ⟨b, gen, owner, d, ki, pu, shp, hh, hshp, hb, hd⟩
  · exact Or.inr (Or.inl ⟨b, gen, owner, d, shp, hh, hshp, hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨sz, ki, pu, d, hh, hd⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hh⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, d, hh, hb⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, rf, v, d, hh, hb⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, w, rf, d, hh, hb⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, d, shp, hh, hshp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh⟩))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,
    hh⟩)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨h, hh⟩))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨k, l, v, d, nf, hh⟩)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨k, d, hh⟩))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨k, dest, hh⟩)))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, d, fa, fb, hh⟩))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, hh,
    hd⟩))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    hh)))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨v, hh, hb⟩))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨v, hh⟩)))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inl ⟨d, rd, hh⟩))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨cell, w, hh⟩)))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, hh, (hrecv m hh).1, (hrecv m hh).2⟩))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, hh, hr⟩))))))))))))))))))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hh)))))))))))))))))))))))))))))))))

  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
      Or.inr (Or.inl ⟨v, hh, hb⟩))))))))))))))))))))))))))))))))))

/-- Every cell created in an execution of `p_big` has label `0`. -/
theorem pBig_cellLabel_zero {M : CodeModel} (F : PBigFacts M)
    {h : Hw} (hc : h.cpuFaults = false) {x : Execution}
    (hx : M.execsB p_big h x) :
    ∀ (i : Nat) (hh : Handle) (lb : Nat), x.CellLabel i hh lb → lb = 0 ∨ lb = 1 <<< 64 := by
  intro i hh lb hl
  rcases hl with ⟨a, size, owner, kind, purpose, st, ha, -, -⟩ | ⟨_, hlb⟩
  · obtain ⟨c, dur, ly, shp, hev⟩ := ha
    obtain ⟨hexec, -, -, -, -, -⟩ := hx
    obtain ⟨-, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c
    have hmem : (a, .alloc c hh.base size hh.gen owner lb kind purpose dur ly shp) ∈ evs :=
      hevOf.1 a _ hev (Or.inl ⟨rfl, rfl⟩)
    exact Or.inl (pBig_thread_alloc_label F hc (hcInfo.1 (F.outsideF c)).1
      (a, .alloc c hh.base size hh.gen owner lb kind purpose dur ly shp)
      hh.base size hh.gen owner lb purpose dur shp kind ly hmem rfl)
  · exact Or.inr hlb

/-- The shape of an allocation event in classified form is `0`. -/
theorem bevent_alloc_shape {pw : Nat} {e : Ev} (hf : BEventFormBig pw e)
    {c base size gen owner lb purpose d shp : Nat} {kind' : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (heq : e = .alloc c base size gen owner lb kind' purpose d ly shp) : shp = 0 := by
  subst heq
  rcases hf with ⟨_, _, _, _, _, _, _, hh, hshp, _, _⟩ | ⟨_, _, _, _, _, hh, hshp, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, hshp⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩
    <;> cases hh <;> try exact hshp

/-- The shape of a free event in classified form is `0`. -/
theorem bevent_free_shape {pw : Nat} {e : Ev} (hf : BEventFormBig pw e)
    {c d shp : Nat} {h : Handle} (heq : e = .free c h d shp) : shp = 0 := by
  subst heq
  rcases hf with ⟨_, _, _, _, _, _, _, hh, hshp, _, _⟩ | ⟨_, _, _, _, _, hh, hshp, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, hshp⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩
    <;> cases hh <;> try exact hshp

/-- No classified event of `p_big` is a spawn. -/
theorem bevent_ne_spawn {pw : Nat} {e : Ev} (hf : BEventFormBig pw e)
    (c c' d : Nat) (hspawn : e = .spawn c c' d) : False := by
  subst hspawn
  rcases hf with ⟨_, _, _, _, _, _, _, hh, _, _, _⟩ | ⟨_, _, _, _, _, hh, _, _⟩ | ⟨_, _, _, _, hh, _⟩
    | ⟨_, hh⟩ | ⟨_, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, _, hh, _⟩ | ⟨_, _, _, _, _, hh, _⟩
    | ⟨_, _, _, hh, _⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩ | ⟨_, hh⟩
    | ⟨_, _, _, _, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, _, _, _, hh⟩ | hh | hh | hh | hh
    | hh | hh | hh | ⟨_, hh, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, hh⟩ | ⟨_, _, hh⟩ | ⟨_, _, hh⟩
    | ⟨_, hh, _, _⟩ | hh | ⟨_, _, _, _, _, _, hh, _, _⟩ | hh | ⟨_, hh, _⟩ | ⟨_, _, hh⟩ | ⟨_, hh⟩
    <;> cases hh

/-- Execution classification for `p_big` (`b_class_big`). -/
theorem b_class_big {M : CodeModel} (F : PBigFacts M) {h : Hw}
    (hrows : M.rowsHold p_big h) {x : Execution} (hx : M.execsB p_big h x) :
    ∀ i e, x.event i = some e → BEventFormBig h.pageWords e := by
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  obtain ⟨-, hpw0⟩ := F.rowsPw h hrows
  have hcell0 : ∀ (i : Nat) (hh : Handle) (lb : Nat), x.CellLabel i hh lb →
      lb = 0 ∨ lb = 1 <<< 64 :=
    pBig_cellLabel_zero F hcpu hx
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  have hrecv0 : ∀ i c m, x.event i = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro i c m hi
    obtain ⟨hl, hp⟩ := hrecv i c m hi
    have hlab : labelOfText p_big m.qid = 0 := F.qlabelF m.qid
    rw [hl, hlab]
    exact ⟨rfl, hp⟩
  have hwf : x.WellFormed := hexec.1
  have hdisj : Disjoint x := hrun.disjoint
  have hfresh := hrun.freshGen
  have hfault : ∀ f l v, x.event f = some (.fault l v) → False := by
    intro f l v hf
    have h1 := hfaultExec f l v hf
    rw [hfaults] at h1
    cases h1
  obtain ⟨-, -, hrun, hfaultExec, -, -, -, -, hctxs, -⟩ := hexec
  have hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0 := by
    intro a base size gen owner l kind purpose hcr
    obtain ⟨c, dur, ly, shp, hev⟩ := hcr
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c
    have hmem : (a, .alloc c base size gen owner l kind purpose dur ly shp) ∈ evs :=
      hevOf.1 a _ hev (Or.inl ⟨rfl, rfl⟩)
    exact pBig_thread_alloc_label F hcpu (hcInfo.1 (F.outsideF c)).1
      (a, .alloc c base size gen owner l kind purpose dur ly shp)
      base size gen owner l purpose dur shp kind ly hmem rfl
  have hshape : ∀ i, (∀ j e, j < i → x.event j = some e →
      BEventFormBig h.pageWords e) → x.shapeAt i = 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hclass
      have hi0 : x.shapeAt i = 0 := ih (fun j e hj he => hclass j e (by omega) he)
      cases hev : x.event i with
      | none =>
        have hstep : x.shapeAt (i + 1) = x.shapeAt i := by
          simp only [Execution.shapeAt, hev]
        rw [hstep]
        exact hi0
      | some e =>
        have hform := hclass i e (by omega) hev
        cases e with
        | alloc c1 base size gen owner lb kind purpose d ly shp =>
          have hstep : x.shapeAt (i + 1) = joinLabel (x.shapeAt i) shp := by
            simp only [Execution.shapeAt, hev]
          rw [hstep, bevent_alloc_shape hform rfl, hi0]
          exact joinLabel_zero_zero
        | free c1 h1 d shp =>
          have hstep : x.shapeAt (i + 1) = joinLabel (x.shapeAt i) shp := by
            simp only [Execution.shapeAt, hev]
          rw [hstep, bevent_free_shape hform rfl, hi0]
          exact joinLabel_zero_zero
        | _ =>
          have hstep : x.shapeAt (i + 1) = x.shapeAt i := by
            simp only [Execution.shapeAt, hev]
          rw [hstep]
          exact hi0
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro e hi
    have hshape_lt : ∀ k, k < i + 1 → x.shapeAt k = 0 := by
      intro k hk
      by_cases hki : k = i
      · rw [hki]
        exact hshape i (fun j e' hj he' => ih j hj e' he')
      · exact hshape k (fun j e' hj he' => ih j (by omega) e' he')
    unfold BEventFormBig
    by_cases hof : e.ofHw = true
    · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
      · exact absurd (hfaultExec i _ _ hi) (by rw [hfaults]; exact Bool.false_ne_true)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr ((Or.inl ⟨_, _, rfl⟩))))))))))))))))))))))))))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
          Or.inr (⟨_, rfl⟩))))))))))))))))))))))))))))))))))))
    · have hofF : e.ofHw = false := by
        cases h2 : e.ofHw with
        | false => rfl
        | true => exact absurd h2 hof
      obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
      have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
      by_cases hc0 : e.ctx = 0
      · have hincr : evs.Pairwise (fun p q => p.1 < q.1) :=
          hevOf.2.2.imp (fun h => hwf.hbForward _ _ h)
        have hform := thread_big_class F hcpu hpw0 hcell0 hrecv0 hfault hdisj hwf hfresh
          hshape_lt hall0 hc0 (hcInfo.1 (F.outsideF e.ctx)).1
          (fun j e' hj => (hevOf.2.1 (j, e') hj).1)
          (fun f e0 hf hc _hle => hevOf.1 f e0 hf hc) hincr
          (fun f e0 hfN hnotmem hf => by
            by_cases hfi : f < i
            · exact ih f hfi e0 hf
            · have hfeq : f = i := by omega
              subst hfeq
              exact (hnotmem hmem).elim)
          (pBigBInv_init F.elaborateEq e.ctx)
          (genB_init F (nextIndex x evs) e.ctx)
          (basesDistB_init F (nextIndex x evs) e.ctx)
          (capHistB_init _ _ (fun f e0 h hf hev0 hends => by
            have hle_next : nextIndex x evs ≤ i :=
              nextIndex_le_of_mem hincr (i, e) hmem
            have hnotmem : (f, e0) ∉ evs := fun hm => by
              have hle := nextIndex_le_of_mem hincr (f, e0) hm
              simp only at hle
              omega
            have hform2 := ih f (by omega) e0 hev0
            have hctx := ends_ctx_zero_of_form hform2 hends
            have hmem2 := hevOf.1 f e0 hev0
              (Or.inl ⟨by rw [hctx.1, hc0], hctx.2⟩)
            exact (hnotmem hmem2).elim))
          (i, e) hmem (Nat.lt_succ_self i)
        rw [hc0] at hform
        exact allowed_to_bevent hform (fun m hm => hrecv0 i 0 m (by rw [← hm]; exact hi))
      · by_cases hcrash : e = .crash
        · rw [hcrash]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
        · obtain ⟨s, c0, d, hs, hsp, -⟩ :=
            (hcInfo.1 (F.outsideF e.ctx)).2.1 hc0 (i, e) hmem
              (fun hcontra => hcrash hcontra)
          have hslt : s < i := hwf.hbForward s i hsp
          have hspawnform := ih s hslt _ hs
          exact False.elim (bevent_ne_spawn hspawnform c0 e.ctx d rfl)

end Gabbro.Core.Goal.M1.BigB
