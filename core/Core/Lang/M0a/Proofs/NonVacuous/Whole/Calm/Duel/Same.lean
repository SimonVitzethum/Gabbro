module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Told

/-
  Two runs in which both contexts are told the same, though the first one reads two different words: the store of the
  second context is in memory in one of them only. So the image is not deterministic (`Duo.no_same`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

section same

variable {A B : Lane} {n : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw} {s z : S.SState} {t : S.Thread}
  {a : Nat}

theorem at_front {α : Type} {l r : List α} {i : Nat} (h : i < l.length) : (l ++ r)[i]? = l[i]? :=
  List.getElem?_append_left h

theorem at_end {α : Type} {l : List α} {x : α} : (l ++ [x])[l.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem Plainly.calm {e : S.SEv} (h : Plainly e) : envOf e = none ∧ ∀ p a, e ≠ .outsideRead p a := by
  rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, nofun⟩

/-- The oldest store of the second thread reaches memory while the first one stands at its load. -/
theorem Lane.Stand.beside (H : A.Stand 0 z a t) {u : S.Thread} {p : S.Pending} (hu : z.threads 1 = some u)
    (hp : u.buf = [p]) (hm : ∀ a, z.mem a = 0) : ∃ z', S.SStep img.code (hostFor o) hw z (.drain 1 p) z' ∧
      A.Stand 0 z' a t ∧ z'.mem = p.apply z.mem := by
  refine ⟨_, .drain hu hp, ⟨H.here, H.runs, ⟨H.near.le, H.near.runs, H.near.own, fun h => ?_⟩, H.quiet, H.still⟩, rfl⟩
  rcases H.near.sent h with h | h
  · rw [hm] at h
    cases h
  · exact .inr h

/-- What the load reads: nothing before the store of the other thread, its byte behind it. -/
theorem Lane.Stand.reads (H : A.Stand 0 s A.look t) : ((∀ a, s.mem a = 0) → S.read64 (t.view s.mem) A.aim = 0) ∧
    (s.mem A.far = 2 → S.read64 (t.view s.mem) A.aim ≠ 0) := by
  have h : ∀ x, x < 8 → t.view s.mem (A.aim + x) = s.mem (A.aim + x) := fun x hx =>
    OnS.behind_out fun p hp => (H.near.own p hp).2 x hx
  refine ⟨fun hm => List.sum_eq_zero fun y hy => ?_, fun hm h0 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [h j (List.mem_range.mp hj), hm, Nat.zero_mod, Nat.zero_mul]
  · have h1 := byte_zero h0
    rw [h 4 (by omega), show s.mem (A.aim + 4) = 2 from hm] at h1
    cases h1

/-- **The image is not deterministic.** -/
theorem Duo.no_same (D : Duo A B n img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (W : Duo.Rides A B n) (RA : A.Looks img) (h1 : A.Shallow img A.aim) (h2 : B.Shallow img A.aim)
    (hL : ∀ q ∈ img.decl.locks, q.2.1 + q.2.2 ≤ A.aim) (hd : img.decl.deterministic = true)
    (hf : hw.cpuFaults = false) : ¬ S.Deterministic img (hostFor o) (hostFor o) hw hw := by
  intro hD
  obtain ⟨tr, wk, s, z, t, u, p, r1, r2, H, H', hu, he, hb, hp, ⟨-, hP⟩, m1, m2, o1, o2⟩ := D.meets (o := o) Q hl hs W
  obtain ⟨d, w, K, v, h4, h5, h6, h7, h8⟩ := RA.load
  obtain ⟨z', p0, H'', m3⟩ := H'.beside (img := img) (o := o) (hw := hw) hu hp m2
  have hb' : (t.buf ++ buffered t (.load d w)).length ≤ 8 := by
    rw [show buffered t (.load d w) = [] from rfl, List.append_nil]
    exact hb
  obtain ⟨_, _, p1, -⟩ := H.goes (o := o) (hw := hw) D.fitA h4 h5 nofun nofun hl hb' hs
  obtain ⟨_, _, p2, -⟩ := H''.goes (o := o) (hw := hw) D.fitA h4 h5 nofun nofun hl hb' hs
  have hc := D.fitA.at_ _ _ h4
  have ha : t.addr w = A.aim := by
    obtain ⟨-, -, K', g1, g2⟩ := H.near.runs H.runs
    cases g1.symm.trans h6
    unfold S.Thread.addr
    rw [g2.regs _ _ h7]
    exact h8
  have hx : img.decl.ctxOf t.entry = some 0 := by rw [he]; exact D.ctxA
  -- the last steps, and the steps of the second thread
  have q0 : ∀ s, Lowly img A.aim (s, .exec 0 (A.base + A.look)) := fun s b s' l k p ly h => by
    have h : ((img.ann (A.base + A.look)).bind fun o => (s.threads 0).map fun t => o.read t) = _ := h
    rw [RA.bare] at h
    cases h
  have hk : ∀ q ∈ wk ++ [(z, S.SEv.drain 1 p)], Plainly q.2 ∧ Lowly img A.aim q ∧ ((∃ k p, q.2 = .drain k p) ∨
      ∃ k t, ((∃ r, q.2 = .exec k r) ∨ ∃ m a r ps, q.2 = .call k m a r ps) ∧ q.1.threads k = some t ∧
        img.decl.ctxOf t.entry ≠ some 0) := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨g1, g2, -, g3⟩ := (o2 q hq).step D.fitB h2
        (Nat.le_trans D.fitB.order.1 (Nat.le_of_lt (Nat.lt_trans D.fitB.order.2.1 D.fitB.order.2.2)))
      refine ⟨g1, g2, .inr (g3 0 fun h => ?_)⟩
      cases h.symm.trans D.ctxB
    · cases List.mem_singleton.mp hq
      exact ⟨.inr (.inr ⟨_, _, rfl⟩), nofun, .inl ⟨_, _, rfl⟩⟩
  have hf0 := fun q hq => (o1 q hq).step D h1 (Nat.le_refl _)
  generalize hmk : wk ++ [(z, S.SEv.drain 1 p)] = mid at hk
  have hrun : S.SRun img (hostFor o) hw s mid z' := hmk ▸ r2.append (.cons p0 (.nil _))
  have i0 : Plainly (.exec 0 (A.base + A.look)) := .inl ⟨_, _, rfl⟩
  have hF : ∀ i, i < tr.length → SameTo (tr ++ [(s, S.SEv.exec 0 (A.base + A.look))])
      (tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))]) i := fun i hi j hj => by
    have hj := Nat.lt_of_le_of_lt hj hi
    rw [at_front hj, List.append_assoc, at_front hj]
  have hN : ∀ i, i < tr.length → (tr ++ [(s, S.SEv.exec 0 (A.base + A.look))])[i]? = tr[i]? := fun i hi => at_front hi
  have hM : ∀ i, tr.length ≤ i → i < tr.length + mid.length →
      ∃ q ∈ mid, (tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))])[i]? = some q := fun i g1 g2 => by
    rw [at_front (by rw [List.length_append]; exact g2), List.getElem?_append_right g1]
    have g := List.getElem?_eq_getElem (show i - tr.length < mid.length by omega)
    exact ⟨_, List.getElem_mem _, g⟩
  have e1 : (tr ++ [(s, S.SEv.exec 0 (A.base + A.look))])[tr.length]? =
      some (s, S.SEv.exec 0 (A.base + A.look)) := at_end
  have e2 : (tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))])[tr.length + mid.length]? =
      some (z', S.SEv.exec 0 (A.base + A.look)) := by
    rw [← List.length_append]
    exact at_end
  have i1 : ∀ q ∈ tr ++ [(s, S.SEv.exec 0 (A.base + A.look))], Plainly q.2 ∧ Lowly img A.aim q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact ⟨(hf0 q hq).1, (hf0 q hq).2.1⟩
    · cases List.mem_singleton.mp hq
      exact ⟨i0, q0 s⟩
  have i2 : ∀ q ∈ tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))], Plainly q.2 ∧ Lowly img A.aim q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact ⟨(hf0 q hq).1, (hf0 q hq).2.1⟩
      · exact ⟨(hk q hq).1, (hk q hq).2.1⟩
    · cases List.mem_singleton.mp hq
      exact ⟨i0, q0 z'⟩
  have w1 : S.RunsWithin img (hostFor o) hw (tr ++ [(s, S.SEv.exec 0 (A.base + A.look))]) :=
    within_calm ⟨_, r1.append (.cons p1 (.nil _))⟩ fun q hq => (i1 q hq).1.calm
  have w2 : S.RunsWithin img (hostFor o) hw (tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))]) :=
    within_calm ⟨_, (r1.append hrun).append (.cons p2 (.nil _))⟩ fun q hq => (i2 q hq).1.calm
  have hlen : (tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))]).length = tr.length + mid.length + 1 := by
    rw [List.length_append, List.length_append]
    rfl
  have hlen' : (tr ++ [(s, S.SEv.exec 0 (A.base + A.look))]).length = tr.length + 0 + 1 := List.length_append
  generalize tr ++ [(s, S.SEv.exec 0 (A.base + A.look))] = tr₁ at *
  generalize tr ++ mid ++ [(z', S.SEv.exec 0 (A.base + A.look))] = tr₂ at *
  obtain ⟨⟨o1, a1, x1⟩, y1⟩ := load_shows (ref := tr₂) (fun q hq => (i1 q hq).1) (fun q hq => (i1 q hq).2) hL e1 H.here
    hc hx ha
  obtain ⟨⟨o2, a2, x2⟩, y2⟩ := load_shows (ref := tr₂) (fun q hq => (i2 q hq).1) (fun q hq => (i2 q hq).2) hL e2
    H''.here hc hx ha
  have hr : ∀ i, i < tr.length → S.recordIn img tr₁ tr₂ 0 0 i = S.recordIn img tr₂ tr₂ 0 0 i ∧
      S.inputIn img tr₁ tr₂ 0 0 i = S.inputIn img tr₂ tr₂ 0 0 i := fun i hi => by
    have g : ∀ q, tr₂[i]? = some q → Loadless img q.2 := fun q hq =>
      (hf0 q (List.mem_of_getElem? ((hN i hi).symm.trans ((hF i hi i (Nat.le_refl i)).trans hq)))).2.2.1
    exact ⟨record_same (hF i hi) g, input_same (hF i hi) g⟩
  have hm : ∀ i, tr.length ≤ i → i < tr.length + mid.length →
      S.recordIn img tr₂ tr₂ 0 0 i = none ∧ S.inputIn img tr₂ tr₂ 0 0 i = none := fun i g1 g2 => by
    obtain ⟨q, g3, g4⟩ := hM i g1 g2
    exact other_shows g4 (hk q g3).2.2
  have b1 : S.behaviourIn img tr₁ tr₂ 0 0 =
      (List.range tr.length).filterMap (S.recordIn img tr₂ tr₂ 0 0) ++ [(o1, a1, [], 0, [])] := by
    unfold S.behaviourIn
    rw [hlen', silent_middle (k := 0) fun i g1 g2 => absurd g2 (Nat.not_lt.mpr g1), Nat.add_zero, x1, H.reads.1 m1,
      List.filterMap_congr fun i hi => (hr i (List.mem_range.mp hi)).1]
    rfl
  have b2 : S.behaviourIn img tr₂ tr₂ 0 0 = (List.range tr.length).filterMap (S.recordIn img tr₂ tr₂ 0 0) ++
      [(o2, a2, [], S.read64 (t.view z'.mem) A.aim, [])] := by
    unfold S.behaviourIn
    rw [hlen, silent_middle fun i g1 g2 => (hm i g1 g2).1, x2]
    rfl
  have hne : S.read64 (t.view z'.mem) A.aim ≠ 0 := H''.reads.2 (by rw [m3, D.farA]; exact hP _)
  have hc' : ∀ c, S.toldIn img tr₁ tr₂ c 0 <+: S.toldIn img tr₂ tr₂ c 0 := fun c => by
    unfold S.toldIn
    by_cases h0 : c = 0
    · subst h0
      rw [hlen', hlen, silent_middle (k := 0) fun i g1 g2 => absurd g2 (Nat.not_lt.mpr g1),
        silent_middle fun i g1 g2 => by
        rw [(hm i g1 g2).1, (hm i g1 g2).2]; rfl, Nat.add_zero, x1, y1, x2, y2,
        List.filterMap_congr fun i hi => by rw [(hr i (List.mem_range.mp hi)).1, (hr i (List.mem_range.mp hi)).2]]
      exact List.prefix_rfl
    · rw [List.filterMap_eq_nil_iff.mpr fun i hi => ?_]
      · exact List.nil_prefix
      · have hi := List.mem_range.mp hi
        rw [hlen'] at hi
        have g : S.recordIn img tr₁ tr₂ c 0 i = none ∧ S.inputIn img tr₁ tr₂ c 0 i = none := by
          by_cases h9 : i = tr.length
          · subst h9
            exact other_shows e1 (.inr ⟨0, t, .inl ⟨_, rfl⟩, H.here, fun h => h0 (Option.some.inj (h.symm.trans hx))⟩)
          · have hi : i < tr.length := by omega
            have g := (hN i hi).trans (List.getElem?_eq_getElem hi)
            exact other_shows g (.inr ((hf0 _ (List.getElem_mem hi)).2.2.2 c h0))
        rw [g.1, g.2]
        rfl
  have hT := (hD hd hf hf rfl rfl tr₁ tr₂ w1 w2 0 (fun i b s l p ly _ h => absurd rfl
    (lowly_op (fun q hq => (i1 q hq).2) h).1) (fun c => .inl (hc' c)) 0).1
  rw [b1, b2] at hT
  have hE : ∀ {α : Type} {l : List α} {x y : α}, l ++ [x] <+: l ++ [y] → x = y := fun h =>
    (List.cons_prefix_cons.mp ((List.prefix_append_right_inj _).mp h)).1
  rcases hT with h | h
  · have h := congrArg (·.2.2.2.1) (hE h)
    exact hne h.symm
  · exact hne (congrArg (·.2.2.2.1) (hE h))

end same

end Gabbro.Core.Lang.M0a
