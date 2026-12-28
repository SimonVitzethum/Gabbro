module

public import Core.Trusted.Proofs.AB.Several.Kept.Mirror

/-
  What the reading of the run beside an execution orders, the execution orders (`Footing.hb`), and a cell in use in the
  reading was made since the last start (`Footing.live`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev}

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
include H

theorem Footing.tame {p : Nat} {e' : Ev} (he : (mirror dom R run).event p = some e') : e'.tame = true :=
  H.root.tame (fun _ _ => H.track.tracked) he

theorem Footing.at {j : Nat} {e' : Ev} (he : (mirror dom R run).event (R.run.length + j) = some e') :
    ∃ a, ix[j]? = some a := by
  obtain ⟨i, a, h1, h2⟩ := H.origin (Nat.le_add_right _ _) he
  rw [Nat.add_left_cancel h1]
  exact ⟨a, h2⟩

/-- No event of the reading is of a kind outside the scope. -/
theorem Footing.never {p : Nat} {e' : Ev} {P : Prop} (he : (mirror dom R run).event p = some e') (h : e'.tame = false) :
    P := by
  rw [H.tame he] at h; cases h

/-- What the reading creates it creates by an allocation. -/
theorem Footing.created {p b m g o l : Nat} {k : CellKind} {pu : Nat}
    (h : (mirror dom R run).Created p b m g o l k pu) :
    ∃ c d ly shp, (mirror dom R run).event p = some (.alloc c b m g o l k pu d ly shp) := by
  rcases h with h | ⟨_, _, _, _, _, h⟩
  · exact h
  · exact H.never h rfl

/-- What ends a cell in the reading is a free. -/
theorem Footing.ends {p b g : Nat} : (mirror dom R run).Ends p b g ↔ (mirror dom R run).Frees p b g := by
  constructor
  · rintro (⟨c, h, d, shp, h1, h2, h3, -⟩ | ⟨_, _, _, h, -⟩ | ⟨_, _, _, h, -⟩)
    · exact ⟨c, h, d, shp, h1, h2, h3⟩
    · exact H.never h rfl
    · exact H.never h rfl
  · rintro ⟨c, h, d, shp, h1, h2, h3⟩
    exact .inl ⟨c, h, d, shp, h1, h2, h3, fun ⟨_, _, _, _, _, h4, _⟩ => H.never h4 rfl⟩

include hK

/-- What comes before the root in the reading is separated from what comes after by a crash. -/
theorem Footing.apart {p q : Nat} {e' : Ev} (hp : p < R.run.length) (hq : R.run.length ≤ q)
    (he : (mirror dom R run).event q = some e') (hc : (mirror dom R run).event p ≠ some .crash) :
    (mirror dom R run).CrashBetween p q := by
  obtain ⟨r, h1, h2, h3⟩ := H.root.cut (run := run) hp
  have h4 : p < r := Nat.lt_of_le_of_ne h1 fun h => hc (h ▸ h3)
  exact ⟨r, .inl h3, hK.wf.crashIn r p (.inl h3) h4, hK.wf.crashOut r q (.inl h3) ⟨_, he⟩ (Nat.lt_of_lt_of_le h2 hq)⟩

/-- A cell in use in the reading was made since the last start, once. -/
theorem Footing.live {q b g : Nat} {e' : Ev} (hq : R.run.length ≤ q) (he : (mirror dom R run).event q = some e')
    (h : (mirror dom R run).LiveAt q b g) : ∃ j c m o l k pu d ly shp,
      (mirror dom R run).event (R.run.length + j) = some (.alloc c b m g o l k pu d ly shp) ∧
      Hb (mirror dom R run) (R.run.length + j) q ∧
      (∀ p m' o' l' k' pu', (mirror dom R run).Created p b m' g o' l' k' pu' → p = R.run.length + j) ∧
      ∀ f, (mirror dom R run).Frees f b g → f = q ∨ Hb (mirror dom R run) q f := by
  obtain ⟨p, m, o, l, k, pu, h1, h2, h3, h4⟩ := h
  obtain ⟨c, d, ly, shp, h5⟩ := H.created h1
  have hp : R.run.length ≤ p := Nat.le_of_not_lt fun h => h3 (H.apart hK h hq he (by rw [h5]; exact nofun))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  exact ⟨j, c, m, o, l, k, pu, d, ly, shp, h5, h2, fun p' _ _ _ _ _ h6 =>
    (agree_temporal hK).2.2.2.2.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 h1, fun f hf => h4 f (H.ends.mpr hf)⟩

/-- A context uses a handle it holds of a cell in use. -/
theorem Footing.uses {q : Nat} {e' : Ev} {c : Ctx} {h : Handle} (he : (mirror dom R run).event q = some e')
    (hu : e'.Uses c h) : (mirror dom R run).Holds c h q ∧ (mirror dom R run).LiveAt q h.base h.gen := by
  rcases (agree_temporal hK).1 _ _ _ _ he hu with h1 | ⟨-, -, -, _, _, _, _, h1, -⟩ | ⟨-, -, -, _, _, _, _, h1, -⟩
  · exact h1
  · exact H.never h1 rfl
  · exact H.never h1 rfl

/-- A synchronisation of the reading is one of the execution. -/
theorem Footing.sync (S : Several code decl hw dom x) {i j a b : Nat} (hi : ix[i]? = some a) (hj : ix[j]? = some b)
    (hab : a < b) (h : Sw (mirror dom R run) (R.run.length + i) (R.run.length + j)) : Hb x a b := by
  have hP := S.plain
  have T := H.track
  have back : ∀ {i a : Nat} {e' : Ev}, ix[i]? = some a → (mirror dom R run).event (R.run.length + i) = some e' →
      ¬ e'.Paces → ∃ e, x.event a = some e ∧ Same e e' := fun h1 h2 h3 => H.back h1 h2 h3
  -- what holds between two events of the execution holds of the reading
  have both : ∀ {e : Ev} (k : Nat), a < k → k < b → x.event k = some e → e.idle = false → ∃ l e', i < l ∧ l < j ∧
      (mirror dom R run).event (R.run.length + l) = some e' ∧ Same e e' := fun k h1 h2 h3 h4 => by
    obtain ⟨l, e', h5, h6, h7⟩ := H.mirrored (Nat.le_trans (T.above a (List.mem_of_getElem? hi)) (Nat.le_of_lt h1))
      (Nat.lt_trans h2 (T.below b (List.mem_of_getElem? hj))) h3 h4
    exact ⟨l, e', T.lt hi h5 h1, T.lt h5 hj h2, h6, h7⟩
  refine .sw ?_
  obtain ⟨f, f', q1, q2, q3, q4, q5, -⟩ := H.twin hj
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, h2, -, h3, -⟩ | ⟨-, h⟩ | ⟨c, c', d, e, -, h1, h2, h3, h4⟩ |
    ⟨c, c', shp, h1, h2, -⟩ | ⟨-, ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩⟩ | ⟨_, _, _, _, _, _, _, -, h1, -⟩ |
    ⟨_, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, -, h1⟩ |
    ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, h1, -⟩ | ⟨w, r, _, e1, _, _, _, _, _, _, h1, -, -, -, -, -, -, -, h2, -⟩
  -- no access is atomic
  · obtain ⟨_, h4, h5⟩ := back hi h1 id
    cases h5 with
    | access _ _ _ h6 => rcases (hP _ _ h4).1 with h7 | h7 <;> (rw [← h6, h7] at h3; cases h3)
  · refine .inr (.inl ?_)
    rw [S.handoff]
    rcases h with ⟨c, c', l, r, h1, h2, h3⟩ | ⟨c, d, h, a', shp, e, h1, h2, h3, h4⟩ | ⟨-, h1 | h1⟩ |
      ⟨c, d, h, shp, e, h1, h2, h3, h4⟩ |
      ⟨c, h, d, sz, p, shp, c₂, b', s, g, o, l, k, pu, du, ly, h1, h2, ⟨c', o', l', k', p', d', shp', ly', h3, -⟩,
        shp₂, h4, h5, h6⟩ |
      ⟨c, q, m, h1, h2, h3⟩ | ⟨h1 | h1, -⟩ | ⟨c, c', l, h1, h2⟩
    · obtain ⟨_, h4, h5⟩ := back hi h1 id
      obtain ⟨_, h6, h7⟩ := back hj h2 id
      cases h5
      cases h7
      refine ⟨hab, .inl ⟨c, c', l, r, h4, h6, fun k h8 h9 c'' r' => ⟨fun h => ?_, fun h => ?_⟩⟩⟩ <;>
      · obtain ⟨m, _, h10, h11, h12, h13⟩ := both k h8 h9 h rfl
        cases h13
        have h14 := h3 _ (Nat.add_lt_add_left h10 _) (Nat.add_lt_add_left h11 _) c'' r'
        first | exact absurd h12 h14.1 | exact absurd h12 h14.2
    · obtain ⟨_, h5, h6⟩ := back hi h1 id
      cases q2.symm.trans h2
      cases h6
      exact ⟨hab, .inr (.inl ⟨c, d, h, _, _, f, h5, q1, q3.trans h3, q4⟩)⟩
    · cases q2.symm.trans h1; cases q5
    · cases q2.symm.trans h1; cases q5
    · obtain ⟨_, h5, h6⟩ := back hi h1 id
      cases q2.symm.trans h2
      cases h6 with
      | share => exact ⟨hab, .inr (.inr (.inr (.inl ⟨c, d, h, _, f, h5, q1, q3.trans h3, q4⟩)))⟩
      | lend => exact ⟨hab, .inr (.inl ⟨c, d, h, _, _, f, h5, q1, q3.trans h3, q4⟩)⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, h7, h8, h9, -⟩ :=
        H.live hK (Nat.le_add_right _ _) h1 (H.uses hK h1 ⟨rfl, rfl⟩).2
      rcases h3 with h3 | ⟨_, h3⟩
      swap
      · exact H.never h3 rfl
      rcases h4 with h4 | ⟨_, h4⟩
      swap
      · exact H.never h4 rfl
      cases h9 _ _ _ _ _ _ (.inl ⟨_, _, _, _, h3⟩)
      obtain ⟨_, h10, h11⟩ := back hi h1 id
      obtain ⟨_, h12, h13⟩ := back hj h4 id
      obtain ⟨γ, hγ⟩ := H.at h3
      obtain ⟨_, h14, h15⟩ := back hγ h3 id
      cases h11
      cases h13
      cases h15
      have h16 : γ < a := Nat.lt_of_le_of_ne (T.le hγ hi (Nat.lt_of_add_lt_add_left h2)) fun h => by
        subst h; cases h14.symm.trans h10
      refine ⟨hab, .inr (.inr (.inr (.inr (.inl ⟨c, h, _, sz, γ, _, c₂, b', s, _, _, _, _, _, _, _, h10, h16,
        ⟨_, _, _, _, _, _, _, _, .inl h14, fun k _ _ _ _ _ _ _ _ _ h17 h18 => ⟨fun h19 => ?_, fun _ h19 =>
          (hP _ _ h19).elim⟩⟩, _, .inl h12, h5, h6⟩))))⟩
      exact S.rt.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.ne_of_lt h17) h14 h19
    · obtain ⟨_, h4, h5⟩ := back hi h1 id
      obtain ⟨_, h6, h7⟩ := back hj h2 id
      cases h5
      cases h7
      exact ⟨hab, .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, m, h4, h6, h3⟩)))))⟩
    · exact (H.lasts (Nat.le_add_right _ _) (.inl h1)).elim
    · exact (H.lasts (Nat.le_add_right _ _) (.inr h1)).elim
    · obtain ⟨_, h4, h5⟩ := back hi h1 id
      obtain ⟨_, h6, h7⟩ := back hj h2 id
      cases h5
      cases h7
      exact ⟨hab, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, h4, h6⟩))))))⟩
  · obtain ⟨_, h5, h6⟩ := back hi h1 id
    cases q2.symm.trans h2
    cases h6
    exact .inr (.inr (.inl ⟨c, c', d, f, hab, h5, q1, q3.trans h3, q4⟩))
  · obtain ⟨_, h4, h5⟩ := back hi h1 id
    obtain ⟨_, h6, h7⟩ := back hj h2 id
    cases h5
    cases h7
    exact .inr (.inr (.inr (.inl ⟨c, c', shp, h4, h6, hab⟩)))
  all_goals first | exact H.never h1 rfl | skip
  -- no order goes through device memory
  rcases h2 with ⟨rfl, h2⟩ | ⟨-, h2⟩
  · obtain ⟨_, h4, h5⟩ := back hi h1 id
    cases h5 with
    | access _ _ _ h6 => rcases (hP _ _ h4).1 with h7 | h7 <;> cases h2.symm.trans (h6.symm.trans h7)
  · exact H.never h2 rfl

/-- Happens-before of the reading is happens-before of the execution. -/
theorem Footing.hb (S : Several code decl hw dom x) {p q : Nat} (h : Hb (mirror dom R run) p q) :
    ∀ {i j a b : Nat}, p = R.run.length + i → q = R.run.length + j → ix[i]? = some a → ix[j]? = some b →
      a = b ∨ Hb x a b := by
  have hw : (mirror dom R run).WellFormed := hK.wf
  have le : ∀ {i j a b : Nat}, R.run.length + i < R.run.length + j → ix[i]? = some a → ix[j]? = some b → a = b ∨
      a < b := fun h h1 h2 => (Nat.lt_or_eq_of_le (H.track.le h1 h2 (Nat.lt_of_add_lt_add_left h))).symm
  induction h with
  | @po p q h1 =>
    rintro i j a b rfl rfl ha hb
    rcases le (hw.hbForward _ _ (.po h1)) ha hb with h | h
    · exact .inl h
    · obtain ⟨e, e₁, h2, h3, h4, h5, -⟩ := H.twin ha
      obtain ⟨f, f₁, h6, h7, h8, h9, -⟩ := H.twin hb
      exact .inr (S.wf.hbSame h2 h6 (h4.trans ((hw.poSameCtx _ _ _ _ h1 h3 h7).trans h8.symm)) h5 h9 h)
  | @sw p q h1 =>
    rintro i j a b rfl rfl ha hb
    rcases le (hw.hbForward _ _ (.sw h1)) ha hb with h | h
    · exact .inl h
    · exact .inr (H.sync hK S ha hb h h1)
  | @trans p r q h1 h2 ih1 ih2 =>
    rintro i j a b rfl rfl ha hb
    have h3 := hw.hbForward _ _ h1
    have h4 := hw.hbForward _ _ h2
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h3))
    have hl := List.getElem?_eq_getElem (l := ix) (Nat.lt_trans (Nat.lt_of_add_lt_add_left h4)
      (List.getElem?_eq_some_iff.mp hb).1)
    rcases ih1 rfl rfl ha hl with h5 | h5
    · rw [h5]
      exact ih2 rfl rfl hl hb
    · rcases ih2 rfl rfl hl hb with h6 | h6
      · exact .inr (h6 ▸ h5)
      · exact .inr (.trans h5 h6)

end reading

end Gabbro.Core.Axiomatic
