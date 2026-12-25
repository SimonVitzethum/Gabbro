module

public import Core.Trusted.Proofs.AB.Several.Kept.Freed
public import Core.Trusted.Proofs.Solo.Next.Carried

/-
  The cells of a domain in use never take more than its limit, in an execution with several contexts (`Watch.memory`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat}

/-- Within the bounds after every step, the live cells are within the limit at the end of the run. -/
theorem _root_.Gabbro.Core.Ref.BoundsMet.last {r : Run} (h : BoundsMet decl (State.empty dom none) r) {d : Domain}
    {lim : Nat} (hl : decl.memLimit d = some lim) : LiveWithin ((State.empty dom none).after r) d lim := by
  rcases List.eq_nil_or_concat r with rfl | ⟨r, st, rfl⟩
  · intro bs _ h1
    cases bs with
    | nil => exact Nat.zero_le _
    | cons b bs =>
      obtain ⟨-, _, h2, -⟩ := h1 b List.mem_cons_self
      cases h2
  · have h1 := (h r.length st (by
      rw [List.concat_eq_append, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl)).1 d lim hl
    rw [List.concat_eq_append, List.take_left] at h1
    rw [List.concat_eq_append, State.after, List.foldl_append]
    exact h1

/-- The base of the cell an event makes. -/
def Execution.baseOf (x : Execution) (a : Nat) : Nat :=
  match x.event a with
  | some (.alloc _ b ..) => b
  | _ => 0

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- A cell neither freed nor lost to a crash is live in the record. -/
theorem Watch.lasting {a c b m g o l pu d shp : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (ha : x.event a = some (.alloc c b m g o l k pu d ly shp)) : ∀ n, a < n → n ≤ x.size →
      (∀ q, a < q → q < n → x.event q ≠ some .crash) → (∀ f, a < f → f < n → ¬ x.Frees f b g) →
      x.cellsAt n b = some (m, g, .live)
  | 0, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, h1, h2, h3, h4 => by
    have S := W.several
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h5 | rfl
    swap
    · rw [Execution.cellsAt, ha]; exact if_pos rfl
    have ih := lasting ha n h5 (Nat.le_of_succ_le h2) (fun q h h' => h3 q h (Nat.lt_succ_of_lt h'))
      fun f h h' => h4 f h (Nat.lt_succ_of_lt h')
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((S.wf.domain n).mpr h2)
    rcases record_step he (S.plain _ _ he) b with ⟨m', g', lb, h6, -⟩ | ⟨-, -, ⟨h6, -⟩ | ⟨-, h6⟩⟩
    · exfalso
      obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h6
      have c1 : x.Created a b m g o l k pu := .inl ⟨_, _, _, _, ha⟩
      have c2 : x.Created n b m' g' _ lb _ _ := .inl ⟨_, _, _, _, he⟩
      have p1 := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ c1).1
      have p2 := (S.rt.disjoint.1 _ _ _ _ _ _ _ _ c2).1
      obtain ⟨-, -, ⟨f, h7, h8⟩ | ⟨f, h7, h8⟩ | ⟨q, h7, h8, h9⟩ | ⟨q, -, h8, h9⟩⟩ :=
        S.rt.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c1 c2 (Nat.ne_of_lt h5) (Nat.lt_add_of_pos_right p2)
          (Nat.lt_add_of_pos_right p1)
      · refine h4 f ?_ (Nat.lt_succ_of_lt (S.wf.hbForward _ _ h8)) h7
        obtain ⟨c₁, h₁, d₁, shp₁, h9, rfl, rfl⟩ := h7
        obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, g2, -⟩ := W.live h9 (.inl ⟨rfl, rfl⟩)
        cases W.once ha g1
        exact S.wf.hbForward _ _ g2
      · obtain ⟨c₁, h₁, d₁, shp₁, h9, rfl, rfl⟩ := h7
        obtain ⟨_, _, _, _, _, _, _, _, _, _, g1, g2, -⟩ := W.live h9 (.inl ⟨rfl, rfl⟩)
        cases W.once he g1
        exact Nat.lt_asymm h5 (Nat.lt_trans (S.wf.hbForward _ _ g2) (S.wf.hbForward _ _ h8))
      · rcases h7 with h7 | h7
        · exact h3 q (S.wf.hbForward _ _ h8) (Nat.lt_succ_of_lt (S.wf.hbForward _ _ h9)) h7
        · exact S.plain _ _ h7
      · exact Nat.lt_asymm h5 (Nat.lt_trans (S.wf.hbForward _ _ h8) (S.wf.hbForward _ _ h9))
    · exfalso
      rcases h6 with rfl | ⟨h, hb, c₁, d₁, shp₁, rfl⟩
      · exact h3 n h5 (Nat.lt_succ_self n) he
      · obtain ⟨_, h7⟩ := W.touched he (.inl ⟨rfl, rfl⟩)
        rw [hb, ih] at h7
        exact h4 n h5 (Nat.lt_succ_self n) ⟨_, h, _, _, he, hb, (congrArg (·.2.1) (Option.some.inj h7)).symm⟩
    · rw [h6]; exact ih

/-- The cells of a domain in use never take more than its limit. -/
theorem Watch.memory : MemoryWithin x decl.memLimit := by
  have S := W.several
  have hf := S.wf.hbForward
  intro i d lim hlim cs hn hcs
  cases hcs' : cs with
  | nil => exact Nat.zero_le _
  | cons a₀ cs₀ =>
  rw [← hcs']
  have made : ∀ a ∈ cs, ∃ c b m g l k pu du ly shp, x.event a = some (.alloc c b m g d l k pu du ly shp) ∧
      x.DomainAt c a d ∧ (x.LiveAt i b g ∧ a < i ∨ a = i) ∧ ¬ x.CrashBetween a i := fun a ha => by
    obtain ⟨c, b, m, g, l, k, pu, du, ly, shp, h1, h2, h3, h4⟩ := hcs a ha
    have h1 := h1.resolve_right fun ⟨_, h⟩ => S.plain _ _ h
    refine ⟨c, b, m, g, l, k, pu, du, ly, shp, h1, h2, h3.imp_left fun h => ⟨h, ?_⟩, h4⟩
    obtain ⟨_, _, _, _, _, _, h5, h6, -⟩ := h
    obtain ⟨_, _, _, _, h5⟩ := W.created h5
    cases W.once h1 h5
    exact hf _ _ h6
  have hi : i < x.size := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, -, h2 | rfl, -⟩ := made a₀ (by rw [hcs']; exact List.mem_cons_self)
    · obtain ⟨⟨_, _, _, _, _, _, _, h3, -⟩, -⟩ := h2
      exact not_past S.wf S.handoff h3
    · exact S.wf.lt_size h1
  obtain ⟨m, him, hm, hsz, hlast⟩ : ∃ m, i ≤ m ∧ (∀ a ∈ cs, a < m) ∧ m ≤ x.size ∧ ∀ q, i ≤ q → q < m → q ∈ cs := by
    by_cases h : i ∈ cs
    · refine ⟨i + 1, Nat.le_succ i, fun a ha => ?_, hi, fun q h1 h2 => ?_⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, h2, -⟩ := made a ha
        exact Nat.lt_succ_of_le (h2.elim (fun h => Nat.le_of_lt h.2) fun h => Nat.le_of_eq h)
      · cases Nat.le_antisymm h1 (Nat.le_of_lt_succ h2)
        exact h
    · refine ⟨i, Nat.le_refl i, fun a ha => ?_, Nat.le_of_lt hi, fun q h1 h2 => absurd h1 (Nat.not_le_of_lt h2)⟩
      obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, h2, -⟩ := made a ha
      exact h2.elim (fun h => h.2) fun h1 => absurd (h1 ▸ ha) h
  obtain ⟨ei, hei⟩ := Option.isSome_iff_exists.mp ((S.wf.domain i).mpr hi)
  obtain ⟨k, R, u, run, ix, L, H⟩ := W.exec.beside S W.start hsz
  obtain ⟨es, h5, h6, h7⟩ := H.reached.by_
  have hK := (W.keeps R H.root es u h5 h6).1
  rw [← h7] at hK
  have hB := hK.guar.boundsMet.last hlim
  rw [show (State.empty dom none).after (R.run ++ run) = u.ref by
    rw [H.reached.ref, H.root.ref, State.after, List.foldl_append]] at hB
  -- what the record and the state of A know of each of the cells
  have cell : ∀ a ∈ cs, ∃ g cl, x.cellsAt m (x.baseOf a) = some (x.allocSize a, g, .live) ∧
      u.ref.cells (x.baseOf a) = some cl ∧ cl.size = x.allocSize a ∧ cl.state = .live ∧ cl.owner = d ∧
      x.baseOf a ∈ u.ref.sinceStart ∧ ∃ c l k pu du ly shp o, x.event a =
        some (.alloc c (x.baseOf a) (x.allocSize a) g o l k pu du ly shp) := by
    intro a ha
    obtain ⟨c, b, sz, g, l, kd, pu, du, ly, shp, h1, h2, h3, h4⟩ := made a ha
    have hb : x.baseOf a = b := by rw [Execution.baseOf, h1]
    have hs : x.allocSize a = sz := by rw [Execution.allocSize, h1]
    have hc := W.lasting h1 m (hm a ha) hsz (fun q g1 g2 g3 => by
      rcases Nat.lt_or_ge q i with g4 | g4
      · exact h4 ⟨q, .inl g3, S.wf.crashIn q a (.inl g3) g1, S.wf.crashOut q i (.inl g3) ⟨_, hei⟩ g4⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, g5, -⟩ := made q (hlast q g4 g2)
        cases g3.symm.trans g5) fun f g1 g2 g3 => by
      have g4 : i ≤ f := by
        rcases h3 with ⟨⟨_, _, _, _, _, _, -, -, -, g5⟩, -⟩ | rfl
        · rcases g5 f (W.ends.mpr g3) with rfl | g5
          · exact Nat.le_refl _
          · exact Nat.le_of_lt (hf _ _ g5)
        · exact Nat.le_of_lt g1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, g5, -⟩ := made f (hlast f g4 g2)
      obtain ⟨_, _, _, _, g6, -⟩ := g3
      cases g6.symm.trans g5
    obtain ⟨cl, g1, rfl, rfl, g4⟩ := H.even.found hc
    obtain ⟨g5, a', c', o', lb', k', pu', du', ly', shp', g6, g7⟩ := H.made b cl g1 g4
    have g8 := W.once h1 g6
    subst g8
    cases h1.symm.trans g6
    have N : Neat x a := ⟨fun _ _ _ _ _ _ h => H.neat.gens _ _ _ _ _ _ (Nat.lt_trans h (hm a ha)),
      fun _ _ _ h => H.neat.named _ _ _ (Nat.lt_trans h (hm a ha)),
      fun _ _ _ _ h => H.neat.homes _ _ _ _ (Nat.lt_trans h (hm a ha))⟩
    rw [hb, hs]
    exact ⟨_, cl, hc, g1, rfl, g4, g7.trans (N.owner S.plain S.wf h2).symm, g5, _, _, _, _, _, _, _, _, h1⟩
  have hsum := hB (cs.map x.baseOf) (List.Nodup.map_on (fun a ha a' ha' hb => by
      obtain ⟨g, _, h1, -, -, -, -, -, _, _, _, _, _, _, _, _, h2⟩ := cell a ha
      obtain ⟨g', _, h3, -, -, -, -, -, _, _, _, _, _, _, _, _, h4⟩ := cell a' ha'
      rw [← hb] at h3 h4
      cases (congrArg (·.2.1) (Option.some.inj (h1.symm.trans h3)) : g = g')
      exact W.once h2 h4) hn) fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨_, cl, -, h1, -, h2, h3, h4, -⟩ := cell a ha
    exact ⟨h4, cl, h1, h2, h3⟩
  rw [List.map_map] at hsum
  refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun a ha => ?_))) hsum
  obtain ⟨_, cl, -, h1, h2, -⟩ := cell a ha
  show _ = (u.ref.cells (x.baseOf a)).elim 0 Cell.size
  rw [h1]
  exact h2.symm

end Gabbro.Core.Axiomatic
