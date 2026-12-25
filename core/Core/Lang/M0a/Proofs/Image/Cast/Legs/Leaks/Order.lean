module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Ends

/-
  A context gives the places it got back before it ends (`Cast.gave`), and in happens-before behind the mark that gave
  them: the gate was held from before its start until behind that mark, and the context takes the gate first.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b c g i j k l n : Nat} {tr : S.STrace}
  {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {w w' : List (Nat × Exchange)} {y : List Exchange}
  {u : S.Thread}

theorem mem_startsOf {t : List Exchange} (h : c ∈ startsOf t) : .start c true ∈ t := by
  obtain ⟨e, h1, h2⟩ := List.mem_filterMap.mp h
  cases e with
  | start d b => cases b <;> cases h2; exact h1
  | _ => cases h2

/-- A take of the gate in a log, where dull exchanges follow: what came before it, and what behind it. -/
theorem split_log {t1 t2 : List Exchange} {v : Option Nat} (h : w.map Prod.snd ++ y = t1 ++ .lock 0 v :: t2)
    (hy : ∀ e ∈ y, ¬ Loud e) : ∃ w₁ a w₂, w = w₁ ++ (a, .lock 0 v) :: w₂ ∧ t2 = w₂.map Prod.snd ++ y := by
  rcases split_gate h with ⟨t3, h4, rfl⟩ | ⟨t3, rfl⟩
  · obtain ⟨w₁, w', rfl, rfl, h5⟩ := List.map_eq_append_iff.mp h4
    obtain ⟨⟨a, e⟩, w₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h5
    exact ⟨w₁, a, w₂, rfl, rfl⟩
  · exact absurd trivial (hy (.lock 0 v) (List.mem_append_right _ (.head _)))

/-- A thread holds the gate as long as its log shows it. -/
theorem Cast.Log.held {γ : Nat → Nat → Tale} {V : Nat → S.SState} {w₁ w₂ : List (Nat × Exchange)} {v : Option Nat}
    (hL : Z.Log tr img γ V n k (w₁ ++ (a, .lock 0 v) :: w₂)) (h : ∀ v', .unlock 0 v' ∉ w₂.map Prod.snd ++ y) :
    ∃ r, S.HoldsLock tr img k 0 n a r := by
  obtain ⟨c1, c2, c3, r, c4⟩ := hL.seen (a, .lock 0 v) (List.mem_append_right _ (.head _))
  refine ⟨r, c1, c2, c4, c3.calm, fun t h1 h2 h3 h4 => ?_⟩
  obtain ⟨v', h5⟩ := hL.all t h2 h3 (c3.sub (Nat.le_of_lt h1) (Nat.le_refl n)) 0 h4
  rcases List.mem_append.mp h5 with h5 | h5
  · exact Nat.not_lt_of_le ((List.pairwise_append.mp hL.sorted).2.2 _ h5 _ (.head _)) h1
  · rcases List.mem_cons.mp h5 with h5 | h5
    · cases h5
    · exact h v' (List.mem_append_left _ (List.mem_map.mpr ⟨_, h5, rfl⟩))

/-- The first exchange of a context that was given places is the take of the gate, and it gives each back later. -/
theorem Cast.Left.gate (G : Z.Gives) {γ : Nat → Nat → Tale} {V : Nat → S.SState}
    (L : Z.Left tr img γ V i k w) (hl : l ∈ Z.gifts (γ i k).ctx) : ∃ a b, a < b ∧ b < i ∧ tr.thread a = some k ∧
      tr.thread b = some k ∧ Smooth tr a i ∧ (∃ r, tr.op img a = some (.acquire 0 r)) ∧
        tr.op img b = some (.give 0 (S.word (8 * Z.latch (.cell l))) false true) := by
  obtain ⟨y, S, h1, h2⟩ := L.stop
  have h3 := (G.stop L.mem h2).1 l hl
  have h4 : .back l ∈ w.map Prod.snd := (List.mem_append.mp h3).resolve_right fun h4 => h1 _ h4 trivial
  obtain ⟨⟨b, e⟩, h5, h6⟩ := List.mem_map.mp h4
  cases h6
  have h7 := h2.on (ev := []) (e := .ret) trivial fun _ => .stop ..
  rw [List.append_nil] at h7
  cases w with
  | nil => cases h5
  | cons q w =>
    obtain ⟨a, e⟩ := q
    rcases G.gate L.mem (fun h => by rw [h] at hl; cases hl) h7 with h8 | ⟨v, t', h8⟩
    · cases h8
    cases (List.cons.inj h8).1
    obtain ⟨a1, a2, a3, r, a4⟩ := L.log.seen _ (.head _)
    obtain ⟨b1, b2, _, b4⟩ := L.log.seen _ h5
    replace b4 : tr.op img b = _ := b4
    replace a4 : tr.op img a = _ := a4
    have h9 : a ≤ b := by
      rcases List.mem_cons.mp h5 with h5 | h5
      · cases h5
      · exact (List.pairwise_cons.mp L.log.sorted).1 _ h5
    refine ⟨a, b, Nat.lt_of_le_of_ne h9 fun h10 => ?_, b1, a2, b2, a3, ⟨r, a4⟩, b4⟩
    subst h10
    cases a4.symm.trans b4

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) (hE : S.LockExclusive tr img)

include O R P N G hap h hE

/-- **A context gives back what it got**, behind the mark that gave it and before it ends. -/
theorem Cast.gave (h1 : g < i) (h2 : Smooth tr g i) (hj : tr.thread g = some j) (hk : tr.thread i = some k)
    (hr : ∀ l, tr.op img g ≠ some (.release l)) (hL : Z.Log tr img γ V g j w)
    (hy : ∀ e ∈ y, ¬ Loud e) (hc : Enclosed (w.map Prod.snd ++ y) (γ i k).ctx) (hu : (V g).threads k = some u)
    (L : Z.Left tr img γ V i k w') (hl : l ∈ Z.gifts (γ i k).ctx) : ∃ b, SHb tr img g b ∧ SHb tr img b i ∧
      tr.thread b = some k ∧ tr.op img b = some (.give 0 (S.word (8 * Z.latch (.cell l))) false true) := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  have hg := Nat.le_trans (Nat.le_of_lt h1) hi
  obtain ⟨t1, v, t2, h3, h4, h5⟩ := hc
  obtain ⟨w₁, a₀, w₂, rfl, rfl⟩ := split_log h3 hy
  obtain ⟨r₀, _, c1, c3, _, c4⟩ := hL.held h4
  have c2 := (hL.seen (a₀, .lock 0 v) (List.mem_append_right _ (.head _))).2.2.1
  rw [startsOf_append, starts_dull hy, List.append_nil] at h5
  obtain ⟨⟨s, e⟩, h4, he⟩ := List.mem_map.mp (mem_startsOf h5)
  cases he
  obtain ⟨a, b, a1, a2, a3, a4, a5, ⟨r, a6⟩, a7⟩ := L.gate G hl
  have b2 := (List.pairwise_append.mp hL.sorted).2.1
  have h5 : a₀ ≤ s := (List.pairwise_cons.mp b2).1 _ h4
  obtain ⟨d1, _, d3, j', u', d4, d5, d6⟩ := hL.seen _ (List.mem_append_right _ (.tail _ h4))
  -- the context started behind the take of the gate
  obtain ⟨_, _, _, e1, _⟩ := Cast.slot h h2 (Nat.le_of_lt h1) hu hi
  have E := (Cast.fates O R P N hap h g hg).1
  obtain ⟨_, e2, _, e3, _⟩ := Cast.slot h (d3.sub (Nat.le_succ s) (Nat.le_refl g)) d1 d5 hg
  rw [d6] at e3
  cases E.one e2 hu (e3.trans e1)
  have h6 : s < a := Nat.lt_of_not_le fun h6 => by
    obtain ⟨_, h7, _⟩ := Cast.op_slot O R h a6 a3
    have h8 := Nat.le_trans (Nat.le_of_lt d1) (Nat.le_of_lt h1)
    cases (Cast.no_slot h (a5.sub (Nat.le_refl a) h8) h6 (Nat.le_trans h8 hi) d4).symm.trans h7
  rcases hE a₀ a j k 0 r₀ r (Nat.lt_of_le_of_lt h5 h6) c1 c3 a3 a6 with ⟨t, f1, f2, f3, f4⟩ | ⟨m, z, f1, f2, f3⟩
  · have h7 : g < t := Nat.lt_of_not_le fun h7 => by
      rcases Nat.lt_or_eq_of_le h7 with h7 | rfl
      · exact c4 t (S.shb_lt f3) h7 f1 f2
      · exact hr 0 f2
    exact ⟨b, .trans (same_thread h7 hj f1) (.trans f4 (same_thread a1 a3 a4)), same_thread a2 a4 hk, a4, a7⟩
  · rcases Nat.lt_or_ge m g with h7 | h7
    · exact absurd f3 (c2 m z (Nat.le_of_lt f1) h7)
    · exact absurd f3 (h2 m z h7 (Nat.lt_trans f2 (Nat.lt_trans a1 a2)))

end run

end Gabbro.Core.Lang.M0a.OnS
