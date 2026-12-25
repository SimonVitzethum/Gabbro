module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Begun

/-
  **A started context was given its places before it uses them** (`Cast.handed`): it takes the gate first, and context `0`
  held the gate from before its start until it had handed over every place.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (SHb)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {a b c g i j k l m n : Nat} {u : S.Thread}
  {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {w : List (Nat × Exchange)} {v : Option Nat}
  {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) (hE : S.LockExclusive tr img)

/-- The place of lock `l` was handed to thread `k` at step `g`, and that is before step `i`. -/
structure Cast.Handed (Z : Cast) (tr : S.STrace) (img : S.SImage) (γ : Nat → Nat → Tale) (V : Nat → S.SState)
    (i k l g : Nat) : Prop where
  before : SHb tr img g i
  smooth : Smooth tr g i
  thread : tr.thread g = some 0
  op : tr.op img g = some (.give (γ i k).ctx (S.word (8 * Z.latch (.cell l))) true true)
  hand : Z.Hand (γ g 0) (Z.seat l)
  there : ∃ u, (V g).threads k = some u ∧ (γ g k).ctx = (γ i k).ctx

include O R P N G hap h hE

/-- Context `0` held the gate where it started a context with places. -/
theorem Cast.gate_held (hb : b < tr.length) (hu : (V b).threads k = none) (hu' : (V (b + 1)).threads k = some u)
    (hk : tr.thread b = some 0) (hl : Z.gifts (γ (b + 1) k).ctx ≠ []) : ∃ a r, S.HoldsLock tr img 0 0 b a r ∧
      tr.op img b = none := by
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[b]? = some q := ⟨_, List.getElem?_eq_getElem hb⟩
  obtain ⟨rfl, hs, ⟨rfl, _⟩ | ⟨he, ⟨h2, _⟩ | ⟨j, o, μ, ν, t, t', T⟩⟩⟩ := Cast.went h hb hq
  · rw [S.STrace.thread, hq] at hk
    cases hk
  · obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hs he.calm hu (by rw [hu']; exact nofun)
    cases h2
  cases hk.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨_, hD⟩ := (h.passed b hb _ _ hq).2.tales
  obtain ⟨w, L⟩ := Cast.logged O R h G N b (Nat.le_of_lt hb) 0 t T.stepped.before
  have hc := (Cast.pointed O R h b (Nat.le_of_lt hb) 0 t T.stepped.before).1
  rcases T.kids O hD.few with ⟨_, h3⟩ | ⟨c, j, u', h3, _, _, _, _, h4, h5, _, _, h6, h7⟩
  · cases (h3 k hu).symm.trans hu'
  have h8 : k = j := by_contra fun h8 => by cases (h7 k h8 hu).symm.trans hu'
  subst h8
  rw [h6] at hl
  obtain ⟨a1, y, a2, a3⟩ := T.begins G N hc hq L.tells L.keyed h3 hl
  obtain ⟨t1, v, t2, a4, a5⟩ := a3
  obtain ⟨w₁, a₀, w₂, rfl, rfl⟩ := split_log a4 a2
  obtain ⟨r, a6⟩ := L.held a5
  exact ⟨a₀, r, a6, a1⟩

/-- **A started context was given its places before it uses them.** -/
theorem Cast.handed (hk : tr.thread i = some k) (hu : (V i).threads k = some u) (h0 : (γ i k).ctx ≠ 0)
    (L : Z.Log tr img γ V i k ((a, .lock 0 v) :: w)) (hl : l ∈ Z.gifts (γ i k).ctx) :
    ∃ g, Z.Handed tr img γ V i k l g := by
  have hi := Nat.le_of_lt (S.Ledger.thread_lt hk)
  obtain ⟨a1, a2, a3, r, a4⟩ := L.seen _ (.head _)
  replace a1 : a < i := a1
  replace a3 : Smooth tr a i := a3
  replace a2 : tr.thread a = some k := a2
  replace a4 : tr.op img a = some (.acquire 0 r) := a4
  have ha := Nat.le_trans (Nat.le_of_lt a1) hi
  have hn : Z.gifts (γ i k).ctx ≠ [] := fun h1 => by rw [h1] at hl; cases hl
  -- the start of the context, before it took the gate
  obtain ⟨ua, b1, _⟩ := Cast.op_slot O R h a4 a2
  obtain ⟨_, b2, _, b3, _⟩ := Cast.slot h a3 (Nat.le_of_lt a1) b1 hi
  obtain ⟨u0, b4, b5⟩ := Cast.lead h a ha
  obtain ⟨w0, L0⟩ := Cast.logged O R h G N a ha 0 u0 b4
  have b6 := (Cast.fates O R P N hap h a ha).1.kids b1 b4 b5 (b3 ▸ h0)
  rw [L0.kids, ← b3] at b6
  obtain ⟨⟨b, e⟩, b7, b8⟩ := List.mem_map.mp (mem_startsOf b6)
  cases b8
  obtain ⟨c1, c2, c3, _, _, _⟩ := Cast.begun O R P N hap h a3 (Nat.le_of_lt a1) hi hu L0 b7
  have c4 := (L0.seen _ b7).2.2.1
  obtain ⟨u1, c5, c6⟩ : ∃ u1, (V (b + 1)).threads k = some u1 ∧ (γ (b + 1) k).ctx = (γ i k).ctx := by
    obtain ⟨_, _, _, j', u', d4, d5, d6⟩ := L0.seen _ b7
    obtain ⟨_, e1, _, e2, _⟩ := Cast.slot h (c4.sub (Nat.le_succ b) (Nat.le_refl a)) c1 d5 ha
    rw [d6] at e2
    cases (Cast.fates O R P N hap h a ha).1.one e1 b1 (e2.trans b3)
    exact ⟨u', d5, by rw [d6]; rfl⟩
  obtain ⟨a₀, r₀, ⟨d1, d2, d3, d4, d5⟩, d6⟩ := Cast.gate_held O R P N G hap h hE (Nat.lt_of_lt_of_le c1 ha) c3 c5 c2
    (c6.symm ▸ hn)
  -- the gate went back between, and then every place was handed over
  rcases hE a₀ a 0 k 0 r₀ r (Nat.lt_trans d1 c1) d2 d3 a2 a4 with ⟨t, f1, f2, f3, f4⟩ | ⟨m, z, f1, f2, f3⟩
  swap
  · rcases Nat.lt_or_ge m b with h7 | h7
    · exact absurd ⟨m, z, f1, h7, f3⟩ d4
    · exact absurd f3 (c4 m z h7 f2)
  have f5 := S.shb_lt f4
  have f6 : b < t := Nat.lt_of_not_le fun h7 => (Nat.lt_or_eq_of_le h7).elim
    (fun h7 => d5 t (S.shb_lt f3) h7 f1 f2) fun h7 => by rw [h7, d6] at f2; cases f2
  have ht := Nat.lt_of_lt_of_le f5 ha
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[t]? = some q := ⟨_, List.getElem?_eq_getElem ht⟩
  obtain ⟨rfl, j, o, μ, ν, t1, t2, _, T, hc, _⟩ := Cast.at_turn O R h hq (op_how hq f2)
  cases f1.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨wt, Lt⟩ := Cast.logged O R h G N t (Nat.le_of_lt ht) 0 t1 T.stepped.before
  have st : Smooth tr t i := (c4.sub (Nat.le_of_lt f6) (Nat.le_refl a)).trans a3
  have hti := Nat.le_of_lt (Nat.lt_trans f5 a1)
  obtain ⟨_, g1, _, g2, _⟩ := Cast.slot h (c4.sub (Nat.le_succ b) (Nat.le_of_lt f5)) f6 c5 (Nat.le_of_lt ht)
  obtain ⟨_, g3, g4⟩ := Cast.lead h t (Nat.le_of_lt ht)
  have g5 := (Cast.fates O R P N hap h t (Nat.le_of_lt ht)).1.kids g1 T.stepped.before g4 (by rw [g2, c6]; exact h0)
  rw [Lt.kids, g2, c6] at g5
  have g6 := T.opens G N hc hq Lt.tells Lt.keyed f2 _ g5 l hl
  obtain ⟨⟨g, e⟩, g7, g8⟩ := List.mem_map.mp g6
  cases g8
  obtain ⟨k1, k2, k3, k4, k5⟩ := Lt.seen _ g7
  replace k1 : g < t := k1
  replace k3 : Smooth tr g t := k3
  refine ⟨g, .trans (same_thread k1 k2 f1) (.trans f4 (same_thread a1 a2 hk)), k3.trans st, k2, k4, k5, ?_⟩
  -- the context was started before the place was handed over
  have hg := Nat.lt_trans k1 ht
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[g]? = some q := ⟨_, List.getElem?_eq_getElem hg⟩
  obtain ⟨rfl, j, o, μ, ν, t3, t4, _, T, hc, _⟩ := Cast.at_turn O R h hq (op_how hq k4)
  cases k2.symm.trans (thread_how hq T.stepped.how)
  obtain ⟨wg, Lg⟩ := Cast.logged O R h G N g (Nat.le_of_lt hg) 0 t3 T.stepped.before
  obtain ⟨y, l', m1, _, ⟨_, _, _, m2, _⟩ | ⟨_, m2, _⟩⟩ := T.gives O G N hc hq Lg.tells Lg.keyed k4
  · have m3 := m2.started
    rw [startsOf_append, starts_dull m1, List.append_nil] at m3
    obtain ⟨⟨b', e⟩, m4, m5⟩ := List.mem_map.mp (mem_startsOf m3)
    cases m5
    exact (Cast.begun O R P N hap h (k3.trans st) (Nat.le_trans (Nat.le_of_lt k1) hti) hi hu Lg m4).2.2.2
  · exact absurd m2 h0

end Gabbro.Core.Lang.M0a.OnS
