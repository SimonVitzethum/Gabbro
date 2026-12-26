module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Held

/-
  The start of a context that was given places of locks: thread 0 is there at every step (`Cast.lead`), it started the
  thread of the context while it held the gate (`Cast.Turn.begins`), and where it gives the gate back it handed over
  every place (`Cast.Turn.opens`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {b c g i j k l m n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {tr : S.STrace}
  {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {x : List Exchange} {w : List (Nat × Exchange)}

/-- A step of a thread that starts a context with places is one while the gate is held, and has no mark. -/
theorem Cast.Turn.begins (G : Z.Gives) (N : Z.Racked) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (ht : Z.Tells (γ k) x)
    (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) (h : (γ' k).kids = (γ k).kids ++ [c]) (hg : Z.gifts c ≠ []) :
    tr.op img n = none ∧ ∃ y, (∀ e ∈ y, ¬ Loud e) ∧ Gated (x ++ y) := by
  have more : ∀ {J : List Nat} {b : Nat}, J ≠ J ++ [b] := fun h => by
    have := congrArg List.length h
    rw [List.length_append] at this
    exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, _, h1⟩
  · obtain ⟨y, h4, h5, _⟩ := ht.dull N G hc hk hv
    generalize hy : ({ γ k with line := v } : Tale) = g at ha h5
    have hx : (γ k).ctx = g.ctx := by rw [← hy]
    have hz : (γ k).kids = g.kids := by rw [← hy]
    rw [hx] at hc
    rw [hz] at h
    generalize γ' k = g' at ha h
    cases ha with
    | started _ _ _ h1 =>
      cases List.append_cancel_left h
      refine ⟨?_, y, h4, G.gated hc (h5 rfl).here hg⟩
      have h2 := h1.ann
      rw [show μ.t.rip = t.rip by rw [T.sees]; rfl] at h2
      rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how, h2]
      rfl
    | _ => exact absurd h more
  · rw [h1] at h
    exact absurd h more

/-- Where a thread gives the gate back, each context it started has its places. -/
theorem Cast.Turn.opens (G : Z.Gives) (N : Z.Racked) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (ht : Z.Tells (γ k) x)
    (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) (h : tr.op img n = some (.release 0)) :
    ∀ c ∈ startsOf x, ∀ l ∈ Z.gifts c, .hand l c ∈ x := by
  have h1 : img.ann μ.t.rip = some (.release 0) := by
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at h
    rw [show μ.t.rip = t.rip by rw [T.sees]; rfl]
    obtain ⟨o, h2, h3⟩ := Option.map_eq_some_iff.mp h
    rw [h2]
    cases o <;> cases h3
    rfl
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
  · obtain ⟨y, h4, h5, _⟩ := ht.dull N G hc hk hv
    generalize hy : ({ γ k with line := v } : Tale) = g at ha h5
    have hx : (γ k).ctx = g.ctx := by rw [← hy]
    rw [hx] at hc
    generalize γ' k = g' at ha
    intro c hx l hl
    have h6 : c ∈ startsOf (x ++ y) := by
      rw [startsOf_append]
      exact List.mem_append_left _ hx
    have fin : .hand l c ∈ x ++ y → .hand l c ∈ x := fun h =>
      (List.mem_append.mp h).resolve_right fun h => h4 _ h trivial
    cases ha with
    | unlock _ h2 =>
      cases h1.symm.trans h2.ann
      exact fin (G.handed hc (h5 rfl).here c h6 l hl)
    | held h2 | drop h2 | given h2 | enter h2 | leave h2 | lent h2 | lock _ h2 => cases h1.symm.trans h2.ann
    | map h2 | noRoom h2 | asked h2 | denied h2 | unmap h2 | send h2 | look h2 | miss h2 | wait h2 | intr h2
      | exit h2 | joined _ _ _ h2
      | started _ _ _ h2 | refused _ _ _ h2 => cases h1.symm.trans h2.ann
    | noted m1 _ m3 =>
      cases h1.symm.trans m1.ann
      cases m3 with
      | more _ hx => cases hx
  · cases h1.symm.trans h7.1.1

theorem Smooth.one (h1 : ∀ s, tr[n]? ≠ some (s, .crash)) : Smooth tr n (n + 1) := fun _ s h2 h3 =>
  Nat.le_antisymm h2 (Nat.le_of_lt_succ h3) ▸ h1 s

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include h

/-- **Thread 0 is there at every step**, and runs the lines of context `0`. -/
theorem Cast.lead : ∀ n ≤ tr.length, ∃ u, (V n).threads 0 = some u ∧ (γ n 0).ctx = 0 := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [h.tale, h.state]
    exact ⟨_, rfl, rfl⟩
  | succ n ih =>
    intro hn
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hp, ⟨rfl, h1⟩ | ⟨he, _⟩⟩ := Cast.went h hn hq
    · have h2 : ∀ {z s'}, S.SStep img.code os hw z .crash s' → ∃ u, s'.threads 0 = some u := fun h3 => by
        cases h3
        exact ⟨_, rfl⟩
      obtain ⟨u, hu⟩ := h2 hp
      exact ⟨u, hu, by rw [h1]; rfl⟩
    · obtain ⟨u, h1, h2⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨u', h3, _, h4, _⟩ := Cast.slot h (Smooth.one fun s h3 => by
        cases hq.symm.trans h3
        exact he) (Nat.le_succ n) h1 hn
      exact ⟨u', h3, h4.trans h2⟩

include O R P N hap

/-- A context whose start a thread tells began there: its thread was not there before, and is from then on. -/
theorem Cast.begun (hs : Smooth tr n i) (hn : n ≤ i) (hi : i ≤ tr.length) (hu : (V i).threads k = some u)
    (L : Z.Log tr img γ V n j w) (hc : (b, .start (γ i k).ctx true) ∈ w) : b < n ∧ tr.thread b = some j ∧
      (V b).threads k = none ∧ ∃ u', (V n).threads k = some u' ∧ (γ n k).ctx = (γ i k).ctx := by
  obtain ⟨d1, d2, d3, j', u', d4, d5, d6⟩ := L.seen _ hc
  obtain ⟨_, e1, _, e2, _⟩ := Cast.slot h (d3.sub (Nat.le_succ b) (Nat.le_refl n)) d1 d5 (Nat.le_trans hn hi)
  obtain ⟨_, e3, _, e4, _⟩ := Cast.slot h hs hn e1 hi
  rw [d6] at e2
  cases (Cast.fates O R P N hap h i hi).1.one e3 hu (e4.trans e2)
  exact ⟨d1, d2, d4, _, e1, e2⟩

end run

end Gabbro.Core.Lang.M0a.OnS
