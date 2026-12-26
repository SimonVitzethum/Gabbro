module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Log
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Books

/-
  The two steps the holding of a place turns on: the mark that gives it (`Cast.Turn.gives`), and the end of a thread
  (`Cast.Left`), whose lines came to their stop and which has no region left.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (EndsRegion)
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {b d i j k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace} {x : List Exchange}
  {a w : Bool} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {r : Nat × Nat}

/-- A mark that gives something away gives the place of a lock: context `0` to a context it started while it held the
    gate, or that one back to context `0`. The thread has that place, or names it and did not give it back. -/
theorem Cast.Turn.gives (O : Z.Ok img os hw Q) (G : Z.Gives) (N : Z.Racked) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (ht : Z.Tells (γ k) x)
    (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) (hop : tr.op img n = some (.give d b a w)) :
    ∃ y l, (∀ e ∈ y, ¬ Loud e) ∧ b = S.word (8 * Z.latch (.cell l)) ∧
      (((γ k).ctx = 0 ∧ Z.mem d ∧ l ∈ Z.gifts d ∧ Enclosed (x ++ y) d ∧ a = true ∧
        Z.Hand (γ k) (Z.seat l)) ∨ ((γ k).ctx ≠ 0 ∧ d = 0 ∧ l ∈ Z.gifts (γ k).ctx ∧ .back l ∉ x ++ y ∧
          ∃ v t, x ++ y = .lock 0 v :: t)) := by
  obtain ⟨g₁, g₂, h1, h2, h3⟩ : ∃ g₁ g₂, img.ann μ.t.rip = some (.give g₁ g₂ a w) ∧ μ.t.reg g₁ = d ∧
      μ.t.reg g₂ = b := by
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how] at hop
    rw [show μ.t.rip = t.rip by rw [T.sees]; rfl, show μ.t.reg = t.reg by rw [T.sees]; rfl]
    obtain ⟨o, h2, h3⟩ := Option.map_eq_some_iff.mp hop
    rw [h2]
    cases o <;> cases h3
    exact ⟨_, _, rfl, rfl, rfl⟩
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h7, _⟩
  · obtain ⟨y, h4, h5, hk'⟩ := ht.dull N G hc hk hv
    have hh := Cast.Hand.hush N hc ht hv
    generalize hg : ({ γ k with line := v } : Tale) = g at ha h5 hh
    have hx : (γ k).ctx = g.ctx := by rw [← hg]
    replace hk' : Z.Keyed g.ctx (x ++ y) g.line.regs := by rw [← hg]; exact hk'
    rw [hx] at hc ⊢
    generalize γ' k = g' at ha
    cases ha with
    | held h2 | drop h2 | given h2 | enter h2 | leave h2 | lent h2 | lock _ h2 | unlock _ h2 =>
      cases h1.symm.trans h2.ann
    | map h2 | noRoom h2 | asked h2 | denied h2 | unmap h2 | send h2 | look h2 | miss h2 | wait h2 | intr h2
      | exit h2 | joined _ _ _ h2
      | started _ _ _ h2 | refused _ _ _ h2 => cases h1.symm.trans h2.ann
    | @noted c J u v d p o m1 m2 m3 =>
      cases h1.symm.trans m1.ann
      cases m3 with
      | more hd hx =>
        have m4 := (h5 rfl).here
        cases hx with
        | @share l x t b y h6 h7 h8 =>
          obtain ⟨rfl, a1, a2, a3, a4⟩ := G.hands hc m4
          cases h6.symm.trans (O.yard 0 hc)
          rw [G.home hc, m2] at h7
          rw [m2] at h8
          refine ⟨y, l, h4, h3.symm.trans h7, .inl ?_⟩
          rw [← h2, h8]
          exact ⟨rfl, a1, a2, a3, rfl, (hh _).mp (.inr (.inr ⟨rfl, rfl, l, (G.seat a1 l a2).2, a4⟩))⟩
        | @grant l x t b y h6 h7 h8 =>
          cases hd with | give b1 =>
          have b2 := hk'.mine (G.back hc m4).1 l b1
          obtain ⟨a1, a2, a3⟩ := G.back hc m4
          cases h6.symm.trans (O.yard _ hc)
          rw [G.home hc, m2] at h7
          rw [m2, a2] at h8
          exact ⟨_, l, h4, h3.symm.trans h7, .inr ⟨a1, h2.symm.trans h8, a3, b2.2⟩⟩
  · cases h1.symm.trans h7.1.1

/-- Thread `k` ends at step `i`: `w` is its log, its lines came to a stop, and it has no region. -/
structure Cast.Left (Z : Cast) (tr : S.STrace) (img : S.SImage) (γ : Nat → Nat → Tale) (V : Nat → S.SState) (i k : Nat)
    (w : List (Nat × Exchange)) : Prop where
  mem : Z.mem (γ i k).ctx
  log : Z.Log tr img γ V i k w
  stop : ∃ y S, (∀ e ∈ y, ¬ Loud e) ∧
    Spot (Z.regs (γ i k).ctx) (Z.tree (γ i k).ctx) (w.map Prod.snd ++ y) .stop S
  bare : ∀ r, ¬ Z.Hand (γ i k) r
  runs : ∃ t, (V i).threads k = some t ∧ t.done = false

/-- The end of a thread is the stop of its lines. -/
theorem Cast.Turn.stopped (G : Z.Gives) (N : Z.Racked) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k .gone μ ν t t') (hq : tr[n]? = some (s, e))
    (ht : Z.Tells (γ k) x) (hk : Z.Keyed (γ k).ctx x (γ k).line.regs) : tr.op img n = none ∧
      ∃ y S, (∀ e ∈ y, ¬ Loud e) ∧ Spot (Z.regs (γ k).ctx) (Z.tree (γ k).ctx) (x ++ y) .stop S := by
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, h1, _⟩
  · obtain ⟨y, h4, h5, _⟩ := ht.dull N G hc hk hv
    generalize hg : ({ γ k with line := v } : Tale) = g at ha h5
    rw [show (γ k).ctx = g.ctx by rw [← hg]]
    generalize γ' k = g' at ha
    cases ha with
    | exit h1 _ _ _ hu ho =>
      refine ⟨?_, ?_⟩
      · have h2 := h1.ann
        rw [show μ.t.rip = t.rip by rw [T.sees]; rfl] at h2
        rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how, h2]
        rfl
      · cases hu with
        | stop => exact ⟨y, _, h4, (h5 rfl).here⟩
        | _ => cases ho
  · cases h1

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q) (R : Z.Orders needs)
  (P : Z.Plots ls) (N : Z.Racked) (G : Z.Gives) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include O R P N G hap h

/-- **Where a thread ends**, its lines stop, and it has no region. -/
theorem Cast.left (hq : tr[i]? = some (s, e)) (he : howOf os e = some (k, .gone)) : ∃ w, Z.Left tr img γ V i k w := by
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  obtain ⟨rfl, j, o, μ, ν, t, t', _, T, hc, _⟩ := Cast.at_turn O R h hq (by rw [he]; exact nofun)
  cases he.symm.trans T.stepped.how
  obtain ⟨w, L⟩ := Cast.logged O R h G N i (Nat.le_of_lt hi) k t T.stepped.before
  obtain ⟨h1, h2⟩ := T.stopped G N hc hq L.tells L.keyed
  have E := (Cast.fates O R P N hap h i (Nat.le_of_lt hi)).1
  refine ⟨w, hc, L, h2, fun r hr => ?_, t, T.stepped.before, T.runs⟩
  have h3 := T.stays O.latched P O.main N E L.tells hq hr fun h3 => by
    rcases h3 with ⟨_, h3⟩ | h3 | h3 <;> cases h1.symm.trans h3
  cases (T.alive N E L.tells h3).symm.trans (T.done.mpr rfl)

end run

end Gabbro.Core.Lang.M0a.OnS
