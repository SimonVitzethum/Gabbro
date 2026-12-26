module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Led
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Takes
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Lines
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Ties

/-
  A thread that comes to a given line is ripe (`ripe_at`), where the lock this line takes is held by no other thread and
  stood at by none, or the thread of the context it waits for has ended.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Rated Tagged Up Ripe Refusing Queues)

/-- Two lines behind one, each with nothing silent behind it, are the same. -/
theorem shut_same {x u v : Mid} (h1 : Relation.ReflTransGen Hush x u) (h2 : Relation.ReflTransGen Hush x v)
    (hu : Shut u) (hv : Shut v) : u = v := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head h2 with h | ⟨y, h, _⟩
    · exact h
    · exact absurd h (hu y)
  | head h _ ih =>
    rcases Relation.ReflTransGen.cases_head h2 with rfl | ⟨y, h3, h4⟩
    · exact absurd h (hv _)
    · cases Hush.same h h3
      exact ih h4

/-- A line of the thin forms, but the look at a handle, shows something. -/
theorem shut_more {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode}
    {K : List KCode} (hx : ∀ a i, x ≠ .pick a i) : Shut ⟨R, B, L, .atom (.more x on) k, K, false⟩ := fun v h => by
  cases h with
  | quiet h2 => cases h2
  | pick => exact absurd rfl (hx _ _)

theorem shut_over {u : Mid} (h : u.over = true) : Shut u := fun v hv => by
  cases h.symm.trans hv.source

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {tr : S.STrace} {s : S.SState}
  {R : Rates Tale} {V : Nat → Sight} {D : Nat → Deal} {B : Book} {k l r : Nat} {σ τ : Sight} {o : How} {g g' : Tale}
  {u : Mid}

/-- The instruction that takes a lock is the line that takes it. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.takes (ha : Z.Acts img Q σ τ o g g')
    (h : img.ann σ.t.rip = some (.acquire l r)) : g.due = .no ∧ ∃ R B L n on k K,
      g.line = ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ := by
  cases ha with
  | lock _ h1 => cases h1.ann.symm.trans h; exact ⟨rfl, _, _, _, _, _, _, _, rfl⟩
  | noted h1 _ h2 => exact absurd (Option.some.inj (h1.ann.symm.trans h)) h2.no_acquire
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | unlock _ h1 => cases h1.ann.symm.trans h
  | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1 | exit h1 =>
    cases h1.ann.symm.trans h
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => cases h1.ann.symm.trans h

/-- **A thread that comes to the line `u` is ripe**, where what this line waits for is there. -/
theorem ripe_at (hO : Refusing os) (T : Tagged img os hw Q (Z.trail img os Q) Tale.ctx)
    (h : Rated tr img os hw Q (Z.trail img os Q) Tale.ctx R V D B s) (hk : Up s k)
    (hu : (R.tale k).due = .no → Relation.ReflTransGen Hush (R.tale k).line u) (hs : Shut u)
    (h1 : ∀ {R B L l n on k' K}, u = ⟨R, B, L, .atom (.more (.lock l n) on) k', K, false⟩ → ∀ j, Up s j → j ≠ k →
      (V j).stand l = .out)
    (h2 : ∀ {R B L x on k K}, u = ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ → ∀ j t, s.threads j = some t →
      img.decl.ctxOf t.entry = some (R.num x) → t.done = true) : Ripe img os Q R s V k := by
  obtain ⟨t, h3, h4⟩ := id hk
  have hn := h.near k hk
  cases hl : R.lap k with
  | some L =>
    refine h.led hk hl ?_
    rw [hl] at hn
    obtain ⟨g1, g2⟩ := hn.lap
    have hb : (V k).t.buf = [] := by rcases g2 with ⟨_, g⟩ | g | ⟨_, _, _, g⟩ <;> exact g.buf
    have hq : Queues (V k) L.l := .inr ⟨L.v, by rw [g2.stand]; exact g1.stand⟩
    obtain ⟨σ', w, τ, g', r, ⟨v, a1, a2, a3⟩, a4⟩ := S.Ledger.Near.takes (G := Z.trail img os Q) hO
        (fun {g σ w τ g'} ⟨v, _, _, a3⟩ l a4 => by
      refine (a3 l).resolve_right fun a5 => ?_
      rcases a4 with a4 | ⟨_, a4⟩ <;> rcases a5 with a5 | a5 <;> cases a4.symm.trans a5) (fun a => a.2.1) hn hb hq
    obtain ⟨a5, R', B', L', n, on, k', K, a6⟩ := a2.takes a4
    dsimp only at a6
    subst a6
    exact h1 (shut_same (hu a5) a1 hs (shut_more nofun))
  | none =>
    refine ⟨hk, ?_⟩
    rw [hl] at hn ⊢
    intro hc j hj
    have g1 := hn.next
    obtain ⟨_, _, a1, _, a2, R', B', L', x, on, k', K, a3, a4⟩ := g1.waits hc j hj
    obtain ⟨N, a5, a6⟩ := g1.case.awaited hc a1 hj
    rw [h.kept.deal k t h3 h4] at a5
    obtain ⟨u', a7, a8, _⟩ := h.kept.bound.kids k t h3 h4 j N a5
    exact ⟨u', a7, h2 (shut_same (hu a2) a3 hs (shut_more nofun)) j u' a7 (by rw [a8, a6, a4])⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
