module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Runs

/-
  The run `r` of machine A shows what a script to `Z` shows (`Said`), and how a script goes on.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {G : Rig} {decl : Decl} {cr : Bool} {r r' : Ref.Run} {Z : Posture} {c : Ctx} {R V : Regs} {a : Atom}
  {k : KCode} {K : List KCode} {ev : List Exchange} {m m' : Mid} {ev' : List Shown} {mk : List (Nat × Nat)}

/-- A script of the program to `Z` exchanges with the outside what the run `r` does, and its contexts mark the same. -/
def Said (G : Rig) (decl : Decl) (cr : Bool) (r : Ref.Run) (Z : Posture) : Prop :=
  ∃ T K, Forward.Plays (Law G decl) cr (dawnOf G) T (aExchangesAll r) K Z ∧
    ∀ c, decl.outside c = false → K c = aMarksOf r c

theorem next_nil (Z : Posture) (c : Ctx) (m : Mid) : Z.next c [] m = { Z with lines := upd Z.lines c m } := by
  unfold Posture.next
  congr 1
  funext d
  exact Bool.or_false _

theorem next_strolled (Z : Posture) (c : Ctx) (ev : List Exchange) (m m' : Mid) :
    ({ Z with lines := upd Z.lines c m' } : Posture).next c ev m = Z.next c ev m := by
  unfold Posture.next
  congr 1
  funext d
  by_cases hd : d = c
  · simp only [upd, if_pos hd]
  · simp only [upd, if_neg hd]

theorem next_same (Z : Posture) (c : Ctx) (h1 : startsOf ev = []) (h2 : ∀ L, leaves L ev = L) :
    Z.next c ev (Z.lines c) = Z := by
  unfold Posture.next
  rw [h1, h2, ByA.upd_same]
  congr 1
  funext d
  exact Bool.or_false _

theorem said_append (h : Speaks decl r' c ev' mk) (K : Ctx → List (Nat × Nat))
    (hK : ∀ c, decl.outside c = false → K c = aMarksOf r c) :
    aExchangesAll (r ++ r') = aExchangesAll r ++ ev' ∧
      ∀ d, decl.outside d = false → upd K c (K c ++ mk) d = aMarksOf (r ++ r') d := by
  refine ⟨by rw [← h.ex]; exact List.filterMap_append, fun d hd => ?_⟩
  have h1 : aMarksOf (r ++ r') d = aMarksOf r d ++ aMarksOf r' d := List.flatMap_append
  rw [h1, h.marks d hd, upd]
  split
  · next h2 => subst h2; rw [hK _ hd]
  · rw [hK _ hd, List.append_nil]

theorem Said.stroll (h : Said G decl cr r Z) (hs : Z.live c = true) (hl : Strolls (Z.lines c) m) :
    Said G decl cr r { Z with lines := upd Z.lines c m } :=
  let ⟨T, K, h1, h2⟩ := h
  ⟨T, K, hl.plays rfl hs h1, h2⟩

theorem Said.rest (h : Said G decl cr r Z) (hs : ∀ d, Speaks decl r' d [] []) : Said G decl cr (r ++ r') Z := by
  obtain ⟨T, K, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := said_append (hs 0) K h2
  refine ⟨T, K, by rw [h3, List.append_nil]; exact h1, fun d hd => ?_⟩
  rw [← h4 d hd, List.append_nil, ByA.upd_same]

/-- A line. -/
theorem Said.does (h : Said G decl cr r Z) (hs : Z.live c = true) (hl : Strolls (Z.lines c) (bare R (.atom a k) K))
    (ha : a ≠ .stop) (hL : Law G decl c R a) (hd : a.Does R ev V)
    (hf : ({ Z with lines := upd Z.lines c (bare R (.atom a k) K) } : Posture).Free c ev)
    (hr : Speaks decl r' c (saidBy c ev) (toldBy R a ev)) :
    Said G decl cr (r ++ r') (Z.next c ev (bare V k K)) := by
  obtain ⟨T, K', h1, h2⟩ := h.stroll hs hl
  obtain ⟨h3, h4⟩ := said_append hr K' h2
  exact ⟨_, _, by rw [h3, ← next_strolled]; exact .does h1 hs (if_pos rfl) ha hL hd hf, h4⟩

theorem Said.stop (h : Said G decl cr r Z) (hs : Z.live c = true) (hl : Strolls (Z.lines c) (bare R (.atom .stop k) K))
    (hL : Law G decl c R .stop) : Said G decl cr r (Z.next c [] (bare R k K true)) := by
  obtain ⟨T, K', h1, h2⟩ := h.stroll hs hl
  refine ⟨T, K', ?_, h2⟩
  rw [← next_strolled _ _ _ _ (bare R (.atom .stop k) K), next_nil]
  exact .stop h1 hs (if_pos rfl) hL

/-- A crash, or a warm start of the machine: the script begins again. -/
theorem Said.crash (h : Said G decl cr r Z) (hc : cr = true) (h1 : aExchangesAll r' = [crashExchange])
    (h2 : ∀ c, aMarksOf r' c = []) : Said G decl cr (r ++ r') (dawnOf G) := by
  obtain ⟨T, K, h3, h4⟩ := h
  refine ⟨T, K, ?_, fun d hd => ?_⟩
  · have h5 : aExchangesAll (r ++ r') = aExchangesAll r ++ aExchangesAll r' := List.filterMap_append
    rw [h5, h1]
    exact .crash hc h3
  · have h5 : aMarksOf (r ++ r') d = aMarksOf r d ++ aMarksOf r' d := List.flatMap_append
    rw [h5, h2, List.append_nil]
    exact h4 d hd

end Gabbro.Core.Lang.M0a.OnS.Script
