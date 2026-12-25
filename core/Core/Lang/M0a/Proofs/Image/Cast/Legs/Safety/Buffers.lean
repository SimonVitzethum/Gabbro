module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Confined
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Safe

/-
  What the accesses, the calls and the drained stores of a run touch (`Cast.touched`), and where what a thread has in
  its buffer comes from (`Cast.buffered`): from a store of the thread, or it was there before.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals bufOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {c j k : Nat} {p : S.Pending} {y : S.STouch}
  {tr : S.STrace} {needs : Nat → List Nat} {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}

/-- **What is in a buffer was there before, or the thread stored it since.** -/
theorem Cast.buffered (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) (hc : c ≤ j) :
    j ≤ tr.length → p ∈ bufOf (V j) k → p ∈ bufOf (V c) k ∨ ∃ m x, c ≤ m ∧ m < j ∧ tr.access img m = some x ∧
      x.thread = k ∧ x.locked = false ∧ p.addr = x.addr ∧ p.bytes.length = 8 := by
  induction j, hc using Nat.le_induction with
  | base => exact fun _ h1 => .inl h1
  | succ j hc ih =>
    intro hj h1
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[j]? = some q := ⟨_, List.getElem?_eq_getElem hj⟩
    obtain ⟨rfl, hs, he⟩ := Cast.went h hj hq
    rcases he with ⟨rfl, _⟩ | ⟨he, _⟩
    · exact (S.Ledger.crash_buf hs h1).elim
    rcases S.Ledger.buf_step hs he hq h1 with h2 | ⟨x, h2, h3, h4, _, h5, h6⟩
    · exact (ih (Nat.le_of_succ_le hj) h2).imp_right fun ⟨m, x, h3, h4, h5⟩ => ⟨m, x, h3, Nat.lt_succ_of_lt h4, h5⟩
    · exact .inr ⟨j, x, hc, Nat.lt_succ_self j, h2, h3, h4, h5, h6⟩

/-- **What a step touches**: the word of its access, the bytes of the store it drains, or nothing. No party outside
    touches memory. -/
theorem Cast.touched (O : Z.Ok img os hw Q) (R : Z.Orders needs)
    (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V) (hy : y ∈ tr.touches img j) :
    y.outside = false ∧ ((∃ x, tr.access img j = some x ∧ y.who = x.thread ∧ y.addr = x.addr ∧ y.len = 8) ∨
      (∃ s p, tr[j]? = some (s, .drain y.who p) ∧ y.addr = p.addr ∧ y.len = p.bytes.length) ∨
      y.addr = 0 ∧ y.len = 0) := by
  have own : ∀ {s : S.SState} {e : S.SEv}, tr[j]? = some (s, e) → e = .crash ∨ S.Ledger.Tame e := fun hq =>
    (Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq).2.2.imp And.left And.left
  rw [S.STrace.touches] at hy
  split at hy
  · next s k n args r ps hq =>
    cases (show ps = [] from (own hq).elim nofun id)
    obtain ⟨rfl, k', o, μ, ν, t, t', _, T, _⟩ := Cast.at_turn O R h hq nofun
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨q, h1, rfl⟩ := List.mem_map.mp hy
        exact ⟨rfl, .inr (.inr (T.reads O (Option.mem_toList.mp h1)))⟩
      · obtain ⟨q, h1, _⟩ := List.mem_map.mp hy
        rw [O.host.io] at h1
        cases h1
    · cases hy
  · next s k p hq =>
    cases List.mem_singleton.mp hy
    exact ⟨rfl, .inr (.inl ⟨s, p, hq, rfl, rfl⟩)⟩
  · next hq => exact ((own hq).elim nofun id).elim
  · next hq => exact ((own hq).elim nofun id).elim
  · obtain ⟨x, h1, rfl⟩ := List.mem_map.mp hy
    exact ⟨rfl, .inl ⟨x, Option.mem_toList.mp h1, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Lang.M0a.OnS
