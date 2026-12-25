module

public import Core.Lang.M0a.Proofs.Image.Several.Sight
public import Core.Lang.M0a.Proofs.Image.Sim.Word

/-
  The memory that threads with buffered stores read, as one memory (`Reads`): where no two threads have a store of one
  byte under way, there is one memory that shows each byte as its writer reads it. Every step that keeps clear of what
  other threads have under way keeps it so.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

/-- The store covers the byte `x`. -/
def Covers (p : S.Pending) (x : Nat) : Prop := p.addr ≤ x ∧ x < p.addr + p.bytes.length

/-- The memory behind the stores `bs`. -/
def behind (bs : List S.Pending) (m : S.Bytes) : S.Bytes := bs.foldl (fun m p => p.apply m) m

/-- `m'` shows what the threads read that have the stores `B` under way to the memory `m`. -/
structure Reads (B : Nat → List S.Pending) (m m' : S.Bytes) : Prop where
  under : ∀ j x, (∃ p ∈ B j, Covers p x) → m' x = behind (B j) m x
  clear : ∀ x, (∀ j, ∀ p ∈ B j, ¬ Covers p x) → m' x = m x

variable {B B' : Nat → List S.Pending} {bs rest : List S.Pending} {m m' : S.Bytes} {k x a len : Nat} {p : S.Pending}

theorem behind_out (h : ∀ p ∈ bs, ¬ Covers p x) : behind bs m x = m x := S.Ledger.fold_apart h

/-- A byte the stores cover does not hang on the memory they come to. -/
theorem behind_in : ∀ {bs : List S.Pending} {m m' : S.Bytes}, (∃ p ∈ bs, Covers p x) → behind bs m x = behind bs m' x
  | [], _, _, h => let ⟨_, h, _⟩ := h; nomatch h
  | q :: bs, m, m', h => by
    by_cases h1 : ∃ p ∈ bs, Covers p x
    · exact behind_in (bs := bs) h1
    · obtain ⟨p, hp, h2⟩ := h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact S.Ledger.fold_at (b := x) (buf := bs) (mem := p.apply m) (mem' := p.apply m')
          ((if_pos h2).trans (if_pos h2).symm)
      · exact absurd ⟨p, hp, h2⟩ h1

theorem apply_at (h : ¬ Covers p x → m x = m' x) : p.apply m x = p.apply m' x := by
  by_cases h1 : Covers p x
  · exact (if_pos h1).trans (if_pos h1).symm
  · exact ((if_neg h1).trans (h h1)).trans (if_neg h1).symm

theorem Reads.same (h : Reads B m m') (hB : ∀ j, B' j = B j) : Reads B' m m' := by
  rwa [show B' = B from funext hB]

/-- Where no other thread has a store under way, thread `k` reads what `m'` shows. -/
theorem Reads.own (h : Reads B m m') (ho : ∀ j, j ≠ k → ∀ p ∈ B j, ¬ Covers p x) : m' x = behind (B k) m x := by
  by_cases h1 : ∃ p ∈ B k, Covers p x
  · exact h.under k x h1
  · have h2 : ∀ p ∈ B k, ¬ Covers p x := fun p hp h2 => h1 ⟨p, hp, h2⟩
    refine (h.clear x fun j => ?_).trans (behind_out h2).symm
    by_cases hj : j = k
    · exact hj ▸ h2
    · exact ho j hj

/-- A thread buffers a store, and `m'` takes it at once. -/
theorem Reads.store (h : Reads B m m') (ho : ∀ j, j ≠ k → ∀ q ∈ B j, ∀ x, Covers p x → ¬ Covers q x)
    (hk : B' k = B k ++ [p]) (hj : ∀ j, j ≠ k → B' j = B j) : Reads B' m (p.apply m') := by
  refine ⟨fun j x h1 => ?_, fun x h1 => ?_⟩
  · by_cases h2 : j = k
    · subst h2
      rw [hk] at h1 ⊢
      rw [show behind (B j ++ [p]) m = p.apply (behind (B j) m) from List.foldl_append]
      refine apply_at fun h3 => h.under j x ?_
      obtain ⟨q, hq, h4⟩ := h1
      rcases List.mem_append.mp hq with hq | hq
      · exact ⟨q, hq, h4⟩
      · exact absurd (List.mem_singleton.mp hq ▸ h4) h3
    · rw [hj j h2] at h1 ⊢
      obtain ⟨q, hq, h3⟩ := h1
      exact (if_neg fun h4 => ho j h2 q hq x h4 h3).trans (h.under j x ⟨q, hq, h3⟩)
  · have h2 : ¬ Covers p x := h1 k p (by rw [hk]; exact List.mem_append_right _ (.head _))
    refine (if_neg h2).trans (h.clear x fun j q hq => ?_)
    by_cases h3 : j = k
    · subst h3
      exact h1 j q (by rw [hk]; exact List.mem_append_left _ hq)
    · exact h1 j q (by rw [hj j h3]; exact hq)

/-- The first store of a thread comes to memory. -/
theorem Reads.drain (h : Reads B m m') (hb : B k = p :: rest) (hk : B' k = rest) (hj : ∀ j, j ≠ k → B' j = B j) :
    Reads B' (p.apply m) m' := by
  refine ⟨fun j x h1 => ?_, fun x h1 => ?_⟩
  · by_cases h2 : j = k
    · subst h2
      rw [hk] at h1 ⊢
      obtain ⟨q, hq, h3⟩ := h1
      refine (h.under j x ⟨q, by rw [hb]; exact .tail _ hq, h3⟩).trans ?_
      rw [hb]
      rfl
    · rw [hj j h2] at h1 ⊢
      exact (h.under j x h1).trans (behind_in h1)
  · refine (h.own (k := k) fun j h2 q hq => h1 j q (by rw [hj j h2]; exact hq)).trans ?_
    rw [hb]
    exact behind_out (bs := rest) fun q hq => h1 k q (by rw [hk]; exact hq)

/-- All stores of a thread come to memory. -/
theorem Reads.flush (h : Reads B m m') (hk : B' k = []) (hj : ∀ j, j ≠ k → B' j = B j) :
    Reads B' (behind (B k) m) m' := by
  refine ⟨fun j x h1 => ?_, fun x h1 => h.own fun j h2 q hq => h1 j q (by rw [hj j h2]; exact hq)⟩
  have h2 : j ≠ k := fun h2 => by
    rw [h2, hk] at h1
    obtain ⟨_, h1, _⟩ := h1
    cases h1
  rw [hj j h2] at h1 ⊢
  exact (h.under j x h1).trans (behind_in h1)

/-- Bytes no thread has a store of under way change in both memories. -/
theorem Reads.over (h : Reads B m m') {n n' : S.Bytes} {P : Nat → Prop} (h1 : ∀ x, P x → n' x = n x)
    (h2 : ∀ x, ¬ P x → n x = m x) (h3 : ∀ x, ¬ P x → n' x = m' x) (ho : ∀ x, P x → ∀ j, ∀ p ∈ B j, ¬ Covers p x) :
    Reads B n n' := by
  refine ⟨fun j x h4 => ?_, fun x h4 => ?_⟩
  · refine (h3 x fun h5 => ?_).trans ((h.under j x h4).trans (behind_in h4))
    obtain ⟨p, hp, h6⟩ := h4
    exact ho x h5 j p hp h6
  · by_cases h5 : P x
    · exact h1 x h5
    · exact (h3 x h5).trans ((h.clear x h4).trans (h2 x h5).symm)

theorem Reads.write (h : Reads B m m') (v : Nat) (ho : ∀ j, ∀ p ∈ B j, ∀ x, a ≤ x → x < a + 8 → ¬ Covers p x) :
    Reads B (S.write64 m a v) (S.write64 m' a v) :=
  h.over (P := fun x => a ≤ x ∧ x < a + 8) (fun _ h1 => (if_pos h1).trans (if_pos h1).symm) (fun _ h1 => if_neg h1)
    (fun _ h1 => if_neg h1) fun x h1 j p hp => ho j p hp x h1.1 h1.2

theorem Reads.zero (h : Reads B m m') (ho : ∀ j, ∀ p ∈ B j, ∀ x, a ≤ x → x < a + len → ¬ Covers p x) :
    Reads B (S.zeroed m a len) (S.zeroed m' a len) :=
  h.over (P := fun x => a ≤ x ∧ x < a + len) (fun _ h1 => (if_pos h1).trans (if_pos h1).symm) (fun _ h1 => if_neg h1)
    (fun _ h1 => if_neg h1) fun x h1 j p hp => ho j p hp x h1.1 h1.2

theorem Reads.empty (h : ∀ j, B j = []) : Reads B m m :=
  ⟨fun j x h1 => by
    rw [h j] at h1
    exact (let ⟨_, h1, _⟩ := h1; nomatch h1), fun _ _ => rfl⟩

end Gabbro.Core.Lang.M0a.OnS
