module

public import Core.Trusted.Proofs.Memory.Litmus.Build
public import Core.Trusted.Proofs.Memory.Bytes
import Init.Omega

/-
  One byte each on machine B: two contexts write different bytes of one word without an order between them. That is no
  race (`RaceFree` speaks of accesses that share a byte), and neither is lost: who reads the word after both finds the
  bytes of both.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable {x : Execution}

/-- What an update that is an access gives the word is the value of the access. -/
theorem At.value {i l v : Nat} {h : Handle} {e : Event} (hi : At x i h e) (hv : x.UpdateValue i l v) : v = e.value := by
  obtain ⟨a, d, hi⟩ := hi
  rcases hv with ⟨_, _, _, _, h1, h2⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, h1⟩, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, -⟩ | ⟨_, h1⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩
  · cases hi.symm.trans h1
    exact h2.symm
  all_goals cases hi.symm.trans h1

/-- What a write of a part goes into. -/
theorem into (R : Runtime x) {i : Nat} {h : Handle} {e : Event} (hi : At x i h e) (hw : e.kind.writes = true)
    (hp : e.part ≠ {}) : ∃ old, ReadsAt x i e.loc e.base old ∧ e.part.set e.value (e.part.get old) = old := by
  obtain ⟨a, d, hi⟩ := hi
  exact R.partsInLine.into i h e a d hi hw hp

/-- A write that goes into the word another one left keeps the bytes of that one it does not meet. -/
theorem keeps (R : Runtime x) {i j : Nat} {h h' : Handle} {u v : Event} (hi : At x i h u) (hj : At x j h' v)
    (hv : v.kind.writes = true) (hp : v.part ≠ {}) (ok : v.part.Ok) (hm : v.part.meets u.part = false)
    (hb : v.base = some i) : u.part.keep v.value = u.part.keep u.value := by
  obtain ⟨old, h1, h2⟩ := into R hj hv hp
  rw [hb] at h1
  have h3 := Bytes.keep_set_apart ok hm v.value (v.part.get old)
  rw [h2] at h3
  rw [← hi.value h1.2.1, h3]

/-- What a read that names an access finds is what the access wrote. -/
theorem At.found (R : Runtime x) {i j : Nat} {h h' : Handle} {w r : Event} (hi : At x i h w) (hj : At x j h' r)
    (hr : r.rf = some i) (hk : r.kind = .read) : r.value = r.part.keep w.value := by
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  have hi' := hi
  rcases R.readsFrom j h' r a' d' i hj hr with ⟨_, _, _, _, h1, _, _, _, _, _, h2⟩ |
    ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _,
      h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, -⟩
  · cases hi.symm.trans h1
    exact h2 hk
  all_goals cases hi.symm.trans h1

/-- The last of the two writes carries the bytes of both, and a read of the word after both finds it. -/
theorem last_found (R : Runtime x) (hn : NoCrash x) {i j k : Nat} {h₁ h₂ h₃ : Handle} {u v r : Event}
    (hi : At x i h₁ u) (hj : At x j h₂ v) (hk : At x k h₃ r) (hv : v.kind.writes = true) (hr : r.kind = .read)
    (l2 : v.loc = r.loc) (pv : v.part ≠ {}) (pr : r.part = {}) (ov : v.part.Ok) (hm : v.part.meets u.part = false)
    (hb : v.base = some i) (h2 : Hb x j k) (hf : r.rf = some i ∨ r.rf = some j) :
    u.part.keep r.value = u.part.keep u.value ∧ v.part.keep r.value = v.part.keep v.value := by
  rcases hf with hf | hf
  · obtain ⟨a, d, hj'⟩ := hj
    obtain ⟨a', d', hk'⟩ := hk
    refine (R.partsInLine.seen k _ _ _ _ i j hk' (.inl ⟨hf, ?_⟩) (.here hj' hv l2 hb) h2 fun q hq => (hn q
      hq).elim).elim
    exact At.meets ⟨a, d, hj'⟩ (by rw [pr]; exact ov.meets_whole)
  · rw [hj.found R hk hf hr, pr, Bytes.keep_whole]
    exact ⟨keeps R hi hj hv pv ov hm hb, rfl⟩

/-- **One byte each**: two writes of parts of a word that share no byte, not ordered in any way. Of the other updates of
    the word at most one is in the execution, before both, as its creation is. A read of the whole word after both finds
    the bytes of both. -/
theorem oneByteEach (R : Runtime x) (hn : NoCrash x) {i j k : Nat} {h₁ h₂ h₃ : Handle}
    {u v r : Event} (hi : At x i h₁ u) (hj : At x j h₂ v) (hk : At x k h₃ r) (hij : i ≠ j) (hu : u.kind.writes = true)
    (hv : v.kind.writes = true) (hr : r.kind = .read) (l1 : u.loc = r.loc) (l2 : v.loc = r.loc) (pu : u.part ≠ {})
    (pv : v.part ≠ {}) (pr : r.part = {}) (ou : u.part.Ok) (ov : v.part.Ok) (hm : u.part.meets v.part = false)
    (old : ∀ n, x.Updates n r.loc → n = i ∨ n = j ∨ (Hb x n i ∧ Hb x n j))
    (one : ∀ n m, x.Updates n r.loc → x.Updates m r.loc → n ≠ i → n ≠ j → m ≠ i → m ≠ j → n = m)
    (named : ∀ n, r.rf = some n → x.Updates n r.loc) (h1 : Hb x i k) (h2 : Hb x j k) :
    u.part.keep r.value = u.part.keep u.value ∧ v.part.keep r.value = v.part.keep v.value := by
  have ss : ∀ {a l b : Nat}, x.SurelySurvives a l b := fun k hk => (hn k hk).elim
  have hrk : r.kind ≠ .write := by rw [hr]; exact nofun
  have mu : u.part.meets r.part = true := by rw [pr]; exact ou.meets_whole
  have mv : v.part.meets r.part = true := by rw [pr]; exact ov.meets_whole
  have base : ∀ {a b : Nat} {h : Handle} {e : Event}, At x a h e → e.kind.writes = true → e.part ≠ {} → e.loc = r.loc →
      (∀ n, x.Updates n r.loc → n = a ∨ n = b ∨ Hb x n a) → (e.base = some b ∧ b < a) ∨
        (e.base = none ∧ ∀ n, x.Updates n r.loc → n = a ∨ n = b) ∨
          ∃ n, e.base = some n ∧ x.Updates n r.loc ∧ n ≠ a ∧ n ≠ b := by
    intro a b h e ha hw hp hl hon
    obtain ⟨old, h3, -⟩ := into R ha hw hp
    rw [hl] at h3
    cases hb : e.base with
    | none =>
      rw [hb] at h3
      exact .inr (.inl ⟨rfl, fun n h4 => (hon n h4).imp id (Or.resolve_right · fun h5 => h3.2 n h4 h5 ss)⟩)
    | some w =>
      rw [hb] at h3
      by_cases h5 : w = b
      · exact .inl ⟨by rw [h5], h5 ▸ h3.2.2.1⟩
      · exact .inr (.inr ⟨w, rfl, h3.1, Nat.ne_of_lt h3.2.2.1, h5⟩)
  have apart : u.base ≠ v.base := by
    obtain ⟨a, d, hi⟩ := hi
    obtain ⟨a', d', hj⟩ := hj
    intro he
    rcases R.partsInLine.one i j _ _ _ _ _ _ _ _ hi hj hu hv pu pv (l1.trans l2.symm) he with h3 | ⟨c, h3, -⟩ | ⟨c,
      h3, -⟩
    · exact hij h3
    · exact hn c h3
    · exact hn c h3
  have from' : r.rf = some i ∨ r.rf = some j := by
    cases hf : r.rf with
    | none => exact (sees R hn hi hk hu hrk l1 mu h1 (.inl hf)).elim
    | some m =>
      obtain ⟨a, d, hk'⟩ := hk
      rcases old m (named m hf) with rfl | rfl | ⟨h3, -⟩
      · exact .inl rfl
      · exact .inr rfl
      · exact (sees R hn hi ⟨a, d, hk'⟩ hu hrk l1 mu h1 (.inr ⟨m, hf, h3⟩)).elim
  have line : v.base = some i ∨ u.base = some j := by
    rcases base (b := j) hi hu pu l1 fun n h3 => (old n h3).imp id (Or.imp id And.left) with ⟨h3, -⟩ | h3
    · exact .inr h3
    rcases base (b := i) hj hv pv l2 fun n h3 => (old n h3).elim (.inr ∘ .inl) (Or.imp id (.inr ∘ And.right)) with
      ⟨h4, -⟩ | h4
    · exact .inl h4
    exfalso
    rcases h3 with ⟨h3, h5⟩ | ⟨n, h3, h5, h6, h7⟩ <;> rcases h4 with ⟨h4, h8⟩ | ⟨m, h4, h8, h9, h10⟩
    · exact apart (h3.trans h4.symm)
    · exact (h5 m h8).elim h10 h9
    · exact (h8 n h5).elim h7 h6
    · exact apart (h3.trans ((congrArg some (one n m h5 h8 h6 h7 h10 h9)).trans h4.symm))
  rcases line with hb | hb
  · exact last_found R hn hi hj hk hv hr l2 pv pr ov (by rw [Bytes.meets_comm]; exact hm) hb h2 from'
  · exact (last_found R hn hj hi hk hu hr l1 pu pr ou hm hb h1 from'.symm).symm

end Gabbro.Core.Axiomatic.Litmus
