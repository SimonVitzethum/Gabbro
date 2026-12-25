module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  A run of a text that is safe from each start on, seen as a whole (`From.history`): the books, the tales and the state
  before every step, each made of those before by what the step does. What a guarantee asks of a run is read off it.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {n : Nat} {tr : STrace} {s s' : SState} {B : Book} {Γ : Type}
  {G : Trail Γ} {g : Γ} {e : SEv}

/-- The step `n` of a run, with the books `B` and the tales `γ` before it and `B'`, `γ'` behind it. -/
structure Passed (G : Trail Γ) (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (g : Γ) (n : Nat) (e : SEv)
    (γ : Nat → Γ) (B : Book) (s : SState) (γ' : Nat → Γ) (B' : Book) (s' : SState) : Prop where
  tales : ∃ D, Tales G.shut tr img os hw W γ D n B s
  world : World tr img W n B s
  step : SStep img.code os hw s e s'
  goes : (e = .crash ∧ (γ' = fun _ => g) ∧ B' = Book.first os W) ∨
    Tame e ∧ Ordered tr img W n B ∧ Act tr img os W n B s e s' B' ∧ Retold G.shut tr img os hw W n B s e B' s' γ γ'

/-- The books `K`, the tales `γ` and the states `S` before each of the first `n` steps, and behind them. -/
structure Annals (G : Trail Γ) (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (g : Γ) (n : Nat)
    (γ : Nat → Nat → Γ) (K : Nat → Book) (S : Nat → SState) : Prop where
  tale : γ 0 = fun _ => g
  book : K 0 = Book.first os W
  state : S 0 = SState.start os
  passed : ∀ i < n, ∀ s e, tr[i]? = some (s, e) →
    s = S i ∧ Passed G tr img os hw W g i e (γ i) (K i) (S i) (γ (i + 1)) (K (i + 1)) (S (i + 1))

/-- One step more. -/
theorem Annals.more {γ : Nat → Nat → Γ} {K : Nat → Book} {S : Nat → SState} {γ' : Nat → Γ} {B' : Book}
    (h : Annals G tr img os hw W g n γ K S) (hn : tr[n]? = some (S n, e))
    (hw' : Passed G tr img os hw W g n e (γ n) (K n) (S n) γ' B' s') :
    ∃ γ₁ K₁ S₁, Annals G tr img os hw W g (n + 1) γ₁ K₁ S₁ ∧ γ₁ (n + 1) = γ' ∧ K₁ (n + 1) = B' ∧ S₁ (n + 1) = s' := by
  have low : ∀ {α : Type} (f : Nat → α) (x : α) {i : Nat}, i ≤ n → (if i ≤ n then f i else x) = f i :=
    fun _ _ _ hi => if_pos hi
  have top : ∀ {α : Type} (f : Nat → α) (x : α), (if n + 1 ≤ n then f (n + 1) else x) = x :=
    fun _ _ => if_neg (Nat.not_succ_le_self n)
  refine ⟨fun i => if i ≤ n then γ i else γ', fun i => if i ≤ n then K i else B', fun i => if i ≤ n then S i else s',
    ⟨(low γ γ' (Nat.zero_le n)).trans h.tale, (low K B' (Nat.zero_le n)).trans h.book,
      (low S s' (Nat.zero_le n)).trans h.state, fun i hi u x hu => ?_⟩, top γ γ', top K B', top S s'⟩
  have hi' := Nat.le_of_lt_succ hi
  rw [low γ γ' hi', low K B' hi', low S s' hi']
  rcases Nat.lt_or_eq_of_le hi' with hi' | rfl
  · rw [low γ γ' hi', low K B' hi', low S s' hi']
    exact h.passed i hi' u x hu
  · cases hn.symm.trans hu
    rw [top γ γ', top K B', top S s']
    exact ⟨rfl, hw'⟩

/-- **A text whose every start is safe runs with one history**, under all the image admits. -/
theorem From.history (hF : Firm img os hw) (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b)
    (h : ∀ r fl, From img os hw W G.shut ⟨g, 0⟩ (Place.begin os W r fl))
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) :
    ∃ γ K S, Annals G tr img os hw W g tr.length γ K S ∧ S tr.length = s' ∧ s'.stopping = [] ∧
      ∃ D, Tales G.shut tr img os hw W (γ tr.length) D tr.length (K tr.length) s' := by
  obtain ⟨_, h1, _, D, _, ⟨γ, K, S, h2, rfl, rfl, h3⟩, h4⟩ := From.follows (γ₀ := fun _ _ => g)
    (R := fun n γ' B s => ∃ γ K S, Annals G tr img os hw W g n γ K S ∧ γ n = γ' ∧ K n = B ∧ S n = s) hF hw' h
    ⟨fun _ _ => g, fun _ => Book.first os W, fun _ => SState.start os,
      ⟨rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩, rfl, rfl, rfl⟩
    (fun n γ' D B s e B' γ₁ s₁ ⟨γ, K, S, h2, h3, h4, h5⟩ hT hW hO hn hs he ha hR => by
      subst h3 h4 h5
      exact h2.more hn ⟨⟨D, hT⟩, hW, hs, .inr ⟨he, hO, ha, hR⟩⟩)
    (fun n γ' D B s s₁ ⟨γ, K, S, h2, h3, h4, h5⟩ hT hW hn hs => by
      subst h3 h4 h5
      exact h2.more hn ⟨⟨D, hT⟩, hW, hs, .inl ⟨rfl, rfl, rfl⟩⟩) hr hout hmap hun hdis
  exact ⟨γ, K, S, h2, h3, h1, D, h4⟩

end Gabbro.Core.S.Ledger
