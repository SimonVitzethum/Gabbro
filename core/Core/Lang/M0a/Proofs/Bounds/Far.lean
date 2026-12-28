module

public import Core.Lang.M0a.Proofs.Image.Live.Down
public import Core.Lang.M0a.Proofs.Live.Costs

/-
  How far the steps of the lines go: a tree that costs `n` instructions of the core text has at most `n` steps of its
  lines behind it (`KCode.Costs.far`), whatever the outside answers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

/-- Every number register holds a word. -/
def Regs.Nums (R : Regs) : Prop := ∀ q, R.num q < wordBound

theorem Regs.Nums.set {R : Regs} (h : R.Nums) (r v : Nat) : (R.set r v).Nums := fun q => by
  show upd R.num r (v % wordBound) q < wordBound
  rw [upd]
  split
  · exact Nat.mod_lt _ (Nat.two_pow_pos 64)
  · exact h q

theorem Regs.nums_zero : Regs.zero.Nums := fun _ => Nat.two_pow_pos 64

theorem Extra.Does.nums {R S : Regs} {x : Extra} {ev : List Exchange} (h : x.Does R ev S) (hR : R.Nums) : S.Nums := by
  cases h <;> first | exact hR | exact Regs.Nums.set (R := R) hR _ _

theorem Atom.Does.nums {R S : Regs} {a : Atom} {ev : List Exchange} (h : a.Does R ev S) (hR : R.Nums) : S.Nums := by
  cases h <;> first | exact hR | exact Regs.Nums.set (R := R) hR _ _ | exact Extra.Does.nums ‹_› hR

namespace OnS

/-- At most `n` steps of the lines lie behind the place. -/
def Far : Nat → Mid → Prop
  | 0, u => ∀ v, ¬ Down v u
  | n + 1, u => ∀ v, Down v u → Far n v

theorem Far.mono : ∀ {n m : Nat} {u : Mid}, Far n u → n ≤ m → Far m u
  | 0, 0, _, h, _ => h
  | 0, _ + 1, _, h, _ => fun v hv => absurd hv (h v)
  | _ + 1, _ + 1, _, h, hm => fun v hv => (h v hv).mono (Nat.le_of_succ_le_succ hm)

variable {R S : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {K : List KCode} {k : KCode} {tr : List Exchange}

theorem far_over {n : Nat} : Far n ⟨R, B, L, k, K, true⟩ := by
  have h : ∀ v, ¬ Down v ⟨R, B, L, k, K, true⟩ := fun v h => by
    cases h with
    | step h => cases h
  exact Far.mono (n := 0) h (Nat.zero_le _)

/-- Bounds whose numbers are functions applied to registers. -/
local macro "count" : tactic => `(tactic| (dsimp only at *; omega))

/-- From a place the steps are at most what the tree costs and what they are from every way out of it. -/
theorem _root_.Gabbro.Core.Lang.M0a.KCode.Costs.far {f : Regs → Nat} (hc : k.Costs f) : ∀ {R : Regs} {B : Nat → Nat}
    {L : List (Nat × Nat)} {K : List KCode} {M : Nat}, R.Nums →
    (∀ S B L tr, S.Nums → Lines R k tr (.fin S) → Far M ⟨S, B, L, .done, K, false⟩) →
    Far (f R + M) ⟨R, B, L, k, K, false⟩ := by
  induction hc with
  | done => exact fun hR h => (h _ _ _ [] hR (.done _)).mono (Nat.le_add_left _ _)
  | @set r e k f _ ih =>
    intro R B L K M hR h
    refine Far.mono (n := f (R.set r (e.val R)) + M + 1) (fun v hv => ?_) (by have := KExpr.size_pos e; count)
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv
    exact ih (hR.set _ _) fun S B L tr hS hl => h S B L tr hS (.set hl)
  | @atom a k n _ ih =>
    intro R B L K M hR h
    have go : ∀ {S : Regs} {ev : List Exchange} (B : Nat → Nat) (L : List (Nat × Nat)), a.Does R ev S →
        Far (n + M) ⟨S, B, L, k, K, false⟩ := fun B L hd =>
      ih (hd.nums hR) fun S B L tr hS hl => h S B L _ hS (.atom hd hl)
    refine Far.mono (n := n + M + 1) (fun v hv => ?_) (by count)
    cases hv with
    | does hd => exact go _ _ hd
    | step hv =>
    cases hv with
    | load h1 h2 => exact go _ _ (.load h1 h2)
    | store h1 h2 => exact go _ _ (.store h1 h2)
    | room h1 _ => exact go _ _ (.granted h1)
    | noRoom h1 => exact go _ _ (.refused h1)
    | drop h1 => exact go _ _ (.free h1)
    | send h1 => exact go _ _ (.send h1)
    | ask => exact go _ _ .ask
    | take h1 => exact go _ _ (.take h1)
    | present => exact go _ _ .present
    | payload => exact go _ _ .payload
    | held h1 => exact go _ _ (.assert h1)
    | stop => exact far_over
  | @cond r x k m n _ _ ihx ihk =>
    intro R B L K M hR h
    refine Far.mono (n := m + (n + M + 1) + 1) (fun v hv => ?_) (by count)
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | skip h0 =>
      refine (ihk hR fun S B L tr hS hl => h S B L _ hS (.cond (by rw [if_pos h0]; exact .done R) hl)).mono (by count)
    | enter h0 =>
      refine ihx hR fun S B L tr hS hl v hv => ?_
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact ihk hS fun S B L tr hS hl' => h S B L _ hS (.cond (by rw [if_neg h0]; exact hl) hl')
  | @alt r x e k m l n _ _ _ ihx ihe ihk =>
    intro R B L K M hR h
    refine Far.mono (n := m + l + (n + M + 1) + 1) (fun v hv => ?_) (by count)
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | other h0 =>
      refine (ihe (M := n + M + 1) hR fun S B L tr hS hl v hv => ?_).mono (by count)
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact ihk hS fun S B L tr hS hl' => h S B L _ hS (.alt (by rw [if_pos h0]; exact hl) hl')
    | one h0 =>
      refine (ihx (M := n + M + 1) hR fun S B L tr hS hl v hv => ?_).mono (by count)
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      exact ihk hS fun S B L tr hS hl' => h S B L _ hS (.alt (by rw [if_neg h0]; exact hl) hl')
  | @loop r x k m n μ h0μ hμ _ _ ihx ihk =>
    intro R B L K M hR h
    generalize hn : μ R = j
    induction j using Nat.strongRecOn generalizing R B L with
    | ind j ih =>
    have hp : μ R * (m + 3) = j * (m + 3) := by rw [hn]
    refine Far.mono (n := j * (m + 3) + n + 1 + M + 1) (fun v hv => ?_) (by count)
    obtain ⟨_, hv⟩ := hv.to_step nofun
    cases hv with
    | leave h0 => exact (ihk hR fun S B L tr hS hl => h S B L _ hS (.loopEnd h0 hl)).mono (by count)
    | again h0 =>
      have hj := h0μ R h0
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have he : (i + 1) * (m + 3) = i * (m + 3) + (m + 3) := Nat.succ_mul _ _
      refine (ihx (M := i * (m + 3) + n + 2 + M + 1) hR fun S B L tr hS hl v hv => ?_).mono (by count)
      obtain ⟨_, hv⟩ := hv.to_step nofun
      cases hv
      have hlt := hμ S R ⟨h0, _, hl⟩
      refine (ih (μ S) (by omega) hS (fun S B L tr hS hl' => h S B L _ hS (.loopPass h0 hl hl')) rfl).mono ?_
      have := Nat.mul_le_mul_right (m + 3) (show μ S ≤ i by omega)
      count
  | more _ hfg ih => exact fun hR h => (ih hR h).mono (Nat.add_le_add_right (hfg _ hR) _)

/-- A whole tree has at most the steps that it costs. -/
theorem far_whole {f : Regs → Nat} (hc : k.Costs f) (hR : R.Nums) : Far (f R) ⟨R, B, L, k, [], false⟩ :=
  hc.far (M := 0) hR fun _ _ _ _ _ _ _ h => let ⟨_, h⟩ := h.to_step nofun; nomatch h

end OnS

end Gabbro.Core.Lang.M0a
