module

public import Core.Lang.M0a.Proofs.B.Soft
public import Mathlib.Order.WellFounded

/-
  Trees whose every loop ends from any registers: which registers a tree leaves alone, which trees never come to their
  end, and that the pass of each loop is well-founded.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {R S T : Regs} {k a x e : KCode} {tr : List Exchange} {r n : Nat} {P : Nat → Prop}

/-- From the registers `S` a loop on `r` with the block `x` comes to its next test with `T`. -/
def Pass (r : Nat) (x : KCode) (T S : Regs) : Prop := S.num r ≠ 0 ∧ ∃ tr, Lines S x tr (.fin T)

/-- A number that every pass of the loop makes smaller, bounded over all registers of machine words. -/
def Falls (r : Nat) (x : KCode) : Prop :=
  ∃ (μ : Regs → Nat) (B : Nat), (∀ S : Regs, (∀ q, S.num q < wordBound) → μ S ≤ B) ∧ ∀ T S, Pass r x T S → μ T < μ S

theorem Falls.wf (h : Falls r x) : WellFounded (Pass r x) := by
  obtain ⟨μ, _, _, h⟩ := h
  exact Subrelation.wf (r := InvImage (· < ·) μ) (fun hp => h _ _ hp) (InvImage.wf _ Nat.lt_wfRel.wf)

/-- Every loop of the tree has a bounded number of passes, whatever the registers are. -/
def KCode.Stops : KCode → Prop
  | .done => True
  | .set _ _ k | .atom _ k => k.Stops
  | .cond _ x k => x.Stops ∧ k.Stops
  | .alt _ x e k => x.Stops ∧ e.Stops ∧ k.Stops
  | .loop r x k => Falls r x ∧ x.Stops ∧ k.Stops

theorem KCode.Stops.app {b : KCode} : ∀ {a : KCode}, a.Stops → b.Stops → (a.app b).Stops
  | .done, _, h => h
  | .set _ _ a, h, h' | .atom _ a, h, h' => KCode.Stops.app (a := a) h h'
  | .cond .., h, h' => ⟨h.1, h.2.app h'⟩
  | .loop .., h, h' | .alt .., h, h' => ⟨h.1, h.2.1, h.2.2.app h'⟩

/-- The line writes no number register of `P`. -/
def Atom.Leaves (P : Nat → Prop) : Atom → Prop
  | .load x .. | .present x _ | .payload x _ | .allocS _ x _ => ¬ P x
  | .more x _ => ∀ r ∈ x.writes, ¬ P r
  | .store .. | .free _ | .send .. | .ask _ | .take .. | .assert _ | .stop => True

/-- The tree writes no number register of `P`. -/
def KCode.Leaves (P : Nat → Prop) : KCode → Prop
  | .done => True
  | .set r _ k => ¬ P r ∧ k.Leaves P
  | .atom a k => a.Leaves P ∧ k.Leaves P
  | .cond _ x k | .loop _ x k => x.Leaves P ∧ k.Leaves P
  | .alt _ x e k => x.Leaves P ∧ e.Leaves P ∧ k.Leaves P

theorem num_set_ne (R : Regs) {q r : Nat} (v : Nat) (h : ¬ P r) (hq : P q) : (R.set r v).num q = R.num q :=
  set_num_ne R v fun he => h (he ▸ hq)

theorem Atom.Leaves.num {a : Atom} {ev : List Exchange} (h : a.Leaves P) (hd : a.Does R ev S) {q : Nat} (hq : P q) :
    S.num q = R.num q := by
  cases hd with
  | load | present | payload | refused => exact num_set_ne _ _ h hq
  | granted => exact num_set_ne _ _ h hq
  | more hd => cases hd <;> first
    | rfl
    | exact num_set_ne _ _ (h _ (.head _)) hq
    | exact num_set_ne _ _ (h _ (.tail _ (.head _))) hq
  | _ => rfl

theorem KCode.Leaves.num {tr : List Exchange} {e : End} (h : Lines R k tr e) {q : Nat} (hq : P q) : k.Leaves P →
    ∀ T, e = .fin T → T.num q = R.num q := by
  induction h with
  | cut | stop | breaks => exact fun _ _ he => by cases he
  | done => exact fun _ _ he => by cases he; rfl
  | set _ ih => exact fun hs T he => (ih hs.2 T he).trans (num_set_ne _ _ hs.1 hq)
  | atom hd _ ih => exact fun hs T he => (ih hs.2 T he).trans (hs.1.num hd hq)
  | cond _ _ ih1 ih2 =>
    refine fun hs T he => (ih2 hs.2 T he).trans (ih1 ?_ _ rfl)
    split
    · trivial
    · exact hs.1
  | alt _ _ ih1 ih2 =>
    refine fun hs T he => (ih2 hs.2.2 T he).trans (ih1 ?_ _ rfl)
    split
    · exact hs.2.1
    · exact hs.1
  | condStop _ ho | altStop _ ho | loopStop _ _ ho => exact fun _ _ he => by rw [he] at ho; exact ho.elim
  | loopEnd _ _ ih => exact fun hs T he => ih hs.2 T he
  | loopPass _ _ _ ih1 ih2 => exact fun hs T he => (ih2 hs T he).trans (ih1 hs.1 _ rfl)

theorem KCode.Leaves.app {b : KCode} : ∀ {a : KCode}, a.Leaves P → b.Leaves P → (a.app b).Leaves P
  | .done, _, h => h
  | .set .., h, h' | .atom .., h, h' | .cond .., h, h' | .loop .., h, h' => ⟨h.1, h.2.app h'⟩
  | .alt .., h, h' => ⟨h.1, h.2.1, h.2.2.app h'⟩

/-- Fresh registers are none of `P`. -/
theorem KCode.Soft.leaves (hn : ∀ r, n ≤ r → ¬ P r) : ∀ {k : KCode}, k.Soft n → k.Leaves P
  | .done, _ => trivial
  | .set .., h => ⟨hn _ h.1, h.2.leaves hn⟩
  | .atom a _, h => ⟨by
      cases a <;> first | exact trivial | exact hn _ h.1 |
        exact h.1.elim, h.2.leaves hn⟩
  | .cond .., h | .loop .., h => ⟨h.1.leaves hn, h.2.leaves hn⟩
  | .alt .., h => ⟨h.1.leaves hn, h.2.1.leaves hn, h.2.2.leaves hn⟩

/-- No run of the tree comes to its end. -/
def KCode.Never (k : KCode) : Prop := ∀ R tr T, ¬ Lines R k tr (.fin T)

theorem KCode.Never.set {e : KExpr} (h : k.Never) : (KCode.set r e k).Never := fun _ _ _ hl => by
  cases hl with
  | set hl => exact h _ _ _ hl

theorem KCode.Never.atom {a : Atom} (h : k.Never) : (KCode.atom a k).Never := fun _ _ _ hl => by
  cases hl with
  | atom _ hl => exact h _ _ _ hl

theorem KCode.Never.cond (h : k.Never) : (KCode.cond r x k).Never := fun _ _ _ hl => by
  cases hl with
  | cond _ hl => exact h _ _ _ hl
  | condStop _ hs => exact hs

theorem KCode.Never.alt (h : k.Never) : (KCode.alt r x e k).Never := fun _ _ _ hl => by
  cases hl with
  | alt _ hl => exact h _ _ _ hl
  | altStop _ hs => exact hs

theorem KCode.Never.both (h : x.Never) (h' : e.Never) : (KCode.alt r x e k).Never := fun R _ _ hl => by
  cases hl with
  | alt hl _ =>
    split at hl
    · exact h' _ _ _ hl
    · exact h _ _ _ hl
  | altStop _ hs => exact hs

theorem never_loop (h : k.Never) {m : KCode} {o : End} (hl : Lines R m tr o) : m = .loop r x k → ∀ T, o ≠ .fin T := by
  induction hl with
  | loopEnd _ hl => exact fun he T ho => by cases he; cases ho; exact h _ _ _ hl
  | loopPass _ _ _ _ ih => exact fun he T ho => ih he T ho
  | loopStop _ _ hs => exact fun _ T ho => by rw [ho] at hs; exact hs
  | _ => exact fun he => by cases he <;> exact nofun

theorem KCode.Never.loop (h : k.Never) : (KCode.loop r x k).Never := fun _ _ T hl => never_loop h hl rfl T rfl

theorem KCode.Never.app (h : k.Never) (a : KCode) : (a.app k).Never := fun _ _ _ hl => by
  rcases (lines_app _ _ _ _ _).mp hl with ⟨_, _, _, _, _, hl⟩ | ⟨_, hs⟩
  · exact h _ _ _ hl
  · exact hs

/-- A value depends on the registers of its expression only. -/
theorem val_same {R S : Regs} : ∀ {e : KExpr}, (∀ r ∈ e.regs, S.num r = R.num r) → e.val S = e.val R
  | .lit _, _ => rfl
  | .reg _, h => h _ (List.mem_singleton.mpr rfl)
  | .bin o a b, h => by
    rw [KExpr.val, KExpr.val, val_same (e := a) fun r hr => h r (List.mem_append_left _ hr),
      val_same (e := b) fun r hr => h r (List.mem_append_right _ hr)]

/-- What an asserted comparison leaves behind. -/
theorem assert_lt {f g : KExpr} (h : Lines R (.set r (.bin .lt f g) (.atom (.assert r) k)) tr (.fin T)) :
    f.val R < g.val R ∧ ∃ v tr', Lines (R.set r v) k tr' (.fin T) := by
  cases h with
  | set h =>
    cases h with
    | atom hd hl =>
      cases hd with
      | assert hne =>
        refine ⟨?_, _, _, hl⟩
        by_contra hn
        rw [lt_val, decide_eq_false hn] at hne
        exact hne (set_false_eq R r)

theorem set_assert {f : KExpr} (h : Lines R (.set r f (.atom (.assert r) k)) tr (.fin T)) :
    ∃ v tr', Lines (R.set r v) k tr' (.fin T) := by
  cases h with
  | set h =>
    cases h with
    | atom hd hl =>
      cases hd
      exact ⟨_, _, hl⟩

end Gabbro.Core.Lang.M0a
