module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Numbers
public import Core.Lang.M0a.Proofs.Crew.Shut

/-
  A lock the lines of a context hold is one that a line of theirs takes (`Spot.taken`), so its number is below the first
  one behind those of the locks the lines take.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {R S : Regs} {k : KCode} {tr : List Exchange} {a : Atom} {N : Nat}

/-- What holds of every instruction line of a tree holds all over it. -/
theorem KCode.All.of {P : Atom → Prop} : ∀ {k : KCode}, (∀ a, KLine.atom a ∈ k.lines → P a) → k.All P
  | .done, _ => trivial
  | .set _ _ k, h => KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ ha)
  | .atom a k, h => ⟨h a List.mem_cons_self, KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
  | .cond _ t k, h | .loop _ t k, h =>
    ⟨KCode.All.of (k := t) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ ha)))⟩
  | .alt _ t e k, h =>
    ⟨KCode.All.of (k := t) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)),
      KCode.All.of (k := e) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ ha)))),
      KCode.All.of (k := k) fun a ha => h a (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_cons_of_mem _ ha)))))⟩

/-- The line takes only a lock below `N`. -/
def Atom.TakesUnder (N : Nat) : Atom → Prop
  | .more (.lock l _) _ => l < N
  | _ => True

theorem KCode.takesUnder (k : KCode) : k.All (Atom.TakesUnder k.latchEnd) := .of fun a ha => by
  unfold Atom.TakesUnder
  split
  · exact KCode.lt_latchEnd (KCode.mem_latched.mpr ⟨_, _, ha⟩)
  · trivial

/-- The locks held have numbers below `N`. -/
def Regs.HeldUnder (N : Nat) (R : Regs) : Prop := ∀ l, R.mine l ≠ none → l < N

theorem does_heldUnder {ev : List Exchange} (ht : a.TakesUnder N) (hd : a.Does R ev S) (h : R.HeldUnder N) :
    S.HeldUnder N := by
  cases hd with
  | more hd =>
    cases hd with
    | lock =>
      intro i hi
      replace hi : upd R.mine _ (some _) i ≠ none := hi
      rw [upd] at hi
      split at hi
      · rename_i he
        exact he ▸ ht
      · exact h i hi
    | unlock =>
      intro i hi
      replace hi : upd R.mine _ none i ≠ none := hi
      rw [upd] at hi
      split at hi
      · exact absurd rfl hi
      · exact h i hi
    | _ => exact h
  | _ => exact h

theorem lines_heldUnder {e : End} (hl : Lines R k tr e) : k.All (Atom.TakesUnder N) → R.HeldUnder N → ∀ S,
    e = .fin S → S.HeldUnder N := by
  induction hl with
  | cut | stop | breaks => exact fun _ _ => nofun
  | done => exact fun _ h _ he => by cases he; exact h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_heldUnder ht.1 hd h)
  | cond _ _ ih1 ih2 => exact fun ht h => ih2 ht.2 (ih1 (.branch ht.1 trivial) h _ rfl)
  | alt _ _ ih1 ih2 => exact fun ht h => ih2 ht.2.2 (ih1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ _ _ ih1 ih2 => exact fun ht h => ih2 ht (ih1 ht.1 h _ rfl)
  | condStop _ hs _ | altStop _ hs _ | loopStop _ _ hs _ => exact fun _ _ _ he => by rw [he] at hs; exact hs.elim
  | loopEnd _ _ ih => exact fun ht h => ih ht.2 h

theorem Spot.heldUnder (hs : Spot R k tr a S) : k.All (Atom.TakesUnder N) → R.HeldUnder N → S.HeldUnder N := by
  induction hs with
  | here => exact fun _ h => h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_heldUnder ht.1 hd h)
  | condIn _ ih => exact fun ht h => ih (.branch ht.1 trivial) h
  | altIn _ ih => exact fun ht h => ih (.branch ht.1 ht.2.1) h
  | loopPast _ _ ih => exact fun ht h => ih ht.2 h
  | loopIn _ _ ih => exact fun ht h => ih ht.1 h
  | condPast h1 _ ih => exact fun ht h => ih ht.2 (lines_heldUnder h1 (.branch ht.1 trivial) h _ rfl)
  | altPast h1 _ ih => exact fun ht h => ih ht.2.2 (lines_heldUnder h1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ h1 _ ih => exact fun ht h => ih ht (lines_heldUnder h1 ht.1 h _ rfl)

/-- **A lock held is one a line takes**, where none was held at the start. -/
theorem Spot.taken (hs : Spot R k tr a S) (h : ∀ l, R.mine l = none) {l : Nat} (hl : S.mine l ≠ none) :
    l < k.latchEnd := hs.heldUnder k.takesUnder (fun i hi => absurd (h i) hi) l hl

end Gabbro.Core.Lang.M0a
