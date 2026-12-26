module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Points
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Taken

/-
  The handles of the places of locks at the lines of a context: a register that holds a place names it
  (`carried_shelved`), and no line gives a context more places than it began with (`carried_given`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {R S : Regs} {k : KCode} {tr ev : List Exchange} {a : Atom} {A : Nat → Prop} {P : Regs → Prop}
  {T : Atom → Prop}

/-- Each step of a line that is one of `T` keeps `P`. -/
def Carried (T : Atom → Prop) (P : Regs → Prop) : Prop :=
  (∀ {R a ev S}, T a → a.Does R ev S → P R → P S) ∧ ∀ {R r v}, P R → P (R.set r v)

theorem lines_carried (hP : Carried T P) {e : End} (hl : Lines R k tr e) : k.All T → P R → ∀ S, e = .fin S → P S := by
  induction hl with
  | cut | stop | breaks => exact fun _ _ => nofun
  | done => exact fun _ h _ he => by cases he; exact h
  | set _ ih => exact fun ht h => ih ht (hP.2 h)
  | atom hd _ ih => exact fun ht h => ih ht.2 (hP.1 ht.1 hd h)
  | cond _ _ ih1 ih2 => exact fun ht h => ih2 ht.2 (ih1 (.branch ht.1 trivial) h _ rfl)
  | alt _ _ ih1 ih2 => exact fun ht h => ih2 ht.2.2 (ih1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ _ _ ih1 ih2 => exact fun ht h => ih2 ht (ih1 ht.1 h _ rfl)
  | condStop _ hs _ | altStop _ hs _ | loopStop _ _ hs _ => exact fun _ _ _ he => by rw [he] at hs; exact hs.elim
  | loopEnd _ _ ih => exact fun ht h => ih ht.2 h

/-- What every line keeps holds where a run comes to. -/
theorem Spot.carried (hP : Carried T P) (hs : Spot R k tr a S) : k.All T → P R → P S := by
  induction hs with
  | here => exact fun _ h => h
  | set _ ih => exact fun ht h => ih ht (hP.2 h)
  | atom hd _ ih => exact fun ht h => ih ht.2 (hP.1 ht.1 hd h)
  | condIn _ ih => exact fun ht h => ih (.branch ht.1 trivial) h
  | altIn _ ih => exact fun ht h => ih (.branch ht.1 ht.2.1) h
  | loopPast _ _ ih => exact fun ht h => ih ht.2 h
  | loopIn _ _ ih => exact fun ht h => ih ht.1 h
  | condPast h1 _ ih => exact fun ht h => ih ht.2 (lines_carried hP h1 (.branch ht.1 trivial) h _ rfl)
  | altPast h1 _ ih => exact fun ht h => ih ht.2.2 (lines_carried hP h1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ h1 _ ih => exact fun ht h => ih ht (lines_carried hP h1 ht.1 h _ rfl)

/-- The line allocates no array into one of the registers `A`. -/
def Atom.Clears (A : Nat → Prop) : Atom → Prop
  | .allocS a _ _ => ¬ A a
  | _ => True

/-- A register of `A` that holds an array names the place of a lock. -/
def Regs.Shelved (A : Nat → Prop) (R : Regs) : Prop := ∀ a, A a → R.arr a ≠ none → R.key a = true

/-- An array goes, and with it the name. -/
theorem Regs.Shelved.less (h : R.Shelved A) (b : Nat) : (R.setArr b none).Shelved A := fun a ha h1 => by
  replace h1 : upd R.arr b none a ≠ none := h1
  rw [upd] at h1
  split at h1
  · exact absurd rfl h1
  · rename_i hn
    show (if (R.arr b).isSome = true then upd R.key b false else R.key) a = true
    split
    · exact (if_neg hn).trans (h a ha h1)
    · exact h a ha h1

/-- An array comes into a register that names a place, or into another one. -/
theorem Regs.Shelved.more (h : R.Shelved A) {b : Nat} {ws : List Nat} (hb : A b → R.key b = true) :
    (R.setArr b (some ws)).Shelved A := fun a ha h1 => by
  replace h1 : upd R.arr b (some ws) a ≠ none := h1
  rw [upd] at h1
  split at h1
  · rename_i he
    exact he ▸ hb (he ▸ ha)
  · exact h a ha h1

theorem carried_shelved : Carried (Atom.Clears A) (Regs.Shelved A) := by
  refine ⟨fun {R a ev S} ht hd h => ?_, fun h => h⟩
  cases hd with
  | store h1 => exact h.more fun ha => h _ ha (by rw [h1]; exact nofun)
  | granted => exact h.more fun ha => absurd ha ht
  | refused => exact h.less _
  | free => exact h.less _
  | @more _ _ _ _ hd =>
    cases hd with
    | @lock l n w h1 h2 h3 =>
      cases w with
      | none => exact h
      | some v =>
        intro a ha h4
        replace h4 : upd R.arr l (some [v]) a ≠ none := h4
        rw [upd] at h4
        split at h4
        · rename_i he
          exact he ▸ h3.1.symm
        · exact h a ha h4
    | @unlock l w h1 h2 =>
      cases w with
      | none => exact h
      | some v =>
        intro a ha h4
        replace h4 : upd R.arr l none a ≠ none := h4
        rw [upd] at h4
        split at h4
        · exact absurd rfl h4
        · exact h a ha h4
    | @placed l s w h1 h2 h3 h4 =>
      intro a ha h5
      replace h5 : upd R.arr l (some [0]) a ≠ none := h5
      show upd R.key l true a = true
      rw [upd] at h5 ⊢
      split
      · rfl
      · rename_i hn
        rw [if_neg hn] at h5
        exact h a ha h5
    | notPlaced => exact h.less _
    | @pick l i h1 h2 h3 => exact fun a _ h4 => absurd (h3 a) h4
    | @give l c h1 h2 h3 =>
      intro a ha h4
      refine (if_neg fun he => ?_).trans (h a ha h4)
      subst he
      exact h4 h3
    | _ => exact h
  | _ => exact h

/-- No line gives a context more places than it began with. -/
theorem carried_given : Carried (fun _ => True) (fun R => R.given = []) := by
  refine ⟨fun {R a ev S} _ hd h => ?_, fun h => h⟩
  cases hd with
  | more hd => cases hd <;> first | exact h | rfl
  | _ => exact h

/-- A register that is no handle allocated or freed at this line names what it named. -/
theorem key_else {ws : Option (List Nat)} {a b : Nat} (h : a ≠ b) : (R.setArr b ws).key a = R.key a := by
  cases ws with
  | some => rfl
  | none =>
    show (if (R.arr b).isSome = true then upd R.key b false else R.key) a = _
    split
    · exact if_neg h
    · rfl

/-- Where an array ends whose register names no place, every register names what it named. -/
theorem key_kept {b : Nat} (h : R.key b = false) (a : Nat) : (R.setArr b none).key a = R.key a := by
  by_cases hb : a = b
  · subst hb
    show (if (R.arr a).isSome = true then upd R.key a false else R.key) a = _
    split
    · exact (if_pos rfl).trans h.symm
    · rfl
  · exact key_else (ws := none) hb

end Gabbro.Core.Lang.M0a
