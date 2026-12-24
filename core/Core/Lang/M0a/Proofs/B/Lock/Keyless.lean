module

public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Decls.Tame

/-
  A run of lines without the forms of locks names no place of a lock and holds no lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- No register names the place of a lock, and no lock is held. -/
def Regs.Keyless (R : Regs) : Prop := (∀ l, R.key l = false) ∧ ∀ l, R.mine l = none

theorem Regs.New.keyless {R : Regs} {gs : List Nat} (h : R.New gs) : R.Keyless := ⟨h.key, h.mine⟩

variable {R S : Regs} {k : KCode} {tr ev : List Exchange} {a : Atom} {e : End}

theorem Regs.Keyless.arr (h : R.Keyless) (b : Nat) : ∀ ws : Option (List Nat), (R.setArr b ws).Keyless
  | some _ => h
  | none => ⟨fun l => by
    show (if (R.arr b).isSome = true then upd R.key b false else R.key) l = false
    split
    · rw [upd]
      split
      · rfl
      · exact h.1 l
    · exact h.1 l, h.2⟩

theorem does_keyless (ht : a.Tame) (hd : a.Does R ev S) (h : R.Keyless) : S.Keyless := by
  cases hd with
  | granted => exact h
  | refused => exact h.arr _ none
  | free => exact h.arr _ none
  | @more _ _ on _ hd =>
    cases hd with
    | started | notStarted | join | mark | require => exact h
    | lock | unlock | placed | notPlaced | share | pick | give => exact ht.elim
  | _ => exact h

theorem KCode.Tame.branch {x e : KCode} {n : Nat} (hx : x.Tame) (he : e.Tame) : (if n = 0 then e else x).Tame := by
  split
  · exact he
  · exact hx

theorem lines_keyless (hl : Lines R k tr e) : k.Tame → R.Keyless → ∀ S, e = .fin S → S.Keyless := by
  induction hl with
  | cut | stop | breaks => exact fun _ _ => nofun
  | done => exact fun _ h _ he => by cases he; exact h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_keyless ht.1 hd h)
  | cond _ _ ih1 ih2 => exact fun ht h => ih2 ht.2 (ih1 (.branch ht.1 trivial) h _ rfl)
  | alt _ _ ih1 ih2 => exact fun ht h => ih2 ht.2.2 (ih1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ _ _ ih1 ih2 => exact fun ht h => ih2 ht (ih1 ht.1 h _ rfl)
  | condStop _ hs _ | altStop _ hs _ | loopStop _ _ hs _ => exact fun _ _ _ he => by rw [he] at hs; exact hs.elim
  | loopEnd _ _ ih => exact fun ht h => ih ht.2 h

theorem Spot.keyless (hs : Spot R k tr a S) : k.Tame → R.Keyless → S.Keyless := by
  induction hs with
  | here => exact fun _ h => h
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht h => ih ht.2 (does_keyless ht.1 hd h)
  | condIn _ ih => exact fun ht h => ih (.branch ht.1 trivial) h
  | altIn _ ih => exact fun ht h => ih (.branch ht.1 ht.2.1) h
  | loopPast _ _ ih => exact fun ht h => ih ht.2 h
  | loopIn _ _ ih => exact fun ht h => ih ht.1 h
  | condPast h1 _ ih => exact fun ht h => ih ht.2 (lines_keyless h1 (.branch ht.1 trivial) h _ rfl)
  | altPast h1 _ ih => exact fun ht h => ih ht.2.2 (lines_keyless h1 (.branch ht.1 ht.2.1) h _ rfl)
  | loopPass _ h1 _ ih => exact fun ht h => ih ht (lines_keyless h1 ht.1 h _ rfl)

theorem does_handless (ht : a.Tame) (hd : a.Does R ev S) (l x : Nat) : .hand l x ∉ ev := by
  intro h
  cases hd with
  | @more _ _ on _ hd =>
    cases hd with
    | share => exact ht
    | pick => cases h
    | _ => exact absurd (List.mem_singleton.mp h) nofun
  | load | store | free | present | payload | assert => cases h
  | _ => exact absurd (List.mem_singleton.mp h) nofun

/-- Such lines hand no place of a lock to another context. -/
theorem lines_handless (hl : Lines R k tr e) : k.Tame → ∀ l x, .hand l x ∉ tr := by
  induction hl with
  | cut | done | stop | breaks => exact fun _ _ _ => nofun
  | set _ ih => exact ih
  | atom hd _ ih => exact fun ht l x h => (List.mem_append.mp h).elim (does_handless ht.1 hd l x) (ih ht.2 l x)
  | cond _ _ ih1 ih2 =>
    exact fun ht l x h => (List.mem_append.mp h).elim (ih1 (.branch ht.1 trivial) l x) (ih2 ht.2 l x)
  | condStop _ _ ih => exact fun ht => ih (.branch ht.1 trivial)
  | alt _ _ ih1 ih2 =>
    exact fun ht l x h => (List.mem_append.mp h).elim (ih1 (.branch ht.1 ht.2.1) l x) (ih2 ht.2.2 l x)
  | altStop _ _ ih => exact fun ht => ih (.branch ht.1 ht.2.1)
  | loopEnd _ _ ih => exact fun ht => ih ht.2
  | loopPass _ _ _ ih1 ih2 => exact fun ht l x h => (List.mem_append.mp h).elim (ih1 ht.1 l x) (ih2 ht l x)
  | loopStop _ _ _ ih => exact fun ht => ih ht.1

theorem Spot.handless (hs : Spot R k tr a S) (ht : k.Tame) (l x : Nat) : .hand l x ∉ tr := by
  intro h
  exact lines_handless (hs.on (ev := []) (e := .cut) trivial fun _ => .cut _ _) ht l x (List.mem_append_left _ h)

end Gabbro.Core.Lang.M0a
