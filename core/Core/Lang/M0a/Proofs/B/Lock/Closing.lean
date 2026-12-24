module

public import Core.Lang.M0a.Proofs.B.Lock.Own
public import Core.Lang.M0a.Proofs.Keep.Close

/-
  The lines with which a context ends have what they need, and leave nothing behind.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers} {d : Decls} {M n : Nat} {me : Ctx} {E : Regs → Prop} {k : KCode} {R : Regs}

theorem room_bare (ha : ∀ a, R.arr a = none) (hr : wholePages n ≤ M) : RoomFor M R n := fun l _ => by
  have h0 : ∀ l : List Nat, R.pages l = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Regs.pages] at ih ⊢
      rw [List.map_cons, List.sum_cons, ih, ha]
      exact wholePages_zero
  rw [h0, Nat.zero_add]
  exact hr

theorem fine_drops (hm : me = 0) (hr : wholePages 1 ≤ M) : ∀ {ls : List Nat} {R : Regs}, ls.Nodup → R.Idle ls →
    (∀ a, R.arr a = none) → Fine (InHand M me) E (R.unkeyed ls) k → Fine (InHand M me) E R (dropAll ls k)
  | [], _, _, _, _, h => h
  | l :: ls, R, hd, hi, ha, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    have hk := hi.key l List.mem_cons_self
    refine fine_atom ⟨fun _ => room_bare ha hr, .inl hk⟩ fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd with
    | @lock _ _ w _ _ hw =>
    cases w with
    | none => exact absurd (hw.1.trans hk) nofun
    | some v =>
    refine fine_atom (fun _ => ⟨hm, fun h => nomatch (if_pos rfl).symm.trans h⟩) fun ev S hd => ?_
    cases hd
    refine fine_atom (.inr (.inl hm)) fun ev S hd => ?_
    have hk1 : ((R.took l l (some v)).setArr l none).key l = false :=
      (congrFun (if_pos (by rw [show (R.took l l (some v)).arr l = some [v] from if_pos rfl]; rfl))
        l).trans (if_pos rfl)
    cases hd with
    | more hd =>
    cases hd with
    | @unlock _ w _ hw =>
    cases w with
    | some w => exact nomatch hk1.symm.trans hw.1
    | none =>
    rw [drop_back (hi.mine l) (ha l)]
    exact fine_drops hm hr h2 (hi.unkey (List.subset_cons_self _ _) h1) ha h

theorem unkeyed_key : ∀ {ls : List Nat} {R : Regs} {l : Nat}, (R.unkeyed ls).key l = true → R.key l = true ∧ l ∉ ls
  | [], _, _, h => ⟨h, List.not_mem_nil⟩
  | i :: ls, R, l, h => by
    obtain ⟨h1, h2⟩ := unkeyed_key (ls := ls) (R := R.unkey i) h
    by_cases hl : l = i
    · exact nomatch (if_pos hl : upd R.key i false l = _).symm.trans h1
    · exact ⟨(if_neg hl : upd R.key i false l = _).symm.trans h1, fun hm => (List.mem_cons.mp hm).elim hl h2⟩

theorem fine_gives (hm : me ≠ 0) : ∀ {ls : List Nat} {R : Regs}, R.num n = 0 → (∀ l, R.mine l = none) →
    (∀ a, R.arr a = none) → Fine (InHand M me) E R (giveAll n ls (.atom .stop .done))
  | [], _, _, h1, h2 => fine_atom ⟨h2, h1, fun h => absurd h hm⟩ nofun
  | _ :: _, _, h0, h1, h2 => fine_atom ⟨h0, hm⟩ fun ev S hd => by
    cases hd with
    | more hd => cases hd; exact fine_gives hm h0 h1 h2

theorem fine_close (hs : num.At me) (hn : (num.drops ++ num.backs).Nodup) (hi : R.Idle (num.drops ++ num.backs))
    (ha : ∀ a, R.arr a = none) (hk : ∀ l, R.key l = true → l ∈ num.locks)
    (hr : num.drops ≠ [] → wholePages 1 ≤ M) : Fine (InHand M me) E R (num.close n) := by
  have hu : ∀ {ls : List Nat} {R : Regs}, (R.unkeyed ls).arr = R.arr ∧ (R.unkeyed ls).mine = R.mine := by
    intro ls
    induction ls with
    | nil => exact ⟨rfl, rfl⟩
    | cons l ls ih => exact ih (R := Regs.unkey _ l)
  have hb : ∀ {S : Regs}, S.arr = R.arr → S.mine = R.mine → (me = 0 → ∀ l, S.key l = false) → Fine (InHand M me)
    E S (match num.backs with
      | [] => .atom .stop .done
      | l :: ls => .set n (.lit 0) (giveAll n (l :: ls) (.atom .stop .done))) := fun {S} h1 h2 h3 => by
    split
    · exact fine_atom ⟨fun a => by rw [h1]; exact ha a, fun l => by rw [h2]; exact hi.mine l, h3⟩ nofun
    · rename_i l ls he
      exact fine_set (fine_gives (hs.backs (by rw [he]; exact nofun)) (set_val _ word_pos)
        (fun l => by rw [show (S.set n _).mine = S.mine from rfl, h2]; exact hi.mine l)
        fun a => by rw [show (S.set n _).arr = S.arr from rfl, h1]; exact ha a)
  rw [Numbers.close]
  by_cases h0 : num.drops = []
  · rw [h0]
    exact hb rfl rfl fun h l => Bool.eq_false_iff.mpr fun hl => by
      have := hs.all h (hk l hl)
      rw [h0] at this
      cases this
  · exact fine_drops (hs.drops h0) (hr h0) (List.nodup_append.mp hn).1 (hi.sub (List.subset_append_left _ _)) ha
      (hb hu.1 hu.2 fun h l => Bool.eq_false_iff.mpr fun hl =>
        (unkeyed_key hl).2 (hs.all h (hk l (unkeyed_key hl).1)))

theorem owned_ret (hn : num.Small) (hs : num.At me) : Owned d num me .ret := by
  intro p ps s ms vs n R hc hp hf ho
  rw [Body.check] at hc
  obtain ⟨_, h1, _⟩ := bind_ok hc
  have h1 := need_ok h1
  refine fine_close hs hn.once ((hf.idle ?_).sub hn.ends) (ho.bare hp h1) hf.keys.only fun h0 => ?_
  · obtain ⟨_, hp⟩ := hp
    exact hp.vars.unheld h1
  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ h0
    have h2 := List.length_pos_of_mem (hn.ends (List.mem_append_left _ hl))
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ h2) (Nat.le_add_left _ _)

end Gabbro.Core.Lang.M0a
