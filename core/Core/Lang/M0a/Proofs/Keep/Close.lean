module

public import Core.Lang.M0a.Proofs.Keep.Gate

/-
  The lines with which a context ends: it gives up the places of the locks it made, and gives back the handles of the
  places it was given.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Register `l` names no place of a lock any more. -/
def Regs.unkey (R : Regs) (l : Nat) : Regs := { R with key := upd R.key l false }

/-- The registers `ls` name no places any more. -/
def Regs.unkeyed (R : Regs) (ls : List Nat) : Regs := ls.foldl Regs.unkey R

/-- What the context does with the places of the locks `ls`. -/
def dropped (w : Nat → Nat) (ls : List Nat) : List Exchange :=
  ls.flatMap fun l => [.lock l (some (w l)), .unlock l none]

/-- No lock is held, and the handles of the locks `ls` name their places. -/
structure Regs.Idle (R : Regs) (ls : List Nat) : Prop where
  mine : ∀ l, R.mine l = none
  key : ∀ l ∈ ls, R.key l = true
  arr : ∀ l ∈ ls, R.arr l = none

section idle

variable {R S : Regs} {k : KCode} {tr : List Exchange} {e : End} {l n : Nat} {ls ms : List Nat}

theorem Regs.Idle.sub (h : R.Idle ls) (hs : ms ⊆ ls) : R.Idle ms :=
  ⟨h.mine, fun l hl => h.key l (hs hl), fun l hl => h.arr l (hs hl)⟩

theorem Regs.Idle.unkey (h : R.Idle ls) (hs : ms ⊆ ls) (hl : l ∉ ms) : (R.unkey l).Idle ms :=
  ⟨h.mine, fun i hi => (if_neg fun he => hl (by rw [← he]; exact hi)).trans (h.key i (hs hi)),
    fun i hi => h.arr i (hs hi)⟩

/-- A place taken and given up is as if it had not been there. -/
theorem drop_back (hm : R.mine l = none) (ha : R.arr l = none) (v : Nat) :
    ((R.took l l (some v)).setArr l none).gave l none = R.unkey l := by
  have h1 : upd (upd R.arr l (some [v])) l none = R.arr := funext fun i => by
    by_cases hi : i = l
    · rw [upd, if_pos hi, hi, ha]
    · rw [upd, if_neg hi, upd, if_neg hi]
  have h2 : upd (upd R.mine l (some l)) l none = R.mine := funext fun i => by
    by_cases hi : i = l
    · rw [upd, if_pos hi, hi, hm]
    · rw [upd, if_neg hi, upd, if_neg hi]
  have h3 : (if (upd R.arr l (some [v]) l).isSome then upd R.key l false else R.key) = upd R.key l false :=
    if_pos (by rw [upd, if_pos rfl]; rfl)
  show ({ R with
    arr := upd (upd R.arr l (some [v])) l none
    key := if (upd R.arr l (some [v]) l).isSome then upd R.key l false else R.key
    mine := upd (upd R.mine l (some l)) l none } : Regs) = _
  rw [h1, h2, h3]
  rfl

/-- What a `lock` of a place that is there finds. -/
theorem lines_take (hk : R.key l = true) (hm : ∀ i, R.mine i = none) : Lines R (.atom (.more (.lock l l) rfl) k) tr e ↔
    ∃ v, v < wordBound ∧ Preface .cut [.lock l (some v)] (Lines (R.took l l (some v)) k) tr e := by
  constructor
  · intro hl
    cases hl with
    | cut => exact ⟨0, word_pos, .inl ⟨List.nil_prefix, rfl⟩⟩
    | atom hd hl =>
      cases hd with
      | more hd =>
      cases hd with
      | @lock _ _ w _ _ hw =>
      cases w with
      | none => exact absurd (hw.1.trans hk) nofun
      | some v => exact ⟨v, hw.2 v rfl, .inr ⟨_, rfl, hl⟩⟩
    | breaks hb =>
      exact hb.elim (fun h => absurd (hm l) h) fun h =>
        absurd (fun i r hi => nomatch (hm i).symm.trans hi) h
  · rintro ⟨v, hv, h⟩
    have hd : (Atom.more (.lock l l) rfl).Does R [.lock l (some v)] (R.took l l (some v)) :=
      Atom.Does.more (.lock (hm l) (fun i r hi => nomatch (hm i).symm.trans hi)
        ⟨hk.symm, fun _ h => by cases h; exact hv⟩)
    rcases h with ⟨h, rfl⟩ | ⟨t, rfl, h⟩
    · rcases List.prefix_cons_iff.mp h with rfl | ⟨t, rfl, h'⟩
      · exact .cut _ _
      · rw [List.prefix_nil.mp h']
        exact .atom hd (.cut _ _)
    · exact .atom hd h

theorem preface_ex {ω α : Type} [Inhabited α] {cut : ω} {l : List Exchange} {P : α → List Exchange → ω → Prop} {o : ω} :
    Preface cut l (fun tr o => ∃ a, P a tr o) tr o ↔ ∃ a, Preface cut l (P a) tr o := by
  constructor
  · rintro (h | ⟨t, rfl, a, h⟩)
    · exact ⟨default, .inl h⟩
    · exact ⟨a, .inr ⟨t, rfl, h⟩⟩
  · rintro ⟨a, h | ⟨t, rfl, h⟩⟩
    · exact .inl h
    · exact .inr ⟨t, rfl, a, h⟩

theorem preface_nil {ω : Type} {cut : ω} {P : List Exchange → ω → Prop} {o : ω} (h : P [] cut) :
    Preface cut [] P tr o ↔ P tr o := by
  constructor
  · rintro (⟨h', rfl⟩ | ⟨t, rfl, h'⟩)
    · rw [List.prefix_nil.mp h']; exact h
    · exact h'
  · exact fun h => .inr ⟨tr, rfl, h⟩

/-- One place is given up. -/
theorem lines_drop (h : R.Idle ls) (hl : l ∈ ls) :
    Lines R (.atom (.more (.lock l l) rfl) (.atom (.free l) (.atom (.more (.unlock l) rfl) k))) tr e ↔
      ∃ v, v < wordBound ∧ Preface .cut [.lock l (some v), .unlock l none] (Lines (R.unkey l) k) tr e := by
  refine (lines_take (h.key l hl) h.mine).trans (exists_congr fun v => and_congr Iff.rfl ?_)
  have ha : (R.took l l (some v)).arr l = some [v] := if_pos rfl
  have h1 : ((R.took l l (some v)).setArr l none).key l = false :=
    (congrFun (if_pos (by rw [ha]; rfl)) l).trans (if_pos rfl)
  have h2 : ((R.took l l (some v)).setArr l none).mine l ≠ none := fun h =>
    nomatch (if_pos rfl : upd R.mine l (some l) l = _).symm.trans h
  have hf : ∀ {tr e}, Lines (R.took l l (some v)) (.atom (.free l) (.atom (.more (.unlock l) rfl) k)) tr e ↔
      Preface .cut [.unlock l none] (Lines (R.unkey l) k) tr e := fun {tr e} => by
    refine (lines_one (ev := []) (.free ha) (fun ev T hd => ?_) (fun hb => ?_) nofun (Nat.zero_le _)).trans
      ((preface_nil (.cut _ _)).trans (lines_one ?_ (fun ev T hd => ?_) (fun hb => ?_) nofun (Nat.le_refl 1)))
    · cases hd
      exact ⟨rfl, rfl⟩
    · exact nomatch ha.symm.trans hb
    · rw [← drop_back (h.mine l) (h.arr l hl) v]
      exact .more (.unlock h2 (w := none) h1)
    · cases hd with
      | more hd =>
      cases hd with
      | @unlock _ w _ hw =>
      cases w with
      | none => exact ⟨rfl, drop_back (h.mine l) (h.arr l hl) v⟩
      | some w => exact nomatch h1.symm.trans hw.1
    · exact hb.elim h2 fun h => h none h1
  exact (preface_iff fun _ _ => hf).trans preface_append

theorem dropped_congr {w w' : Nat → Nat} (h : ∀ l ∈ ls, w l = w' l) : dropped w ls = dropped w' ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [dropped, dropped, List.flatMap_cons, List.flatMap_cons, h l List.mem_cons_self]
    exact congrArg _ (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- The places are given up one after the other. -/
theorem lines_drops : ∀ {ls : List Nat} {R : Regs} {tr : List Exchange} {e : End}, ls.Nodup → R.Idle ls →
    (Lines R (dropAll ls k) tr e ↔ ∃ w : Nat → Nat, (∀ l, w l < wordBound) ∧
      Preface .cut (dropped w ls) (Lines (R.unkeyed ls) k) tr e)
  | [], R, tr, e, _, _ => by
    constructor
    · exact fun h => ⟨fun _ => 0, fun _ => word_pos, (preface_nil (.cut _ _)).mpr h⟩
    · rintro ⟨_, _, h⟩
      exact (preface_nil (.cut _ _)).mp h
  | l :: ls, R, tr, e, hd, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    have ih : ∀ {tr e}, Lines (R.unkey l) (dropAll ls k) tr e ↔ ∃ w : Nat → Nat, (∀ l, w l < wordBound) ∧
        Preface .cut (dropped w ls) (Lines ((R.unkey l).unkeyed ls) k) tr e :=
      lines_drops h2 (h.unkey (List.subset_cons_self _ _) h1)
    refine (lines_drop h List.mem_cons_self).trans ?_
    constructor
    · rintro ⟨v, hv, hp⟩
      obtain ⟨w, hp⟩ := preface_ex.mp ((preface_iff fun _ _ => ih).mp hp)
      have hw : Preface .cut [.lock l (some v), .unlock l none] (fun tr e => (∀ l, w l < wordBound) ∧
          Preface .cut (dropped w ls) (Lines ((R.unkey l).unkeyed ls) k) tr e) tr e := hp
      by_cases hb : ∀ l, w l < wordBound
      · refine ⟨upd w l v, fun i => ?_, ?_⟩
        · rw [upd]
          split
          · exact hv
          · exact hb i
        · have hp := preface_append.mp ((preface_iff fun _ _ => and_iff_right hb).mp hw)
          rw [dropped, List.flatMap_cons, show upd w l v l = v from if_pos rfl]
          rw [dropped_congr (w' := upd w l v) fun i hi => (if_neg fun he => h1 (by rw [← he]; exact hi)).symm] at hp
          exact hp
      · refine ⟨fun _ => v, fun _ => hv, ?_⟩
        rcases hw with ⟨h, rfl⟩ | ⟨_, _, h, _⟩
        · exact .inl ⟨h.trans (List.prefix_append _ _), rfl⟩
        · exact absurd h hb
    · rintro ⟨w, hw, hp⟩
      refine ⟨w l, hw l, (preface_iff fun _ _ => ih).mpr (preface_ex.mpr ⟨w, ?_⟩)⟩
      exact (preface_iff fun _ _ => and_iff_right hw).mpr (preface_append.mpr hp)

/-- The handles are given back one after the other, and the context stops. -/
theorem lines_gives : ∀ {ls : List Nat} {R : Regs} {tr : List Exchange} {e : End}, ls.Nodup → R.Idle ls →
    (Lines R (giveAll n ls (.atom .stop .done)) tr e ↔ Preface .cut (ls.map .back) (fun tr e => tr = [] ∧
      (e = .ret ∨ e = .cut)) tr e)
  | [], R, tr, e, _, _ => by
    refine Iff.trans ?_ (preface_nil (P := fun tr (e : End) => tr = [] ∧ (e = .ret ∨ e = .cut)) ⟨rfl, .inr rfl⟩).symm
    constructor
    · intro h
      cases h with
      | cut => exact ⟨rfl, .inr rfl⟩
      | stop => exact ⟨rfl, .inl rfl⟩
      | atom hd => cases hd
      | breaks hb => exact hb.elim
    · rintro ⟨rfl, rfl | rfl⟩
      · exact .stop _ _
      · exact .cut _ _
  | l :: ls, R, tr, e, hd, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hd
    have h3 := h.unkey (List.subset_cons_self _ _) h1
    have hk := h.key l List.mem_cons_self
    refine (lines_one (ev := [.back l]) (.more (.give hk (h.mine l) (h.arr l List.mem_cons_self))) (fun ev T hd => ?_)
      (fun hb => ?_) nofun (Nat.le_refl 1)).trans ((preface_iff fun _ _ => lines_gives (R := R.back l) h2
        ⟨h3.mine, h3.key, h3.arr⟩).trans preface_append)
    · cases hd with
      | more hd => cases hd; exact ⟨rfl, rfl⟩
    · rcases hb with hb | hb | hb
      · exact nomatch hk.symm.trans hb
      · exact hb (h.mine l)
      · exact hb (h.arr l List.mem_cons_self)

theorem Regs.Idle.unkeyed : ∀ {ls : List Nat} {R : Regs}, R.Idle (ls ++ ms) → (ls ++ ms).Nodup → (R.unkeyed ls).Idle ms
  | [], _, h, _ => h
  | _ :: _, _, h, hd => (h.unkey (List.subset_cons_self _ _)
    (List.nodup_cons.mp hd).1).unkeyed (List.nodup_cons.mp hd).2

variable {num : Numbers}

/-- The lines of the end, from registers without a lock that is held. -/
theorem lines_close (hn : (num.drops ++ num.backs).Nodup) (h : R.Idle (num.drops ++ num.backs)) :
    Lines R (num.close n) tr e ↔ ∃ w : Nat → Nat, (∀ l, w l < wordBound) ∧
      (tr <+: num.closing w ∧ e = .cut ∨ tr = num.closing w ∧ e = .ret) := by
  refine (lines_drops (List.nodup_append.mp hn).1 (h.sub (List.subset_append_left _ _))).trans
    (exists_congr fun w => and_congr Iff.rfl ?_)
  have hb : ∀ {tr e}, Lines (R.unkeyed num.drops) (match num.backs with
      | [] => .atom .stop .done
      | l :: ls => .set n (.lit 0) (giveAll n (l :: ls) (.atom .stop .done))) tr e ↔
      Preface .cut (num.backs.map .back) (fun tr e => tr = [] ∧ (e = .ret ∨ e = .cut)) tr e := fun {tr e} => by
    have h1 := h.unkeyed hn
    have h2 := (List.nodup_append.mp hn).2.1
    generalize R.unkeyed num.drops = S at h1
    cases hc : num.backs with
    | nil => exact lines_gives (n := n) (ls := []) .nil ⟨h1.mine, nofun, nofun⟩
    | cons l ls =>
      rw [hc] at h1 h2
      exact (onto_set S n (.lit 0) _ tr e).trans (lines_gives h2 ⟨h1.mine, h1.key, h1.arr⟩)
  refine ((preface_iff fun _ _ => hb).trans preface_append).trans ?_
  show Preface .cut (num.closing w) _ tr e ↔ _
  constructor
  · rintro (h | ⟨t, rfl, rfl, rfl | rfl⟩)
    · exact .inl h
    · exact .inr ⟨List.append_nil _, rfl⟩
    · exact .inl ⟨by rw [List.append_nil]; exact List.prefix_refl _, rfl⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · exact .inl h
    · exact .inr ⟨[], (List.append_nil _).symm, rfl, .inl rfl⟩

end idle

variable {num : Numbers} {vs : Homes} {n : Nat} {s : Vals} {R : Regs}

/-- Where no lock is held the places the context has are as at its start. -/
theorem Fit.idle (h : Fit num vs n s R) (hs : s.cells = []) : R.Idle num.locks := by
  have hv : vs.cells = [] := h.hold.cells.symm.trans hs
  refine ⟨fun l => ?_, h.keys.key, fun l hl => ?_⟩
  · rw [h.keys.mine, if_neg (by rw [hv]; exact List.not_mem_nil)]
  · have := h.keys.here l hl
    rwa [if_neg (by rw [hv]; exact List.not_mem_nil)] at this

theorem keeps_ret (hn : num.Small) : Keeps num .ret := by
  intro vs n s R hf hs
  have hi := (hf.idle (Classical.not_not.mp hs.ok)).sub hn.ends
  constructor
  · intro tr o h
    cases h with
    | cut => exact ⟨_, .cut _ _, trivial⟩
    | wrong h => exact absurd h hs.ok
    | ret _ hw => exact ⟨_, (lines_close hn.once hi).mpr ⟨_, hw, .inr ⟨rfl, rfl⟩⟩, trivial⟩
    | retCut _ hw h => exact ⟨_, (lines_close hn.once hi).mpr ⟨_, hw, .inl ⟨h, rfl⟩⟩, trivial⟩
  · intro tr e h
    obtain ⟨w, hw, ⟨h1, rfl⟩ | ⟨rfl, rfl⟩⟩ := (lines_close hn.once hi).mp h
    · exact ⟨_, .retCut _ hw h1, trivial⟩
    · exact ⟨_, .ret _ hw, trivial⟩

end Gabbro.Core.Lang.M0a
