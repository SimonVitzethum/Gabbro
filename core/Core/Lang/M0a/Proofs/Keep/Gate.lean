module

public import Core.Lang.M0a.Proofs.Keep.Blocks
public import Core.Lang.M0a.Proofs.Keep.App

/-
  A start and a lock, in the source and in the lines, in terms of the runs of their parts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The numbers are words, and a context hands over only places it has, and at its end lets go of each of them once. -/
structure Numbers.Small (num : Numbers) : Prop where
  word : ∀ x, num x < wordBound
  gifts : ∀ c, ∀ l ∈ num.gifts c, l ∈ num.locks
  ends : num.drops ++ num.backs ⊆ num.locks
  once : (num.drops ++ num.backs).Nodup

section list

variable {ω : Type} {cut : ω} {l m : List Exchange} {P Q : List Exchange → ω → Prop} {tr : List Exchange} {o : ω}

/-- Watched up to one of the exchanges `l`, or all of them and then a run of `P`. -/
def Preface (cut : ω) (l : List Exchange) (P : List Exchange → ω → Prop) (tr : List Exchange) (o : ω) : Prop :=
  (tr <+: l ∧ o = cut) ∨ ∃ t, tr = l ++ t ∧ P t o

theorem preface_iff (h : ∀ tr o, P tr o ↔ Q tr o) : Preface cut l P tr o ↔ Preface cut l Q tr o :=
  or_congr Iff.rfl (exists_congr fun _ => and_congr Iff.rfl (h _ _))

theorem preface_append : Preface cut l (Preface cut m P) tr o ↔ Preface cut (l ++ m) P tr o := by
  constructor
  · rintro (⟨h, rfl⟩ | ⟨t, rfl, ⟨h, rfl⟩ | ⟨t, rfl, h⟩⟩)
    · exact .inl ⟨h.trans (List.prefix_append _ _), rfl⟩
    · exact .inl ⟨(List.prefix_append_right_inj l).mpr h, rfl⟩
    · exact .inr ⟨t, (List.append_assoc ..).symm, h⟩
  · rintro (⟨h, rfl⟩ | ⟨t, rfl, h⟩)
    · by_cases hl : tr.length ≤ l.length
      · exact .inl ⟨List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl, rfl⟩
      · obtain ⟨t, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append l m) h (Nat.le_of_not_le hl)
        exact .inr ⟨t, rfl, .inl ⟨(List.prefix_append_right_inj l).mp h, rfl⟩⟩
    · exact .inr ⟨m ++ t, List.append_assoc .., .inr ⟨t, rfl, h⟩⟩

theorem preface_or : Preface cut l (fun tr o => P tr o ∨ Q tr o) tr o ↔ Preface cut l P tr o ∨ Preface cut l Q tr o :=
    by
  constructor
  · rintro (h | ⟨t, h, h' | h'⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨t, h, h'⟩)
    · exact .inr (.inr ⟨t, h, h'⟩)
  · rintro ((h | ⟨t, h, h'⟩) | (h | ⟨t, h, h'⟩))
    · exact .inl h
    · exact .inr ⟨t, h, .inl h'⟩
    · exact .inl h
    · exact .inr ⟨t, h, .inr h'⟩

theorem pre_preface {x : Exchange} (h0 : P [] cut) : Pre cut x P tr o ↔ Preface cut [x] P tr o := by
  constructor
  · rintro (⟨rfl, rfl⟩ | h)
    · exact .inl ⟨List.nil_prefix, rfl⟩
    · exact .inr h
  · rintro (⟨h, rfl⟩ | ⟨t, rfl, h⟩)
    · rcases List.prefix_cons_iff.mp h with rfl | ⟨t, rfl, h'⟩
      · exact .inl ⟨rfl, rfl⟩
      · rw [List.prefix_nil.mp h']
        exact .inr ⟨[], rfl, h0⟩
    · exact .inr ⟨t, rfl, h⟩

end list

theorem Both.preface {P : List Exchange → Outcome → Prop} {Q : List Exchange → End → Prop} {J : Vals → Regs → Prop}
    {s : Vals} (h : Both P Q J) (l : List Exchange) : Both (Preface (.cut s) l P) (Preface .cut l Q) J := by
  constructor
  · rintro tr o (⟨h', rfl⟩ | ⟨t, rfl, h'⟩)
    · exact ⟨.cut, .inl ⟨h', rfl⟩, trivial⟩
    · obtain ⟨e, h1, h2⟩ := h.there t o h'
      exact ⟨e, .inr ⟨t, rfl, h1⟩, h2⟩
  · rintro tr e (⟨h', rfl⟩ | ⟨t, rfl, h'⟩)
    · exact ⟨.cut _, .inl ⟨h', rfl⟩, trivial⟩
    · obtain ⟨o, h1, h2⟩ := h.back t e h'
      exact ⟨o, .inr ⟨t, rfl, h1⟩, h2⟩

section lines

variable {num : Numbers} {vs : Homes} {R S : Regs} {k : KCode} {tr : List Exchange} {o : End} {n c : Nat}

/-- A line with one outcome, which breaks nothing. -/
theorem lines_one {a : Atom} {ev : List Exchange} (h : a.Does R ev S) (h1 : ∀ ev' T, a.Does R ev' T → ev' = ev ∧ T = S)
    (h2 : ¬ a.Breaks R) (h3 : a ≠ .stop) (he : ev.length ≤ 1) :
    Lines R (.atom a k) tr o ↔ Preface .cut ev (Lines S k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨List.nil_prefix, rfl⟩
    | stop => exact absurd rfl h3
    | atom hd hl =>
      obtain ⟨rfl, rfl⟩ := h1 _ _ hd
      exact .inr ⟨_, rfl, hl⟩
    | breaks hb => exact absurd hb h2
  · rintro (⟨hp, rfl⟩ | ⟨t, rfl, hl⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with he | he
      · rw [List.length_eq_zero_iff.mp he] at hp
        rw [List.prefix_nil.mp hp]
        exact .cut _ _
      · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp he
        rcases List.prefix_cons_iff.mp hp with rfl | ⟨t, rfl, hp'⟩
        · exact .cut _ _
        · rw [List.prefix_nil.mp hp']
          exact .atom (ev := [x]) h (.cut _ _)
    · exact .atom h hl

theorem lines_shares {k : KCode} : ∀ {ls : List Nat}, (∀ l ∈ ls, R.key l = true) → ∀ {tr : List Exchange} {o : End},
    Lines R ((shareAll n ls).app k) tr o ↔ Preface .cut (ls.map (Exchange.hand · (R.num n))) (Lines R k) tr o
  | [], _, tr, o => by
    constructor
    · exact fun h => .inr ⟨tr, rfl, h⟩
    · rintro (⟨h, rfl⟩ | ⟨t, rfl, h⟩)
      · rw [List.prefix_nil.mp h]
        exact .cut _ _
      · exact h
  | l :: ls, h, tr, o => by
    have hl := h l List.mem_cons_self
    refine (lines_one (ev := [.hand l (R.num n)]) (.more (.share hl)) (fun ev T hd => ?_) (fun hb => ?_) nofun
      (Nat.le_refl 1)).trans ((preface_iff fun tr o => lines_shares fun l hl => h l (List.mem_cons_of_mem _ hl)).trans
        preface_append)
    · cases hd with
      | more hd => cases hd; exact ⟨rfl, rfl⟩
    · exact absurd (hl.symm.trans hb) nofun

/-- The gate taken and given back. -/
theorem gate_back (h : R.mine 0 = none) (r v : Nat) : ((R.took 0 0 none).set r v).gave 0 none = R.set r v := by
  have : upd (upd R.mine 0 (some 0)) 0 none = R.mine := funext fun l => by
    by_cases hl : l = 0
    · rw [upd, if_pos hl, hl, h]
    · rw [upd, if_neg hl, upd, if_neg hl]
  show ({ R.set r v with mine := upd (upd R.mine 0 (some 0)) 0 none } : Regs) = _
  rw [this]
  rfl

/-- The lines of a start, from registers that hold no lock where places are handed over. -/
theorem lines_begin {h : (Extra.spawn (n + 1) n 0).on = true} (hc : R.num n = c) (hk : Keys num vs R)
    (hg : ∀ l ∈ num.gifts c, l ∈ num.locks) (hv : num.gifts c = [] ∨ vs.cells = []) :
    Lines R (spawnLines num c n h k) tr o ↔ Preface .cut (num.began c true) (Lines (R.set (n + 1) 1) k) tr o ∨
      Preface .cut (num.began c false) (Lines (R.set (n + 1) 0) k) tr o := by
  have lines_spawn : ∀ {T : Regs} {m : KCode} {tr : List Exchange} {o : End}, T.num n = c →
      (Lines T (.atom (.more (.spawn (n + 1) n 0) h) m) tr o ↔
        Preface .cut [.start c true] (Lines (T.set (n + 1) 1) m) tr o ∨
          Preface .cut [.start c false] (Lines (T.set (n + 1) 0) m) tr o) := by
    intro T m tr o hc
    rw [← pre_preface (.cut _ _), ← pre_preface (.cut _ _)]
    constructor
    · intro hl
      cases hl with
      | cut => exact .inl (.inl ⟨rfl, rfl⟩)
      | atom hd hl =>
        cases hd with
        | more hd =>
          cases hd with
          | started => exact .inl (.inr ⟨_, by rw [hc]; rfl, hl⟩)
          | notStarted => exact .inr (.inr ⟨_, by rw [hc]; rfl, hl⟩)
      | breaks hb => exact hb.elim
    · subst hc
      rintro ((⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩) | (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩))
      · exact .cut _ _
      · exact .atom (.more .started) hl
      · exact .cut _ _
      · exact .atom (.more .notStarted) hl
  cases he : num.gifts c with
  | nil =>
    rw [spawnLines, Numbers.began, Numbers.began, he]
    exact lines_spawn hc
  | cons l ls =>
    rw [spawnLines, Numbers.began, Numbers.began, he]
    dsimp only
    rw [he] at hg hv
    have hv : vs.cells = [] := hv.resolve_left nofun
    have hm : ∀ l, R.mine l = none := fun l => by
      rw [hk.mine, if_neg (by rw [hv]; exact List.not_mem_nil)]
    have f0 : R.Finds 0 none := ⟨hk.gate.symm, fun _ h => nomatch h⟩
    have h1 := lines_one (k := .atom (.more (.spawn (n + 1) n 0) h) (.cond (n + 1) (shareAll n (l :: ls).reverse)
        (.atom (.more (.unlock 0) rfl) k))) (tr := tr) (o := o) (a := .more (.lock 0 0) rfl) (R := R)
        (.more (.lock (hm 0) (fun k r h => absurd ((hm k).symm.trans h) nofun) f0)) (fun ev T hd => by
          cases hd with
          | more hd =>
            cases hd with
            | @lock _ _ w _ _ hw =>
              cases w with
              | none => exact ⟨rfl, rfl⟩
              | some w => exact absurd (hw.1.trans hk.gate) nofun)
        (fun hb => hb.elim (fun h => h (hm 0)) fun h => h fun k r h => absurd ((hm k).symm.trans h) nofun) nofun
        (Nat.le_refl 1)
    let T := R.took 0 0 none
    have rest : ∀ v : Nat, ∀ {tr o}, Lines (T.set (n + 1) v) (.atom (.more (.unlock 0) rfl) k) tr o ↔
        Preface .cut [.unlock 0 none] (Lines (R.set (n + 1) v) k) tr o := by
      intro v tr o
      have he : (T.set (n + 1) v).gave 0 none = R.set (n + 1) v := gate_back (hm 0) _ _
      have h0 : (T.set (n + 1) v).mine 0 ≠ none := fun h =>
        nomatch (if_pos rfl : upd R.mine 0 (some 0) 0 = _).symm.trans h
      refine lines_one (S := R.set (n + 1) v) (he ▸ .more (.unlock h0 (w := none) hk.gate)) (fun ev S hd => ?_)
        (fun hb => ?_) nofun (Nat.le_refl 1)
      · cases hd with
        | more hd =>
          cases hd with
          | @unlock _ w _ hw =>
            cases w with
            | none => exact ⟨rfl, he⟩
            | some w => exact absurd (hw.1.symm.trans hk.gate) nofun
      · exact hb.elim h0 fun h => h none hk.gate
    have hn : ∀ v, (T.set (n + 1) v).num n = c := fun v => (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans hc
    have on : ∀ {tr o}, Lines (T.set (n + 1) 1) (.cond (n + 1) (shareAll n (l :: ls).reverse)
        (.atom (.more (.unlock 0) rfl) k)) tr o ↔ Preface .cut ((l :: ls).reverse.map (Exchange.hand · c) ++
          [.unlock 0 none]) (Lines (R.set (n + 1) 1) k) tr o := by
      intro tr o
      have hz : (T.set (n + 1) 1).num (n + 1) ≠ 0 := set_true_ne T (n + 1)
      rw [lines_cond, if_neg hz, ← lines_app, lines_shares (R := T.set (n + 1) 1) fun l hl =>
        hk.key l (hg l (List.mem_reverse.mp hl)), hn]
      exact (preface_iff fun _ _ => rest 1).trans preface_append
    have off : ∀ {tr o}, Lines (T.set (n + 1) 0) (.cond (n + 1) (shareAll n (l :: ls).reverse)
        (.atom (.more (.unlock 0) rfl) k)) tr o ↔ Preface .cut [.unlock 0 none] (Lines (R.set (n + 1) 0) k) tr o :=
      fun {tr o} => (onto_skip (set_false_eq T (n + 1)) _ _ tr o).trans (rest 0)
    refine h1.trans ((preface_iff fun tr o => (lines_spawn (T := T) hc).trans (or_congr
      ((preface_iff fun _ _ => on).trans preface_append) ((preface_iff fun _ _ => off).trans preface_append))).trans ?_)
    exact preface_or.trans (or_congr preface_append preface_append)

end lines

end Gabbro.Core.Lang.M0a
