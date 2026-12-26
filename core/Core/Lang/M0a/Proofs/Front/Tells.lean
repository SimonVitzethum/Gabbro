module

public import Core.Lang.M0a.Proofs.B.Lock.Closing

/-
  What the first lines of a context do from any registers: at each line what a run of an accepted text has in hand, the
  exchanges, and the registers behind them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {G : Atom → Regs → Prop} {Q Q' : List Exchange → End → Prop} {R S : Regs} {k x m : KCode} {a : Atom} {n M :
    Nat}
  {me : Ctx}

/-- At every line a run comes to `G` holds, and `Q` of every run. -/
structure Tells (G : Atom → Regs → Prop) (Q : List Exchange → End → Prop) (R : Regs) (k : KCode) : Prop where
  at_ : ∀ {tr a S}, Spot R k tr a S → G a S
  runs : ∀ {tr e}, Lines R k tr e → Q tr e

theorem Tells.mono (h : Tells G Q R k) (hq : ∀ tr e, Q tr e → Q' tr e) : Tells G Q' R k :=
    ⟨h.at_, fun hl => hq _ _ (h.runs hl)⟩

theorem tells_set {r : Nat} {v : KExpr} (h : Tells G Q (R.set r (v.val R)) k) : Tells G Q R (.set r v k) :=
  ⟨fun hl => by cases hl with | set hl => exact h.at_ hl, fun hl => h.runs ((onto_set R r v k _ _).mp hl)⟩

theorem tells_atom (hs : a ≠ .stop) (ha : G a R) (hb : ¬ a.Breaks R) (hc : Q [] .cut)
    (h : ∀ ev S, a.Does R ev S → Tells G (fun t e => Q (ev ++ t) e) S k) : Tells G Q R (.atom a k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | here => exact ha
    | atom hd hl => exact (h _ _ hd).at_ hl
  · intro tr e hl
    cases hl with
    | cut => exact hc
    | stop => exact absurd rfl hs
    | atom hd hl => exact (h _ _ hd).runs hl
    | breaks h => exact absurd h hb

theorem tells_past {r : Nat} (h0 : R.num r = 0) (h : Tells G Q R k) : Tells G Q R (.cond r x k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | condIn hl =>
      rw [if_pos h0] at hl
      cases hl
    | condPast h1 hl =>
      rw [if_pos h0] at h1
      cases h1
      exact h.at_ hl
  · intro tr e hl
    cases hl with
    | cut => exact h.runs (.cut _ _)
    | cond h1 hl =>
      rw [if_pos h0] at h1
      cases h1
      exact h.runs hl
    | condStop h1 h2 =>
      rw [if_pos h0] at h1
      cases h1 with
      | cut => exact h.runs (.cut _ _)
      | done => exact h2.elim

theorem tells_in {r : Nat} (h0 : R.num r ≠ 0) (h : Tells G (fun t e => e.stops ∧ Q t e) R x) :
    Tells G Q R (.cond r x k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | condIn hl =>
      rw [if_neg h0] at hl
      exact h.at_ hl
    | condPast h1 hl =>
      rw [if_neg h0] at h1
      exact (h.runs h1).1.elim
  · intro tr e hl
    cases hl with
    | cut => exact (h.runs (.cut _ _)).2
    | cond h1 hl =>
      rw [if_neg h0] at h1
      exact (h.runs h1).1.elim
    | condStop h1 h2 =>
      rw [if_neg h0] at h1
      exact (h.runs h1).2

/-- The registers of a context that has the places of the locks `ks` and nothing else in hand. -/
structure Regs.Ready (R : Regs) (ks : List Nat) : Prop where
  words : R.Words
  bare : ∀ a, R.arr a = none
  mine : ∀ l, R.mine l = none
  key : ∀ l, R.key l = true ↔ l ∈ ks

/-- The registers of a new start: any words, no array and no lock, and the handles of the places of the locks `gs`
    given to the context. -/
structure Regs.New (R : Regs) (gs : List Nat := []) : Prop where
  words : R.Words
  bare : ∀ a, R.arr a = none
  key : ∀ l, R.key l = false
  mine : ∀ l, R.mine l = none
  given : R.given = gs

namespace Regs.Ready

variable {ks : List Nat} {l : Nat}

theorem of (hn : ∀ r, R.num r < wordBound) (hm : ∀ m w, R.msg m = some w → w < wordBound) (ha : ∀ a, R.arr a = none)
    (hl : ∀ l, R.mine l = none) (hk : ∀ l, R.key l = true ↔ l ∈ ks) : R.Ready ks :=
  ⟨⟨hn, fun a _ h => (nomatch (ha a).symm.trans h), hm⟩, ha, hl, hk⟩

theorem unkeyed (h : R.Ready ks) (hl : l ∉ ks) : R.key l = false := Bool.eq_false_iff.mpr fun hk => hl ((h.key l).mp hk)

theorem idle (h : R.Ready ks) : R.Idle ks := ⟨h.mine, fun l hl => (h.key l).mpr hl, fun l _ => h.bare l⟩

theorem set (h : R.Ready ks) (r v : Nat) : (R.set r v).Ready ks := ⟨h.words.set r v, h.bare, h.mine, h.key⟩

theorem fit {num : Numbers} (h : R.Ready num.locks) (h0 : 0 ∉ num.locks) (hn : ∀ l ∈ num.locks, l < n) :
    Fit num [] n [] R :=
  ⟨.nil, h.words, fun _ h => (by cases h), .nil, ⟨h.unkeyed h0, fun l hl => (h.key l).mpr hl, h.mine,
    fun l _ => h.bare l, fun _ h => (nomatch h), fun _ h => (nomatch h), fun l hl => (h.key l).mp hl⟩, hn⟩

theorem own (h : R.Ready ks) : Own [] [] R := fun a ws ha => by
  rw [h.bare a] at ha
  cases ha

end Regs.Ready

theorem madeOf_at (d : List Nat) : (madeOf d).At 0 :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ h => absurd rfl h, fun _ => List.Subset.refl _⟩

theorem set_lit {R S : Regs} {r v : Nat} (h : v < wordBound) : (R.set r ((KExpr.lit v).val S)).num r = v := by
  rw [KExpr.val, set_num, Nat.mod_mod, Nat.mod_eq_of_lt h]

theorem upd_at {α : Type} (f : Nat → α) (l : Nat) (v : α) : upd f l v l = v := if_pos rfl

theorem num_set {q v : Nat} (h : ∀ r, R.num r < wordBound) (r : Nat) : (R.set q v).num r < wordBound := by
  by_cases hr : r = q
  · rw [hr, set_num]
    exact Nat.mod_lt _ word_pos
  · rw [set_num_ne _ _ hr]
    exact h r

/-- The registers once the place of a lock is made and given its value. -/
theorem Regs.Ready.placed {d ws : List Nat} {l x y a b v : Nat} (hR : R.Ready d) :
    ((((({ ((R.took l l none).set n x).setArr l (some [0]) with key := upd R.key l true }.set (n + 1) 1).set (n + 2)
      y).set n a).set (n + 2) b).setArr l (some ws) |>.gave l (some v)).Ready (d ++ [l]) := by
  refine .of ?_ hR.words.msg (fun a => ?_) (fun a => ?_) fun a => ?_
  · refine num_set (num_set (num_set (num_set fun r => ?_)))
    exact num_set (R := R) (q := n) hR.words.num r
  · show upd _ l none a = none
    by_cases ha : a = l
    · exact if_pos ha
    · exact (if_neg ha).trans ((if_neg ha).trans ((if_neg ha).trans (hR.bare a)))
  · show upd _ l none a = none
    by_cases ha : a = l
    · exact if_pos ha
    · exact (if_neg ha).trans ((if_neg ha).trans (hR.mine a))
  · show upd R.key l true a = true ↔ _
    by_cases ha : a = l
    · exact ⟨fun _ => List.mem_append_right _ (List.mem_singleton.mpr ha), fun _ => if_pos ha⟩
    · rw [show upd R.key l true a = R.key a from if_neg ha, hR.key, List.mem_append, List.mem_singleton]
      exact ⟨.inl, fun h => h.resolve_right ha⟩

theorem Regs.Ready.refused_key {d : List Nat} {l : Nat} (hR : R.Ready d) :
    ((R.took l l none).setArr l none).key = R.key :=
  if_neg (by rw [show (R.took l l none).arr l = R.arr l from rfl, hR.bare]; exact nofun)

/-- The registers once the place of a lock was refused and the lock given back. -/
theorem Regs.Ready.unplaced {d : List Nat} {l x y z : Nat} (hR : R.Ready d) :
    ((((((R.took l l none).set n x).setArr l none).set (n + 1) y).set (n + 2) z).gave l none).Ready d := by
  refine .of (((hR.words.set n x).set (n + 1) y).set (n + 2) z).num hR.words.msg (fun a => ?_) (fun a => ?_)
    fun a => ?_
  · by_cases ha : a = l
    · exact if_pos ha
    · exact (if_neg ha).trans (hR.bare a)
  · by_cases ha : a = l
    · exact if_pos ha
    · exact (if_neg ha).trans ((if_neg ha).trans (hR.mine a))
  · exact (iff_of_eq (congrArg (· = true) (congrFun hR.refused_key a))).trans (hR.key a)

/-- The lines that make the places of the locks and give them their values. -/
theorem placeAll_tells : ∀ (ls : List (Nat × Nat)) (d : List Nat) {Q : List Exchange → End → Prop}
    {R : Regs}, (ls ≠ [] → wholePages 1 ≤ M) → R.Ready d → (d ++ ls.map Prod.fst).Nodup → 0 ∉ ls.map Prod.fst →
      (∀ x ∈ ls, x.2 < wordBound) →
    (∀ {t}, Placing ls d t .ret → Q t .ret) → (∀ {t}, Placing ls d t (.cut []) → Q t .cut) →
    (∀ {t S}, Placing ls d t (.fin []) → S.Ready (d ++ ls.map Prod.fst) →
      Tells (InHand M 0) (fun t' e => Q (t ++ t') e) S k) → Tells (InHand M 0) Q R (placeAll n ls d k)
  | [], d, Q, R, _, hR, _, _, _, _, _, h => h (.over d) (by rw [List.map_nil, List.append_nil]; exact hR)
  | (l, v) :: ls, d, Q, R, hM, hR, hn, h0, hv, hr, hc, h => by
    have hM := hM (List.cons_ne_nil _ _)
    have hl : l ∉ d := fun hm => (List.nodup_append.mp hn).2.2 l hm l List.mem_cons_self rfl
    have hl0 : l ≠ 0 := fun h => h0 (h ▸ List.mem_cons_self)
    have hk := hR.unkeyed hl
    have hw := hv _ List.mem_cons_self
    have hw0 : ∀ l : Nat, (fun _ : Nat => 0) l < wordBound := fun _ => word_pos
    have done : ∀ {t}, t <+: gotPlace l v → Q t .cut := fun ht => hc (.cut hw0 (.inl ht))
    rw [placeAll, lineOf, dif_pos (alloc_on hl0)]
    refine tells_atom nofun ⟨fun h => (nomatch hk.symm.trans h), .inr (.inl rfl)⟩
      (fun hb => hb.elim (fun h => h (hR.mine l)) fun h => h fun i r hi => nomatch (hR.mine i).symm.trans hi)
      (done List.nil_prefix) fun ev S hd => ?_
    cases hd with
    | more hd =>
    cases hd with
    | @lock _ _ w _ _ hf =>
    have hw' : w = none := by
      cases w with
      | none => rfl
      | some _ => exact nomatch hf.1.trans hk
    subst hw'
    have hm : (R.took l l none).mine l ≠ none := by
      rw [show (R.took l l none).mine l = some l from if_pos rfl]
      exact nofun
    refine tells_set (tells_atom nofun ⟨⟨hR.bare l, by
        rw [set_lit one_lt_word]
        exact room_bare hR.bare hM⟩, rfl⟩ (fun hb => ?_) (done ⟨_, rfl⟩) fun ev S hd => ?_)
    · rcases hb with h | h | h | h | h | h | h
      · exact h rfl
      · exact h rfl
      · exact h rfl
      · exact hl0 h
      · exact h (set_lit one_lt_word)
      · exact hm h
      · exact nomatch hk.symm.trans h
    have hq : ∀ {t}, t <+: noPlace l d (fun _ => 0) → Q t .cut := fun ht => hc (.cut hw0 (.inr ht))
    cases hd with
    | more hd =>
    cases hd with
    | placed _ _ _ _ =>
      -- the place is there: a word, whose handle register names it
      refine tells_set (tells_past ?_ (tells_set (tells_set (tells_atom nofun trivial (fun hb => ?_) (done ⟨_, rfl⟩)
        fun ev S hd => ?_))))
      · rw [isZero_reg (w := 1) (set_val _ one_lt_word)]
        exact set_val _ word_pos
      · have := hb [0] (if_pos rfl)
        rw [set_num_ne _ _ (by omega), set_lit word_pos] at this
        exact absurd this (Nat.not_succ_le_zero 0)
      · cases hd with
        | @store _ _ _ ws ha _ =>
        have ha : upd (R.took l l none).arr l (some [0]) l = some ws := ha
        rw [upd_at] at ha
        cases ha
        have hz : ∀ T U V : Regs, ([0] : List Nat).set (((T.set n ((KExpr.lit 0).val U)).set (n + 2) ((KExpr.lit v).val
            V)).num n) (((T.set n ((KExpr.lit 0).val U)).set (n + 2) ((KExpr.lit v).val V)).num (n + 2)) = [v] :=
              fun T U V => by
          rw [set_num_ne _ _ (by omega), set_lit word_pos, set_lit hw]
          rfl
        refine tells_atom nofun (.inr (.inl rfl)) (fun hb => ?_) (done ⟨_, rfl⟩) fun ev S hd => ?_
        · rcases hb with hb | hb
          · exact hm hb
          · exact hb (some v) ⟨upd_at R.key l true, show upd _ l (some _) l = some [v] from
              (upd_at _ _ _).trans (congrArg some (hz _ _ _))⟩
        · cases hd with
          | more hd =>
          cases hd with
          | @unlock _ w _ hw' =>
          cases w with
          | none => exact nomatch (if_pos rfl : upd R.key l true l = true).symm.trans hw'
          | some w =>
          have h1 : upd _ l (some _) l = some [w] := hw'.2
          rw [upd_at] at h1
          have h1 := List.singleton_inj.mp ((hz _ _ _).symm.trans (Option.some.inj h1))
          subst h1
          refine placeAll_tells ls (d ++ [l]) (Q := fun t e => Q (gotPlace l v ++ t) e) (fun _ => hM) hR.placed
            (by rw [List.append_assoc]; exact hn) (fun h => h0 (List.mem_cons_of_mem _ h))
            (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (fun h => hr (.placed h)) (fun h => hc (.placed h))
            fun h' hS => ?_
          have h2 := h (.placed h') (by rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]; exact hS)
          exact h2.mono fun t e hq => by rwa [← List.append_assoc]
    | notPlaced _ _ _ _ =>
      -- the memory is refused: the places made so far are given up
      have hk1 := hR.refused_key (l := l)
      refine tells_set (tells_in ?_ (tells_atom nofun (.inr (.inl rfl)) (fun hb => ?_) ⟨trivial, hq ⟨_, rfl⟩⟩
        fun ev S hd => ?_))
      · rw [isZero_reg (w := 0) (set_val _ word_pos), set_val _ (by exact one_lt_word)]
        exact Nat.one_ne_zero
      · rcases hb with hb | hb
        · exact hm hb
        · exact hb none ((congrFun hk1 l).trans hk)
      · cases hd with
        | more hd =>
        cases hd with
        | @unlock _ w _ hw' =>
        cases w with
        | some w => exact nomatch ((congrFun hk1 l).trans hk).symm.trans hw'.1
        | none =>
        have hd : ((madeOf d).drops ++ (madeOf d).backs).Nodup := by
          rw [show (madeOf d).drops ++ (madeOf d).backs = d ++ [] from rfl, List.append_nil]
          exact (List.nodup_append.mp hn).1
        have hi : ∀ {T : Regs}, T.Ready d → T.Idle ((madeOf d).drops ++ (madeOf d).backs) := fun h => by
          rw [show (madeOf d).drops ++ (madeOf d).backs = d ++ [] from rfl, List.append_nil]
          exact h.idle
        refine ⟨(fine_close (E := fun _ => True) (madeOf_at d) hd (hi hR.unplaced) hR.unplaced.bare
          (fun l => (hR.unplaced.key l).mp) fun _ => hM).at_,
          fun hl => ?_⟩
        obtain ⟨w, hw2, ⟨h1, rfl⟩ | ⟨rfl, rfl⟩⟩ := (lines_close hd (hi hR.unplaced)).mp hl
        · exact ⟨trivial, hc (.cut hw2 (.inr ((List.prefix_append_right_inj [_, _, _]).mpr h1)))⟩
        · exact ⟨trivial, hr (.refused hw2)⟩

end Gabbro.Core.Lang.M0a
