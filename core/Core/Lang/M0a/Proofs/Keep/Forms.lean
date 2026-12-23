module

public import Core.Lang.M0a.Proofs.Keep.Fit
public import Core.Lang.M0a.Proofs.Keep.Steps

/-
  The forms without blocks: the lines of each do what the source says, both ways.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Name → Nat}

/-- The lines of the block do what the block does: from every place whose registers fit, where the block never goes
    wrong, both have the same runs. -/
def Keeps (num : Name → Nat) (b : Body) : Prop :=
  ∀ vs n s R, Fit vs n s R → Safe num s b → Both (Run num s b) (Lines R (b.low num vs n).1) (After vs n R)

theorem keeps_done : Keeps num .done := by
  intro vs n s R hf _
  constructor
  · intro tr o h
    cases h with
    | cut => exact ⟨_, .cut _ _, trivial⟩
    | wrong hs => exact hs.elim
    | done => exact ⟨_, .done _, hf.after⟩
  · intro tr e h
    cases h with
    | cut => exact ⟨_, .cut _ _, trivial⟩
    | done => exact ⟨_, .done _, hf.after⟩

theorem keeps_ret : Keeps num .ret := by
  intro vs n s R _ _
  constructor
  · intro tr o h
    cases h with
    | cut => exact ⟨_, .cut _ _, trivial⟩
    | wrong hs => exact hs.elim
    | ret => exact ⟨_, .stop _ _, trivial⟩
  · intro tr e h
    cases h with
    | cut => exact ⟨_, .cut _ _, trivial⟩
    | stop => exact ⟨_, .ret _, trivial⟩
    | atom hd _ => cases hd
    | breaks hb => exact hb.elim

/-- An access inside an array, where it does not go wrong. -/
theorem access_ok {s : Vals} {a : Name} {e : Num}
    (h : ¬ ∀ ws i, s.array a = some ws → e.run s = some i → ws.length ≤ i) :
    ∃ ws i, s.array a = some ws ∧ e.run s = some i ∧ i < ws.length := by
  by_contra hc
  refine h fun ws i h1 h2 => Nat.not_lt.mp fun h3 => hc ⟨ws, i, h1, h2, h3⟩

theorem fresh_ne {n r m : Nat} (hr : r < n) (hm : n ≤ m) : r ≠ m := Nat.ne_of_lt (Nat.lt_of_lt_of_le hr hm)

section forms

variable {vs : Homes} {n : Nat} {s : Vals} {R : Regs}

/-- The line that computes a number. -/
theorem num_onto (hf : Fit vs n s R) {e : Num} {w : Nat} (hw : e.run s = some w) (r : Nat) (k : KCode) :
    Onto R (.set r (e.low vs) k) (R.set r w) k ∧ w < wordBound := by
  obtain ⟨h1, h2⟩ := num_val hf.hold hf.words e hw
  have := onto_set R r (e.low vs) k
  rw [h1] at this
  exact ⟨this, h2⟩

theorem keeps_letNum {x : Name} {mu : Bool} {t : Option Ty} {e : Num} {k : Body} (ih : Keeps num k) :
    Keeps num (.letNum x mu t e k) := by
  intro vs n s R hf hs
  obtain ⟨w, hw⟩ := of_none hs.ok
  obtain ⟨ho, hb⟩ := num_onto hf hw n (k.low num ((x, .word n) :: vs) (n + 1)).1
  have hp := past_set R w (Nat.le_refl n)
  have hf' := (hf.past hp (Nat.le_refl n)).cons (x := x) (v := .word w) (o := .word n) (m := n + 1) (set_val n hb)
    (Nat.le_succ n) fun c hc => by rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.letNum hw h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_letNum hw) ho
  exact h.tail (Nat.le_succ n) (fun c hc => by rw [List.mem_singleton.mp hc]) fun r hr _ => hp.num r hr

theorem keeps_setNum {x : Name} {e : Num} {k : Body} (ih : Keeps num k) : Keeps num (.setNum x e k) := by
  intro vs n s R hf hs
  have hs' := not_or.mp hs.ok
  obtain ⟨w, hw⟩ := of_none hs'.1
  obtain ⟨v, hv⟩ := of_none hs'.2
  obtain ⟨ho, hb⟩ := num_onto hf hw (vs.word x) (k.low num vs n).1
  have hx := (hf.hold.word hv).1
  have hf' := hf.put (S := R.set (vs.word x) w) (v := .word w) hx (set_val _ hb) (same_set R _ w) (hf.words.set _ w)
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.setNum hv hw h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_setNum hv hw) ho
  refine h.weaken (Nat.le_refl n) fun r _ hr => set_num_ne R w fun he => ?_
  obtain ⟨u, hu, hc⟩ := find_mem hx
  exact hr u hu (by rw [hc, he]; exact List.mem_cons_self)

theorem keeps_letLoad {x a : Name} {mu : Bool} {e : Num} {k : Body} (ih : Keeps num k) :
    Keeps num (.letLoad x mu a e k) := by
  intro vs n s R hf hs
  obtain ⟨ws, i, ha, hi, hl⟩ := access_ok hs.ok
  have hg := List.getElem?_eq_getElem hl
  obtain ⟨ho, hb⟩ := num_onto hf hi n (.atom (.load (n + 1) (vs.handle a) n)
    (k.low num ((x, .word (n + 1)) :: vs) (n + 2)).1)
  obtain ⟨_, _, rest, har⟩ := hf.hold.array ha
  have hbw : ws[i] < wordBound := hf.words.arr _ _ har _ (List.mem_append_left _ (List.getElem_mem hl))
  have hp := (past_set R i (Nat.le_refl n)).trans (past_set (R.set n i) ws[i] (Nat.le_succ n))
  have ho' := onto_load (R := R.set n i) (x := n + 1) (a := vs.handle a) (i := n) (w := ws[i]) har (by
    rw [set_val n hb, List.getElem?_append_left hl, hg]) (k.low num ((x, .word (n + 1)) :: vs) (n + 2)).1
  have hf' := (hf.past hp (Nat.le_refl n)).cons (x := x) (v := .word ws[i]) (o := .word (n + 1)) (m := n + 2)
    (set_val _ hbw) (Nat.le_add_right n 2) fun c hc => by
      rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_succ n, Nat.lt_succ_self _⟩
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.letLoad ha hi hg h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_letLoad ha hi hg) (ho.trans ho')
  exact h.tail (Nat.le_add_right n 2) (fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.le_succ n)
    fun r hr _ => hp.num r hr

theorem keeps_setLoad {x a : Name} {e : Num} {k : Body} (ih : Keeps num k) : Keeps num (.setLoad x a e k) := by
  intro vs n s R hf hs
  have hs' := not_or.mp hs.ok
  obtain ⟨v, hv⟩ := of_none hs'.1
  obtain ⟨ws, i, ha, hi, hl⟩ := access_ok hs'.2
  have hg := List.getElem?_eq_getElem hl
  obtain ⟨ho, hb⟩ := num_onto hf hi n (.atom (.load (vs.word x) (vs.handle a) n) (k.low num vs (n + 1)).1)
  obtain ⟨_, _, rest, har⟩ := hf.hold.array ha
  have hbw : ws[i] < wordBound := hf.words.arr _ _ har _ (List.mem_append_left _ (List.getElem_mem hl))
  have ho' := onto_load (R := R.set n i) (x := vs.word x) (a := vs.handle a) (i := n) (w := ws[i]) har (by
    rw [set_val n hb, List.getElem?_append_left hl, hg]) (k.low num vs (n + 1)).1
  have hx := (hf.hold.word hv).1
  have hf1 := hf.word (w := i) (Nat.le_refl n)
  have hf' := hf1.put (S := (R.set n i).set (vs.word x) ws[i]) (v := .word ws[i]) hx (set_val _ hbw)
    (same_set _ _ _) (hf1.words.set _ _)
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.setLoad hv ha hi hg h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_setLoad hv ha hi hg) (ho.trans ho')
  refine h.weaken (Nat.le_succ n) fun r hr hfr => (set_num_ne _ _ fun he => ?_).trans
    (set_num_ne R i (Nat.ne_of_lt hr))
  obtain ⟨u, hu, hc⟩ := find_mem hx
  exact hfr u hu (by rw [hc, he]; exact List.mem_cons_self)

theorem keeps_store {a : Name} {e f : Num} {k : Body} (ih : Keeps num k) : Keeps num (.store a e f k) := by
  intro vs n s R hf hs
  have hs' := not_or.mp hs.ok
  obtain ⟨v, hv⟩ := of_none hs'.1
  obtain ⟨ws, i, ha, hi, hl⟩ := access_ok hs'.2
  obtain ⟨ho, hb⟩ := num_onto hf hi n (.set (n + 1) (f.low vs) (.atom (.store (vs.handle a) n (n + 1))
    (k.low num vs (n + 2)).1))
  have hf1 := hf.word (w := i) (Nat.le_refl n)
  obtain ⟨ho1, hb1⟩ := num_onto hf1 hv (n + 1) (.atom (.store (vs.handle a) n (n + 1)) (k.low num vs (n + 2)).1)
  have hf2 := hf1.word (w := v) (Nat.le_refl (n + 1))
  obtain ⟨hx, hln, rest, har⟩ := hf.hold.array ha
  have e1 : ((R.set n i).set (n + 1) v).num n = i :=
    (set_num_ne _ v (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  have e2 : ((R.set n i).set (n + 1) v).num (n + 1) = v := set_val _ hb1
  have ho2 := onto_store (R := (R.set n i).set (n + 1) v) (a := vs.handle a) (i := n) (v := n + 1) har (by
    rw [e1, List.length_append]; exact Nat.lt_of_lt_of_le hl (Nat.le_add_right _ _)) (k.low num vs (n + 2)).1
  rw [e1, e2, List.set_append_left _ _ hl] at ho2
  have hln' : ((R.set n i).set (n + 1) v).num (vs.len a) = ws.length := (hf2.hold.array ha).2.1
  have hw : ∀ w ∈ ws.set i v ++ rest, w < wordBound := fun w hw => by
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_or_eq_of_mem_set hw with hw | rfl
      · exact hf.words.arr _ _ har w (List.mem_append_left _ hw)
      · exact hb1
    · exact hf.words.arr _ _ har w (List.mem_append_right _ hw)
  have hf' := hf2.put (S := ((R.set n i).set (n + 1) v).setArr (vs.handle a) (some (ws.set i v ++ rest)))
    (v := .arr (ws.set i v)) hx ⟨by rw [List.length_set]; exact hln', rest, setArr_arr _ _ _⟩ (same_setArr _ _ _ _)
    (arr_words hf2.words fun l hl => by cases hl; exact hw)
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.store ha hi hl hv h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_store ha hi hl hv) ((ho.trans ho1).trans ho2)
  exact h.weaken (Nat.le_add_right n 2) fun r hr _ => (set_num_ne _ v (fresh_ne hr (Nat.le_succ n))).trans
    (set_num_ne R i (Nat.ne_of_lt hr))

theorem keeps_free {a : Name} {k : Body} (ih : Keeps num k) : Keeps num (.free a k) := by
  intro vs n s R hf hs
  obtain ⟨ws, ha⟩ := of_none hs.ok
  obtain ⟨hx, _, rest, har⟩ := hf.hold.array ha
  have hf' := hf.put (S := R.setArr (vs.handle a) none) (v := .gone) hx trivial (same_setArr _ _ _ _)
    (arr_words hf.words fun l hl => by cases hl)
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.free ha h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_free ha) (onto_free har _)
  exact h.weaken (Nat.le_refl n) fun r _ _ => rfl

theorem keeps_send (hn : ∀ x, num x < wordBound) {c : Name} {e : Num} {k : Body} (ih : Keeps num k) :
    Keeps num (.send c e k) := by
  intro vs n s R hf hs
  obtain ⟨w, hw⟩ := of_none hs.ok
  obtain ⟨ho, hb⟩ := num_onto hf hw n (.set (n + 1) (.lit (num c)) (.atom (.send (n + 1) n (num c))
    (k.low num vs (n + 2)).1))
  have ho1 := onto_set (R.set n w) (n + 1) (.lit (num c)) (.atom (.send (n + 1) n (num c)) (k.low num vs (n + 2)).1)
  rw [show (KExpr.lit (num c)).val (R.set n w) = num c from Nat.mod_eq_of_lt (hn c)] at ho1
  have hf' := (hf.word (w := w) (Nat.le_refl n)).word (w := num c) (Nat.le_refl (n + 1))
  have e1 : ((R.set n w).set (n + 1) (num c)).num n = w :=
    (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  refine (((ih _ _ _ _ hf' fun tr h => hs _ (.send hw h)).mono fun s' S h => ?_).pre (.send (num c) w)).congr
    (fun tr o => run_send hw) fun tr o => ((ho.trans ho1) tr o).trans (by
      rw [lines_send (set_val _ (hn c)), e1])
  exact h.weaken (Nat.le_add_right n 2) fun r hr _ => (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans
    (set_num_ne R w (Nat.ne_of_lt hr))

theorem keeps_ask (hn : ∀ x, num x < wordBound) {p q : Name} {e : Num} {k : Body} (ih : Keeps num k) :
    Keeps num (.ask p q e k) := by
  intro vs n s R hf hs
  obtain ⟨w, hw⟩ := of_none hs.ok
  obtain ⟨ho, hb⟩ := num_onto hf hw n (.set (n + 1) (.lit (num q)) (.atom (.send (n + 1) n (num q))
    (.atom (.ask (n + 1)) (k.low num ((p, .ans (n + 1)) :: vs) (n + 2)).1)))
  have ho1 := onto_set (R.set n w) (n + 1) (.lit (num q)) (.atom (.send (n + 1) n (num q))
    (.atom (.ask (n + 1)) (k.low num ((p, .ans (n + 1)) :: vs) (n + 2)).1))
  rw [show (KExpr.lit (num q)).val (R.set n w) = num q from Nat.mod_eq_of_lt (hn q)] at ho1
  have hp := (past_set R w (Nat.le_refl n)).trans (past_set (R.set n w) (num q) (Nat.le_succ n))
  have e1 : ((R.set n w).set (n + 1) (num q)).num n = w :=
    (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  have e2 : ((R.set n w).set (n + 1) (num q)).num (n + 1) = num q := set_val _ (hn q)
  have hf' := (hf.past hp (Nat.le_refl n)).cons (x := p) (v := .ans (num q)) (o := .ans (n + 1)) (m := n + 2) e2
    (Nat.le_add_right n 2) fun c hc => by
      rw [List.mem_singleton.mp hc]; exact ⟨Nat.le_succ n, Nat.lt_succ_self _⟩
  refine ((((ih _ _ _ _ hf' fun tr h => hs _ (.ask hw h)).mono fun s' S h => ?_).pre (.ask (num q))).pre
    (.send (num q) w)).congr (fun tr o => run_ask hw) fun tr o => ((ho.trans ho1) tr o).trans (by
      rw [lines_send e2, e1]
      exact pre_iff fun tr o => by rw [lines_ask, e2])
  exact h.tail (Nat.le_add_right n 2) (fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.le_succ n)
    fun r hr _ => hp.num r hr

theorem keeps_assert {c : Cond} {k : Body} (ih : Keeps num k) : Keeps num (.assert c k) := by
  intro vs n s R hf hs
  have hc : c.run s = some true := by_contra hs.ok
  have hf' := hf.word (w := bit true) (Nat.le_refl n)
  refine ((ih _ _ _ _ hf' fun tr h => hs tr (.assert hc h)).mono fun s' S h => ?_).step (.cut _ _)
    (fun tr o => run_assert hc) ((test_onto hf.hold hf.words hf.below hc).trans (onto_assert (set_true_ne R n) _))
  exact h.weaken (Nat.le_succ n) fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)

end forms

end Gabbro.Core.Lang.M0a
