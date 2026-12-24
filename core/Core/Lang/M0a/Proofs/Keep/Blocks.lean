module

public import Core.Lang.M0a.Proofs.Decls.Ends
public import Core.Lang.M0a.Proofs.Keep.Forms

/-
  The forms with blocks and without a loop: `if`, an allocation and the looks for an answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers}

/-- The registers of a block are numbered upwards. -/
theorem low_le (num : Numbers) (b : Body) : ∀ vs n, n ≤ (b.low num vs n).2 := by
  induction b with
  | done => exact fun _ _ => Nat.le_refl _
  | ret => exact fun _ => past_le num
  | letNum x mu t e k ih => exact fun vs n => Nat.le_trans (Nat.le_succ n) (ih _ _)
  | setNum x e k ih => exact fun vs n => ih _ _
  | letLoad x mu a e k ih => exact fun vs n => Nat.le_trans (Nat.le_add_right n 2) (ih _ _)
  | setLoad x a e k ih => exact fun vs n => Nat.le_trans (Nat.le_succ n) (ih _ _)
  | store a e v k ih => exact fun vs n => Nat.le_trans (Nat.le_add_right n 2) (ih _ _)
  | alloc a mu e b k ihb ih =>
    exact fun vs n => Nat.le_trans (Nat.le_add_right n 5) (Nat.le_trans (ihb _ _) (ih _ _))
  | free a k ih => exact fun vs n => ih _ _
  | send c e k ih => exact fun vs n => Nat.le_trans (Nat.le_add_right n 2) (ih _ _)
  | ask q c e k ih => exact fun vs n => Nat.le_trans (Nat.le_add_right n 2) (ih _ _)
  | poll x mu a i b k ihb ih =>
    exact fun vs n => Nat.le_trans (Nat.le_add_right n 5)
      (Nat.le_trans (ihb _ _) (Nat.le_trans (Nat.le_succ _) (ih _ _)))
  | ite c t k iht ih => exact fun vs n => Nat.le_trans (Nat.le_succ n) (Nat.le_trans (iht _ _) (ih _ _))
  | alt c t e k iht ihe ih =>
    exact fun vs n => Nat.le_trans (Nat.le_succ n) (Nat.le_trans (iht _ _) (Nat.le_trans (ihe _ _) (ih _ _)))
  | loop c invs m b k ihb ih =>
    intro vs n
    have h1 := ihb vs (n + invs.length + 1 + m.measureRegs)
    rw [Body.low]
    dsimp only
    refine Nat.le_trans ?_ (ih _ _)
    split
    · dsimp only
      omega
    · dsimp only
      omega
  | more f on xs es b e k ihb ihe ih =>
    intro vs n
    unfold Body.low
    split
    · exact Nat.le_trans (Nat.le_add_right n 3) (Nat.le_trans (ihe _ _) (ih _ _))
    · exact ih _ _
    · exact Nat.le_trans (Nat.le_add_right n 2) (Nat.le_trans (ihb _ _) (Nat.le_trans (Nat.le_succ _) (ih _ _)))
    · exact Nat.le_refl n
  | assert c k ih => exact fun vs n => Nat.le_trans (Nat.le_succ n) (ih _ _)

theorem bit_eq_zero {b : Bool} (h : b = false) : bit b = 0 := by rw [h]; rfl

/-- The part of an `if` that is taken. -/
theorem taken {b : Bool} {n : Nat} {R : Regs} {α : Type} (x y : α) :
    (if (R.set n (bit b)).num n = 0 then y else x) = if b then x else y := by
  cases b
  · rw [if_pos (set_false_eq R n)]
    rfl
  · rw [if_neg (set_true_ne R n)]
    rfl

section forms

variable {vs : Homes} {n m : Nat} {s : Vals} {R : Regs}

/-- A block and what follows it. -/
theorem then_both {b k : Body} {x : KCode} {T : Regs} (hf : Fit num vs n s R) (hn : n ≤ m)
    (hT : ∀ r, r < n → vs.Free r → T.num r = R.num r)
    (hb : Both (Run num s b) (Lines T x) (After num vs n R)) (ih : Keeps num k)
    (hs : ∀ tr s', Run num s b tr (.fin s') → Safe num (s'.leave s.length) k) :
    Both (Seqs (Run num s b) (fun s' => Run num (s'.leave s.length) k))
      (Seqt (Lines T x) (fun S => Lines S (k.low num vs m).1)) (After num vs n R) := by
  refine hb.seq fun tr s' S h hj => ?_
  have hl := hf.hold.length
  have hf' : Fit num vs m (s'.leave s.length) S := by rw [hl]; exact hj.fit hf hn
  exact (ih _ _ _ _ hf' (hs tr s' h)).mono fun s' T h => h.weaken hn fun r hr hfr => hj.keep r hr hfr

theorem keeps_ite {c : Cond} {t k : Body} (iht : Keeps num t) (ih : Keeps num k) : Keeps num (.ite c t k) := by
  intro vs n s R hf hs
  obtain ⟨b, hb⟩ := of_none hs.ok
  have hf' := hf.word (w := bit b) (Nat.le_refl n)
  have hk : ∀ r, r < n → vs.Free r → (R.set n (bit b)).num r = R.num r := fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)
  have hb' : Both (Run num s (if b then t else .done))
      (Lines (R.set n (bit b)) (if b then (t.low num vs (n + 1)).1 else .done)) (After num vs n R) := by
    cases b with
    | true =>
      exact (iht _ _ _ _ hf' fun tr h => hs tr (.iteStop hb h trivial)).mono fun s' S h => h.weaken (Nat.le_succ n) hk
    | false => exact (keeps_done _ _ _ _ hf' fun tr h => by cases h with | wrong h => exact h).mono fun s' S h =>
        h.weaken (Nat.le_succ n) hk
  refine (then_both hf (Nat.le_trans (Nat.le_succ n) (low_le num t vs (n + 1))) hk hb' ih
    fun tr s' h tr' h' => hs _ (.ite hb h h')).congr (fun tr o => run_ite hb) fun tr o =>
      (test_onto hf.hold hf.words hf.below hb tr o).trans ?_
  rw [lines_cond, taken]

theorem keeps_alt {c : Cond} {t e k : Body} (iht : Keeps num t) (ihe : Keeps num e) (ih : Keeps num k) :
    Keeps num (.alt c t e k) := by
  intro vs n s R hf hs
  obtain ⟨b, hb⟩ := of_none hs.ok
  have h1 := low_le num t vs (n + 1)
  have h2 := low_le num e vs (t.low num vs (n + 1)).2
  have hf' := hf.word (w := bit b) (Nat.le_refl n)
  have hk : ∀ r, r < n → vs.Free r → (R.set n (bit b)).num r = R.num r := fun r hr _ => set_num_ne R _ (Nat.ne_of_lt hr)
  have hb' : Both (Run num s (if b then t else e))
      (Lines (R.set n (bit b)) (if b then (t.low num vs (n + 1)).1 else (e.low num vs (t.low num vs (n + 1)).2).1))
      (After num vs n R) := by
    cases b with
    | true =>
      exact (iht _ _ _ _ hf' fun tr h => hs tr (.altStop hb h trivial)).mono fun s' S h => h.weaken (Nat.le_succ n) hk
    | false =>
      have hf'' := hf'.past (Past.refl _ _) h1
      exact (ihe _ _ _ _ hf'' fun tr h => hs tr (.altStop hb h trivial)).mono fun s' S h =>
        h.weaken (Nat.le_trans (Nat.le_succ n) h1) hk
  refine (then_both hf (Nat.le_trans (Nat.le_succ n) (Nat.le_trans h1 h2)) hk hb' ih
    fun tr s' h tr' h' => hs _ (.alt hb h h')).congr (fun tr o => run_alt hb) fun tr o =>
      (test_onto hf.hold hf.words hf.below hb tr o).trans ?_
  rw [lines_alt, taken]

/-- The size that is asked for: `n`, or one word for none. -/
theorem size_val {R : Regs} {r w : Nat} (h : R.num r = w) (hw : w < wordBound) :
    (KExpr.bin .add (.reg r) (KExpr.reg r).isZero).val R = max 1 w := by
  have h0 : (KExpr.reg r).isZero.val R = bit (w == 0) := by
    have := eq_val (R := R) (e := .reg r) (f := .lit 0)
    rwa [show (KExpr.reg r).val R = w from h, show (KExpr.lit 0).val R = 0 from Nat.zero_mod _] at this
  show (R.num r + (KExpr.reg r).isZero.val R) % wordBound = max 1 w
  rw [h0, h]
  cases w with
  | zero => exact Nat.mod_eq_of_lt one_lt_word
  | succ w => exact (Nat.mod_eq_of_lt hw).trans (Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le w))).symm

theorem isZero_reg {R : Regs} {r w : Nat} (h : R.num r = w) : (KExpr.reg r).isZero.val R = bit (w == 0) := by
  have := eq_val (R := R) (e := .reg r) (f := .lit 0)
  rwa [show (KExpr.reg r).val R = w from h, show (KExpr.lit 0).val R = 0 from Nat.zero_mod _] at this

theorem keeps_alloc {a : Name} {mu : Bool} {e : Num} {b k : Body} (ihb : Keeps num b) (ih : Keeps num k) :
    Keeps num (.alloc a mu e b k) := by
  intro vs n s R hf hs
  obtain ⟨w, hw⟩ := of_none hs.ok
  obtain ⟨_, hb⟩ := num_onto hf hw n .done
  have hnf : ∀ tr s', ¬ Run num s b tr (.fin s') := fun tr s' h => hs _ (.refusedOn hw h)
  let R1 := (R.set n w).set (n + 1) (max 1 w)
  have hm : max 1 w < wordBound := Nat.max_lt.mpr ⟨one_lt_word, hb⟩
  have hf1 : Fit num vs (n + 2) s R1 := (hf.word (w := w) (Nat.le_refl n)).word (Nat.le_refl (n + 1))
  have e1 : R1.num (n + 1) = max 1 w := set_val _ hm
  have e0 : R1.num n = w := (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self n))).trans (set_val n hb)
  have hR1 : ∀ r, r < n → R1.num r = R.num r := fun r hr => (set_num_ne _ _ (fresh_ne hr (Nat.le_succ n))).trans
    (set_num_ne R w (Nat.ne_of_lt hr))
  -- the registers after either outcome
  have hfa : ∀ (us : Option (List Nat)) (st : Bool), (∀ l, us = some l → ∀ w ∈ l, w < wordBound) →
      Fit num vs (n + 5) s (((R1.setArr (n + 2) us).set (n + 3) (bit st)).set (n + 4) (bit (!st))) := by
    intro us st hu
    have h1 : Fit num vs (n + 3) s (R1.setArr (n + 2) us) :=
      ⟨hf1.hold.same fun v hv c hc => ⟨fun _ => rfl, fun _ => if_neg (Nat.ne_of_lt (hf1.below v hv c hc))⟩,
        arr_words hf1.words hu, hf1.below.mono (Nat.le_succ _), hf1.apart,
        hf1.keys.setArr (fun hl => absurd (hf1.low _ hl) (Nat.lt_irrefl _)) _,
        fun l hl => Nat.lt_succ_of_lt (hf1.low l hl)⟩
    exact (h1.word (Nat.le_refl _)).word (Nat.le_refl _)
  have hk : ∀ us (st : Bool) r, r < n + 3 → (((R1.setArr (n + 2) us).set (n + 3) (bit st)).set (n + 4)
    (bit (!st))).num r =
      R1.num r := fun us st r hr => (set_num_ne _ _ (fresh_ne hr (Nat.le_succ _))).trans
        (set_num_ne _ _ (Nat.ne_of_lt hr))
  have hlow := low_le num b vs (n + 5)
  -- granted
  have hg := hfa (some (List.replicate (max 1 w) 0)) true fun l hl x hx => by
    cases hl
    rw [List.eq_of_mem_replicate hx]
    exact word_pos
  have hgc := hg.consFrom hf.below hf.low (x := a) (v := .arr (List.replicate w 0)) (o := .arr (n + 2) n)
    (m := (b.low num vs (n + 5)).2)
    ⟨by rw [hk _ _ _ (Nat.lt_add_of_pos_right (Nat.succ_pos 2)), e0, List.length_replicate],
      List.replicate (max 1 w - w) 0, by
        rw [← List.replicate_add, Nat.add_sub_cancel' (Nat.le_max_right 1 w)]
        exact setArr_arr _ _ _⟩ hlow fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨Nat.le_add_right n 2, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_add_left 2 (Nat.lt_succ_self 2))
        n) hlow⟩
      · rw [List.mem_singleton.mp hc]
        exact ⟨Nat.le_refl n, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 4)) hlow⟩
  have hr := hfa none false fun l hl => by cases hl
  have bk := ((ih _ _ _ _ hgc fun tr h => hs _ (.granted hw h)).mono (J' := After num vs n R) fun s' S h =>
    h.tail (Nat.le_trans (Nat.le_add_right n 5) hlow) (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_add_right n 2
      · exact Nat.le_of_eq (congrArg Prod.snd (List.mem_singleton.mp hc)).symm) fun r hr _ =>
        (hk _ _ r (Nat.lt_of_lt_of_le hr (Nat.le_add_right n 3))).trans (hR1 r hr))
  have bh := (ihb _ _ _ _ hr fun tr h => hs _ (.refused hw h trivial)).never (J' := After num vs n R) hnf
    fun S => Lines S (k.low num ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2).1
  refine ((bk.pre (.room (max 1 w) true)).or (bh.pre (.room (max 1 w) false))).congr
    (fun tr o => run_alloc hw hnf) fun tr o => ?_
  have o1 := onto_set (R.set n w) (n + 1) (.bin .add (.reg n) (KExpr.reg n).isZero)
    (.atom (.allocS (n + 2) (n + 3) (n + 1)) (.set (n + 4) (KExpr.reg (n + 3)).isZero (.cond (n + 4)
      (b.low num vs (n + 5)).1 (k.low num ((a, .arr (n + 2) n) :: vs) (b.low num vs (n + 5)).2).1)))
  rw [size_val (set_val n hb) hb] at o1
  have hne : R1.num (n + 1) ≠ 0 := by
    rw [e1]
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left 1 w))
  refine (((num_onto hf hw n _).1.trans o1) tr o).trans ((lines_alloc hne).trans ?_)
  rw [e1]
  have o2 : ∀ us (st : Bool) k', Onto ((R1.setArr (n + 2) us).set (n + 3) (bit st))
      (.set (n + 4) (KExpr.reg (n + 3)).isZero k') (((R1.setArr (n + 2) us).set (n + 3) (bit st)).set (n + 4)
        (bit (!st))) k' := by
    intro us st k'
    have := onto_set ((R1.setArr (n + 2) us).set (n + 3) (bit st)) (n + 4) (KExpr.reg (n + 3)).isZero k'
    rw [isZero_val (e := .reg (n + 3)) (set_val _ (bit_lt st))] at this
    exact this
  refine or_congr (pre_iff fun tr o => ?_) (pre_iff fun tr o => ?_)
  · exact ((o2 _ true _).trans (onto_skip (set_false_eq _ _) _ _)) tr o
  · refine (o2 _ false _ tr o).trans ?_
    have hz : (((R1.setArr (n + 2) none).set (n + 3) (bit false)).set (n + 4) (bit (!false))).num (n + 4) ≠ 0 :=
      set_true_ne _ (n + 4)
    rw [lines_cond, if_neg hz]

end forms

end Gabbro.Core.Lang.M0a
