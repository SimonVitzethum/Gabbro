module

public import Core.Lang.M0a.Proofs.Keep.Close
public import Core.Lang.M0a.Proofs.Keep.Crew
public import Core.Lang.M0a.Proofs.Keep.Look

/-
  A loop: its lines make the passes of the source, check its clauses where they hold, and leave where its condition
  does not hold.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {num : Numbers}

/-- The lines after the body of a loop, up to the next test. -/
def loopTail (vs : Homes) (c : Cond) (invs : List Cond) (m : Num) (g l : Nat) : KCode :=
  assertAll vs l invs (measureEnd vs m (g + 1) (l + invs.length) (c.test vs g .done))

/-- The place before the test of a loop, in the source and in the lines: the clauses hold, and register `g` has the
    value of the condition. -/
structure Head (num : Numbers) (vs : Homes) (n g : Nat) (c : Cond) (invs : List Cond) (s : Vals) (R : Regs)
    (b : Bool) : Prop where
  fit : Fit num vs n s R
  holds : Holds s invs
  cond : c.run s = some b
  test : R.num g = bit b

section loop

variable {vs : Homes} {n g : Nat} {c : Cond} {invs : List Cond} {m : Num} {b k : Body} {s : Vals}

/-- Where the loop never goes wrong its clauses hold, its condition has a value, and so has the measure of a pass. -/
theorem safe_loop (h : Safe num s (.loop c invs m b k)) : Holds s invs ∧ ∃ v, c.run s = some v ∧
    (v = true → ∃ u, m.sides s = some u) := by
  have h' := not_or.mp h.ok
  have h2 := not_or.mp h'.2
  obtain ⟨v, hv⟩ := of_none h2.1
  exact ⟨by_contra h'.1, v, hv, fun ht => of_none fun hm => h2.2 ⟨by rw [hv, ht], hm⟩⟩

/-- Where the loop never goes wrong a pass that comes to its end leaves the clauses true and the measure smaller. -/
theorem safe_pass {s' : Vals} {u : Nat × Nat} {tr : List Exchange} (h : Safe num s (.loop c invs m b k))
    (hc : c.run s = some true) (hu : m.sides s = some u) (hr : Run num s b tr (.fin s')) :
    Holds (s'.leave s.length) invs ∧ (∃ y, m.sides (s'.leave s.length) = some y ∧ Smaller y u) ∧
      Safe num (s'.leave s.length) (.loop c invs m b k) := by
  have h1 := (safe_loop h).1
  have h2 := by_contra fun hn => h _ (.loopWrong h1 hc hu hr hn)
  obtain ⟨h3, y, hy, hs⟩ := h2
  exact ⟨h3, ⟨y, hy, hs⟩, fun tr' h' => h _ (.loopPass h1 hc hu hr h3 hy hs h')⟩

theorem sides_zero {u : Nat × Nat} (h : m.sides s = some u) (hm : m.measure.2 = none) : u.2 = 0 := by
  obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
  rw [hm] at h
  cases h
  rfl

theorem free_of {r : Nat} (h : vs.Below n) (hr : n ≤ r) : vs.Free r :=
  fun v hv hc => absurd (h v hv _ hc) (Nat.not_lt.mpr hr)

/-- The lines after the body: they show nothing and leave the value of the condition. -/
theorem tail_onto {l : Nat} {S : Regs} {u y : Nat × Nat} {v : Bool} (hS : vs.Hold s S) (hw : S.Words)
    (hv : vs.Below n) (hg : n ≤ g) (hl : g + 1 + m.measureRegs ≤ l) (h1 : S.num (g + 1) = u.1)
    (h2 : m.measure.2.isSome → S.num (g + 1 + 1) = u.2) (hu : m.measure.2 = none → u.2 = 0) (hi : Holds s invs)
    (hy : m.sides s = some y) (hs : Smaller y u) (hc : c.run s = some v) :
    ∃ T, Past n S T ∧ T.num g = bit v ∧ Onto S (loopTail vs c invs m g l) T .done := by
  have hgl : g + 1 < l := by
    have : 1 ≤ m.measureRegs := by
      rw [Num.measureRegs]
      split <;> omega
    omega
  have hnl : n ≤ l := by omega
  have hb := hv.mono hnl
  obtain ⟨S1, p1, o1⟩ := assertAll_onto (k := measureEnd vs m (g + 1) (l + invs.length) (c.test vs g .done)) invs hS hw
    hb (Nat.le_refl l) hi
  have h2' : m.measure.2.isSome → S1.num (g + 1 + 1) = u.2 := fun h => by
    refine (p1.num _ ?_).trans (h2 h)
    rw [Num.measureRegs] at hl
    split at hl
    · omega
    · rename_i hm
      rw [hm] at h
      cases h
  have hx : m.measure.2.isSome → g + 1 + 1 < l := fun h => by
    rw [Num.measureRegs] at hl
    split at hl
    · omega
    · rename_i hm
      rw [hm] at h
      cases h
  obtain ⟨S2, p2, o2⟩ := measureEnd_onto (k := c.test vs g .done) (hS.past hb p1) (p1.words hw)
    (hb.mono (Nat.le_add_right l invs.length)) (x := g + 1) (Nat.lt_of_lt_of_le hgl (Nat.le_add_right _ _))
    ((p1.num _ hgl).trans h1) h2' hu hy hs fun h => Nat.lt_of_lt_of_le (hx h) (Nat.le_add_right _ _)
  have p := p1.trans (p2.mono (Nat.le_add_right l invs.length))
  have o3 := test_onto (k := .done) (hS.past hb p) (p.words hw) (hv.mono hg) hc
  exact ⟨_, (p.mono hnl).trans (past_set S2 (bit v) hg), set_val g (bit_lt v), (o1.trans o2).trans o3⟩

variable {l : Nat} {x kk tl : KCode}

/-- The setting of one loop: what holds of its body and of what follows it. -/
structure Setting (num : Numbers) (vs : Homes) (n g l : Nat) (c : Cond) (invs : List Cond) (m : Num) (b k : Body)
    (x kk tl : KCode) : Prop where
  body : ∀ s R, Fit num vs (g + 1 + m.measureRegs) s R → Safe num s b →
    Both (Run num s b) (Lines R x) (After num vs (g + 1 + m.measureRegs) R)
  next : ∀ s R, Fit num vs n s R → Safe num s k → Both (Run num s k) (Lines R kk) (After num vs n R)
  below : vs.Below n
  start : n ≤ g
  past : g + 1 + m.measureRegs ≤ l
  tail : tl = if b.ends then .done else loopTail vs c invs m g l

/-- The start of a pass: its lines come to the body with the measure kept. -/
theorem pass_start (h : Setting num vs n g l c invs m b k x kk tl) {R : Regs} {u : Nat × Nat} (hf : Fit num vs n s R)
    (hu : m.sides s = some u) : ∃ S, Past (g + 1) R S ∧ Fit num vs (g + 1 + m.measureRegs) s S ∧ S.num (g + 1) = u.1 ∧
      (m.measure.2.isSome → S.num (g + 1 + 1) = u.2) ∧ ∀ y, Onto R (measureStart vs m (g + 1) y) S y := by
  have hb := h.below.mono (Nat.le_succ_of_le h.start)
  obtain ⟨S, h1, h2, h3, _, ho⟩ := measureStart_onto hf.hold hf.words hb hu
  exact ⟨S, h1, ⟨hf.hold.past hb h1, h1.words hf.words, hb.mono (Nat.le_add_right _ _), hf.apart, hf.keys.past h1,
    fun l hl => Nat.lt_of_lt_of_le (hf.low l hl) (Nat.le_trans h.start (by omega))⟩, h2, h3, ho⟩

/-- The registers after the body, with the lines of the end of the pass run. -/
theorem pass_end (h : Setting num vs n g l c invs m b k x kk tl) {R S S' : Regs} {u : Nat × Nat} {s' : Vals}
    {tr : List Exchange} (hs : Safe num s (.loop c invs m b k)) (hf : Fit num vs n s R) (hc : c.run s = some true)
    (hu : m.sides s = some u) (hp : Past (g + 1) R S) (h1 : S.num (g + 1) = u.1)
    (h2 : m.measure.2.isSome → S.num (g + 1 + 1) = u.2) (hr : Run num s b tr (.fin s'))
    (ha : After num vs (g + 1 + m.measureRegs) S s' S') :
    ∃ T v, Head num vs n g c invs (s'.leave s.length) T v ∧ Onto S' tl T .done ∧ ∀ r, r < n → vs.Free r →
      T.num r = R.num r := by
  obtain ⟨hi, ⟨y, hy, hsm⟩, hs'⟩ := safe_pass hs hc hu hr
  obtain ⟨_, v, hv, _⟩ := safe_loop hs'
  have hm1 : 1 ≤ m.measureRegs := by
    rw [Num.measureRegs]
    split <;> omega
  have hl := hf.hold.length
  have hh : vs.Hold (s'.leave s.length) S' := by rw [hl]; exact ha.hold
  have k1 : S'.num (g + 1) = u.1 :=
    (ha.keep _ (by omega) (free_of h.below (Nat.le_succ_of_le h.start))).trans h1
  have k2 : m.measure.2.isSome → S'.num (g + 1 + 1) = u.2 := fun hm => by
    refine (ha.keep _ ?_ (free_of h.below (Nat.le_succ_of_le (Nat.le_succ_of_le h.start)))).trans (h2 hm)
    rw [Num.measureRegs]
    split
    · omega
    · rename_i h0
      rw [h0] at hm
      cases hm
  have he : b.ends = false := by
    by_contra he
    exact ends_stops hr (Bool.not_eq_false _ ▸ he)
  obtain ⟨T, p, ht, ho⟩ := tail_onto hh ha.words h.below h.start h.past k1 k2 (sides_zero hu) hi hy hsm hv
  have hfn := free_of h.below (Nat.le_refl n)
  refine ⟨T, v, ⟨⟨hh.past h.below p, p.words ha.words, h.below, hf.apart, ha.keys.past p, hf.low⟩, hi, hv, ht⟩, ?_,
    fun r hr hfr => ?_⟩
  · rw [h.tail, he]
    exact ho
  · have hng := h.start
    exact (p.num r hr).trans ((ha.keep r (by omega) hfr).trans (hp.num r (by omega)))

/-- Every run of the loop is a run of its lines. -/
theorem loop_there (h : Setting num vs n g l c invs m b k x kk tl) {B : Body} {tr : List Exchange} {o : Outcome}
    (hr : Run num s B tr o) : B = .loop c invs m b k → ∀ R v, Safe num s B → Head num vs n g c invs s R v →
      ∃ e, Lines R (.loop g (measureStart vs m (g + 1) (x.app tl)) kk) tr e ∧ Meets (After num vs n R) o e := by
  induction hr with
  | cut => exact fun _ _ _ _ _ => ⟨.cut, .cut _ _, trivial⟩
  | wrong hw => exact fun _ _ _ hs _ => absurd hw hs.ok
  | loopWrong h1 h2 h3 h4 h5 => exact fun _ _ _ hs _ => absurd (.loopWrong h1 h2 h3 h4 h5) (hs _)
  | loopEnd h1 h2 h3 _ =>
    rintro ⟨⟩ R v hs hh
    obtain rfl : false = v := Option.some.inj (h2.symm.trans hh.cond)
    obtain ⟨e, h4, h5⟩ := (h.next _ _ hh.fit fun tr hr => hs tr (.loopEnd h1 h2 hr)).there _ _ h3
    exact ⟨e, .loopEnd hh.test h4, h5⟩
  | loopStop h1 h2 h3 h4 h5 _ =>
    rintro ⟨⟩ R v hs hh
    obtain rfl : true = v := Option.some.inj (h2.symm.trans hh.cond)
    obtain ⟨S, p, hf, _, _, ho⟩ := pass_start h hh.fit h3
    obtain ⟨e, h6, h7⟩ := (h.body _ _ hf fun tr hr => hs tr (.loopStop h1 h2 h3 hr trivial)).there _ _ h4
    obtain ⟨h8, _, h9⟩ := h7.stops (J' := After num vs n R) (.inl h5)
    exact ⟨e, .loopStop (by rw [hh.test]; exact Nat.one_ne_zero) ((ho _ _ _).mpr (app_stops h6 h9 _)) h9, h8⟩
  | loopPass h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
    rintro ⟨⟩ R v hs hh
    obtain rfl : true = v := Option.some.inj (h2.symm.trans hh.cond)
    obtain ⟨S, p, hf, k1, k2, ho⟩ := pass_start h hh.fit h3
    obtain ⟨e, h9, h10⟩ := (h.body _ _ hf fun tr hr => hs tr (.loopStop h1 h2 h3 hr trivial)).there _ _ h4
    obtain ⟨S', rfl, ha⟩ := h10.fin
    obtain ⟨T, v, hh', ho', hk⟩ := pass_end h hs hh.fit h2 h3 p k1 k2 h4 ha
    obtain ⟨e, h11, h12⟩ := ih rfl T v (fun tr hr => hs _ (.loopPass h1 h2 h3 h4 h5 h6 h7 hr)) hh'
    have hb := (ho _ _ _).mpr (app_fin h9 rfl ((ho' _ _).mpr (.done T)))
    rw [List.append_nil] at hb
    exact ⟨e, .loopPass (by rw [hh.test]; exact Nat.one_ne_zero) hb h11,
      h12.mono fun s' S h => h.weaken (Nat.le_refl n) hk⟩
  | _ => exact fun he => by cases he

/-- Every run of the lines of the loop is a run of the loop. -/
theorem loop_back (h : Setting num vs n g l c invs m b k x kk tl) {K : KCode} {R : Regs} {tr : List Exchange} {e : End}
    (hr : Lines R K tr e) : K = .loop g (measureStart vs m (g + 1) (x.app tl)) kk → ∀ s v,
      Safe num s (.loop c invs m b k) → Head num vs n g c invs s R v →
      ∃ o, Run num s (.loop c invs m b k) tr o ∧ Meets (After num vs n R) o e := by
  induction hr with
  | cut => exact fun _ _ _ _ _ => ⟨.cut _, .cut _ _, trivial⟩
  | loopEnd h0 h1 _ =>
    rintro ⟨⟩ s v hs hh
    have hv : v = false := by
      cases v with
      | false => rfl
      | true => rw [hh.test] at h0; cases h0
    subst hv
    obtain ⟨o, h4, h5⟩ := (h.next _ _ hh.fit fun tr hr => hs tr (.loopEnd hh.holds hh.cond hr)).back _ _ h1
    exact ⟨o, .loopEnd hh.holds hh.cond h4, h5⟩
  | loopStop h0 h1 h2 _ =>
    rintro ⟨⟩ s v hs hh
    have hv : v = true := by
      cases v with
      | true => rfl
      | false => exact absurd hh.test h0
    subst hv
    obtain ⟨_, v', hv', hu⟩ := safe_loop hs
    obtain rfl : v' = true := Option.some.inj (hv'.symm.trans hh.cond)
    obtain ⟨u, hu⟩ := hu rfl
    obtain ⟨S, p, hf, k1, k2, ho⟩ := pass_start h hh.fit hu
    have hb := h.body _ _ hf fun tr hr => hs tr (.loopStop hh.holds hh.cond hu hr trivial)
    rcases (lines_app _ _ _ _ _).mp ((ho _ _ _).mp h1) with ⟨t, t', S', rfl, h3, h4⟩ | ⟨h3, _⟩
    · obtain ⟨o', h5, h6⟩ := hb.back _ _ h3
      obtain ⟨s', rfl, ha⟩ := h6.fin'
      obtain ⟨T, v, hh', ho', hk⟩ := pass_end h hs hh.fit hh.cond hu p k1 k2 h5 ha
      obtain ⟨hi, ⟨y, hy, hsm⟩, _⟩ := safe_pass hs hh.cond hu h5
      cases (ho' _ _).mp h4 with
      | cut => exact ⟨.cut _, .loopPass hh.holds hh.cond hu h5 hi hy hsm (.cut _ _), trivial⟩
      | done => cases h2
    · obtain ⟨o', h5, h6⟩ := hb.back _ _ h3
      obtain ⟨h7, h8, _⟩ := h6.stops (J' := After num vs n _) (.inr h2)
      exact ⟨o', .loopStop hh.holds hh.cond hu h5 h8, h7⟩
  | loopPass h0 h1 h2 _ ih =>
    rintro ⟨⟩ s v hs hh
    have hv : v = true := by
      cases v with
      | true => rfl
      | false => exact absurd hh.test h0
    subst hv
    obtain ⟨_, v', hv', hu⟩ := safe_loop hs
    obtain rfl : v' = true := Option.some.inj (hv'.symm.trans hh.cond)
    obtain ⟨u, hu⟩ := hu rfl
    obtain ⟨S, p, hf, k1, k2, ho⟩ := pass_start h hh.fit hu
    have hb := h.body _ _ hf fun tr hr => hs tr (.loopStop hh.holds hh.cond hu hr trivial)
    rcases (lines_app _ _ _ _ _).mp ((ho _ _ _).mp h1) with ⟨t, t', S', rfl, h3, h4⟩ | ⟨_, h3⟩
    · obtain ⟨o', h5, h6⟩ := hb.back _ _ h3
      obtain ⟨s', rfl, ha⟩ := h6.fin'
      obtain ⟨T, v, hh', ho', hk⟩ := pass_end h hs hh.fit hh.cond hu p k1 k2 h5 ha
      obtain ⟨hi, ⟨y, hy, hsm⟩, hs'⟩ := safe_pass hs hh.cond hu h5
      cases (ho' _ _).mp h4 with
      | done =>
        obtain ⟨o, h7, h8⟩ := ih rfl _ v hs' hh'
        rw [List.append_nil]
        exact ⟨o, .loopPass hh.holds hh.cond hu h5 hi hy hsm h7, h8.mono fun s' S h => h.weaken (Nat.le_refl n) hk⟩
    · exact h3.elim
  | _ => exact fun he => by cases he

theorem keeps_loop (ihb : Keeps num b) (ih : Keeps num k) : Keeps num (.loop c invs m b k) := by
  intro vs n s R hf hs
  obtain ⟨hi, v, hv, _⟩ := safe_loop hs
  let g := n + invs.length
  let bl := b.low num vs (g + 1 + m.measureRegs)
  have hbl : g + 1 + m.measureRegs ≤ bl.2 := low_le num b vs _
  let tl := if b.ends then (KCode.done, bl.2) else
      (loopTail vs c invs m g bl.2, bl.2 + invs.length + m.measureRegs)
  have hng : n ≤ g := Nat.le_add_right n _
  have hnt : n ≤ tl.2 := by
    show n ≤ (if b.ends then (KCode.done, bl.2) else
      (loopTail vs c invs m g bl.2, bl.2 + invs.length + m.measureRegs)).2
    split
    · dsimp only
      omega
    · dsimp only
      omega
  have hset : Setting num vs n g bl.2 c invs m b k bl.1 (k.low num vs tl.2).1 tl.1 := by
    refine ⟨fun s R hf hs => ihb _ _ _ _ hf hs, fun s R hf hs => ?_, hf.below, hng, hbl, ?_⟩
    · exact (ih _ _ _ _ (hf.past (Past.refl _ _) hnt) hs).mono fun s' S h => h.weaken hnt fun _ _ _ => rfl
    · show (if b.ends then (KCode.done, bl.2) else
        (loopTail vs c invs m g bl.2, bl.2 + invs.length + m.measureRegs)).1 = _
      split <;> rfl
  let kl := KCode.loop g (measureStart vs m (g + 1) (bl.1.app tl.1)) (k.low num vs tl.2).1
  obtain ⟨S, p, ho⟩ := assertAll_onto (k := c.test vs g kl) invs hf.hold hf.words hf.below (Nat.le_refl n) hi
  have ho' := ho.trans (test_onto (k := kl) (hf.hold.past hf.below p) (p.words hf.words) (hf.below.mono hng) hv)
  have p' := p.trans (past_set S (bit v) hng)
  have hh : Head num vs n g c invs s (S.set g (bit v)) v :=
    ⟨hf.past p' (Nat.le_refl n), hi, hv, set_val g (bit_lt v)⟩
  have hJ : ∀ s' T, After num vs n (S.set g (bit v)) s' T → After num vs n R s' T := fun s' T h =>
    h.weaken (Nat.le_refl n) fun r hr _ => p'.num r hr
  constructor
  · intro tr o hr
    obtain ⟨e, h1, h2⟩ := loop_there hset hr rfl _ v hs hh
    exact ⟨e, (ho' _ _).mpr h1, h2.mono hJ⟩
  · intro tr e hr
    obtain ⟨o, h1, h2⟩ := loop_back hset ((ho' _ _).mp hr) rfl _ v hs hh
    exact ⟨o, h1, h2.mono hJ⟩

end loop

/-- The lines of every block do what the block does. -/
theorem keeps_body (hn : num.Small) (b : Body) : Keeps num b := by
  induction b with
  | done => exact keeps_done
  | ret => exact keeps_ret hn
  | letNum x mu t e k ih => exact keeps_letNum ih
  | setNum x e k ih => exact keeps_setNum ih
  | letLoad x mu a e k ih => exact keeps_letLoad ih
  | setLoad x a e k ih => exact keeps_setLoad ih
  | store a e v k ih => exact keeps_store ih
  | alloc a mu e b k ihb ih => exact keeps_alloc ihb ih
  | free a k ih => exact keeps_free ih
  | send c e k ih => exact keeps_send hn.word ih
  | ask q c e k ih => exact keeps_ask hn.word ih
  | poll x mu a i b k ihb ih => exact keeps_poll ihb ih
  | ite c t k iht ih => exact keeps_ite iht ih
  | alt c t e k iht ihe ih => exact keeps_alt iht ihe ih
  | loop c invs m b k ihb ih => exact keeps_loop ihb ih
  | more f on xs es b e k ihb ihe ih => exact keeps_more hn ihb ihe ih
  | assert c k ih => exact keeps_assert ih

end Gabbro.Core.Lang.M0a
