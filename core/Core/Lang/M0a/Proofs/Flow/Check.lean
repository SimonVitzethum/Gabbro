module

public import Core.Lang.M0a.Proofs.Flow.Body
public import Core.Lang.M0a.Proofs.Decls.More

/-
  Every form of a checked block lowers to lines that read only written registers; the text of a program in order writes
  every register before it reads it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {g : Decls} {num : Name → Nat}

/-- What the induction gives for a block. -/
def Low (g : Decls) (num : Name → Nat) (b : Body) : Prop :=
  ∀ p ws vs, b.check g p = .ok ws → Matches p.vars vs → Lowers num b vs ws

theorem cons_sub {c : Cell} {L : List Cell} : L ⊆ c :: L := List.subset_cons_self _ _

theorem cons_sub2 {c d : Cell} {L : List Cell} : L ⊆ c :: d :: L := List.subset_cons_of_subset _ cons_sub

theorem one_sub {c : Cell} {L : List Cell} (h : c ∈ L) : [c] ⊆ L := List.cons_subset.mpr ⟨h, List.nil_subset _⟩

theorem two_sub {c d : Cell} {L : List Cell} (h : c ∈ L) (h' : d ∈ L) : [c, d] ⊆ L :=
  List.cons_subset.mpr ⟨h, one_sub h'⟩

theorem low_letNum {x : Name} {mu : Bool} {t : Option Ty} {e : Num} {k : Body} (ih : Low g num k) :
    Low g num (.letNum x mu t e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, ht, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hk := fun n => ih _ _ ((x, .word n) :: vs) h (.cons ⟨rfl, trivial⟩ hm)
  exact ⟨fun n L hv => ⟨letTy_fed hm hv ht, (hk n).1 _ _ ((hv.mono cons_sub).cons (one_sub List.mem_cons_self))⟩,
    ends_cons (hk 0).2⟩

theorem low_setNum {x : Name} {e : Num} {k : Body} (ih : Low g num k) : Low g num (.setNum x e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hk := ih _ _ vs h (hm.update fun _ => ⟨rfl, .inl rfl⟩)
  exact ⟨fun n L hv => ⟨asked_fed hm hv he, hk.1 _ _ (hv.mono cons_sub)⟩, hk.2⟩

theorem low_letLoad {x a : Name} {mu : Bool} {e : Num} {k : Body} (ih : Low g num k) :
    Low g num (.letLoad x mu a e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, ha⟩ := livingArray_ok ha
  have hk := fun n => ih _ _ ((x, .word n) :: vs) h (.cons ⟨rfl, trivial⟩ hm)
  exact ⟨fun n L hv => ⟨indexOk_fed hm hv he, two_sub List.mem_cons_self (List.mem_cons_of_mem _ ((hm.arr ha).2 L hv).1),
    (hk _).1 _ _ ((hv.mono cons_sub2).cons (one_sub List.mem_cons_self))⟩, ends_cons (hk 0).2⟩

theorem low_setLoad {x a : Name} {e : Num} {k : Body} (ih : Low g num k) : Low g num (.setLoad x a e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, ha⟩ := livingArray_ok ha
  have hk := ih _ _ vs h (hm.update fun _ => ⟨rfl, .inl rfl⟩)
  exact ⟨fun n L hv => ⟨indexOk_fed hm hv he, two_sub List.mem_cons_self (List.mem_cons_of_mem _ ((hm.arr ha).2 L hv).1),
    hk.1 _ _ (hv.mono cons_sub2)⟩, hk.2⟩

theorem low_store {a : Name} {e v : Num} {k : Body} (ih : Low g num k) : Low g num (.store a e v k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, hv', h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, ha⟩ := livingArray_ok ha
  have hk := ih _ _ vs h hm
  exact ⟨fun n L hv => ⟨indexOk_fed hm hv he, (asked_fed hm hv hv').mono cons_sub, List.cons_subset.mpr
    ⟨List.mem_cons_of_mem _ List.mem_cons_self, two_sub List.mem_cons_self (cons_sub2 ((hm.arr ha).2 L hv).1)⟩,
    hk.1 _ _ (hv.mono cons_sub2)⟩, hk.2⟩

theorem low_alloc {a : Name} {mu : Bool} {e : Num} {b k : Body} (ihb : Low g num b) (ih : Low g num k) :
    Low g num (.alloc a mu e b k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hb := ihb _ _ vs hb hm
  have hk := fun r n => ih _ _ ((a, .arr r n) :: vs) h (.cons ⟨rfl, trivial⟩ hm)
  refine ⟨fun n L hv => ⟨asked_fed hm hv he, ?_, one_sub List.mem_cons_self, ?_, List.mem_cons_self, ?_, ?_⟩,
    ends_cons (hk 0 0).2⟩
  · exact KExpr.Fed.bin (.reg List.mem_cons_self) (KExpr.Fed.isZero (.reg List.mem_cons_self))
  · exact KExpr.Fed.isZero (.reg List.mem_cons_self)
  · exact hb.1 _ _ (hv.mono fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (cons_sub2 h)))
  · refine (hk _ _).1 _ _ ((hv.mono fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (cons_sub2 h))).cons ?_)
    exact two_sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem low_free {a : Name} {k : Body} (ih : Low g num k) : Low g num (.free a k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, _, ha⟩ := livingArray_ok ha
  have hk := ih _ _ vs h hm.gone
  exact ⟨fun n L hv => ⟨one_sub ((hm.arr ha).2 L hv).1, hk.1 _ _ hv⟩, hk.2⟩

theorem low_send {c : Name} {e : Num} {k : Body} (ih : Low g num k) : Low g num (.send c e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hk := ih _ _ vs h hm
  exact ⟨fun n L hv => ⟨asked_fed hm hv he, KExpr.Fed.lit, two_sub List.mem_cons_self (List.mem_cons_of_mem _
    List.mem_cons_self), hk.1 _ _ (hv.mono cons_sub2)⟩, hk.2⟩

theorem low_ask {q c : Name} {e : Num} {k : Body} (ih : Low g num k) : Low g num (.ask q c e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hk := fun n => ih _ _ ((q, .ans n) :: vs) h (.cons ⟨rfl, trivial⟩ hm)
  exact ⟨fun n L hv => ⟨asked_fed hm hv he, KExpr.Fed.lit, two_sub List.mem_cons_self (List.mem_cons_of_mem _
    List.mem_cons_self), one_sub List.mem_cons_self, (hk _).1 _ _ ((hv.mono cons_sub2).cons
    (one_sub List.mem_cons_self))⟩, ends_cons (hk 0).2⟩

theorem low_poll {x a : Name} {mu : Bool} {i : Nat} {b k : Body} (ihb : Low g num b) (ih : Low g num k) :
    Low g num (.poll x mu a i b k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  have hq : ∃ n q t, findSlot p.vars a = some ⟨n, .ans q, t⟩ := by
    split at h
    · rename_i hs
      exact ⟨_, _, _, hs⟩
    · cases h
    · cases h
  obtain ⟨n, q, t, hq⟩ := hq
  rw [hq] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hb := ihb _ _ vs hb hm.gone
  have h : k.check g ⟨p.facts.fresh.2, ⟨x, .word mu .u64, p.facts.fresh.1⟩ :: goneSlot p.vars a, p.marks⟩ = .ok ws := h
  have hk := fun n => ih _ _ ((x, .word n) :: vs) h (.cons ⟨rfl, trivial⟩ hm.gone)
  refine ⟨fun n L hv => looks_fed ((hm.ans hq).2 L hv) ⟨?_, List.mem_cons_self, ?_, List.nil_subset _, ?_⟩,
    ends_cons (hk 0).2⟩
  · exact KExpr.Fed.isZero (.reg (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hb.1 _ _ (hv.mono fun _ h => cons_sub2 (cons_sub2 h))
  · exact (hk _).1 _ _ ((hv.mono fun _ h => List.mem_cons_of_mem _ (cons_sub2 (cons_sub2 h))).cons
      (one_sub List.mem_cons_self))

theorem low_assert {c : Cond} {k : Body} (ih : Low g num k) : Low g num (.assert c k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  have hk := ih _ _ vs h hm
  exact ⟨fun n L hv => test_fed (cond_fed hm hv hc) (assert_fed (hk.1 _ _ (hv.mono cons_sub))), hk.2⟩

theorem low_done : Low g num .done := fun p ws vs h hm => by
  rw [Body.check] at h
  cases h
  exact ⟨fun _ _ _ => trivial, fun w hw => ⟨[], by rw [List.mem_singleton.mp hw]; exact hm⟩⟩

theorem low_ret : Low g num .ret := fun p ws vs h hm => by
  rw [Body.check] at h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact ⟨fun _ _ _ => ⟨List.nil_subset _, trivial⟩, fun w hw => by cases hw⟩

theorem low_ite {c : Cond} {t k : Body} (iht : Low g num t) (ih : Low g num k) : Low g num (.ite c t k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, ht, h⟩ := bind_ok h
  obtain ⟨ws', hl, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨m, hg, h⟩ := bind_ok h
  have ht := iht _ _ vs ht hm
  have hl := leave_all hm.length ht.2 hl
  have hk : Lowers num k vs ws := by
    split at h
    · rename_i hd
      cases h
      rw [isDone_eq hd]
      exact ⟨fun _ _ _ => trivial, none_left fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ hm) (hl w)⟩
    · exact ih _ _ vs h (merge_ok (vs := vs) (by exact hm) hg)
  exact ⟨fun n L hv => test_fed (cond_fed hm hv hc) ⟨List.mem_cons_self, ht.1 _ _ (hv.mono cons_sub),
    hk.1 _ _ (hv.mono cons_sub)⟩, hk.2⟩

theorem low_alt {c : Cond} {t e k : Body} (iht : Low g num t) (ihe : Low g num e) (ih : Low g num k) :
    Low g num (.alt c t e k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨_, hc, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, ht, h⟩ := bind_ok h
  obtain ⟨ws', hl, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, he, h⟩ := bind_ok h
  obtain ⟨vs', hr, h⟩ := bind_ok h
  have ht := iht _ _ vs ht hm
  have he := ihe _ _ vs he hm
  have ha : ∀ w ∈ ws' ++ vs', Matches w.vars vs := fun w hw => (List.mem_append.mp hw).elim
    (leave_all hm.length ht.2 hl w) (leave_all hm.length he.2 hr w)
  have hk : Lowers num k vs ws := by
    split at h
    · split at h
      · rename_i hd
        cases h
        rw [isDone_eq hd]
        exact ⟨fun _ _ _ => trivial, fun _ hw => by cases hw⟩
      · cases h
    · rename_i w r hw
      rw [hw] at ha
      obtain ⟨m, hg, h⟩ := bind_ok h
      split at h
      · rename_i hd
        cases h
        rw [isDone_eq hd]
        exact ⟨fun _ _ _ => trivial, none_left ha⟩
      · exact ih _ _ vs h (merge_ok (ha w List.mem_cons_self) hg)
  exact ⟨fun n L hv => test_fed (cond_fed hm hv hc) ⟨List.mem_cons_self, ht.1 _ _ (hv.mono cons_sub),
    he.1 _ _ (hv.mono cons_sub), hk.1 _ _ (hv.mono cons_sub)⟩, hk.2⟩

theorem loopHead_ok {c : Cond} {invs : List Cond} {m : Num} {xs : List Name} {p q : Place} {vs : Homes}
    (hm : Matches p.vars vs) (h : loopHead g c invs m xs p = .ok q) : Matches q.vars vs ∧ ∀ L, vs.In L →
      (∀ d ∈ c.all, (d.low vs).Fed L) ∧ (∀ i ∈ invs, ∀ d ∈ i.all, (d.low vs).Fed L) ∧ (m.low vs).Fed L := by
  obtain ⟨_, h1, h⟩ := bind_ok h
  obtain ⟨_, h2, h⟩ := bind_ok h
  obtain ⟨_, h3, h⟩ := bind_ok h
  obtain ⟨f, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases h
  exact ⟨hm.forget xs f, fun L hv => ⟨cond_fed hm hv h1, fun i hi => cond_fed hm hv (forM_ok h2 i hi),
    num_fed hm hv m h3⟩⟩

theorem loopBody_vars {c : Cond} {m : Num} {p q : Place} (h : loopBody c m p = .ok q) : q.vars = p.vars := by
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  cases hb : m.measure.2 with
  | none =>
    rw [hb] at h
    cases h
    rfl
  | some b =>
    rw [hb] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    cases h
    rfl

theorem low_loop {c : Cond} {invs : List Cond} {m : Num} {b k : Body} (ihb : Low g num b) (ih : Low g num k) :
    Low g num (.loop c invs m b k) := by
  intro p ws vs h hm
  rw [Body.check] at h
  obtain ⟨q, hq, h⟩ := bind_ok h
  obtain ⟨q', hq', h⟩ := bind_ok h
  obtain ⟨_, hb, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨hn, hf⟩ := loopHead_ok hm hq
  have hb := ihb _ _ vs hb (by rw [loopBody_vars hq']; exact hn)
  have hk := ih _ _ vs h hn
  refine ⟨fun n L hv => ?_, hk.2⟩
  obtain ⟨h1, h2, h3⟩ := hf L hv
  rw [Body.low]
  dsimp only
  refine assertAll_fed (L := L) ?_ (List.Subset.refl _) h2
  refine test_fed h1 ⟨List.mem_cons_self, ?_, hk.1 _ _ (hv.mono cons_sub)⟩
  refine measureStart_fed (h3.mono cons_sub) fun M hM hx hy => (hb.1 _ _ (hv.mono fun _ h => hM (cons_sub h))).app ?_
  have hL : L ⊆ M := fun _ h => hM (cons_sub h)
  have hv' := hv.mono hL
  obtain ⟨h1, h2, h3⟩ := hf M hv'
  split
  · trivial
  · exact assertAll_fed (measureEnd_fed h3 hx hy (test_fed (k := .done) h1 trivial)) (List.Subset.refl _) h2

theorem low_more {f : Form} {on : f.on = true} {xs : List Name} {es : List Num} {b e k : Body} (ihe : Low g num e)
    (ih : Low g num k) : Low g num (.more f on xs es b e k) := by
  intro p ws vs h hm
  cases more_ok h with
  | start _ _ he _ hk =>
    have he := ihe _ _ vs he hm
    have hk := fun n => ih _ _ ((_, .ctx n) :: vs) hk (.cons ⟨rfl, trivial⟩ hm)
    refine ⟨fun n L hv => ⟨KExpr.Fed.lit, one_sub List.mem_cons_self, KExpr.Fed.isZero (.reg List.mem_cons_self),
      List.mem_cons_self, he.1 _ _ (hv.mono ?_), (hk _).1 _ _ ((hv.mono ?_).cons (one_sub ?_))⟩, ends_cons (hk 0).2⟩
    · exact List.subset_cons_of_subset _ cons_sub2
    · exact List.subset_cons_of_subset _ cons_sub2
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | wait _ _ hf hk =>
    have hk := ih _ _ vs hk hm.gone
    exact ⟨fun n L hv => ⟨one_sub ((hm.ctx hf).2 L hv), hk.1 _ _ hv⟩, hk.2⟩

/-- Every block in order lowers to lines that read only written registers. -/
theorem body_low (g : Decls) (num : Name → Nat) (b : Body) : Low g num b := by
  induction b with
  | done => exact low_done
  | ret => exact low_ret
  | letNum x mu t e k ih => exact low_letNum ih
  | setNum x e k ih => exact low_setNum ih
  | letLoad x mu a e k ih => exact low_letLoad ih
  | setLoad x a e k ih => exact low_setLoad ih
  | store a e v k ih => exact low_store ih
  | alloc a mu e b k ihb ih => exact low_alloc ihb ih
  | free a k ih => exact low_free ih
  | send c e k ih => exact low_send ih
  | ask q c e k ih => exact low_ask ih
  | poll x mu a i b k ihb ih => exact low_poll ihb ih
  | ite c t k iht ih => exact low_ite iht ih
  | alt c t e k iht ihe ih => exact low_alt iht ihe ih
  | loop c invs m b k ihb ih => exact low_loop ihb ih
  | more f on xs es b e k _ ihe ih => exact low_more ihe ih
  | assert c k ih => exact low_assert ih

/-- The text of a program in order writes every register before it reads it. -/
theorem Prog.Ok.writesFirst {p : Prog} (hp : p.Ok) : (elaborateText p.text).WritesFirst := by
  refine Prog.Ok.writesFirst_of fun c hc => ?_
  obtain ⟨g, ws, h, _⟩ := hp.contextChecked hc
  exact (body_low g p.number _ _ _ [] h .nil).1 0 [] fun _ hv => by cases hv

/-- Every accepted text writes every register before it reads it. -/
theorem accepts_writesFirst {text : String} (h : accepts text = true) : (elaborateText text).WritesFirst := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact hp.writesFirst

end Gabbro.Core.Lang.M0a
