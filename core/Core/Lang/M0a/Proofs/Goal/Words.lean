module

public import Core.Lang.M0a.Proofs.Decls.More
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  The numbers in the code of an accepted program are words: the checker reads every number the text of the program
  gives, and the translation adds only 0, 1 and the numbers of channels.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Every number of the expression is a word. -/
def KExpr.Words : KExpr → Prop
  | .lit n => n < wordBound
  | .reg _ => True
  | .bin _ a b => a.Words ∧ b.Words

/-- Every number an instruction line of a thin form names is a word. -/
def Extra.Words : Extra → Prop
  | .spawn _ _ n | .mark n | .require n | .unlock n | .switchDomain n | .mac _ _ _ n | .seal _ _ n => n < wordBound
  | .lock n m | .allocP _ _ _ n m | .sendL _ _ n m | .sendR _ _ n m | .sendBy _ _ n m _ => n < wordBound ∧ m < wordBound
  | .allocL _ _ _ l k n => l < wordBound ∧ k ≤ 2 ∧ n < wordBound
  | _ => True

/-- The channel an instruction line names is a word. -/
def Atom.Words : Atom → Prop
  | .more x _ => x.Words
  | .send _ _ c => c < wordBound
  | _ => True

/-- Every number of the tree is a word. -/
def KCode.Words : KCode → Prop
  | .done => True
  | .set _ e k => e.Words ∧ k.Words
  | .atom a k => a.Words ∧ k.Words
  | .cond _ t k | .loop _ t k => t.Words ∧ k.Words
  | .alt _ t e k => t.Words ∧ e.Words ∧ k.Words

/-- Every number the source expression names is a word. -/
def Num.Words : Num → Prop
  | .lit n => n < wordBound
  | .var _ | .len _ => True
  | .paren e | .cast e _ => e.Words
  | .bin _ a b => a.Words ∧ b.Words

theorem lit_zero : 0 < wordBound := Nat.two_pow_pos 64
theorem lit_one : 1 < wordBound := Nat.one_lt_two_pow (Nat.succ_ne_zero 63)

theorem KCode.Words.app {k m : KCode} (hk : k.Words) (hm : m.Words) : (k.app m).Words := by
  induction k with
  | done => exact hm
  | set r e k ih | atom a k ih => exact ⟨hk.1, ih hk.2⟩
  | cond r t k _ ih | loop r t k _ ih => exact ⟨hk.1, ih hk.2⟩
  | alt r t e k _ _ ih => exact ⟨hk.1, hk.2.1, ih hk.2.2⟩

theorem ty_words {g : Decls} {vars : List Slot} (e : Num) : ∀ {t}, e.ty g vars = .ok t → e.Words := by
  induction e with
  | lit n =>
    intro t ht
    rw [Num.ty] at ht
    split at ht
    · assumption
    · cases ht
  | var x | len a => exact fun _ => trivial
  | paren e ih => exact fun ht => ih ht
  | cast e u ih =>
    intro t ht
    obtain ⟨_, ht, _⟩ := bind_ok ht
    exact ih ht
  | bin o a b iha ihb =>
    intro t ht
    obtain ⟨_, ha, ht⟩ := bind_ok ht
    obtain ⟨_, hb, _⟩ := bind_ok ht
    exact ⟨iha ha, ihb hb⟩

theorem asked_words {g : Decls} {vars : List Slot} {e : Num} {t : Ty} {u : Unit} (h : e.asked g vars t = .ok u) :
    e.Words := by
  obtain ⟨_, h, _⟩ := bind_ok h
  exact ty_words e h

theorem letTy_words {g : Decls} {vars : List Slot} {e : Num} : ∀ {t : Option Ty} {u : Ty},
    letTy g vars e t = .ok u → e.Words
  | some _, _, h => by
    obtain ⟨_, h, _⟩ := bind_ok h
    exact asked_words h
  | none, _, h => by
    obtain ⟨_, h, _⟩ := bind_ok h
    exact ty_words e h

theorem indexOk_words {g : Decls} {vars : List Slot} {len : Term} {e : Num} {f f' : Facts}
    (h : indexOk g vars len e f = .ok f') : e.Words := by
  obtain ⟨_, h, _⟩ := bind_ok h
  exact ty_words e h

theorem Num.Words.low {vs : Homes} {e : Num} (h : e.Words) : (e.low vs).Words := by
  induction e with
  | lit n => exact h
  | var x | len a => exact trivial
  | paren e ih | cast e t ih => exact ih h
  | bin o a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

theorem KExpr.Words.isZero {e : KExpr} (h : e.Words) : e.isZero.Words := ⟨h, lit_zero⟩

/-- Both sides of the comparison have words for numbers. -/
def Cmp.Words (c : Cmp) : Prop := c.a.Words ∧ c.b.Words

theorem cond_words {g : Decls} {vars : List Slot} {c : Cond} {u : Unit} (h : c.ty g vars = .ok u) :
    ∀ x ∈ c.all, x.Words := fun x hx => by
  have h := forM_ok h x hx
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, hb, _⟩ := bind_ok h
  exact ⟨ty_words _ ha, ty_words _ hb⟩

theorem Cmp.Words.low {vs : Homes} {c : Cmp} (h : c.Words) : (c.low vs).Words := by
  have ha := h.1.low (vs := vs)
  have hb := h.2.low (vs := vs)
  rw [Cmp.low]
  cases c.op
  · exact ⟨ha, hb⟩
  · exact KExpr.Words.isZero ⟨ha, hb⟩
  all_goals first
    | exact ⟨ha, hb⟩
    | exact ⟨hb, ha⟩
    | exact KExpr.Words.isZero ⟨ha, hb⟩
    | exact KExpr.Words.isZero ⟨hb, ha⟩

theorem testMore_words {vs : Homes} {r : Nat} {k : KCode} (hk : k.Words) : ∀ {cs : List Cmp}, (∀ c ∈ cs, c.Words) →
    (testMore vs r k cs).Words
  | [], _ => hk
  | c :: _, h => ⟨⟨(h c List.mem_cons_self).low, trivial⟩,
    testMore_words hk fun x hx => h x (List.mem_cons_of_mem c hx)⟩

theorem test_words {vs : Homes} {r : Nat} {k : KCode} {c : Cond} (h : ∀ x ∈ c.all, x.Words) (hk : k.Words) :
    (c.test vs r k).Words :=
  ⟨(h _ List.mem_cons_self).low, testMore_words hk fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem assertAll_words {vs : Homes} {k : KCode} (hk : k.Words) : ∀ {cs : List Cond} {n : Nat},
    (∀ c ∈ cs, ∀ x ∈ c.all, x.Words) → (assertAll vs n cs k).Words
  | [], _, _ => hk
  | c :: _, _, h => test_words (h c List.mem_cons_self)
      ⟨trivial, assertAll_words hk fun x hx => h x (List.mem_cons_of_mem c hx)⟩

theorem measure_words {m : Num} (h : m.Words) : m.measure.1.Words ∧ ∀ b, m.measure.2 = some b → b.Words := by
  induction m with
  | paren e ih | cast e t ih => exact ih h
  | bin o a b _ _ =>
    cases o with
    | sub => exact ⟨h.1, fun _ hb => by cases hb; exact h.2⟩
    | _ => exact ⟨h, fun _ hb => by cases hb⟩
  | _ => exact ⟨h, fun _ hb => by cases hb⟩

theorem measureStart_words {vs : Homes} {m : Num} {x : Nat} {k : KCode} (h : m.Words) (hk : k.Words) :
    (measureStart vs m x k).Words := by
  obtain ⟨h1, h2⟩ := measure_words h
  refine ⟨h1.low, ?_⟩
  split
  · exact hk
  · rename_i b hb
    exact ⟨(h2 b hb).low, hk⟩

theorem measureEnd_words {vs : Homes} {m : Num} {x n : Nat} {k : KCode} (h : m.Words) (hk : k.Words) :
    (measureEnd vs m x n k).Words := by
  obtain ⟨h1, h2⟩ := measure_words h
  rw [measureEnd]
  split
  · exact ⟨⟨h1.low, trivial⟩, trivial, hk⟩
  · rename_i b hb
    have hb := (h2 b hb).low (vs := vs)
    exact ⟨KExpr.Words.isZero ⟨h1.low, hb⟩, trivial, ⟨⟨h1.low, hb⟩, trivial, trivial⟩, trivial, hk⟩

theorem looks_words {i p n : Nat} {k : KCode} (hi : i < wordBound) (hk : k.Words) : (looks i p n k).Words :=
  ⟨hi, lit_zero, lit_one, ⟨trivial, trivial, ⟨trivial, lit_one⟩, ⟨⟨trivial, lit_zero⟩, lit_zero, trivial⟩, trivial⟩,
    hk⟩

theorem spawnLines_words {num : Numbers} {c n : Nat} {h : (Extra.spawn (n + 1) n 0).on = true} {k : KCode}
    (hk : k.Words) : (spawnLines num c n h k).Words := by
  have shares : ∀ ls : List Nat, (shareAll n ls).Words := by
    intro ls
    induction ls with
    | nil => exact trivial
    | cons l ls ih => exact ⟨trivial, ih⟩
  unfold spawnLines
  split
  · exact ⟨lit_zero, hk⟩
  · exact ⟨⟨lit_zero, lit_zero⟩, lit_zero, shares _, lit_zero, hk⟩

/-- Every number in the code of a block the checker accepts is a word. -/
theorem Body.low_words {num : Numbers} (hn : ∀ x, num x < wordBound) (hd : ∀ l ∈ num.drops, l < wordBound)
    {g : Decls} (b : Body) :
    ∀ {p : Place} {ws : List Place}, b.check g p = .ok ws → ∀ vs n, (b.low num vs n).1.Words := by
  induction b with
  | done => exact fun _ _ _ => trivial
  | ret =>
    exact fun _ _ _ => close_ind (Q := KCode.Words) ⟨trivial, trivial⟩ (fun _ _ h => ⟨lit_zero, h⟩)
      (fun l hl _ h => ⟨⟨hd l hl, hd l hl⟩, trivial, hd l hl, h⟩) fun _ _ _ h => ⟨trivial, h⟩
  | letNum x mu t e k ih =>
    intro p ws h vs n
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(letTy_words h1).low, ih h _ _⟩
  | setNum x e k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(asked_words h1).low, ih h _ _⟩
  | letLoad x mu a e k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(indexOk_words h1).low, trivial, ih h _ _⟩
  | setLoad x a e k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    exact ⟨(indexOk_words h1).low, trivial, ih h _ _⟩
  | store a e v k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(indexOk_words h1).low, (asked_words h2).low, trivial, ih h _ _⟩
  | alloc a mu e l k ihl ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(asked_words h1).low, ⟨trivial, trivial, lit_zero⟩, trivial, ⟨trivial, lit_zero⟩, ihl h2 _ _, ih h _ _⟩
  | free a k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨trivial, ih h _ _⟩
  | send c e k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(asked_words h1).low, hn _, hn _, ih h _ _⟩
  | ask x q e k ih =>
    intro p ws h vs n
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact ⟨(asked_words h1).low, hn _, hn _, trivial, ih h _ _⟩
  | poll x mu a i l k ihl ih =>
    intro p ws h vs n
    rw [Body.check] at h
    have hq : ∃ n q t, findSlot p.vars a = some ⟨n, .ans q, t⟩ := by
      split at h
      · rename_i hs
        exact ⟨_, _, _, hs⟩
      · cases h
      · cases h
    obtain ⟨_, q, t, hq⟩ := hq
    rw [hq] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact looks_words (decide_eq_true_eq.mp (need_ok h1)) ⟨⟨trivial, lit_zero⟩, ihl h2 _ _, trivial, ih h _ _⟩
  | ite c t k iht ih =>
    intro p ws h vs n
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine test_words (cond_words h1) ⟨iht h2 _ _, ?_⟩
    split at h
    · rename_i hk
      cases k with
      | done => exact trivial
      | _ => cases hk
    · exact ih h _ _
  | alt c t e k iht ihe ih =>
    intro p ws h vs n
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h3, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    have hd : k.isDone = true → ∀ vs n, (k.low num vs n).1.Words := fun hk => by
      cases k with
      | done => exact fun _ _ => trivial
      | _ => cases hk
    refine test_words (cond_words h1) ⟨iht h2 _ _, ihe h3 _ _, ?_⟩
    split at h
    · split at h
      · rename_i hk
        exact hd hk _ _
      · cases h
    · obtain ⟨_, _, h⟩ := bind_ok h
      split at h
      · rename_i hk
        exact hd hk _ _
      · exact ih h _ _
  | loop c invs m b k ihb ih =>
    intro p ws h vs n
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, hc, h1⟩ := bind_ok h1
    obtain ⟨_, hi, h1⟩ := bind_ok h1
    obtain ⟨_, hm, _⟩ := bind_ok h1
    have hc := cond_words hc
    have hi : ∀ i ∈ invs, ∀ x ∈ i.all, x.Words := fun i hx => cond_words (forM_ok hi i hx)
    have hm := ty_words m hm
    refine assertAll_words ?_ hi
    refine test_words hc ?_
    refine ⟨measureStart_words hm ((ihb h2 _ _).app ?_), ih h _ _⟩
    split
    · exact trivial
    · exact assertAll_words (measureEnd_words hm (test_words (k := .done) hc trivial)) hi
  | more f on xs es l e k ihb ihe ih =>
    intro p ws h vs n
    cases more_ok h with
    | start _ _ he _ _ hk =>
      exact ⟨hn _, spawnLines_words ⟨KExpr.Words.isZero trivial, ihe he _ _, ih hk _ _⟩⟩
    | wait _ _ _ _ hk => exact ⟨trivial, ih hk _ _⟩
    | @lock _ _ _ _ _ _ _ w m _ _ _ _ _ hb _ _ hk =>
      refine ⟨⟨hn _, hn _⟩, lit_zero, trivial, (ihb hb _ _).app ⟨lit_zero, trivial, hn _, ?_⟩⟩
      split at hk
      · rename_i hd
        cases k with
        | done => exact trivial
        | _ => cases hd
      · exact ih hk _ _
  | assert c k ih =>
    intro p ws h vs n
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact test_words (cond_words h1) ⟨trivial, ih h _ _⟩

end Gabbro.Core.Lang.M0a
