module

public import Core.Lang.M0a.Proofs.Bounds.TollCode
public import Core.Lang.M0a.Proofs.Live.Costs
public import Core.Lang.M0a.Proofs.Live.Body
public import Core.Lang.M0a.Proofs.Decls.Single

/-
  The loops in the lines of a body: every way through one passes a look or a measure that holds, and without a `while`
  all of them look for an answer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {vs : Homes} {n : Nat} {k : KCode} {b : Bool}

theorem app_pay (k' : KCode) : ∀ (k : KCode) (b : Bool), (k.app k').pay b = k'.pay (k.pay b)
  | .done, _ => rfl
  | .set _ _ k, b => app_pay k' k b
  | .atom _ k, _ => app_pay k' k _
  | .cond _ _ k, _ => app_pay k' k _
  | .alt _ _ _ k, _ => app_pay k' k _
  | .loop _ _ k, _ => app_pay k' k _

theorem app_tolled {k' : KCode} (h' : k'.Tolled) : ∀ {k : KCode}, k.Tolled → (k.app k').Tolled
  | .done, _ => h'
  | .set _ _ k, h => app_tolled h' (k := k) h
  | .atom _ k, h => app_tolled h' (k := k) h
  | .cond _ _ k, h => ⟨h.1, app_tolled h' (k := k) h.2⟩
  | .alt _ _ _ k, h => ⟨h.1, h.2.1, app_tolled h' (k := k) h.2.2⟩
  | .loop _ _ k, h => ⟨h.1, h.2.1, app_tolled h' (k := k) h.2.2⟩

/-- Lines without a loop. -/
def KCode.Plain : KCode → Prop
  | .done => True
  | .set _ _ k | .atom _ k => k.Plain
  | .cond _ x k => x.Plain ∧ k.Plain
  | .alt _ x e k => x.Plain ∧ e.Plain ∧ k.Plain
  | .loop .. => False

theorem KCode.Plain.tolled : ∀ {k : KCode}, k.Plain → k.Tolled
  | .done, _ => trivial
  | .set _ _ k, h => KCode.Plain.tolled (k := k) h
  | .atom _ k, h => KCode.Plain.tolled (k := k) h
  | .cond _ _ _, h => ⟨h.1.tolled, h.2.tolled⟩
  | .alt _ _ _ _, h => ⟨h.1.tolled, h.2.1.tolled, h.2.2.tolled⟩

theorem KCode.Plain.polls : ∀ {k : KCode}, k.Plain → k.Polls
  | .done, _ => .done
  | .set _ _ k, h => .set (KCode.Plain.polls (k := k) h)
  | .atom _ k, h => .atom (KCode.Plain.polls (k := k) h)
  | .cond _ _ _, h => .cond h.1.polls h.2.polls
  | .alt _ _ _ _, h => .alt h.1.polls h.2.1.polls h.2.2.polls

theorem more_plain (r : Nat) (hk : k.Plain) : ∀ cs, (testMore vs r k cs).Plain
  | [] => hk
  | _ :: cs => ⟨trivial, more_plain r hk cs⟩

theorem test_plain (c : Cond) (r : Nat) (hk : k.Plain) : (c.test vs r k).Plain := more_plain r hk _

theorem asserts_plain (hk : k.Plain) : ∀ (cs : List Cond) (n : Nat), (assertAll vs n cs k).Plain
  | [], _ => hk
  | c :: cs, n => test_plain c n (k := .atom _ _) (asserts_plain hk cs (n + 1))

theorem start_plain (hk : k.Plain) (m : Num) (x : Nat) : (measureStart vs m x k).Plain := by
  rw [measureStart]
  show KCode.Plain (match m.measure.2 with | none => k | some b => .set (x + 1) (b.low vs) k)
  split <;> exact hk

theorem tail_plain (c : Cond) (invs : List Cond) (m : Num) (g l : Nat) : (loopTail vs c invs m g l).Plain := by
  refine asserts_plain ?_ invs l
  rw [measureEnd]
  split <;> exact test_plain c g (k := .done) trivial

theorem more_pay (r : Nat) (k : KCode) (b : Bool) : ∀ cs, (testMore vs r k cs).pay b = k.pay b
  | [] => rfl
  | _ :: cs => by
    rw [testMore, KCode.pay, KCode.pay, KCode.pay, Bool.and_self]
    exact more_pay r k b cs

theorem test_pay (c : Cond) (r : Nat) (k : KCode) (b : Bool) : (c.test vs r k).pay b = k.pay b := more_pay r k b _

/-- The end of a pass checks the measure. -/
theorem tail_pay (c : Cond) (invs : List Cond) (m : Num) (g l : Nat) (b : Bool) :
    (loopTail vs c invs m g l).pay b = true := by
  have key : ∀ (cs : List Cond) (n : Nat) (b : Bool) {k : KCode}, (∀ b, k.pay b = true) →
      (assertAll vs n cs k).pay b = true := fun cs => by
    induction cs with
    | nil => exact fun _ b _ h => h b
    | cons c cs ih =>
      intro n b k h
      rw [assertAll, test_pay]
      exact ih (n + 1) _ h
  refine key invs l b fun b => ?_
  rw [measureEnd]
  split <;> simp only [KCode.pay, test_pay, Atom.tolls, Bool.or_true, Bool.true_or]

theorem close_pay (num : Numbers) (n : Nat) (b : Bool) : (num.close n).pay b = true := by
  refine close_ind (Q := fun k => ∀ b, k.pay b = true) (fun b => ?_) (fun _ _ h => h) (fun _ _ _ h b => h _)
    (fun _ _ _ h b => h _) b
  exact Bool.or_true b

theorem close_plain (num : Numbers) (n : Nat) : (num.close n).Plain :=
  close_ind (Q := KCode.Plain) trivial (fun _ _ h => h) (fun _ _ _ h => h) fun _ _ _ h => h

theorem spawn_plain {c n : Nat} {h : (Extra.spawn (n + 1) n 0).on = true} : (spawnLines num c n h .done).Plain := by
  have shares : ∀ ls, (shareAll n ls).Plain := fun ls => by
    induction ls with
    | nil => trivial
    | cons l ls ih => exact ih
  unfold spawnLines
  split
  · trivial
  · exact ⟨shares _, trivial⟩

/-- Where the last statement of a block lets no control pass, every way through its lines has passed a toll. -/
theorem low_pay : ∀ (b : Body) {vs : Homes} {n : Nat}, b.ends = true → ∀ c, (b.low num vs n).1.pay c = true := by
  intro b
  induction b with
  | done => exact fun h => by cases h
  | ret => exact fun _ => close_pay num _
  | letNum x mu t e k ih | setNum x e k ih => exact fun h c => ih h c
  | letLoad x mu a e k ih | setLoad x a e k ih => exact fun h c => ih h _
  | store a e v k ih | send c e k ih => exact fun h c => ih h _
  | alloc a mu e b k _ ih => exact fun h c => ih h _
  | free a k ih => exact fun h c => ih h _
  | ask q c e k ih => exact fun h c => ih h _
  | poll x mu a i b k _ ih =>
    intro vs n h c
    show (looks _ _ _ _).pay c = true
    rw [looks_app, app_pay]
    exact ih h _
  | ite c t k _ ih => exact fun h b => (test_pay c _ _ b).trans (ih h _)
  | alt c t e k iht ihe ih =>
    intro vs n h b
    refine (test_pay c _ _ b).trans ?_
    rcases ends_cont h with ⟨rfl, h1, h2⟩ | h
    · exact Bool.and_eq_true_iff.mpr ⟨iht h1 _, ihe h2 _⟩
    · exact ih h _
  | loop c invs m b k _ ih =>
    intro vs n h b'
    show (assertAll _ _ _ _).pay b' = true
    rw [assertAll_app, app_pay]
    exact (test_pay c _ _ _).trans (ih h _)
  | more f on xs es b e k _ _ ih =>
    intro vs n h c
    unfold Body.low
    split
    · dsimp only
      rw [spawnLines_app]
      show ((spawnLines _ _ _ _ .done).app _).pay c = true
      rw [app_pay]
      exact ih h _
    · exact ih h _
    · dsimp only
      show ((Body.low num b _ _).1.app _).pay _ = true
      rw [app_pay]
      exact ih h _
    · exact Bool.or_true c
  | assert c k ih => exact fun h b => (test_pay c _ _ b).trans (ih h _)

/-- **The loops of a body**: every way through one passes a toll, and without a `while` they look for answers. -/
theorem low_loops : ∀ (b : Body) {vs : Homes} {n : Nat}, (b.low num vs n).1.Tolled ∧
    (b.whileless = true → (b.low num vs n).1.Polls) := by
  have two : ∀ {a b : Bool}, (a && b) = true → a = true ∧ b = true := fun h => Bool.and_eq_true_iff.mp h
  have test : ∀ {vs : Homes} {c : Cond} {r : Nat} {k : KCode}, k.Tolled → (c.test vs r k).Tolled := fun h => by
    rw [test_app]
    exact app_tolled h (test_plain _ _ (k := .done) trivial).tolled
  have test' : ∀ {vs : Homes} {c : Cond} {r : Nat} {k : KCode}, k.Polls → (c.test vs r k).Polls := fun h => by
    rw [test_app]
    exact h.app (test_plain _ _ (k := .done) trivial).polls
  intro b
  induction b with
  | done => exact ⟨trivial, fun _ => .done⟩
  | ret => exact ⟨(close_plain num _).tolled, fun _ => (close_plain num _).polls⟩
  | letNum x mu t e k ih | setNum x e k ih => exact ⟨ih.1, fun h => .set (ih.2 h)⟩
  | letLoad x mu a e k ih | setLoad x a e k ih => exact ⟨ih.1, fun h => .set (.atom (ih.2 h))⟩
  | store a e v k ih | send c e k ih => exact ⟨ih.1, fun h => .set (.set (.atom (ih.2 h)))⟩
  | alloc a mu e b k ihb ih =>
    exact ⟨⟨ihb.1, ih.1⟩, fun h => .set (.set (.atom (.set (.cond (ihb.2 (two h).1) (ih.2 (two h).2)))))⟩
  | free a k ih => exact ⟨ih.1, fun h => .atom (ih.2 h)⟩
  | ask q c e k ih => exact ⟨ih.1, fun h => .set (.set (.atom (.atom (ih.2 h))))⟩
  | poll x mu a i b k ihb ih =>
    exact ⟨⟨rfl, trivial, ihb.1, ih.1⟩, fun h => .looks (.set (.cond (ihb.2 (two h).1) (.atom (ih.2 (two h).2))))⟩
  | ite c t k iht ih => exact ⟨test ⟨iht.1, ih.1⟩, fun h => test' (.cond (iht.2 (two h).1) (ih.2 (two h).2))⟩
  | alt c t e k iht ihe ih =>
    exact ⟨test ⟨iht.1, ihe.1, ih.1⟩, fun h => test' (.alt (iht.2 (two (two h).1).1) (ihe.2 (two (two h).1).2)
      (ih.2 (two h).2))⟩
  | loop c invs m b k ihb ih =>
    intro vs n
    refine ⟨?_, fun h => by cases h⟩
    show (assertAll _ _ _ _).Tolled
    rw [assertAll_app]
    refine app_tolled (test (k := .loop _ _ _) ⟨?_, ?_, ih.1⟩) (asserts_plain (k := .done) trivial _ _).tolled
    · rw [measureStart_app, app_pay, app_pay]
      split
      · rename_i h
        exact low_pay b h _
      · exact tail_pay ..
    · rw [measureStart_app]
      refine app_tolled (app_tolled ?_ ihb.1) (start_plain (k := .done) trivial _ _).tolled
      split
      · trivial
      · exact (tail_plain ..).tolled
  | more f on xs es b e k ihb ihe ih =>
    intro vs n
    unfold Body.low
    split
    · dsimp only
      rw [spawnLines_app]
      exact ⟨app_tolled (k' := .set _ _ (.cond _ _ _)) ⟨ihe.1, ih.1⟩ spawn_plain.tolled, fun h =>
        .set (KCode.Polls.app (.set (.cond (ihe.2 (two (two h).1).2) (ih.2 (two h).2))) spawn_plain.polls)⟩
    · exact ⟨ih.1, fun h => .atom (ih.2 (two h).2)⟩
    · exact ⟨app_tolled (k' := .set _ _ (.atom _ (.atom _ _))) ih.1 ihb.1, fun h =>
        .atom (.set (.atom (KCode.Polls.app (.set (.atom (.atom (ih.2 (two h).2)))) (ihb.2 (two (two h).1).1))))⟩
    · exact ⟨trivial, fun _ => .atom .done⟩
  | assert c k ih => exact ⟨test ih.1, fun h => test' (.atom (ih.2 h))⟩

/-- The loops of the entry of a program without a lock. -/
theorem Prog.entry_loops {p : Prog} (h : p.locks = []) : p.code.Tolled ∧ (p.main.whileless = true → p.code.Polls) := by
  have h1 := low_loops (num := p.number) p.main (vs := []) (n := 0)
  rw [p.code_split h, p.lowBody_main h]
  exact ⟨app_tolled (k' := .atom .stop .done) trivial h1.1, fun h => KCode.Polls.app (.atom .done) (h1.2 h)⟩

end Gabbro.Core.Lang.M0a
