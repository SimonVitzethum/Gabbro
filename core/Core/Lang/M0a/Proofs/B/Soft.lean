module

public import Core.Lang.M0a.Proofs.B.Lock.Own
public import Core.Lang.M0a.Proofs.Keep.Look

/-
  The lines a statement needs beside its instructions, tests, clauses and looks: they write only fresh registers.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The line writes only number registers from `n` on, or a message register. -/
def Atom.Soft (n : Nat) : Atom → Prop
  | .load x .. | .present x _ | .payload x _ => n ≤ x
  | .send .. | .ask _ | .take .. | .assert _ => True
  | .store .. | .allocS .. | .free _ | .more .. | .stop => False

/-- So do the lines of the tree. -/
def KCode.Soft (n : Nat) : KCode → Prop
  | .done => True
  | .set r _ k => n ≤ r ∧ k.Soft n
  | .atom a k => a.Soft n ∧ k.Soft n
  | .cond _ x k | .loop _ x k => x.Soft n ∧ k.Soft n
  | .alt _ x e k => x.Soft n ∧ e.Soft n ∧ k.Soft n

variable {n m M : Nat} {R S T : Regs} {k a : KCode}

theorem Atom.Soft.past {a : Atom} {ev : List Exchange} (h : a.Soft n) (hd : a.Does R ev S) : Past n R S := by
  cases hd with
  | load | present | payload => exact past_set _ _ h
  | send | ask | assert => exact .refl _ _
  | take hw =>
    exact ⟨fun _ _ => rfl, rfl, rfl, rfl, fun hR => hR.setMsg _ hw⟩
  | more => exact h.elim
  | _ => exact h.elim

theorem KCode.Soft.past {tr : List Exchange} {e : End} (h : Lines R k tr e) : k.Soft n → ∀ T, e = .fin T →
    Past n R T := by
  induction h with
  | cut | stop | breaks => exact fun _ _ he => by cases he
  | done => exact fun _ _ he => by cases he; exact .refl _ _
  | set _ ih => exact fun hs T he => (past_set _ _ hs.1).trans (ih hs.2 T he)
  | atom hd _ ih => exact fun hs T he => (hs.1.past hd).trans (ih hs.2 T he)
  | cond _ _ ih1 ih2 =>
    refine fun hs T he => (ih1 ?_ _ rfl).trans (ih2 hs.2 T he)
    split
    · trivial
    · exact hs.1
  | alt _ _ ih1 ih2 =>
    refine fun hs T he => (ih1 ?_ _ rfl).trans (ih2 hs.2.2 T he)
    split
    · exact hs.2.1
    · exact hs.1
  | condStop _ ho | altStop _ ho | loopStop _ _ ho => exact fun _ _ he => by rw [he] at ho; exact ho.elim
  | loopEnd _ _ ih => exact fun hs T he => ih hs.2 T he
  | loopPass _ _ _ ih1 ih2 => exact fun hs T he => (ih1 hs.1 _ rfl).trans (ih2 hs T he)

theorem Atom.Soft.hand {a : Atom} (h : a.Soft n) : InHand M me a R := by
  cases a
  case more => exact h.elim
  all_goals first | trivial | exact h.elim

theorem KCode.Soft.hand {tr : List Exchange} {b : Atom} (h : Spot R k tr b S) : k.Soft n → InHand M me b S := by
  induction h with
  | here => exact fun hs => hs.1.hand
  | set _ ih | atom _ _ ih | condPast _ _ ih | loopPast _ _ ih => exact fun hs => ih hs.2
  | altPast _ _ ih => exact fun hs => ih hs.2.2
  | condIn _ ih =>
    refine fun hs => ih ?_
    split
    · trivial
    · exact hs.1
  | altIn _ ih =>
    refine fun hs => ih ?_
    split
    · exact hs.2.1
    · exact hs.1
  | loopIn _ _ ih => exact fun hs => ih hs.1
  | loopPass _ _ _ ih => exact ih

/-- Such lines may come first. -/
theorem fine_soft {E : Regs → Prop} (ha : a.Soft n) (h : ∀ S, Past n R S → Fine (InHand M me) E S k) :
    Fine (InHand M me) E R (a.app k) :=
  fine_app (E' := Past n R) ⟨fun hl => KCode.Soft.hand hl ha, fun hl => KCode.Soft.past hl ha _ rfl⟩ h

/-- Such lines with one outcome. -/
theorem fine_onto {E : Regs → Prop} (ha : a.Soft n) (ho : Onto R a S .done) (h : Fine (InHand M me) E S k) :
    Fine (InHand M me) E R (a.app k) :=
  fine_app (E' := fun T => T = S) ⟨fun hl => KCode.Soft.hand hl ha, fun hl => by cases (ho _ _).mp hl; rfl⟩
    fun _ he => he ▸ h

theorem KCode.Soft.app {b : KCode} : ∀ {a : KCode}, a.Soft n → b.Soft n → (a.app b).Soft n
  | .done, _, h => h
  | .set .., h, h' | .atom .., h, h' | .cond .., h, h' | .loop .., h, h' => ⟨h.1, h.2.app h'⟩
  | .alt .., h, h' => ⟨h.1, h.2.1, h.2.2.app h'⟩

theorem app_assoc (b c : KCode) : ∀ a : KCode, (a.app b).app c = a.app (b.app c)
  | .done => rfl
  | .set _ _ a | .atom _ a | .cond _ _ a | .loop _ _ a | .alt _ _ _ a => by
    rw [KCode.app, KCode.app, app_assoc b c a, KCode.app]

variable {vs : Homes}

theorem more_soft {r : Nat} (hr : n ≤ r) : ∀ cs, (testMore vs r .done cs).Soft n
  | [] => trivial
  | _ :: cs => ⟨⟨hr, trivial⟩, more_soft hr cs⟩

theorem more_app (r : Nat) (k : KCode) : ∀ cs, testMore vs r k cs = (testMore vs r .done cs).app k
  | [] => rfl
  | c :: cs => by rw [testMore, testMore, KCode.app, more_app r k cs]

theorem test_soft (c : Cond) {r : Nat} (hr : n ≤ r) : (c.test vs r .done).Soft n := ⟨hr, more_soft hr _⟩

theorem test_app (c : Cond) (r : Nat) (k : KCode) : c.test vs r k = (c.test vs r .done).app k := by
  rw [Cond.test, Cond.test, KCode.app, more_app]

/-- A test sets its register. -/
theorem fine_test {E : Regs → Prop} {s : Vals} {c : Cond} {r : Nat} {v : Bool} (hh : vs.Hold s R) (hw : R.Words)
    (hv : vs.Below r) (hc : c.run s = some v) (h : Fine (InHand M me) E (R.set r (bit v)) k) :
    Fine (InHand M me) E R (c.test vs r k) := by
  rw [test_app]
  exact fine_onto (test_soft c (Nat.le_refl r)) (test_onto hh hw hv hc) h

theorem assertAll_soft : ∀ {m : Nat} (cs : List Cond), n ≤ m → (assertAll vs m cs .done).Soft n
  | _, [], _ => trivial
  | m, c :: cs, h => by
    rw [assertAll, test_app]
    exact (test_soft c h).app ⟨trivial, assertAll_soft cs (Nat.le_succ_of_le h)⟩

theorem assertAll_app (k : KCode) : ∀ (m : Nat) (cs : List Cond),
    assertAll vs m cs k = (assertAll vs m cs .done).app k
  | _, [] => rfl
  | m, c :: cs => by
    rw [assertAll, assertAll, test_app, test_app (k := .atom _ (assertAll vs (m + 1) cs .done)), app_assoc, KCode.app,
      assertAll_app k (m + 1) cs]

theorem measureStart_soft (m : Num) {x : Nat} (hx : n ≤ x) : (measureStart vs m x .done).Soft n := by
  refine ⟨hx, ?_⟩
  split
  · trivial
  · exact ⟨Nat.le_succ_of_le hx, trivial⟩

theorem measureStart_app (m : Num) (x : Nat) (k : KCode) : measureStart vs m x k = (measureStart vs m x .done).app k
    := by
  rw [measureStart, measureStart, KCode.app]
  cases m.measure.2 <;> rfl

theorem tail_soft (c : Cond) (invs : List Cond) (m : Num) {g l : Nat} (hg : n ≤ g) (hl : n ≤ l) :
    (loopTail vs c invs m g l).Soft n := by
  have hi : n ≤ l + invs.length := Nat.le_add_right_of_le hl
  rw [loopTail, assertAll_app]
  refine (assertAll_soft invs hl).app ?_
  rw [measureEnd]
  split
  · exact ⟨hi, trivial, test_soft c hg⟩
  · exact ⟨hi, trivial, Nat.le_succ_of_le hi, trivial, test_soft c hg⟩

theorem looks_soft (i p : Nat) : (looks i p n .done).Soft n :=
  ⟨Nat.le_refl n, Nat.le_succ n, Nat.le_add_right n 2,
    ⟨trivial, Nat.le_succ n, Nat.le_refl n, Nat.le_add_right n 2, trivial⟩, trivial⟩

theorem looks_app (i p n : Nat) (k : KCode) : looks i p n k = (looks i p n .done).app k := rfl

theorem fine_looks {E : Regs → Prop} {i p : Nat} (h : ∀ S, Past n R S → Fine (InHand M me) E S k) :
    Fine (InHand M me) E R (looks i p n k) := by
  rw [looks_app]
  exact fine_soft (looks_soft i p) h

end Gabbro.Core.Lang.M0a
