module

public import Core.Lang.M0a.Proofs.Decls.Forms
public import Core.Lang.M0a.Proofs.Keep.App

/-
  The places of a tree a run comes to, with the registers there, and the rules that follow a claim about them through a
  tree.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The lines `k` from `R` come, after the exchanges `tr`, to the line `a` with the registers `S`. -/
inductive Spot : Regs → KCode → List Exchange → Atom → Regs → Prop where
  | here (R : Regs) (a : Atom) (k : KCode) : Spot R (.atom a k) [] a R
  | set {R S : Regs} {r : Nat} {e : KExpr} {k : KCode} {tr : List Exchange} {a : Atom} :
      Spot (R.set r (e.val R)) k tr a S → Spot R (.set r e k) tr a S
  | atom {R S T : Regs} {a b : Atom} {k : KCode} {ev tr : List Exchange} :
      b.Does R ev S → Spot S k tr a T → Spot R (.atom b k) (ev ++ tr) a T
  | condIn {R S : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {a : Atom} :
      Spot R (if R.num r = 0 then .done else x) tr a S → Spot R (.cond r x k) tr a S
  | condPast {R S T : Regs} {r : Nat} {x k : KCode} {tr tr' : List Exchange} {a : Atom} :
      Lines R (if R.num r = 0 then .done else x) tr (.fin S) → Spot S k tr' a T → Spot R (.cond r x k) (tr ++ tr') a T
  | altIn {R S : Regs} {r : Nat} {x e k : KCode} {tr : List Exchange} {a : Atom} :
      Spot R (if R.num r = 0 then e else x) tr a S → Spot R (.alt r x e k) tr a S
  | altPast {R S T : Regs} {r : Nat} {x e k : KCode} {tr tr' : List Exchange} {a : Atom} :
      Lines R (if R.num r = 0 then e else x) tr (.fin S) → Spot S k tr' a T → Spot R (.alt r x e k) (tr ++ tr') a T
  | loopPast {R S : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {a : Atom} :
      R.num r = 0 → Spot R k tr a S → Spot R (.loop r x k) tr a S
  | loopIn {R S : Regs} {r : Nat} {x k : KCode} {tr : List Exchange} {a : Atom} :
      R.num r ≠ 0 → Spot R x tr a S → Spot R (.loop r x k) tr a S
  | loopPass {R S T : Regs} {r : Nat} {x k : KCode} {tr tr' : List Exchange} {a : Atom} :
      R.num r ≠ 0 → Lines R x tr (.fin S) → Spot S (.loop r x k) tr' a T → Spot R (.loop r x k) (tr ++ tr') a T

/-- The line of a place is one of the tree. -/
theorem Spot.all {P : Atom → Prop} {R S : Regs} {k : KCode} {tr : List Exchange} {a : Atom} (h : Spot R k tr a S) :
    k.All P → P a := by
  induction h with
  | here => exact fun h => h.1
  | set _ ih => exact ih
  | atom _ _ ih | condPast _ _ ih => exact fun h => ih h.2
  | condIn _ ih =>
    refine fun h => ih ?_
    split
    · trivial
    · exact h.1
  | altIn _ ih =>
    refine fun h => ih ?_
    split
    · exact h.2.1
    · exact h.1
  | altPast _ _ ih => exact fun h => ih h.2.2
  | loopPast _ _ ih => exact fun h => ih h.2
  | loopIn _ _ ih => exact fun h => ih h.1
  | loopPass _ _ _ ih => exact ih

/-- From a place the run goes on as its line does. -/
theorem Spot.on {R S : Regs} {k : KCode} {tr ev : List Exchange} {a : Atom} {e : End} (h : Spot R k tr a S)
    (he : e.stops) (ha : ∀ m, Lines S (.atom a m) ev e) : Lines R k (tr ++ ev) e := by
  induction h with
  | here => exact ha _
  | set _ ih => exact .set (ih ha)
  | atom hd _ ih => rw [List.append_assoc]; exact .atom hd (ih ha)
  | condIn _ ih => exact .condStop (ih ha) he
  | condPast h1 _ ih => rw [List.append_assoc]; exact .cond h1 (ih ha)
  | altIn _ ih => exact .altStop (ih ha) he
  | altPast h1 _ ih => rw [List.append_assoc]; exact .alt h1 (ih ha)
  | loopPast h0 _ ih => exact .loopEnd h0 (ih ha)
  | loopIn h0 _ ih => exact .loopStop h0 (ih ha) he
  | loopPass h0 h1 _ ih => rw [List.append_assoc]; exact .loopPass h0 h1 (ih ha)

/-- A line that breaks a guarantee where the run comes to it is a wrong run. -/
theorem Spot.wrong {R S : Regs} {k : KCode} {tr : List Exchange} {a : Atom} (h : Spot R k tr a S) (hb : a.Breaks S) :
    Lines R k tr .wrong := by
  have := h.on (ev := []) (e := .wrong) trivial fun _ => .breaks hb
  rwa [List.append_nil] at this

/-- The run up to a place, and the exchanges of the line there. -/
theorem Spot.cut {R S T : Regs} {k : KCode} {tr ev : List Exchange} {a : Atom} (h : Spot R k tr a S)
    (hd : a.Does S ev T) : Lines R k (tr ++ ev) .cut :=
  h.on trivial fun m => by
    have := Lines.atom (k := m) hd (.cut _ _)
    rwa [List.append_nil] at this

theorem Spot.app {R S : Regs} {b m : KCode} {tr : List Exchange} {c : Atom} (h : Spot R b tr c S) :
    ∀ {a : KCode}, b = a.app m → Spot R a tr c S ∨
      ∃ t t' T, tr = t ++ t' ∧ Lines R a t (.fin T) ∧ Spot T m t' c S := by
  -- the tree before is over: the place is in the tree after it
  have over : ∀ {R : Regs} {b : KCode} {tr : List Exchange}, Spot R b tr c S → b = KCode.done.app m →
      ∃ t t' T, tr = t ++ t' ∧ Lines R .done t (.fin T) ∧ Spot T m t' c S :=
    fun h he => ⟨[], _, _, rfl, .done _, (show _ = m from he) ▸ h⟩
  -- one step more before a run of the rest
  have more : ∀ {R R' : Regs} {a a' : KCode} {u tr : List Exchange},
      (Spot R' a' tr c S ∨ ∃ t t' T, tr = t ++ t' ∧ Lines R' a' t (.fin T) ∧ Spot T m t' c S) →
      (Spot R' a' tr c S → Spot R a (u ++ tr) c S) → (∀ t T, Lines R' a' t (.fin T) → Lines R a (u ++ t) (.fin T)) →
      Spot R a (u ++ tr) c S ∨ ∃ t t' T, u ++ tr = t ++ t' ∧ Lines R a t (.fin T) ∧ Spot T m t' c S := by
    intro R R' a a' u tr h h1 h2
    rcases h with h | ⟨t, t', T, rfl, h3, h4⟩
    · exact .inl (h1 h)
    · exact .inr ⟨u ++ t, t', T, (List.append_assoc _ _ _).symm, h2 t T h3, h4⟩
  induction h with
  | here R c k =>
    intro a he
    cases a with
    | done => exact .inr (over (.here R c k) he)
    | atom => cases he; exact .inl (.here _ _ _)
    | _ => cases he
  | @set _ _ _ _ _ tr _ hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.set hl) he)
    | set => cases he; exact more (u := []) (ih over more rfl) .set fun _ _ => .set
    | _ => cases he
  | atom hd hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.atom hd hl) he)
    | atom => cases he; exact more (ih over more rfl) (.atom hd) fun _ _ => .atom hd
    | _ => cases he
  | condIn hl =>
    intro a he
    cases a with
    | done => exact .inr (over (.condIn hl) he)
    | cond => cases he; exact .inl (.condIn hl)
    | _ => cases he
  | condPast h1 hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.condPast h1 hl) he)
    | cond => cases he; exact more (ih over more rfl) (.condPast h1) fun _ _ => .cond h1
    | _ => cases he
  | altIn hl =>
    intro a he
    cases a with
    | done => exact .inr (over (.altIn hl) he)
    | alt => cases he; exact .inl (.altIn hl)
    | _ => cases he
  | altPast h1 hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.altPast h1 hl) he)
    | alt => cases he; exact more (ih over more rfl) (.altPast h1) fun _ _ => .alt h1
    | _ => cases he
  | loopPast h0 hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.loopPast h0 hl) he)
    | loop => cases he; exact more (u := []) (ih over more rfl) (.loopPast h0) fun _ _ => .loopEnd h0
    | _ => cases he
  | loopIn h0 hl =>
    intro a he
    cases a with
    | done => exact .inr (over (.loopIn h0 hl) he)
    | loop => cases he; exact .inl (.loopIn h0 hl)
    | _ => cases he
  | loopPass h0 h1 hl ih =>
    intro a he
    cases a with
    | done => exact .inr (over (.loopPass h0 h1 hl) he)
    | loop => cases he; exact more (ih over more rfl) (.loopPass h0 h1) fun _ _ => .loopPass h0 h1
    | _ => cases he

/-- From `R`, `G` holds of every line a run of `k` comes to and `E` of the registers at its end. -/
structure Fine (G : Atom → Regs → Prop) (E : Regs → Prop) (R : Regs) (k : KCode) : Prop where
  at_ : ∀ {tr a S}, Spot R k tr a S → G a S
  fin : ∀ {tr S}, Lines R k tr (.fin S) → E S

section fine

variable {G : Atom → Regs → Prop} {E E' : Regs → Prop} {R : Regs} {k x e : KCode} {r : Nat}

theorem Fine.mono (h : Fine G E' R k) (he : ∀ S, E' S → E S) : Fine G E R k := ⟨h.at_, fun hl => he _ (h.fin hl)⟩

theorem fine_done (h : E R) : Fine G E R .done := ⟨nofun, fun hl => by cases hl; exact h⟩

theorem fine_set {v : KExpr} (h : Fine G E (R.set r (v.val R)) k) : Fine G E R (.set r v k) :=
  ⟨fun hl => by cases hl with | set hl => exact h.at_ hl, fun hl => by cases hl with | set hl => exact h.fin hl⟩

theorem fine_atom {a : Atom} (ha : G a R) (h : ∀ ev S, a.Does R ev S → Fine G E S k) : Fine G E R (.atom a k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | here => exact ha
    | atom hd hl => exact (h _ _ hd).at_ hl
  · intro tr S hl
    cases hl with
    | atom hd hl => exact (h _ _ hd).fin hl

theorem fine_cond (h1 : Fine G E' R (if R.num r = 0 then .done else x)) (h : ∀ S, E' S → Fine G E S k) :
    Fine G E R (.cond r x k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | condIn hl => exact h1.at_ hl
    | condPast h2 hl => exact (h _ (h1.fin h2)).at_ hl
  · intro tr S hl
    cases hl with
    | cond h2 hl => exact (h _ (h1.fin h2)).fin hl
    | condStop _ hs => exact hs.elim

theorem fine_alt (h1 : Fine G E' R (if R.num r = 0 then e else x)) (h : ∀ S, E' S → Fine G E S k) :
    Fine G E R (.alt r x e k) := by
  constructor
  · intro tr b S hl
    cases hl with
    | altIn hl => exact h1.at_ hl
    | altPast h2 hl => exact (h _ (h1.fin h2)).at_ hl
  · intro tr S hl
    cases hl with
    | alt h2 hl => exact (h _ (h1.fin h2)).fin hl
    | altStop _ hs => exact hs.elim

theorem fine_loop {I : Regs → Prop} (h0 : I R) (hx : ∀ S, I S → S.num r ≠ 0 → Fine G I S x)
    (h : ∀ S, I S → S.num r = 0 → Fine G E S k) : Fine G E R (.loop r x k) := by
  constructor
  · intro tr b S hl
    generalize hm : KCode.loop r x k = m at hl
    induction hl with
    | loopPast h1 hl => cases hm; exact (h _ h0 h1).at_ hl
    | loopIn h1 hl => cases hm; exact (hx _ h0 h1).at_ hl
    | loopPass h1 h2 _ ih => cases hm; exact ih ((hx _ h0 h1).fin h2) rfl
    | _ => cases hm
  · intro tr S hl
    generalize hm : KCode.loop r x k = m at hl
    generalize ho : End.fin S = o at hl
    induction hl with
    | loopEnd h1 hl => cases hm; cases ho; exact (h _ h0 h1).fin hl
    | loopPass h1 h2 _ _ ih => cases hm; exact ih ((hx _ h0 h1).fin h2) rfl ho
    | loopStop _ _ hs => cases ho; exact hs.elim
    | cut => cases ho
    | _ => cases hm

theorem fine_app {a : KCode} (h1 : Fine G E' R a) (h : ∀ S, E' S → Fine G E S k) : Fine G E R (a.app k) := by
  constructor
  · intro tr b S hl
    rcases hl.app rfl with hl | ⟨t, t', T, _, h2, h3⟩
    · exact h1.at_ hl
    · exact (h _ (h1.fin h2)).at_ h3
  · intro tr S hl
    rcases (lines_app _ _ _ _ _).mp hl with ⟨t, t', T, _, h2, h3⟩ | ⟨_, hs⟩
    · exact (h _ (h1.fin h2)).fin h3
    · exact hs.elim

theorem Fine.and {G' : Atom → Regs → Prop} (h : Fine G E R k) (h' : Fine G' E' R k) :
    Fine (fun a S => G a S ∧ G' a S) (fun S => E S ∧ E' S) R k :=
  ⟨fun hl => ⟨h.at_ hl, h'.at_ hl⟩, fun hl => ⟨h.fin hl, h'.fin hl⟩⟩

end fine

end Gabbro.Core.Lang.M0a
