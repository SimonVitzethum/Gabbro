module

public import Core.Lang.M0a.Proofs.Bounds.Toll
public import Core.Lang.M0a.Proofs.Decls.Forms

/-
  The instructions of a tree each loop of which passes, on every way through its block, the look of a question or a line
  that holds: they go back only behind such a one (`image_road`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

/-- The line is a look, a measure, or the end: its instructions are a toll. -/
def Atom.tolls : Atom → Bool
  | .take _ _ | .assert _ | .stop => true
  | _ => false

/-- The line does not take a lock. -/
def Atom.Loose : Atom → Prop
  | .more (.lock _ _) _ => False
  | _ => True

/-- Whether a tree has passed a toll at its end on every way, where `b` says whether it had at its start. -/
def KCode.pay : KCode → Bool → Bool
  | .done, b => b
  | .set _ _ k, b => k.pay b
  | .atom a k, b => k.pay (b || a.tolls)
  | .cond _ x k, b => k.pay (b && x.pay b)
  | .alt _ x e k, b => k.pay (x.pay b && e.pay b)
  | .loop _ _ k, _ => k.pay false

/-- Every way through the block of a loop passes a toll. -/
def KCode.Tolled : KCode → Prop
  | .done => True
  | .set _ _ k => k.Tolled
  | .atom _ k => k.Tolled
  | .cond _ x k => x.Tolled ∧ k.Tolled
  | .alt _ x e k => x.Tolled ∧ e.Tolled ∧ k.Tolled
  | .loop _ x k => x.pay false = true ∧ x.Tolled ∧ k.Tolled

theorem linear_getI (d : S.GReg) (r : Nat) : linear (getI d r) = true := by
  rw [getI]; split <;> rfl

theorem linear_putI (r : Nat) (s : S.GReg) : linear (putI r s) = true := by
  rw [putI]; split <;> rfl

theorem linear_opI (o : ArithOp) (z : Bool) : (opI o z).all linear = true := by cases o <;> cases z <;> rfl

theorem linear_evalI : ∀ (e : KExpr) (t : Nat), (e.evalI t).all linear = true
  | .lit _, _ => rfl
  | .reg r, _ => by rw [KExpr.evalI, List.all_cons, linear_getI]; rfl
  | .bin o a b, t => by
    rw [KExpr.evalI, List.all_append, List.all_append, linear_evalI a t, linear_opI, Bool.true_and, Bool.and_true]
    split
    · rename_i i hi
      rw [List.all_cons, List.all_nil, Bool.and_true]
      cases b with
      | lit => cases hi; rfl
      | reg r => cases hi; exact linear_getI _ _
      | bin => cases hi
    · rw [List.cons_append, List.all_cons, List.all_append, linear_evalI b]; rfl

theorem all_linear (is : List S.SInstr) : (plain is).all (fun x => linear x.1) = is.all linear := by
  rw [plain, List.all_map]; rfl

variable {l hi : Nat} {b : Bool}

theorem Road.plain {is : List S.SInstr} (h : is.all linear = true) (b : Bool) :
    Road (plain is) l (l + (M0a.plain is).length) b b := .flat ((all_linear is).trans h) (Nat.le_refl _) b

/-- What an instruction ahead may lead to. -/
abbrev Leap (hi a : Nat) (x : S.SInstr × Option S.SOp) : Prop :=
  ∀ y ∈ x.1.succsClosed a, y = a ∧ x.1 = .jmp a ∨ a < y ∧ y ≤ hi

theorem leap_linear {i : S.SInstr} {o : Option S.SOp} (h : linear i = true) {a : Nat} (ha : a + 1 ≤ hi) :
    Leap hi a (i, o) := fun y hy => by
  rw [linear_next h, List.mem_singleton] at hy
  exact .inr ⟨by omega, by omega⟩

theorem leap_jcc {cc : S.Cond} {t a : Nat} {o : Option S.SOp} (h : a < t) (ht : t ≤ hi) (ha : a + 1 ≤ hi) :
    Leap hi a (.jcc cc t, o) := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact .inr ⟨h, ht⟩
  · rw [List.mem_singleton] at hy
    exact .inr ⟨by omega, by omega⟩

theorem leap_jmp {t a : Nat} {o : Option S.SOp} (h : a < t) (ht : t ≤ hi) : Leap hi a (.jmp t, o) := fun y hy => by
  obtain rfl := List.mem_singleton.mp hy
  exact .inr ⟨h, ht⟩

theorem leap_stay {a : Nat} {o : Option S.SOp} : Leap hi a (.jmp a, o) := fun y hy =>
  .inl ⟨List.mem_singleton.mp hy, rfl⟩

theorem road_alloc (a s w l : Nat) (b : Bool) : Road (allocI a s w l) l (l + (allocI a s w l).length) b b := by
  have g := linear_getI
  have p := linear_putI
  have hn : (allocI a s w l).length = 28 := rfl
  rw [hn]
  refine .ahead ?_ b
  rw [allocI]
  refine AllAt.append.mpr ⟨⟨leap_linear (g _ _) ?_, leap_linear rfl ?_, leap_linear rfl ?_,
      leap_jcc ?_ ?_ ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_,
      leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_,
      leap_linear rfl ?_, leap_jcc ?_ ?_ ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_jcc ?_ ?_ ?_,
      leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_jcc ?_ ?_ ?_,
      trivial⟩, ?_⟩
  all_goals first | omega | skip
  rw [show ∀ is : List S.SInstr, (plain is).length = is.length from fun is => List.length_map ..]
  simp only [List.length_cons, List.length_nil]
  exact ⟨leap_linear rfl (by omega), leap_linear (p _ _) (by omega), leap_linear (p _ _) (by omega),
    leap_jmp (by omega) (by omega), leap_linear (p _ _) (by omega), trivial⟩

theorem road_stop (m : Option S.SOp) (l : Nat) (b : Bool) : Road (stopI m l) l (l + (stopI m l).length) b true := by
  have h1 : Road (plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ [(.movRI .rax 4, m)] ++
      [((.syscall, none) : S.SInstr × Option S.SOp)] ++ []) l (l + 5) b true :=
    .flatToll (c₁ := plain [.movRI .rdi 0, .movRI .rsi 0, .movRI .rdx 0] ++ [(.movRI .rax 4, m)]) (c₂ := []) rfl rfl b
  have h2 : AllAt (fun a x => Leap (l + 6) a x) (l + 5) [((.jmp (l + 5), none) : S.SInstr × Option S.SOp)] :=
    ⟨leap_stay, trivial⟩
  exact h1.append (.ahead h2 true) (Nat.le_succ _)

theorem road_place (c s a l : Nat) (b : Bool) : Road (placeI c s a l) l (l + (placeI c s a l).length) b b := by
  have hn : (placeI c s a l).length = 14 := rfl
  rw [hn]
  refine .ahead ?_ b
  refine ⟨leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_,
    leap_linear rfl ?_, leap_linear rfl ?_, leap_jcc ?_ ?_ ?_, leap_linear rfl ?_, leap_linear rfl ?_,
    leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear (linear_putI _ _) ?_, trivial⟩ <;> omega

theorem road_spawn (y : Yard) (s c l : Nat) (b : Bool) : Road (spawnI y s c l) l (l + (spawnI y s c l).length) b b := by
  have hn : (spawnI y s c l).length = 13 := rfl
  rw [hn]
  refine .ahead ?_ b
  refine ⟨leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_,
    leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_, leap_linear rfl ?_,
    leap_jcc ?_ ?_ ?_, leap_linear rfl ?_, leap_linear (linear_putI _ _) ?_, trivial⟩ <;> omega

/-- The instructions of a line of the thin forms that takes no lock. -/
theorem extra_road (y : Yard) {x : Extra} {on : x.on = true} (h : (Atom.more x on).Loose) (l : Nat) (b : Bool) :
    Road ((x.image y l).getD []) l (l + ((x.image y l).getD []).length) b b := by
  have none_ : Road [] l (l + ([] : SCode).length) b b := .flat rfl (Nat.le_refl _) b
  have one : ∀ {c : SCode}, (c.all fun x => linear x.1) = true → Road c l (l + c.length) b b := fun h =>
    .flat h (Nat.le_refl _) b
  cases x with
  | lock => exact h.elim
  | spawn s c _ => exact road_spawn y s c l b
  | allocL a s =>
    rw [Extra.image]
    cases y.cell a with
    | none => exact none_
    | some c => exact road_place c s a l b
  | share a c | grant a c =>
    refine one ?_
    show (linear (getI .rcx c) && _) = true
    rw [linear_getI]
    rfl
  | join | unlock | mark | require => exact one rfl
  | _ => exact none_

/-- The instructions of a line that takes no lock. -/
theorem atom_road (size : Nat → Nat) (m : Around) {s : Atom} (h : s.Loose) (l : Nat) (b : Bool) :
    Road (s.image size m l) l (l + (s.image size m l).length) b (b || s.tolls) := by
  have g := linear_getI
  have p := linear_putI
  have flat : ∀ {c : SCode}, (c.all fun x => linear x.1) = true → Road c l (l + c.length) b (b || false) := fun h => by
    rw [Bool.or_false]
    exact .flat h (Nat.le_refl _) b
  have toll : ∀ {b' : Bool} {c : SCode} {hi : Nat}, Road c l hi b b' → b' = true → Road c l hi b (b || true) :=
    fun h h' => by rw [Bool.or_true, ← h']; exact h
  cases s with
  | more x on =>
    show Road (m.more x l) l (l + (m.more x l).length) b (b || false)
    rw [Bool.or_false, Around.more]
    cases m.yard with
    | none => exact .flat rfl (Nat.le_refl _) b
    | some y => exact extra_road y h l b
  | ask z => exact flat rfl
  | load x a i =>
    show Road (loadBy x a i (m.cell a)) l (l + (loadBy x a i (m.cell a)).length) b _
    cases m.cell a with
    | none =>
      refine flat ((all_linear _).trans ?_)
      simp only [wordAt, List.cons_append, List.nil_append, List.all_cons, List.all_nil, g, p]; rfl
    | some c =>
      refine flat ?_
      show (true && (true && (linear (putI x .rax) && true))) = true
      rw [p]; rfl
  | store a i v =>
    show Road (storeBy a i v (m.cell a)) l (l + (storeBy a i v (m.cell a)).length) b _
    cases m.cell a with
    | none =>
      refine flat ((all_linear _).trans ?_)
      simp only [wordAt, List.cons_append, List.nil_append, List.all_cons, List.all_nil, g, p]; rfl
    | some c =>
      refine flat ?_
      show (true && (linear (getI .rcx v) && _)) = true
      rw [g]; rfl
  | send z v c | present h m | payload x m =>
    refine flat ((all_linear _).trans ?_)
    simp only [List.all_cons, List.all_nil, g, p]; rfl
  | take m' q =>
    refine toll (.flatToll (c₁ := plain [getI .rdi q, .movRI .rsi 0, .movRI .rdx 1,
      .movRI .rax (if m' = q then 0 else 9)])
      (x := (.syscall, none)) (c₂ := plain [putI m' .rax]) ?_ rfl b) rfl
    show (linear (getI .rdi q) && (true && (true && (true && (true && (linear (putI m' .rax) && true)))))) = true
    rw [g, p]; rfl
  | assert r =>
    refine toll (.flatToll (c₁ := [(getI .rax r, none)]) (x := (.movRI .rax 0, some (.clause .rax))) (c₂ := []) ?_ rfl
      b) rfl
    show (linear (getI .rax r) && (true && true)) = true
    rw [g]; rfl
  | free a =>
    show Road (freeBy a (size a) (m.cell a)) l (l + (freeBy a (size a) (m.cell a)).length) b _
    cases m.cell a with
    | none =>
      refine flat ?_
      show (linear (getI .rdi a) && (linear (getI .rsi (size a)) && _)) = true
      rw [g, g]; rfl
    | some c => exact flat rfl
  | stop =>
    show Road (m.stop l) l (l + (m.stop l).length) b _
    rw [Around.stop]
    cases m.yard with
    | none => exact toll (road_stop m.mark l b) rfl
    | some y =>
      refine toll (.append (c₁ := [(.mfence, none)]) (.flat rfl (Nat.le_refl _) b) (road_stop m.mark (l + 1) b) ?_) rfl
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) l
  | allocS a s w =>
    show Road (allocI a s w l) l _ b (b || false)
    rw [Bool.or_false]
    exact road_alloc a s w l b

/-- **The instructions of a tree whose loops pass a toll**, and that takes no lock, go back only behind one. -/
theorem image_road (size : Nat → Nat) (m : Around) (tmp : Nat) (k : KCode) : k.Tolled → k.All Atom.Loose → ∀ l b,
    Road (k.image size m tmp l) l (l + (k.image size m tmp l).length) b (k.pay b) := by
  have glue : ∀ {c c' : SCode} {l l' : Nat} {b b' b'' : Bool}, Road c l l' b b' → l' = l + c.length →
      Road c' l' (l' + c'.length) b' b'' → Road (c ++ c') l (l + (c ++ c').length) b b'' := fun h1 h2 h3 => by
    subst h2
    rw [List.length_append, ← Nat.add_assoc]
    exact h1.append h3 (Nat.le_add_right _ _)
  induction k with
  | done => exact fun _ _ _ b => .flat rfl (Nat.le_refl _) b
  | set r e k ih =>
    intro h h' l b
    refine glue (.plain ?_ b) rfl (ih h h' _ _)
    rw [List.all_append, linear_evalI, List.all_cons, linear_putI]; rfl
  | atom s k ih => exact fun h h' l b => glue (atom_road size m h'.1 l b) rfl (ih h h'.2 _ _)
  | cond r x k ihx ihk =>
    intro h h' l b
    refine glue (Road.cond (ihx h.1 h'.1 _ b)) ?_ (ihk h.2 h'.2 _ _)
    rw [List.length_append, show ∀ t, (testI r t).length = 3 from fun _ => rfl, Nat.add_assoc]
  | alt r x e k ihx ihe ihk =>
    intro h h' l b
    refine glue (Road.alt (ihx h.1 h'.1 _ b) (ihe h.2.1 h'.2.1 _ b)) ?_ (ihk h.2.2 h'.2.2 _ _)
    rw [List.length_append, List.length_append, List.length_append, show ∀ t, (testI r t).length = 3 from fun _ => rfl,
      show ∀ t, (plain [.jmp t]).length = 1 from fun _ => rfl]
    omega
  | loop r x k ihx ihk =>
    intro h h' l b
    refine glue (Road.loop (h.1 ▸ ihx h.2.1 h'.1 _ false) b) ?_ (ihk h.2.2 h'.2 _ _)
    rw [List.length_append, List.length_append, show ∀ t, (testI r t).length = 3 from fun _ => rfl,
      show ∀ t, (plain [.jmp t]).length = 1 from fun _ => rfl]
    omega

end Gabbro.Core.Lang.M0a
