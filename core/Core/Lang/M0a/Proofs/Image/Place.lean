module

public import Core.Lang.M0a.Image.Rules
public import Core.Trusted.Platform.S.Rules

/-
  Two facts about the translation for a check piece by piece: the image of a tree at an address is its image at zero
  with the jump targets moved, so every piece can be translated on its own and placed by a pass of its own; and a text
  with a line that has no rule has no image, and the line is named.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core

/-- The pass that places a piece of code `a` addresses further on. -/
def place (a : Nat) (c : SCode) : SCode := c.map fun p => (p.1.reloc a, p.2)

theorem place_append (a : Nat) (c d : SCode) : place a (c ++ d) = place a c ++ place a d := List.map_append
theorem place_length (a : Nat) (c : SCode) : (place a c).length = c.length := List.length_map _

/-- The instruction names no address. -/
def NoTarget (i : S.SInstr) : Prop := ∀ a, i.reloc a = i

theorem place_plain {is : List S.SInstr} (h : ∀ i ∈ is, NoTarget i) (a : Nat) : place a (plain is) = plain is := by
  rw [place, plain, List.map_map]
  exact List.map_congr_left fun i hi => congrArg (·, none) (h i hi a)

theorem noTarget_getI (d : S.GReg) (r : Nat) : NoTarget (getI d r) := fun a => by
  rw [getI]
  split <;> rfl
theorem noTarget_putI (r : Nat) (s : S.GReg) : NoTarget (putI r s) := fun a => by
  rw [putI]
  split <;> rfl

theorem noTarget_nil : ∀ i ∈ ([] : List S.SInstr), NoTarget i := fun _ h => absurd h List.not_mem_nil
theorem noTarget_cons {i : S.SInstr} {is : List S.SInstr} (h : NoTarget i) (hs : ∀ i ∈ is, NoTarget i) :
    ∀ j ∈ i :: is, NoTarget j :=
  fun j hj => (List.mem_cons.mp hj).elim (fun e => e ▸ h) (hs j)
theorem noTarget_append {is js : List S.SInstr} (h : ∀ i ∈ is, NoTarget i) (hs : ∀ i ∈ js, NoTarget i) :
    ∀ j ∈ is ++ js, NoTarget j :=
  fun j hj => (List.mem_append.mp hj).elim (h j) (hs j)

theorem noTarget_opI (o : ArithOp) (z : Bool) : ∀ i ∈ opI o z, NoTarget i := by
  cases o <;> cases z <;> (rw [opI]; repeat first | exact noTarget_nil | refine noTarget_cons (fun _ => rfl) ?_)

theorem noTarget_evalI : ∀ (e : KExpr) (t : Nat), ∀ i ∈ e.evalI t, NoTarget i
  | .lit _, _ => noTarget_cons (fun _ => rfl) noTarget_nil
  | .reg r, _ => noTarget_cons (noTarget_getI _ r) noTarget_nil
  | .bin o a b, t => by
    rw [KExpr.evalI]
    refine noTarget_append (noTarget_append (noTarget_evalI a t) ?_) (noTarget_opI _ _)
    cases b with
    | lit => exact noTarget_cons (fun _ => rfl) noTarget_nil
    | reg r => exact noTarget_cons (noTarget_getI _ r) noTarget_nil
    | bin o a c =>
      exact noTarget_append (noTarget_cons (i := .store (slotMem t) .rax) (fun _ => rfl)
        (noTarget_evalI (.bin o a c) (t + 1)))
        (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) noTarget_nil))

variable {size : Nat → Nat} {m : Around} {tmp : Nat}

theorem place_cons {i : S.SInstr} (h : NoTarget i) (o : Option S.SOp) (a : Nat) {c d : SCode} (hc : d = place a c) :
    (i, o) :: d = place a ((i, o) :: c) := by
  rw [hc]
  exact congrArg (fun j => (j, o) :: place a c) (h a).symm

/-- An address moved. -/
theorem moved (l n a : Nat) : l + a + n = l + n + a := Nat.add_right_comm l a n

theorem place_atom (x : Atom) (l a : Nat) : x.image size m (l + a) = place a (x.image size m l) := by
  have g := noTarget_getI
  have q := noTarget_putI
  cases x with
  | load x b i =>
    show loadBy x b i (m.cell b) = place a (loadBy x b i (m.cell b))
    cases m.cell b with
    | none => exact (place_plain (noTarget_cons (g _ _) (noTarget_cons (g _ _) (noTarget_cons (fun _ => rfl)
        (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) (noTarget_cons (q _ _)
          noTarget_nil))))))) a).symm
    | some c => exact place_cons (fun _ => rfl) _ a (place_cons (fun _ => rfl) _ a (place_cons (q _ _) _ a rfl))
  | store b i v =>
    show storeBy b i v (m.cell b) = place a (storeBy b i v (m.cell b))
    cases m.cell b with
    | none => exact (place_plain (noTarget_cons (g _ _) (noTarget_cons (g _ _) (noTarget_cons (fun _ => rfl)
        (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) (noTarget_cons (g _ _) (noTarget_cons (fun _ => rfl)
          noTarget_nil))))))) a).symm
    | some c => exact place_cons (fun _ => rfl) _ a (place_cons (g _ _) _ a (place_cons (fun _ => rfl) _ a rfl))
  | send z v c => exact (place_plain (noTarget_cons (fun _ => rfl) (noTarget_cons (g _ _) (noTarget_cons (g _ _)
      (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) noTarget_nil))))) a).symm
  | take m' p => exact (place_plain (noTarget_cons (g _ _) (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl)
      (noTarget_cons (fun _ => rfl) (noTarget_cons (fun _ => rfl) (noTarget_cons (q _ _) noTarget_nil)))))) a).symm
  | present h m' => exact (place_plain (noTarget_cons (q _ _) noTarget_nil) a).symm
  | payload x m' => exact (place_plain (noTarget_cons (g _ _) (noTarget_cons (q _ _) noTarget_nil)) a).symm
  | ask => rfl
  | more x on =>
    show m.more x (l + a) = place a (m.more x l)
    unfold Around.more
    cases m.yard with
    | none => rfl
    | some y =>
      cases x with
      | spawn s c d =>
        show spawnI y s c (l + a) = place a (spawnI y s c l)
        have q1 := fun d r => q d r a
        rw [spawnI, moved l 12]
        simp only [spawnI, place, plain, List.map_cons, List.map_nil, q1]
        rfl
      | lock i r =>
        show lockI y i r (l + a) = place a (lockI y i r l)
        rw [lockI, moved l 4]
        rfl
      | allocL b s =>
        show ((y.cell b).map (placeI · s b (l + a))).getD [] = place a (((y.cell b).map (placeI · s b l)).getD [])
        cases y.cell b with
        | none => rfl
        | some c =>
          show placeI c s b (l + a) = place a (placeI c s b l)
          have q1 := fun d r => q d r a
          rw [placeI, moved l 13]
          simp only [placeI, commitI, place, plain, List.cons_append, List.nil_append, List.map_cons, List.map_nil, q1]
          rfl
      | share | grant => exact place_cons (g _ _) _ a (place_cons (fun _ => rfl) _ a rfl)
      | _ => rfl
  | assert r =>
    show assertI r = [((getI .rax r).reloc a, none), _]
    rw [g]
    rfl
  | free b =>
    show freeBy b (size b) (m.cell b) = place a (freeBy b (size b) (m.cell b))
    cases m.cell b with
    | some c => rfl
    | none =>
    show freeI b (size b) = place a (plain _ ++ _ :: plain _)
    rw [place_append, place_plain (noTarget_cons (g _ _) (noTarget_cons (g _ _) (noTarget_cons (fun _ => rfl)
      (noTarget_cons (fun _ => rfl) noTarget_nil))))]
    rfl
  | allocS b s w =>
    show allocI b s w (l + a) = place a (allocI b s w l)
    have g1 := fun d r => g d r a
    have q1 := fun d r => q d r a
    rw [allocI, moved l 27, moved l 28]
    simp only [allocI, place, plain, List.map_append, List.map_cons, List.map_nil, g1, q1]
    rfl
  | stop =>
    show m.stop (l + a) = place a (m.stop l)
    unfold Around.stop
    cases m.yard with
    | none =>
      show stopI m.mark (l + a) = place a (stopI m.mark l)
      rw [stopI, moved]
      rfl
    | some y =>
      show endI m.mark (l + a) = place a (endI m.mark l)
      rw [endI, stopI, moved l 1, moved (l + 1) 5]
      rfl

theorem place_test (r t a : Nat) : testI r (t + a) = place a (testI r t) := by
  show _ = [((getI .rax r).reloc a, none), _, _]
  rw [noTarget_getI]
  rfl

theorem place_jmp (t a : Nat) : plain [.jmp (t + a)] = place a (plain [.jmp t]) := rfl

/-- **The image of a tree at an address is its image elsewhere, placed.** -/
theorem image_place (a : Nat) : ∀ (k : KCode) (l : Nat), k.image size m tmp (l + a) = place a (k.image size m tmp l)
  | .done, _ => rfl
  | .set r e k, l => by
    simp only [KCode.image]
    rw [moved, image_place a k, place_append,
      place_plain (noTarget_append (noTarget_evalI e tmp) (noTarget_cons (noTarget_putI _ _) noTarget_nil))]
  | .atom x k, l => by
    simp only [KCode.image]
    rw [place_atom, place_length, moved, image_place a k, place_append]
  | .cond r t k, l => by
    simp only [KCode.image]
    rw [moved l 3, image_place a t, place_length, moved, image_place a k, place_test, place_append, place_append]
  | .alt r t e k, l => by
    simp only [KCode.image]
    rw [moved l 3, image_place a t, place_length, moved (l + 3), moved _ 1, image_place a e, place_length,
      moved (l + 3 + (t.image size m tmp (l + 3)).length + 1), image_place a k, place_test, place_jmp]
    simp only [place_append]
  | .loop r b k, l => by
    simp only [KCode.image]
    rw [moved l 3, image_place a b, place_length, moved (l + 3), moved _ 1, image_place a k, place_test, place_jmp]
    simp only [place_append]

/-- A tree is read only from lines that have a rule. -/
theorem readTree_rules : ∀ (n : Nat) (ls : List LineForm) (k : KCode) (r : List LineForm), readTree n ls = some (k, r) →
    ∃ c, ls = c ++ r ∧ ∀ f ∈ c, hasRule f = true := by
  have some' : ∀ {α : Type} {x : Option α} {a : α}, x = some a → x.isSome = true := fun h => by rw [h]; rfl
  have one : ∀ {f : LineForm} {c : List LineForm}, hasRule f = true → (∀ f ∈ c, hasRule f = true) →
      ∀ g ∈ f :: c, hasRule g = true := fun h hc g hg => (List.mem_cons.mp hg).elim (fun e => e ▸ h) (hc g)
  have two : ∀ {c d : List LineForm}, (∀ f ∈ c, hasRule f = true) → (∀ f ∈ d, hasRule f = true) →
      ∀ g ∈ c ++ d, hasRule g = true := fun h hd g hg => (List.mem_append.mp hg).elim (h g) (hd g)
  intro n
  induction n with
  | zero => exact fun _ _ _ h => by cases h
  | succ n ih =>
    intro ls k r h
    rcases ls with _ | ⟨f, ls⟩
    · cases h
      exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
    · cases f with
      | empty | bad => cases h
      | elseL | endL =>
        cases h
        exact ⟨[], rfl, fun _ h => absurd h List.not_mem_nil⟩
      | atom s =>
        simp only [readTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.exists, Prod.mk.injEq] at h
        obtain ⟨a, ha, k1, r1, h1, _, rfl⟩ := h
        obtain ⟨c, rfl, hc⟩ := ih _ _ _ h1
        exact ⟨.atom s :: c, rfl, one (some' ha) hc⟩
      | assign x e =>
        simp only [readTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
          Prod.exists, Prod.mk.injEq] at h
        obtain ⟨x', hx, e', he, k1, r1, h1, _, rfl⟩ := h
        obtain ⟨c, rfl, hc⟩ := ih _ _ _ h1
        exact ⟨.assign x e :: c, rfl, one (Bool.and_eq_true_iff.mpr ⟨some' hx, some' he⟩) hc⟩
      | ifL x =>
        simp only [readTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Prod.exists] at h
        obtain ⟨x', hx, t, r1, h1, h⟩ := h
        obtain ⟨c, rfl, hc⟩ := ih _ _ _ h1
        split at h
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
          obtain ⟨k2, r2, h2, _, rfl⟩ := h
          obtain ⟨d, rfl, hd⟩ := ih _ _ _ h2
          exact ⟨.ifL x :: (c ++ .endL :: d), by simp only [List.cons_append, List.append_assoc],
            one (some' hx) (two hc (one rfl hd))⟩
        · simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨e, r2, h2, h⟩ := h
          obtain ⟨d, rfl, hd⟩ := ih _ _ _ h2
          split at h
          · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
            obtain ⟨k3, r3, h3, _, rfl⟩ := h
            obtain ⟨e', rfl, he⟩ := ih _ _ _ h3
            exact ⟨.ifL x :: (c ++ .elseL :: (d ++ .endL :: e')), by simp only [List.cons_append, List.append_assoc],
              one (some' hx) (two hc (one rfl (two hd (one rfl he))))⟩
          · cases h
        · cases h
      | whileL x =>
        simp only [readTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Prod.exists] at h
        obtain ⟨x', hx, t, r1, h1, h⟩ := h
        obtain ⟨c, rfl, hc⟩ := ih _ _ _ h1
        split at h
        · simp only [Option.bind_eq_some_iff, Option.some.injEq, Prod.exists, Prod.mk.injEq] at h
          obtain ⟨k2, r2, h2, _, rfl⟩ := h
          obtain ⟨d, rfl, hd⟩ := ih _ _ _ h2
          exact ⟨.whileL x :: (c ++ .endL :: d), by simp only [List.cons_append, List.append_assoc],
            one (some' hx) (two hc (one rfl hd))⟩
        · cases h

/-- **A line without a rule is refused, and named.** -/
theorem refused_none {code : String} {k : KCode} (h : readCode code = some k) : refusedLine code = none := by
  rw [readCode] at h
  split at h
  · rename_i k' hk
    obtain ⟨c, h1, h2⟩ := readTree_rules _ _ _ _ hk
    rw [List.append_nil] at h1
    refine List.find?_eq_none.mpr fun f hf => ?_
    rw [h2 f (h1 ▸ hf)]
    exact nofun
  · cases h

end Gabbro.Core.Lang.M0a
