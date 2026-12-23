module

public import Core.Lang.M0a.Proofs.Place.Opener

/-
  The elaboration of a core text places the instructions of its tree.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The machine register a register of the text elaborates to. -/
def wordReg (text : String) (r : Nat) : Reg := elaborateOperand (namedRegs text) (.name (regName r))

theorem length_instrs (ρ : Nat → Reg) (e : KExpr) : ∀ d t, (e.instrs ρ d t).length = e.size := by
  induction e with
  | lit n => exact fun _ _ => rfl
  | reg r => exact fun _ _ => rfl
  | bin o a b iha ihb =>
    intro d t
    rw [KExpr.instrs, List.length_append, List.length_append, iha, ihb, KExpr.size]
    rfl

theorem compileExpr_expr (text : String) (e : KExpr) :
    ∀ d t, compileExpr (namedRegs text) e.expr d t = e.instrs (wordReg text) d t := by
  induction e with
  | lit n => exact fun _ _ => rfl
  | reg r => exact fun _ _ => rfl
  | bin o a b iha ihb =>
    intro d t
    rw [KExpr.expr, compileExpr, iha, ihb]
    rfl

theorem elaborateStmt_atom (text : String) (addr : Nat → Nat) (a : Atom) :
    elaborateStmt (namedRegs text) (a.stmt.relocate addr) = a.instr (wordReg text) := by
  cases a
  case more x _ => exact elaborateStmt_extra (namedRegs text) addr x
  all_goals rfl

/-- The size of a form in a text. -/
def sizeIn (text : String) (f : LineForm) : Nat := f.size (namedRegs text) (tempBase text)

theorem sizeIn_set (text : String) (r : Nat) (e : KExpr) :
    sizeIn text (.assign (.name (regName r)) e.expr) = e.size := by
  rw [sizeIn, LineForm.size, compileExpr_expr, length_instrs]

theorem sum_sizes (text : String) (k : KCode) : (k.forms.map (sizeIn text)).sum = k.size := by
  induction k with
  | done => rfl
  | set r e k ih => rw [forms_set, List.map_cons, List.sum_cons, sizeIn_set, ih, KCode.size]
  | atom a k ih => rw [forms_atom, List.map_cons, List.sum_cons, ih, KCode.size]; exact Nat.add_comm _ _
  | cond r t k iht ihk | loop r t k iht ihk =>
    first | rw [forms_cond] | rw [forms_loop]
    rw [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, iht, ihk,
      KCode.size]
    simp only [sizeIn, LineForm.size]
    omega
  | alt r t e k iht ihe ihk =>
    rw [forms_alt, List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, List.map_cons, List.sum_cons, iht, ihe, ihk, KCode.size]
    simp only [sizeIn, LineForm.size]
    omega

/-- The address of the line after `pre`. -/
theorem addrIn_mid (text : String) (pre post : List LineForm) :
    addrIn ((pre ++ post).map (sizeIn text)) pre.length = (pre.map (sizeIn text)).sum := by
  rw [addrIn, List.map_append, List.take_append_of_le_length (Nat.le_of_eq (List.length_map _).symm),
    List.take_of_length_le (Nat.le_of_eq (List.length_map _)), List.length_append, List.length_map]
  omega

theorem addrIn_at (text : String) {fs pre post : List LineForm} (h : fs = pre ++ post) {n : Nat} (hn : n = pre.length) :
    addrIn (fs.map (sizeIn text)) n = (pre.map (sizeIn text)).sum := by
  subst h hn
  exact addrIn_mid text pre post

/-- What the elaboration places for line `i`. -/
def placeAt (text : String) (fs : List LineForm) (i : Nat) : List (Option Instr × Option Nat) :=
  (fs[i]?.map (lineFragment text fs (addrIn (fs.map (sizeIn text))) i)).getD []

/-- The pieces `g s`, ..., `g (s + n - 1)` in a row. -/
def gather {α : Type} (g : Nat → List α) : Nat → Nat → List α
  | _, 0 => []
  | s, n + 1 => g s ++ gather g (s + 1) n

theorem gather_add {α : Type} (g : Nat → List α) : ∀ (m n s : Nat),
    gather g s (m + n) = gather g s m ++ gather g (s + m) n
  | 0, n, s => by rw [Nat.zero_add]; rfl
  | m + 1, n, s => by
    rw [show m + 1 + n = (m + n) + 1 by omega, gather, gather, gather_add g m n, List.append_assoc,
      show s + 1 + m = s + (m + 1) by omega]

theorem range_flatMap {α : Type} (g : Nat → List α) (n : Nat) : (List.range n).flatMap g = gather g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ih, gather_add g n 1, Nat.zero_add]
    rfl

theorem placed_eq (text : String) :
    placed text = gather (placeAt text (lineForms text)) 0 (lineForms text).length := range_flatMap _ _

theorem placeAt_mid (text : String) {fs pre post : List LineForm} {f : LineForm} (h : fs = pre ++ f :: post) {n : Nat}
    (hn : n = pre.length) :
    placeAt text fs n = lineFragment text fs (addrIn (fs.map (sizeIn text))) n f := by
  subst h hn
  rw [placeAt, getElem?_mid]
  rfl

/-- An instruction as the elaboration places it. -/
def placedOf (x : Instr × Option Nat) : Option Instr × Option Nat := (some x.1, x.2)

theorem gather_block {α : Type} (g : Nat → List α) (s m n : Nat) : gather g s (m + n + 2) =
    g s ++ (gather g (s + 1) m ++ (g (s + 1 + m) ++ gather g (s + 1 + m + 1) n)) := by
  rw [show m + n + 2 = (m + (n + 1)) + 1 by omega, gather, gather_add, gather]

section block

variable (text : String) {pre post : List LineForm} {o c : LineForm} {t : KCode}

theorem sum_block (ho : sizeIn text o = 2) :
    ((pre ++ o :: t.forms).map (sizeIn text)).sum = (pre.map (sizeIn text)).sum + 2 + t.size := by
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, sum_sizes, ho]
  omega

theorem length_block : pre.length + 1 + t.len = (pre ++ o :: t.forms).length := by
  rw [List.length_append, List.length_cons, length_forms]
  omega

theorem split_block : pre ++ o :: (t.forms ++ c :: post) = (pre ++ o :: t.forms) ++ c :: post := by
  rw [List.append_assoc]
  rfl

theorem getElem?_close : (pre ++ o :: (t.forms ++ c :: post))[pre.length + 1 + t.len]? = some c := by
  rw [split_block, length_block (o := o)]
  exact getElem?_mid _ c post

theorem addrIn_open :
    addrIn ((pre ++ o :: (t.forms ++ c :: post)).map (sizeIn text)) pre.length = (pre.map (sizeIn text)).sum :=
  addrIn_mid text pre _

theorem addrIn_close (ho : sizeIn text o = 2) :
    addrIn ((pre ++ o :: (t.forms ++ c :: post)).map (sizeIn text)) (pre.length + 1 + t.len) =
      (pre.map (sizeIn text)).sum + 2 + t.size := by
  rw [split_block, length_block (o := o), addrIn_mid, sum_block text ho]

/-- The first line of a block: a branch into it and a jump over it. -/
theorem placeAt_open {r : Nat} {fs : List LineForm}
    (ho : o = .ifL (.name (regName r)) ∧ (c = .endL ∨ c = .elseL) ∨ o = .whileL (.name (regName r)) ∧ c = .endL)
    (hfs : fs = pre ++ o :: (t.forms ++ c :: post)) :
    placeAt text fs pre.length = [(some (.branch (wordReg text r) ((pre.map (sizeIn text)).sum + 2)), none),
      (some (.jump ((pre.map (sizeIn text)).sum + t.size + 3)), none)] := by
  have hs : sizeIn text o = 2 := by rcases ho with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hc : closeOf fs pre.length = some (pre.length + 1 + t.len) := by
    rw [hfs]
    refine closeOf_forms ?_
    rcases ho with ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact .inl h
  have hg : fs[pre.length + 1 + t.len]? = some c := by rw [hfs]; exact getElem?_close
  have h1 : addrIn (fs.map (sizeIn text)) pre.length = (pre.map (sizeIn text)).sum := by rw [hfs]; exact addrIn_open text
  have h2 : addrIn (fs.map (sizeIn text)) (pre.length + 1 + t.len) = (pre.map (sizeIn text)).sum + 2 + t.size := by
    rw [hfs]
    exact addrIn_close text hs
  rw [placeAt_mid text hfs rfl]
  have he : (pre.map (sizeIn text)).sum + 2 + t.size + 1 = (pre.map (sizeIn text)).sum + t.size + 3 := by omega
  rcases ho with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;>
  simp only [lineFragment, hc, Option.bind_some, hg, Option.map_some, h1, h2, he] <;> rfl

/-- The last line of a block without `else`. -/
theorem placeAt_end {fs : List LineForm} {r : Operand} (ho : o = .ifL r ∨ o = .whileL r)
    (hfs : fs = pre ++ o :: (t.forms ++ .endL :: post)) :
    placeAt text fs (pre.length + 1 + t.len) = [(some (.jump (match o with
      | .whileL _ => (pre.map (sizeIn text)).sum
      | _ => (pre.map (sizeIn text)).sum + t.size + 3)), none)] := by
  have hs : sizeIn text o = 2 := by rcases ho with rfl | rfl <;> rfl
  have hop : openerOf fs (pre.length + 1 + t.len) = some pre.length := by
    rw [hfs]
    exact openerOf_block ⟨r, ho⟩
  have hg : fs[pre.length]? = some o := by rw [hfs]; exact getElem?_mid _ _ _
  have h1 : addrIn (fs.map (sizeIn text)) pre.length = (pre.map (sizeIn text)).sum := by rw [hfs]; exact addrIn_open text
  have h2 : addrIn (fs.map (sizeIn text)) (pre.length + 1 + t.len) = (pre.map (sizeIn text)).sum + 2 + t.size := by
    rw [hfs]
    exact addrIn_close text hs
  rw [placeAt_mid text (hfs.trans split_block) length_block]
  have he : (pre.map (sizeIn text)).sum + 2 + t.size + 1 = (pre.map (sizeIn text)).sum + t.size + 3 := by omega
  rcases ho with rfl | rfl <;> simp only [lineFragment, hop, Option.bind_some, hg, Option.map_some, h1, h2, he]

end block

section otherwise

variable (text : String) {pre post : List LineForm} {r : Operand} {t e : KCode}

theorem sum_else : ((pre ++ .ifL r :: t.forms).map (sizeIn text)).sum = (pre.map (sizeIn text)).sum + 2 + t.size :=
  sum_block text rfl

theorem addrIn_endElse {fs : List LineForm}
    (hfs : fs = pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post))) :
    addrIn (fs.map (sizeIn text)) (pre.length + 1 + t.len + 1 + e.len) =
      (pre.map (sizeIn text)).sum + 2 + t.size + 1 + e.size := by
  have h : fs = ((pre ++ .ifL r :: t.forms) ++ .elseL :: e.forms) ++ .endL :: post := by
    simp only [hfs, List.append_assoc, List.cons_append]
  rw [addrIn_at text h (by rw [length_block (o := .ifL r), length_block (o := .elseL)]), List.map_append,
    List.sum_append, sum_else, List.map_cons, List.sum_cons, sum_sizes]
  simp only [sizeIn, LineForm.size]
  omega

theorem placeAt_else {fs : List LineForm}
    (hfs : fs = pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post))) :
    placeAt text fs (pre.length + 1 + t.len) =
      [(some (.jump ((pre.map (sizeIn text)).sum + t.size + e.size + 3)), none)] := by
  have hfs' := hfs.trans split_block
  have hc := closeOf_forms (pre := pre ++ .ifL r :: t.forms) (o := .elseL) (t := e) (post := post) (.inl rfl)
  have hg := getElem?_close (pre := pre ++ .ifL r :: t.forms) (o := .elseL) (t := e) (c := .endL) (post := post)
  rw [← hfs', ← length_block] at hc hg
  have h2 := addrIn_endElse text hfs
  have he : (pre.map (sizeIn text)).sum + 2 + t.size + 1 + e.size =
    (pre.map (sizeIn text)).sum + t.size + e.size + 3 := by omega
  rw [placeAt_mid text hfs' length_block]
  simp only [lineFragment, hc, Option.bind_some, hg, Option.map_some, h2, he]

theorem placeAt_endElse {fs : List LineForm}
    (hfs : fs = pre ++ .ifL r :: (t.forms ++ .elseL :: (e.forms ++ .endL :: post))) :
    placeAt text fs (pre.length + 1 + t.len + 1 + e.len) =
      [(some (.jump ((pre.map (sizeIn text)).sum + t.size + e.size + 4)), none)] := by
  have h : fs = ((pre ++ .ifL r :: t.forms) ++ .elseL :: e.forms) ++ .endL :: post := by
    simp only [hfs, List.append_assoc, List.cons_append]
  have hop : openerOf fs (pre.length + 1 + t.len + 1 + e.len) = some pre.length := by rw [hfs]; exact openerOf_else
  have hg : fs[pre.length]? = some (.ifL r) := by rw [hfs]; exact getElem?_mid _ _ _
  have h2 := addrIn_endElse text hfs
  have he : (pre.map (sizeIn text)).sum + 2 + t.size + 1 + e.size + 1 =
    (pre.map (sizeIn text)).sum + t.size + e.size + 4 := by omega
  rw [placeAt_mid text h (by rw [length_block (o := .ifL r), length_block (o := .elseL)])]
  simp only [lineFragment, hop, Option.bind_some, hg, Option.map_some, h2, he]

end otherwise

/-- The lines of `k` after a line `x` of size `n`, from the statement for `k` everywhere. -/
theorem placed_next {text : String} {k : KCode} (ih : ∀ (fs pre post : List LineForm), fs = pre ++ (k.forms ++ post) →
      gather (placeAt text fs) pre.length k.len =
        (k.instrs (wordReg text) (tempBase text) pre.length (pre.map (sizeIn text)).sum).map placedOf)
    {fs pre post : List LineForm} {x : LineForm} {n j a : Nat} (hfs : fs = pre ++ x :: (k.forms ++ post))
    (hx : sizeIn text x = n) (hj : j = pre.length + 1) (ha : a = (pre.map (sizeIn text)).sum + n) :
    gather (placeAt text fs) j k.len = (k.instrs (wordReg text) (tempBase text) j a).map placedOf := by
  have := ih fs (pre ++ [x]) post (by rw [hfs, List.append_assoc]; rfl)
  rw [List.length_append, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    hx, Nat.add_zero] at this
  rw [hj, ha]
  exact this

theorem placed_forms (text : String) (k : KCode) : ∀ (fs pre post : List LineForm), fs = pre ++ (k.forms ++ post) →
    gather (placeAt text fs) pre.length k.len =
      (k.instrs (wordReg text) (tempBase text) pre.length (pre.map (sizeIn text)).sum).map placedOf := by
  induction k with
  | done => exact fun _ _ _ _ => rfl
  | set r e k ih =>
    intro fs pre post hfs
    rw [forms_set, List.cons_append] at hfs
    rw [KCode.len, gather, placeAt_mid text hfs rfl, KCode.instrs, List.map_append]
    refine congrArg₂ (· ++ ·) ?_ (placed_next ih hfs (sizeIn_set text r e) rfl rfl)
    rw [lineFragment, compileExpr_expr, List.map_map]
    rfl
  | atom a k ih =>
    intro fs pre post hfs
    rw [forms_atom, List.cons_append] at hfs
    rw [KCode.len, gather, placeAt_mid text hfs rfl, KCode.instrs, List.map_cons]
    rw [lineFragment, elaborateStmt_atom]
    exact congrArg (_ :: ·) (placed_next ih hfs (n := 1) rfl rfl rfl)
  | cond r t k iht ihk =>
    intro fs pre post hfs
    rw [forms_cond, List.cons_append, List.append_assoc, List.cons_append] at hfs
    have hfs' := hfs.trans split_block
    rw [KCode.len, gather_block, placeAt_open text (.inl ⟨rfl, .inl rfl⟩) hfs, placeAt_end text (.inl rfl) hfs,
      placed_next iht hfs (n := 2) rfl rfl rfl,
      placed_next ihk hfs' (n := 1) (a := (pre.map (sizeIn text)).sum + t.size + 3) rfl
        (congrArg (· + 1) length_block) (by rw [sum_block text rfl]; omega),
      show pre.length + 1 + t.len + 1 = pre.length + t.len + 2 by omega]
    simp only [KCode.instrs, List.map_append, List.map_cons, List.cons_append, List.nil_append]
    rfl
  | loop r t k iht ihk =>
    intro fs pre post hfs
    rw [forms_loop, List.cons_append, List.append_assoc, List.cons_append] at hfs
    have hfs' := hfs.trans split_block
    rw [KCode.len, gather_block, placeAt_open text (.inr ⟨rfl, rfl⟩) hfs, placeAt_end text (.inr rfl) hfs,
      placed_next iht hfs (n := 2) rfl rfl rfl,
      placed_next ihk hfs' (n := 1) (a := (pre.map (sizeIn text)).sum + t.size + 3) rfl
        (congrArg (· + 1) length_block) (by rw [sum_block text rfl]; omega),
      show pre.length + 1 + t.len + 1 = pre.length + t.len + 2 by omega]
    simp only [KCode.instrs, List.map_append, List.map_cons, List.cons_append, List.nil_append]
    rfl
  | alt r t e k iht ihe ihk =>
    intro fs pre post hfs
    rw [forms_alt, List.cons_append, List.append_assoc, List.cons_append, List.append_assoc, List.cons_append] at hfs
    have hfs' := hfs.trans split_block
    have hfs'' : fs = ((pre ++ .ifL (.name (regName r)) :: t.forms) ++ .elseL :: e.forms) ++
        .endL :: (k.forms ++ post) := by simp only [hfs, List.append_assoc, List.cons_append]
    rw [KCode.len, show t.len + e.len + k.len + 3 = t.len + (e.len + k.len + 1) + 2 by omega, gather_block,
      show e.len + k.len + 1 = e.len + (k.len + 1) by omega, gather_add _ e.len (k.len + 1), gather]
    rw [placeAt_open text (.inl ⟨rfl, .inr rfl⟩) hfs, placeAt_else text hfs, placeAt_endElse text hfs,
      placed_next iht hfs (n := 2) rfl rfl rfl,
      placed_next ihe hfs' (n := 1) (a := (pre.map (sizeIn text)).sum + t.size + 3) rfl
        (congrArg (· + 1) length_block) (by rw [sum_block text rfl]; omega),
      placed_next ihk hfs'' (n := 1) (a := (pre.map (sizeIn text)).sum + t.size + e.size + 4) rfl
        (by rw [← length_block, ← length_block])
        (by
          rw [List.map_append, List.sum_append, sum_else, List.map_cons, List.sum_cons, sum_sizes]
          simp only [sizeIn, LineForm.size]
          omega),
      show pre.length + 1 + t.len + 1 = pre.length + t.len + 2 by omega,
      show pre.length + t.len + 2 + e.len + 1 = pre.length + t.len + e.len + 3 by omega]
    simp only [KCode.instrs, List.map_append, List.map_cons, List.cons_append, List.nil_append,
      List.append_assoc]
    rfl

end Gabbro.Core.Lang.M0a
