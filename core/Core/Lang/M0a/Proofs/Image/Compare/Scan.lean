module

public import Core.Lang.M0a.Image.Shape
public import Core.Lang.M0a.Proofs.Image.Tree

/-
  The registers a call loses. A system call leaves its own values in `rcx` and `r11`. The image never reads `r11`, and
  it reads `rcx` only after it wrote it since the last call and since the last place a jump leads to (`scan`): so what a
  processor leaves there is seen nowhere.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- The registers an instruction reads. -/
def uses : S.SInstr → List S.GReg
  | .movRR _ s => [s]
  | .load _ o => [o.base]
  | .store o s => [o.base, s]
  | .alu _ d s => [d, s]
  | .div s => [s, .rax, .rdx]
  | .cmp a b => [a, b]
  | .setcc d _ => [d]
  | .syscall => [.rax, .rdi, .rsi, .rdx, .r10, .r8, .r9]
  | .locked _ o r => [o.base, r, .rax]
  | _ => []

/-- The registers a mark reads. -/
def markUses : Option S.SOp → List S.GReg
  | some (.alloc b s ..) => [b, s]
  | some (.give a b ..) => [a, b]
  | some (.wrap a b) => [a, b]
  | some (.crypto k n _) => k :: n.toList
  | some (.finishRegion b _) | some (.clause b) | some (.finishPrivate b) | some (.join b) | some (.use _ b)
  | some (.protect b) | some (.revoke b) => [b]
  | _ => []

/-- Where an instruction jumps. -/
def goes : S.SInstr × Option S.SOp → Option Nat
  | (.jmp k, _) => some k
  | (.jcc _ k, _) => some k
  | _ => none

/-- Whether `rcx` is known after an instruction, where `b` tells it before. -/
def known (b : Bool) : S.SInstr → Bool
  | .syscall => false
  | .movRI d _ => (d == .rcx) || b
  | .movRR d _ => (d == .rcx) || b
  | .load d _ => (d == .rcx) || b
  | .alu _ d _ => (d == .rcx) || b
  | _ => b

/-- The registers `u` are known where `b` tells whether `rcx` is. -/
def readable (b : Bool) (u : List S.GReg) : Bool := !u.contains .r11 && (!u.contains .rcx || b)

/-- Straight through the code every register is read only where it is known. -/
def scan : Bool → SCode → Bool
  | _, [] => true
  | b, x :: c => readable b (uses x.1 ++ markUses x.2) && scan (known b x.1) c

theorem readable_mono {b : Bool} {u : List S.GReg} (h : readable false u = true) : readable b u = true := by
  unfold readable at h ⊢
  rw [Bool.or_false] at h
  rw [(Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2]
  rfl

theorem known_mono {b : Bool} (i : S.SInstr) (h : known false i = true) : known b i = true := by
  cases i <;> first | exact absurd h Bool.false_ne_true | (cases b; exact h; exact Bool.or_true _)

theorem scan_mono : ∀ {c : SCode} {b : Bool}, scan false c = true → scan b c = true
  | [], _, _ => rfl
  | x :: c, b, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine Bool.and_eq_true_iff.mpr ⟨readable_mono h1, ?_⟩
    cases h3 : known false x.1 with
    | true => rw [known_mono x.1 h3]; rwa [h3] at h2
    | false => rw [h3] at h2; exact scan_mono h2

theorem scan_append : ∀ {a c : SCode} {b : Bool}, scan b a = true → scan false c = true → scan b (a ++ c) = true
  | [], _, _, _, h => scan_mono h
  | _ :: _, _, _, h, h' =>
    let ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    Bool.and_eq_true_iff.mpr ⟨h1, scan_append h2 h'⟩

/-- A register of the text comes into `d`. -/
theorem scan_getI {b : Bool} {c : SCode} (d : S.GReg) : ∀ r : Nat,
    scan b ((getI d r, none) :: c) = scan ((d == .rcx) || b) c
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem scan_putI {b : Bool} {c : SCode} {g : S.GReg} (hg : g = .rax ∨ g = .r8 ∨ g = .rdx) : ∀ r : Nat,
    scan b ((putI r g, none) :: c) = scan b c := by
  rcases hg with rfl | rfl | rfl <;> exact fun | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem scan_putI_rcx {c : SCode} : ∀ r : Nat, scan true ((putI r .rcx, none) :: c) = scan true c
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem plain_append (a b : List S.SInstr) : plain (a ++ b) = plain a ++ plain b := List.map_append

theorem scan_op (o : ArithOp) (z : Bool) (c : SCode) (h : scan false c = true) :
    scan true (plain (opI o z) ++ c) = true := by
  refine scan_append ?_ h
  cases o <;> cases z <;> rfl

theorem scan_eval : ∀ (e : KExpr) (t : Nat), scan false (plain (e.evalI t)) = true
  | .lit _, _ => rfl
  | .reg r, _ => scan_getI .rax r
  | .bin o a b, t => by
    rw [KExpr.evalI, plain_append, plain_append, List.append_assoc]
    refine scan_append (scan_eval a t) ?_
    have hop := scan_op o b.mayZero [] rfl
    rw [List.append_nil] at hop
    cases b with
    | lit n => exact hop
    | reg r => exact (scan_getI .rcx r).trans hop
    | bin o' a' b' =>
      show scan false ((.store (slotMem t) .rax, none) :: (plain ((KExpr.bin o' a' b').evalI (t + 1) ++
        [.movRR .rcx .rax, .load .rax (slotMem t)]) ++ _)) = true
      rw [plain_append, List.append_assoc]
      exact scan_append (scan_eval (.bin o' a' b') (t + 1)) hop

theorem scan_wordAt (a i : Nat) (c : SCode) (h : scan false c = true) :
    scan false (plain (wordAt a i) ++ c) = true := by
  show scan false ((getI .rax a, none) :: (getI .rcx i, none) :: _) = true
  rw [scan_getI, scan_getI]
  show scan true c = true
  exact scan_mono h

/-- A line of the thin forms. -/
theorem scan_extra (y : Yard) (l : Nat) (x : Extra) : scan false ((x.image y l).getD []) = true := by
  cases x with
  | spawn s => exact scan_putI (b := true) (c := []) (.inl rfl) s
  | allocL a s =>
    show scan false (((y.cell a).map (placeI · s a l)).getD []) = true
    cases y.cell a with
    | none => rfl
    | some c => exact scan_putI (b := true) (c := []) (.inl rfl) s
  | share _ c | grant _ c => exact (scan_getI .rcx c).trans rfl
  | _ => rfl

theorem scan_atom (size : Nat → Nat) {m : Around} (hm : m.mark = none ∨ m.mark = some (.finishPrivate .rbp)) (l : Nat) :
    ∀ a : Atom, scan false (a.image size m l) = true
  | .load x a i => by
    show scan false (loadBy x a i (m.cell a)) = true
    cases m.cell a with
    | some c => exact scan_putI (b := false) (c := []) (.inl rfl) x
    | none =>
      rw [loadBy, loadI, plain_append]
      refine scan_wordAt a i _ ?_
      exact scan_putI (.inl rfl) x
  | .store a i v => by
    show scan false (storeBy a i v (m.cell a)) = true
    cases m.cell a with
    | some c => exact (scan_getI .rcx v).trans rfl
    | none =>
      rw [storeBy, storeI, plain_append]
      refine scan_wordAt a i _ ?_
      exact scan_getI .rcx v
  | .allocS a s w => by
    show scan false ((getI .rdi w, none) :: _) = true
    rw [scan_getI]
    show scan true ((putI a .rax, none) :: (putI s .rcx, none) :: (.jmp (l + 28), none) :: (putI s .r8, none) :: []) =
      true
    rw [scan_putI (.inl rfl), scan_putI_rcx]
    exact scan_putI (.inr (.inl rfl)) s
  | .free a => by
    show scan false (freeBy a (size a) (m.cell a)) = true
    cases m.cell a with
    | some c => rfl
    | none =>
      show scan false ((getI .rdi a, none) :: (getI .rsi (size a), none) :: _) = true
      rw [scan_getI, scan_getI]
      rfl
  | .send z v c => by
    show scan false ((.movRI .rdi (S.word c), none) :: (getI .rsi z, none) :: (getI .rdx v, none) :: _) = true
    show scan false ((getI .rsi z, none) :: (getI .rdx v, none) :: _) = true
    rw [scan_getI, scan_getI]
    rfl
  | .ask _ => rfl
  | .take m' p => by
    show scan false ((getI .rdi p, none) :: _) = true
    rw [scan_getI]
    exact scan_putI (.inl rfl) m'
  | .present h _ => scan_putI (.inr (.inr rfl)) h
  | .payload x m' => by
    show scan false ((getI .rax m', none) :: _) = true
    rw [scan_getI]
    exact scan_putI (.inl rfl) x
  | .more x _ => by
    show scan false (m.more x l) = true
    rw [Around.more]
    split
    · rfl
    · exact scan_extra _ l x
  | .assert r => scan_getI .rax r
  | .stop => by
    show scan false (m.stop l) = true
    obtain ⟨o, y⟩ := m
    cases y <;> rcases hm with h | h <;> cases h <;> rfl

theorem scan_test (r t : Nat) : scan false (testI r t) = true := scan_getI .rax r

variable {size : Nat → Nat} {m : Around} {tmp : Nat} (hm : m.mark = none ∨ m.mark = some (.finishPrivate .rbp))
include hm

theorem scan_image : ∀ (k : KCode) (l : Nat), scan false (k.image size m tmp l) = true
  | .done, _ => rfl
  | .set r e k, l => by
    refine scan_append ?_ (scan_image k _)
    rw [plain_append]
    exact scan_append (scan_eval e tmp) (scan_putI (.inl rfl) r)
  | .atom a k, l => scan_append (scan_atom size hm l a) (scan_image k _)
  | .cond r t k, l => scan_append (scan_append (scan_test r _) (scan_image t _)) (scan_image k _)
  | .alt r t e k, l => scan_append (scan_append (scan_append (scan_append (scan_test r _) (scan_image t _))
      (show scan false (plain [.jmp _]) = true from rfl)) (scan_image e _)) (scan_image k _)
  | .loop r b k, l => scan_append (scan_append (scan_append (scan_test r _) (scan_image b _))
      (show scan false (plain [.jmp _]) = true from rfl)) (scan_image k _)

end Gabbro.Core.Lang.M0a.OnS
