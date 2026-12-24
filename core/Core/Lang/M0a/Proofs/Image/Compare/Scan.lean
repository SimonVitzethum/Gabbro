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
  | _ => []

/-- The registers a mark of an image reads. -/
def markUses : Option S.SOp → List S.GReg
  | some (.alloc b s ..) => [b, s]
  | some (.finishRegion b _) => [b]
  | some (.clause h) => [h]
  | some (.finishPrivate b) => [b]
  | _ => []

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

theorem scan_atom (size : Nat → Nat) {m : Around}
    (hy : m.yard = none) (hm : m.mark = none ∨ m.mark = some (.finishPrivate .rbp)) (l : Nat) :
    ∀ a : Atom, scan false (a.image size m l) = true
  | .load x a i => by
    rw [load_alone hy, loadI, plain_append]
    refine scan_wordAt a i _ ?_
    exact scan_putI (.inl rfl) x
  | .store a i v => by
    rw [store_alone hy, storeI, plain_append]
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
    rw [free_alone hy]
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
    rw [more_alone hy]
    rfl
  | .assert r => scan_getI .rax r
  | .stop => by
    show scan false (m.stop l) = true
    rw [stop_alone hy]
    rcases hm with h | h <;> rw [h] <;> rfl

theorem scan_test (r t : Nat) : scan false (testI r t) = true := scan_getI .rax r

variable {size : Nat → Nat} {m : Around} {tmp : Nat} (hy : m.yard = none)
  (hm : m.mark = none ∨ m.mark = some (.finishPrivate .rbp))
include hy hm

theorem scan_image : ∀ (k : KCode) (l : Nat), scan false (k.image size m tmp l) = true
  | .done, _ => rfl
  | .set r e k, l => by
    refine scan_append ?_ (scan_image k _)
    rw [plain_append]
    exact scan_append (scan_eval e tmp) (scan_putI (.inl rfl) r)
  | .atom a k, l => scan_append (scan_atom size hy hm l a) (scan_image k _)
  | .cond r t k, l => scan_append (scan_append (scan_test r _) (scan_image t _)) (scan_image k _)
  | .alt r t e k, l => scan_append (scan_append (scan_append (scan_append (scan_test r _) (scan_image t _))
      (show scan false (plain [.jmp _]) = true from rfl)) (scan_image e _)) (scan_image k _)
  | .loop r b k, l => scan_append (scan_append (scan_append (scan_test r _) (scan_image b _))
      (show scan false (plain [.jmp _]) = true from rfl)) (scan_image k _)

omit hy hm in
/-- Where an instruction jumps. -/
def goes : S.SInstr × Option S.SOp → Option Nat
  | (.jmp k, _) => some k
  | (.jcc _ k, _) => some k
  | _ => none

/-- Every jump of `c`, which stands between `a` and `d`, leads to a place where no register is known. -/
def Clear (a c d : SCode) : Prop := ∀ t ∈ c.filterMap goes, scan false ((a ++ (c ++ d)).drop t) = true

omit hy hm

theorem scan_at {a c : SCode} {t : Nat} (ht : a.length = t) (h : scan false c = true) :
    scan false ((a ++ c).drop t) = true := by
  rw [List.drop_left' ht]
  exact h

theorem Clear.append {a b c d : SCode} (h : Clear a b (c ++ d)) (h' : Clear (a ++ b) c d) : Clear a (b ++ c) d := by
  intro t ht
  rw [List.filterMap_append] at ht
  rw [List.append_assoc]
  rcases List.mem_append.mp ht with ht | ht
  · exact h t ht
  · have := h' t ht
    rwa [List.append_assoc] at this

theorem clear_none {a c d : SCode} (h : c.filterMap goes = []) : Clear a c d := by
  intro t ht
  rw [h] at ht
  exact absurd ht List.not_mem_nil

theorem goes_getI (d : S.GReg) (m : Option S.SOp) : ∀ r : Nat, goes (getI d r, m) = none
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem goes_putI (g : S.GReg) (m : Option S.SOp) : ∀ r : Nat, goes (putI r g, m) = none
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => rfl

theorem goes_eval : ∀ (e : KExpr) (t : Nat), (plain (e.evalI t)).filterMap goes = []
  | .lit _, _ => rfl
  | .reg r, _ => List.filterMap_cons_none (goes_getI .rax none r)
  | .bin o a b, t => by
    rw [KExpr.evalI, plain_append, plain_append, List.filterMap_append, List.filterMap_append, goes_eval a t]
    have hop : (plain (opI o b.mayZero)).filterMap goes = [] := by cases o <;> cases b.mayZero <;> rfl
    rw [hop]
    cases b with
    | lit n => rfl
    | reg r => exact List.append_eq_nil_iff.mpr ⟨List.filterMap_cons_none (goes_getI .rcx none r), rfl⟩
    | bin o' a' b' =>
      show (((.store (slotMem t) .rax, none) :: (plain ((KExpr.bin o' a' b').evalI (t + 1) ++
        [.movRR .rcx .rax, .load .rax (slotMem t)]))).filterMap goes) ++ [] = []
      rw [List.append_nil, List.filterMap_cons_none rfl, plain_append, List.filterMap_append,
        goes_eval (.bin o' a' b') (t + 1)]
      rfl

theorem clear_test {a c : SCode} {r t : Nat} (h : scan false ((a ++ (testI r t ++ c)).drop t) = true) :
    Clear a (testI r t) c := by
  intro u hu
  have hs : (testI r t).filterMap goes = [t] := by
    show List.filterMap goes ((getI .rax r, none) :: _) = _
    rw [List.filterMap_cons_none (goes_getI .rax none r)]
    rfl
  rw [hs] at hu
  rw [List.mem_singleton.mp hu]
  exact h

theorem clear_jmp {a c : SCode} {t : Nat} (h : scan false ((a ++ (plain [.jmp t] ++ c)).drop t) = true) :
    Clear a (plain [.jmp t]) c := fun _ hu => List.mem_singleton.mp hu ▸ h

theorem drop_past (a c : SCode) (n : Nat) : (a ++ c).drop (a.length + n) = c.drop n := by
  rw [← List.drop_drop, List.drop_left]

theorem clear_alloc (a : SCode) (x s w : Nat) {c : SCode} (h : scan false c = true) :
    Clear a (allocI x s w a.length) c := by
  intro t ht
  have hs : (allocI x s w a.length).filterMap goes =
      [a.length + 27, a.length + 27, a.length + 27, a.length + 27, a.length + 28] := by
    show ((getI .rdi w, none) :: _).filterMap goes = _
    rw [List.filterMap_cons_none (goes_getI .rdi none w)]
    show _ :: _ :: _ :: _ :: List.filterMap goes ((putI x .rax, none) :: (putI s .rcx, none) :: _) = _
    rw [List.filterMap_cons_none (goes_putI .rax none x), List.filterMap_cons_none (goes_putI .rcx none s)]
    show _ :: _ :: _ :: _ :: _ :: List.filterMap goes [(putI s .r8, none)] = _
    rw [List.filterMap_cons_none (goes_putI .r8 none s)]
    rfl
  have h27 : scan false ((a ++ (allocI x s w a.length ++ c)).drop (a.length + 27)) = true := by
    rw [drop_past]
    show scan false ((putI s .r8, none) :: c) = true
    rw [scan_putI (.inr (.inl rfl))]
    exact h
  have h28 : scan false ((a ++ (allocI x s w a.length ++ c)).drop (a.length + 28)) = true := by
    rw [drop_past]
    exact h
  rw [hs] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl <;> assumption

theorem goes_wordAt (a i : Nat) (c : List S.SInstr) :
    (plain (wordAt a i ++ c)).filterMap goes = (plain c).filterMap goes := by
  show List.filterMap goes ((getI .rax a, none) :: (getI .rcx i, none) :: _) = _
  rw [List.filterMap_cons_none (goes_getI .rax none a), List.filterMap_cons_none (goes_getI .rcx none i)]
  rfl

include hy in
theorem clear_atom (a : SCode) {c : SCode} (h : scan false c = true) : ∀ x : Atom, Clear a (x.image size m a.length) c
  | .load x b i => load_alone hy x b i _ ▸ clear_none ((goes_wordAt b i _).trans
      ((List.filterMap_cons_none rfl).trans (List.filterMap_cons_none (goes_putI .rax none x))))
  | .store b i v => store_alone hy b i v _ ▸ clear_none ((goes_wordAt b i _).trans
      (List.filterMap_cons_none (goes_getI .rcx none v)))
  | .allocS x s w => clear_alloc a x s w h
  | .free b => free_alone hy b _ ▸ clear_none ((List.filterMap_cons_none (goes_getI .rdi none b)).trans
      (List.filterMap_cons_none (goes_getI .rsi none (size b))))
  | .send z v _ => clear_none ((List.filterMap_cons_none rfl).trans
      ((List.filterMap_cons_none (goes_getI .rsi none z)).trans (List.filterMap_cons_none (goes_getI .rdx none v))))
  | .ask _ => clear_none rfl
  | .take m' p => clear_none ((List.filterMap_cons_none (goes_getI .rdi none p)).trans
      (List.filterMap_cons_none (goes_putI .rax none m')))
  | .present x _ => clear_none (List.filterMap_cons_none (goes_putI .rdx none x))
  | .payload x m' => clear_none ((List.filterMap_cons_none (goes_getI .rax none m')).trans
      (List.filterMap_cons_none (goes_putI .rax none x)))
  | .more x _ => by
    show Clear a (m.more x _) c
    rw [more_alone hy]
    exact clear_none rfl
  | .assert r => clear_none (List.filterMap_cons_none (goes_getI .rax none r))
  | .stop => by
    show Clear a (m.stop _) c
    rw [stop_alone hy]
    intro t ht
    rw [List.mem_singleton.mp (show t ∈ [a.length + 5] from ht), drop_past]
    exact h

include hy hm in
/-- Every jump of the code of a tree leads to a place where no register is known. -/
theorem clear_image : ∀ (k : KCode) {l : Nat} {a c : SCode}, a.length = l → scan false c = true →
    Clear a (k.image size m tmp l) c
  | .done, _, _, _, _, _ => clear_none rfl
  | .set r e k, l, a, c, ha, h => by
    refine Clear.append (clear_none ?_) (clear_image k (by rw [List.length_append, ha]) h)
    rw [plain_append, List.filterMap_append, goes_eval]
    exact List.filterMap_cons_none (goes_putI .rax none r)
  | .atom x k, l, a, c, ha, h => by
    refine Clear.append ?_ (clear_image k (by rw [List.length_append, ha]) h)
    subst ha
    exact clear_atom hy a (scan_append (scan_image hy hm k _) h) x
  | .cond r t k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hy hm k l) h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ t.image size m tmp (l + 3))).length =
        l + 3 + (t.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    refine Clear.append (Clear.append (clear_test ?_) (clear_image t (h3 _) (hk _))) (clear_image k (h4 _) h)
    rw [← List.append_assoc, ← List.append_assoc, List.append_assoc a]
    exact scan_at (h4 _) (hk _)
  | .alt r t e k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hy hm k l) h
    have he : ∀ l l', scan false (e.image size m tmp l ++ (k.image size m tmp l' ++ c)) = true := fun l _ =>
      scan_append (scan_image hy hm e l) (hk _)
    have hj : ∀ j (d : SCode), scan false d = true → scan false (plain [.jmp j] ++ d) = true := fun _ _ h => h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ t.image size m tmp (l + 3))).length =
        l + 3 + (t.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    have h5 : ∀ j i, (a ++ (testI r j ++ t.image size m tmp (l + 3) ++ plain [.jmp i])).length =
        l + 3 + (t.image size m tmp (l + 3)).length + 1 := fun j i => by
      rw [← List.append_assoc, List.length_append, h4]; rfl
    have h6 : ∀ j i n,
        (a ++ (testI r j ++ t.image size m tmp (l + 3) ++ plain [.jmp i] ++ e.image size m tmp n)).length =
        l + 3 + (t.image size m tmp (l + 3)).length + 1 + (e.image size m tmp n).length := fun j i n => by
      rw [← List.append_assoc, List.length_append, h5]
    refine Clear.append (Clear.append (Clear.append (Clear.append (clear_test ?_)
      (clear_image t (h3 _) (hj _ _ (he _ _)))) (clear_jmp ?_)) (clear_image e (h5 _ _) (hk _)))
      (clear_image k (h6 _ _ _) h)
    · have h7 := fun i n n' => scan_at (h5 (l + 3 + (t.image size m tmp (l + 3)).length + 1) i) (he n n')
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _ _
    · have h7 := fun i n n' => scan_at (h6 (l + 3 + (t.image size m tmp (l + 3)).length + 1) i n) (hk n')
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _ _
  | .loop r b k, l, a, c, ha, h => by
    have hk : ∀ l, scan false (k.image size m tmp l ++ c) = true := fun l => scan_append (scan_image hy hm k l) h
    have h3 : ∀ j, (a ++ testI r j).length = l + 3 := fun j => by rw [List.length_append, ha]; rfl
    have h4 : ∀ j, (a ++ (testI r j ++ b.image size m tmp (l + 3))).length =
        l + 3 + (b.image size m tmp (l + 3)).length := fun j => by
      rw [← List.append_assoc, List.length_append, h3]
    have h5 : ∀ j i, (a ++ (testI r j ++ b.image size m tmp (l + 3) ++ plain [.jmp i])).length =
        l + 3 + (b.image size m tmp (l + 3)).length + 1 := fun j i => by
      rw [← List.append_assoc, List.length_append, h4]; rfl
    refine Clear.append (Clear.append (Clear.append (clear_test ?_) (clear_image b (h3 _) (hk _)))
      (clear_jmp ?_)) (clear_image k (h5 _ _) h)
    · have h7 := fun i n => scan_at (h5 (l + 3 + (b.image size m tmp (l + 3)).length + 1) i) (hk n)
      simp only [List.append_assoc] at h7 ⊢
      exact h7 _ _
    · have h6 := scan_at ha (scan_append (scan_image (size := size) (tmp := tmp) hy hm (.loop r b k) l) h)
      simpa only [KCode.image, List.append_assoc] using h6

/-- What the code of a tree reads is known wherever a run of it can be. -/
theorem scan_full (k : KCode) : scan false k.fullImage = true ∧
    ∀ t ∈ k.fullImage.filterMap goes, scan false (k.fullImage.drop t) = true := by
  have hm : (ownEnd k.slots).mark = none ∨ (ownEnd k.slots).mark = some (.finishPrivate .rbp) := by
    unfold ownEnd
    split
    · exact .inl rfl
    · exact .inr rfl
  have h1 : scan false (prologue k.slots) = true := by
    unfold prologue prologueAt
    split <;> rfl
  have h2 : (prologue k.slots).filterMap goes = [] := by
    unfold prologue prologueAt
    split <;> rfl
  refine ⟨scan_append h1 (scan_image rfl hm k _), fun t ht => ?_⟩
  rw [KCode.fullImage, List.filterMap_append, h2, List.nil_append] at ht
  have h3 := clear_image rfl hm k (c := []) (a := prologue k.slots) rfl rfl t ht
  rwa [List.append_nil] at h3

end Gabbro.Core.Lang.M0a.OnS
