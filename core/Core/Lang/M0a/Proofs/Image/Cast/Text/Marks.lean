module

public import Core.Lang.M0a.Proofs.Image.Run.Program
public import Core.Lang.M0a.Proofs.Image.Legs.Marks
public import Core.Lang.M0a.Proofs.Image.Several.Sight

/-
  The marks of the image of any text, whether it has one context or several (`wide_code`): rooms and their ends, what a
  context hands to another, locks, points, waits, checked clauses and shared accesses, and neither domains, nor keys,
  nor what ends a room for others. And its instructions: none flushes a line, and none uses a key.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The marks of an image of several contexts. -/
def Wide : Option S.SOp → Bool
  | none => true
  | some (.alloc _ _ label kind _) => label == 0 && kind != 1
  | some (.finishRegion _ r) => r
  | some (.give _ _ _ w) => w
  | some (.clause _) | some (.finishPrivate _) | some .shared | some (.join _) => true
  | some (.acquire _ _) | some (.release _) | some (.mark _) | some (.require _) => true
  | _ => false

/-- The instruction flushes nothing and uses no key. -/
def dry : S.SInstr → Bool
  | .clflush .. | .mac .. | .hash .. => false
  | _ => true

theorem dry_tame {i : S.SInstr} (h : tame i = true) : dry i = true := by
  cases i <;> first | rfl | cases h

theorem dry_getI (d : S.GReg) (r : Nat) : dry (getI d r) = true := dry_tame (tame_getI d r)
theorem dry_putI (r : Nat) (s : S.GReg) : dry (putI r s) = true := dry_tame (tame_putI r s)

theorem dry_all {is : List S.SInstr} (h : is.all tame = true) : is.all dry = true :=
  List.all_eq_true.mpr fun i hi => dry_tame (List.all_eq_true.mp h i hi)

/-- The instruction loads or stores nothing, or its mark, if it has one, is that of an access to shared memory. -/
def mute (x : S.SInstr × Option S.SOp) : Bool :=
  (match x.1 with | .load .. | .store .. => false | _ => true) ||
    match x.2 with | none | some .shared => true | _ => false

/-- Every mark of `c` is one of an image, and every instruction. -/
def WideCode (c : SCode) : Prop := ∀ x ∈ c, Wide x.2 = true ∧ dry x.1 = true ∧ mute x = true

theorem wide_nil : WideCode [] := fun _ h => nomatch h

theorem wide_append {a b : SCode} (ha : WideCode a) (hb : WideCode b) : WideCode (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem wide_cons {x : S.SInstr × Option S.SOp} {c : SCode} (h : Wide x.2 = true) (h' : dry x.1 = true)
    (hc : WideCode c) (h'' : mute x = true := by first | rfl | exact Bool.or_true _) : WideCode (x :: c) :=
  List.forall_mem_cons.mpr ⟨⟨h, h', h''⟩, hc⟩

theorem wide_ite {a : Prop} [Decidable a] {c d : SCode} (hc : WideCode c) (hd : WideCode d) :
    WideCode (if a then c else d) := by
  split
  · exact hc
  · exact hd

theorem wide_plain {is : List S.SInstr} (h : is.all dry = true) : WideCode (plain is) := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact ⟨rfl, List.all_eq_true.mp h i hi, Bool.or_true _⟩

/-- A few instructions of a template. -/
local macro "drily" : tactic => `(tactic| (simp only [wordAt, List.cons_append, List.nil_append,
  List.all_cons, List.all_nil, dry_getI, dry_putI, Bool.true_and, Bool.and_true]; try rfl))

theorem wide_prologue {i : S.SInstr} (h : dry i = true) (n : Nat) : WideCode (prologueAt i n) := by
  refine wide_append (wide_plain (by simp only [List.all_cons, List.all_nil, h, Bool.true_and, Bool.and_true]; rfl)) ?_
  split
  · exact wide_nil
  · exact wide_cons rfl rfl wide_nil

theorem wide_ownEnd (n : Nat) : Wide (ownEnd n).mark = true := by
  rw [ownEnd]
  split <;> rfl

theorem wide_extra (y : Yard) (x : Extra) (l : Nat) : WideCode ((x.image y l).getD []) := by
  cases x with
  | spawn => exact wide_plain (by drily)
  | join | lock | unlock => exact wide_append (wide_plain rfl) (wide_cons rfl rfl wide_nil)
  | allocL a s' =>
    show WideCode (((y.cell a).map _).getD [])
    cases y.cell a with
    | none => exact wide_nil
    | some c =>
      show WideCode (placeI c s' a)
      exact wide_cons rfl rfl (wide_cons rfl rfl (wide_cons rfl rfl (wide_cons rfl rfl (wide_cons rfl rfl
        (wide_cons rfl (dry_putI _ _) wide_nil)))))
  | mark | require => exact wide_cons rfl rfl wide_nil
  | share | grant => exact wide_cons rfl (dry_getI _ _) (wide_cons rfl rfl (wide_cons rfl rfl wide_nil))
  | _ => exact wide_nil

variable {size : Nat → Nat} {m : Around} {tmp : Nat}

theorem wide_atom (hm : Wide m.mark = true) (a : Atom) (l : Nat) : WideCode (a.image size m l) := by
  cases a with
  | load x a i =>
    show WideCode (loadBy x a i (m.cell a))
    cases m.cell a with
    | none => exact wide_plain (by drily)
    | some c => exact wide_cons rfl rfl (wide_cons rfl rfl (wide_cons rfl (dry_putI _ _) wide_nil))
  | store a i v =>
    show WideCode (storeBy a i v (m.cell a))
    cases m.cell a with
    | none => exact wide_plain (by drily)
    | some c => exact wide_cons rfl rfl (wide_cons rfl (dry_getI _ _) (wide_cons rfl rfl wide_nil))
  | send | take | present | payload => exact wide_plain (by drily)
  | allocS => exact wide_append (wide_plain (by drily)) (wide_cons rfl rfl (wide_plain (by drily)))
  | free a =>
    show WideCode (freeBy a (size a) (m.cell a))
    cases m.cell a with
    | none => exact wide_append (wide_plain (by drily)) (wide_cons rfl rfl (wide_plain rfl))
    | some c => exact wide_cons rfl rfl (wide_cons rfl rfl wide_nil)
  | ask => exact wide_nil
  | assert => exact wide_cons rfl (dry_getI _ _) (wide_cons rfl rfl wide_nil)
  | more x on =>
    show WideCode (m.more x l)
    rw [Around.more]
    split
    · exact wide_nil
    · exact wide_extra _ x l
  | stop =>
    show WideCode (m.stop l)
    have h : ∀ a, WideCode (stopI m.mark a) := fun a => wide_append (wide_plain rfl) (wide_cons hm rfl (wide_plain rfl))
    obtain ⟨o, y⟩ := m
    cases y with
    | none => exact h l
    | some y => exact wide_cons rfl rfl (h _)

theorem wide_set (e : KExpr) (r t : Nat) : WideCode (plain (e.evalI t ++ [putI r .rax])) :=
  wide_plain (by rw [List.all_append, dry_all (tame_evalI e t), List.all_cons, dry_putI]; rfl)

theorem wide_test (r t : Nat) : WideCode (testI r t) := wide_plain (by drily)

theorem wide_image (hm : Wide m.mark = true) : ∀ (k : KCode) (l : Nat), WideCode (k.image size m tmp l)
  | .done, _ => wide_nil
  | .set _ _ k, _ => wide_append (wide_set _ _ _) (wide_image hm k _)
  | .atom a k, l => wide_append (wide_atom hm a l) (wide_image hm k _)
  | .cond _ t k, _ => wide_append (wide_append (wide_test _ _) (wide_image hm t _)) (wide_image hm k _)
  | .alt _ t e k, _ => wide_append (wide_append (wide_append (wide_append (wide_test _ _) (wide_image hm t _))
      (wide_plain rfl)) (wide_image hm e _)) (wide_image hm k _)
  | .loop _ b k, _ => wide_append (wide_append (wide_append (wide_test _ _) (wide_image hm b _)) (wide_plain rfl))
      (wide_image hm k _)

theorem wide_worker (k : KCode) : WideCode k.workerImage := by
  rw [KCode.workerImage, padded, KCode.workerCode, KCode.enter]
  generalize k.yardAt 0 = y
  exact wide_append (wide_append (wide_prologue rfl _)
    (wide_image (m := ⟨(ownEnd k.words).mark, some y⟩) (wide_ownEnd k.words) k _)) (wide_plain
      (List.all_eq_true.mpr fun i hi => by rw [List.eq_of_mem_replicate hi]; rfl))

theorem wide_full (k : KCode) : WideCode k.fullImage := by
  rw [KCode.fullImage]
  exact wide_append (wide_prologue rfl _) (wide_image (wide_ownEnd _) k _)

theorem wide_main (k : KCode) : WideCode k.mainImage := by
  rw [KCode.mainImage, KCode.mainWith, KCode.lead, KCode.enter]
  generalize k.yard = y
  exact wide_append (wide_prologue rfl _) (wide_image (m := ⟨(ownEnd k.words).mark, some y⟩) (wide_ownEnd k.words) k _)

theorem wide_template (f : String) : WideCode (template f) := by
  rw [template]
  cases readCode (splitText f).2 with
  | none => exact wide_plain rfl
  | some k =>
    rw [Option.elim]
    exact wide_ite (wide_worker k) (wide_ite (wide_full k) (wide_main k))

theorem wide_layout {T : String → SCode} (h : ∀ f, WideCode (T f)) : ∀ (fs : List String) (off : Nat),
    WideCode (S.layout T off fs)
  | [], _ => wide_nil
  | f :: fs, off => by
    rw [S.layout]
    refine wide_append (fun x hx => ?_) (wide_layout h fs _)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    refine ⟨(h f y hy).1, ?_⟩
    obtain ⟨i, o⟩ := y
    have h1 := (h f _ hy).2
    cases i <;> first | exact ⟨rfl, rfl⟩ | exact h1 | cases h1.1

/-- **The marks and the instructions of the image of a text.** -/
theorem wide_code (t : String) : WideCode (srules.code t) := by
  rw [S.Rules.code, srules_template]
  exact wide_layout wide_template _ _

namespace OnS

open Gabbro.Core.Goal

variable (M : CodeModel) (hr : M.srules = srules)

include hr in
theorem wide_simage (t : String) (l : Nat) : Wide ((M.simage t).ann l) = true := by
  rw [CodeModel.simage, hr, image_ann]
  show Wide (((srules.code t)[l]?).bind Prod.snd) = true
  cases h : (srules.code t)[l]? with
  | none => rfl
  | some x => exact (wide_code t x (List.mem_of_getElem? h)).1

include hr in
theorem dry_simage (t : String) {l : Nat} {i : S.SInstr} (h : (M.simage t).code l = some i) : dry i = true := by
  rw [CodeModel.simage, hr, image_code] at h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact (wide_code t x (List.mem_of_getElem? h1)).2.1

include hr in
/-- An instruction with a mark loads and stores nothing, unless the mark is that of an access to shared memory. -/
theorem mute_simage (t : String) {l : Nat} {i : S.SInstr} {o : S.SOp} (h : (M.simage t).ann l = some o)
    (h' : (M.simage t).code l = some i) (ho : o ≠ .shared) (u : S.Thread) : S.Ledger.reach u i = none := by
  rw [CodeModel.simage, hr, image_code] at h'
  rw [CodeModel.simage, hr, image_ann] at h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h'
  replace h : ((srules.code t)[l]?).bind Prod.snd = some o := h
  rw [h1] at h
  have h2 := (wide_code t x (List.mem_of_getElem? h1)).2.2
  obtain ⟨i, o'⟩ := x
  cases (show o' = some o from h)
  cases i <;> first | rfl | (cases o <;> first | exact absurd rfl ho | cases h2)

/-- No thread of an image enters a domain. -/
theorem wide_domain {img : S.SImage} (h : ∀ l, Wide (img.ann l) = true) {tr : S.STrace} {i d : Nat} :
    tr.op img i ≠ some (.switchDomain d) := fun ho => by
  have no : ∀ {a : Nat} {t : S.Thread} {o : S.SOp}, img.ann a = some o → o.read t = .switchDomain d → False :=
    fun {a t o} h1 h2 => by
      have h3 := h a
      rw [h1] at h3
      cases o <;> first | (cases h2; done) | (cases h3; done)
  rw [S.STrace.op] at ho
  have two : ∀ {x : Option S.Thread}, (x.bind fun t => (img.ann t.rip).map fun o => o.read t) ≠
      some (.switchDomain d) := fun {x} hx => by
    obtain ⟨t, _, h2⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨o', h1, h3⟩ := Option.map_eq_some_iff.mp h2
    exact no h1 h3
  split at ho
  · obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨t, _, h3⟩ := Option.map_eq_some_iff.mp h2
    exact no h1 h3
  · exact two ho
  · exact two ho
  · exact two ho
  · cases ho

end OnS

end Gabbro.Core.Lang.M0a
