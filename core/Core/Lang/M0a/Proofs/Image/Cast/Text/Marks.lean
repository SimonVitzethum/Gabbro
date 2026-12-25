module

public import Core.Lang.M0a.Proofs.Image.Run.Program

/-
  The marks of the image of any text, whether it has one context or several (`wide_code`): rooms and their ends, what a
  context hands to another, locks, points, waits, checked clauses and shared accesses, and neither domains, nor keys,
  nor what ends a room for others.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The marks of an image of several contexts. -/
def Wide : Option S.SOp → Bool
  | none => true
  | some (.alloc _ _ label _ _) => label == 0
  | some (.finishRegion _ r) => r
  | some (.give _ _ _ w) => w
  | some (.clause _) | some (.finishPrivate _) | some .shared | some (.join _) => true
  | some (.acquire _ _) | some (.release _) | some (.mark _) | some (.require _) => true
  | _ => false

/-- Every mark of `c` is one of an image. -/
def WideCode (c : SCode) : Prop := ∀ x ∈ c, Wide x.2 = true

theorem wide_nil : WideCode [] := fun _ h => nomatch h

theorem wide_append {a b : SCode} (ha : WideCode a) (hb : WideCode b) : WideCode (a ++ b) :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem wide_cons {x : S.SInstr × Option S.SOp} {c : SCode} (h : Wide x.2 = true) (hc : WideCode c) :
    WideCode (x :: c) := List.forall_mem_cons.mpr ⟨h, hc⟩

theorem wide_ite {a : Prop} [Decidable a] {c d : SCode} (hc : WideCode c) (hd : WideCode d) :
    WideCode (if a then c else d) := by
  split
  · exact hc
  · exact hd

theorem wide_plain (is : List S.SInstr) : WideCode (plain is) := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  rfl

theorem wide_prologue (i : S.SInstr) (n : Nat) : WideCode (prologueAt i n) := by
  refine wide_append (wide_plain _) ?_
  split
  · exact wide_nil
  · exact wide_cons rfl wide_nil

theorem wide_ownEnd (n : Nat) : Wide (ownEnd n).mark = true := by
  rw [ownEnd]
  split <;> rfl

theorem wide_extra (y : Yard) (x : Extra) (l : Nat) : WideCode ((x.image y l).getD []) := by
  cases x with
  | spawn => exact wide_plain _
  | join | lock | unlock => exact wide_append (wide_plain _) (wide_cons rfl wide_nil)
  | allocL a =>
    show WideCode (((y.cell a).map _).getD [])
    cases y.cell a with
    | none => exact wide_nil
    | some c =>
      exact wide_cons rfl (wide_cons rfl (wide_cons rfl (wide_cons rfl (wide_cons rfl (wide_cons rfl wide_nil)))))
  | mark | require => exact wide_cons rfl wide_nil
  | share | grant => exact wide_cons rfl (wide_cons rfl (wide_cons rfl wide_nil))
  | _ => exact wide_nil

variable {size : Nat → Nat} {m : Around} {tmp : Nat}

theorem wide_atom (hm : Wide m.mark = true) (a : Atom) (l : Nat) : WideCode (a.image size m l) := by
  cases a with
  | load x a i =>
    show WideCode (loadBy x a i (m.cell a))
    cases m.cell a with
    | none => exact wide_plain _
    | some c => exact wide_cons rfl (wide_cons rfl (wide_cons rfl wide_nil))
  | store a i v =>
    show WideCode (storeBy a i v (m.cell a))
    cases m.cell a with
    | none => exact wide_plain _
    | some c => exact wide_cons rfl (wide_cons rfl (wide_cons rfl wide_nil))
  | send | take | present | payload => exact wide_plain _
  | allocS => exact wide_append (wide_plain _) (wide_cons rfl (wide_plain _))
  | free a =>
    show WideCode (freeBy a (size a) (m.cell a))
    cases m.cell a with
    | none => exact wide_append (wide_plain _) (wide_cons rfl (wide_plain _))
    | some c => exact wide_cons rfl (wide_cons rfl wide_nil)
  | ask => exact wide_nil
  | assert => exact wide_cons rfl (wide_cons rfl wide_nil)
  | more x on =>
    show WideCode (m.more x l)
    rw [Around.more]
    split
    · exact wide_nil
    · exact wide_extra _ x l
  | stop =>
    show WideCode (m.stop l)
    have h : ∀ a, WideCode (stopI m.mark a) := fun a => wide_append (wide_plain _) (wide_cons hm (wide_plain _))
    obtain ⟨o, y⟩ := m
    cases y with
    | none => exact h l
    | some y => exact wide_cons rfl (h _)

theorem wide_image (hm : Wide m.mark = true) : ∀ (k : KCode) (l : Nat), WideCode (k.image size m tmp l)
  | .done, _ => wide_nil
  | .set _ _ k, _ => wide_append (wide_plain _) (wide_image hm k _)
  | .atom a k, l => wide_append (wide_atom hm a l) (wide_image hm k _)
  | .cond _ t k, _ => wide_append (wide_append (wide_plain _) (wide_image hm t _)) (wide_image hm k _)
  | .alt _ t e k, _ => wide_append (wide_append (wide_append (wide_append (wide_plain _) (wide_image hm t _))
      (wide_plain _)) (wide_image hm e _)) (wide_image hm k _)
  | .loop _ b k, _ => wide_append (wide_append (wide_append (wide_plain _) (wide_image hm b _)) (wide_plain _))
      (wide_image hm k _)

theorem wide_worker (k : KCode) : WideCode k.workerImage := by
  rw [KCode.workerImage, padded, KCode.workerCode, KCode.enter]
  generalize k.yardAt 0 = y
  exact wide_append (wide_append (wide_prologue _ _)
    (wide_image (m := ⟨(ownEnd k.words).mark, some y⟩) (wide_ownEnd k.words) k _)) (wide_plain _)

theorem wide_full (k : KCode) : WideCode k.fullImage := by
  rw [KCode.fullImage]
  exact wide_append (wide_prologue _ _) (wide_image (wide_ownEnd _) k _)

theorem wide_main (k : KCode) : WideCode k.mainImage := by
  rw [KCode.mainImage, KCode.mainWith, KCode.lead, KCode.enter]
  generalize k.yard = y
  exact wide_append (wide_prologue _ _) (wide_image (m := ⟨(ownEnd k.words).mark, some y⟩) (wide_ownEnd k.words) k _)

theorem wide_template (f : String) : WideCode (template f) := by
  rw [template]
  cases readCode (splitText f).2 with
  | none => exact wide_plain _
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
    exact h f y hy

/-- **The marks of the image of a text.** -/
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
  | some x => exact wide_code t x (List.mem_of_getElem? h)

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
