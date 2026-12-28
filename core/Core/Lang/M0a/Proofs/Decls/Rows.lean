module

public import Core.Lang.M0a.Proofs.Decls.Tame
public import Core.Lang.M0a.Proofs.Decls.Well
public import Core.Lang.M0a.Proofs.Place.Closed
public import Core.Trusted.Goal.Legs

/-
  What the declarations and the code of a core text hold, and what they do not: the rows it selects, no secret, no
  device, no durable region, no bound of time.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem foldl_keep {β : Type} {f : β → DeclLine → β} {b : β} : ∀ {l : List DeclLine}, (∀ d ∈ l, f b d = b) →
    l.foldl f b = b
  | [], _ => rfl
  | d :: l, h => by
    rw [List.foldl_cons, h d List.mem_cons_self]
    exact foldl_keep fun d hd => h d (List.mem_cons_of_mem _ hd)

theorem foldl_or {β : Type} (P : β → Prop) {f : β → DeclLine → β} : ∀ (l : List DeclLine) (b : β), P b →
    (∀ b, ∀ d ∈ l, P b → P (f b d)) → P (l.foldl f b)
  | [], _, h, _ => h
  | d :: l, b, h, hf =>
    foldl_or P l (f b d) (hf b d List.mem_cons_self h) fun b e he => hf b e (List.mem_cons_of_mem _ he)

/-- In a text whose families have one context each, every context stands for itself. -/
theorem headOfText_ones {t : String} (h : ∀ f ∈ familiesOfText t, f.2.2 = 1) (c : Ctx) : headOfText t c = c := by
  rw [headOfText]
  cases hf : (familiesOfText t).find? fun f => decide (f.1 ≤ c ∧ c < f.1 + f.2.2) with
  | none => rfl
  | some f =>
    have h1 : f.1 ≤ c ∧ c < f.1 + f.2.2 := by
      simpa only [decide_eq_true_eq] using List.find?_some hf
    rw [h f (List.mem_of_find?_eq_some hf)] at h1
    exact Nat.le_antisymm h1.1 (Nat.le_of_lt_succ h1.2)

section rows

variable {limit parties : Nat} {links questions es : List Nat} {text : String}

/-- The declarations of the text are those of a header. -/
def Headed (limit parties : Nat) (links questions es : List Nat) (text : String) : Prop :=
  ∀ d ∈ declLines text, HeadShape limit parties links questions es d

variable (cls : Headed limit parties links questions es text)

include cls

theorem Headed.head_self (c : Ctx) : headOfText text c = c := by
  refine headOfText_ones (fun f hf => ?_) c
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp hf
  have hs := cls d hd
  cases d with
  | entry c' l' n => cases hc; exact hs.1
  | _ => cases hc

theorem Headed.durable : durableOfText text = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.budget (c : Nat) : (Decl.ofText text).budget c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.holdLimit (c : Nat) : (Decl.ofText text).holdLimit c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.random (c : Nat) : (Decl.ofText text).random c = [] :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.items (q : Nat) : (Decl.ofText text).items q = false :=
  List.any_eq_false.mpr fun d hd h => by
    have := cls d hd
    cases d <;> first | exact this.elim | cases h
theorem Headed.guess (c : Nat) : (Decl.ofText text).guess c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.privacy (c : Nat) : (Decl.ofText text).privacy c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.faults : (Decl.ofText text).faults = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.session (c : Nat) : (Decl.ofText text).session c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.deviceBase : deviceBaseOfText text = 2 ^ 40 :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl

theorem Headed.devices : devicesOfText text = [] := by
  have : ((declLines text).filterMap fun d => match d with
      | .device dv c ps => some (dv, c, { (paramsOf ps).normalize with ordered := messageOrderedText text })
      | _ => none) = [] := by
    refine List.filterMap_eq_nil_iff.mpr fun d hd => ?_
    have := cls d hd
    cases d <;> first | exact this.elim | rfl
  exact congrArg (List.foldl _ []) this

theorem Headed.device (c : Nat) : (Decl.ofText text).device c = false := by
  cases h : (Decl.ofText text).device c with
  | false => rfl
  | true =>
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
    have := cls d hd
    cases d with
    | device => exact this.elim
    | _ => cases h

theorem Headed.delivers (c : Nat) : (Decl.ofText text).delivers c = false := by
  cases h : (Decl.ofText text).delivers c with
  | false => rfl
  | true =>
    obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
    have := cls d hd
    cases d with
    | device => exact this.elim
    | _ => cases h

theorem Headed.level (c : Nat) : levelOfText text c = 0 := by
  refine foldl_keep fun d hd => ?_
  have := cls d hd
  cases d with
  | level d n => dsimp only; rw [this.2]; exact ite_self 0
  | _ => first | exact this.elim | rfl

theorem Headed.clearance (c : Nat) : (Decl.ofText text).clearance c = 0 := by
  refine foldl_keep fun d hd => ?_
  have := cls d hd
  cases d with
  | outside c' n => dsimp only; rw [this.2.2]; exact ite_self 0
  | _ => first | exact this.elim | rfl

theorem Headed.outside {c : Nat} (h : (Decl.ofText text).outside c = true) : 1 ≤ c ∧ c ≤ parties := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  have := cls d hd
  cases d with
  | outside c' n => rw [← beq_iff_eq.mp h]; exact ⟨this.1, this.2.1⟩
  | device => exact this.elim
  | _ => cases h

theorem Headed.channel {n p l : Nat} (h : channelOfText text n = some (p, l)) : l = 0 := by
  have : ∀ x, channelOfText text n = some x → x.2 = 0 := by
    refine foldl_or (fun o : Option (Ctx × Nat) => ∀ x, o = some x → x.2 = 0) _ _ (by rintro _ ⟨⟩) fun b d hd hb => ?_
    have := cls d hd
    cases d with
    | channel n' p' l' =>
      dsimp only
      split
      · rintro x ⟨⟩
        exact this.2.2.2
      · exact hb
    | _ => exact hb
  exact this _ h

theorem Headed.label (q : Nat) : labelOfText text q = 0 := by
  have h1 : (declLines text).foldl (fun n d => match d with
      | .label q' m => if q' = q then m else n | _ => n) 0 = 0 :=
    foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
  have h2 : (channelOfText text q).elim 0 Prod.snd = 0 := by
    cases h : channelOfText text q with
    | none => rfl
    | some x => exact cls.channel (p := x.1) (l := x.2) h
  exact congrArg₂ (· ||| ·) h1 h2

theorem Headed.rows {i : Nat} (h : i = 29 ∨ i = 30 ∨ some (DeclLine.row i) ∈ (declLines text).map some) :
    i ∈ rowsOfText text := by
  rcases h with rfl | rfl | h
  · exact List.mem_append_right _ List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · obtain ⟨d, hd, he⟩ := List.mem_map.mp h
    cases he
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hd, List.mem_singleton.mpr rfl⟩)

end rows

end Gabbro.Core.Lang.M0a
