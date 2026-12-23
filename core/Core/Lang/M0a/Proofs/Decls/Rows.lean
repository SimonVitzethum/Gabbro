module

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

/-- The instructions a tree is made of. -/
def InstrForm : Instr → Prop
  | .const .. | .arith .. | .jump _ | .branch .. | .free _ | .ask _ | .take .. | .msgPresent .. | .msgPayload ..
    | .assert _ | .stop => True
  | .load _ _ _ o t w => o = .na ∧ t = 0 ∧ w = 1
  | .store _ _ _ o t w a => o = .na ∧ t = 0 ∧ w = 1 ∧ a = none
  | .allocS _ _ _ l kd pu ly ex => l = 0 ∧ kd = 0 ∧ pu = 0 ∧ ly = (fun _ => some (0, 1)) ∧ ex = false
  | .send _ _ l _ rel au => l = 0 ∧ rel = false ∧ au = none
  | _ => False

theorem instrForm_expr (ρ : Nat → Reg) (e : KExpr) : ∀ d t, ∀ i ∈ e.instrs ρ d t, InstrForm i := by
  induction e with
  | lit n => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | reg r => intro d t i hi; rw [List.mem_singleton.mp hi]; exact trivial
  | bin o a b iha ihb =>
    intro d t i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact iha _ _ i hi
      · exact ihb _ _ i hi
    · rw [List.mem_singleton.mp hi]
      exact trivial

theorem instrForm_atom (ρ : Nat → Reg) (a : Atom) : InstrForm (a.instr ρ) := by
  cases a
  case more => exact (Extra.off _ (by assumption)).elim
  all_goals first
    | exact trivial
    | exact ⟨rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl⟩
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem instrForm_code (ρ : Nat → Reg) (t : Reg) (k : KCode) : ∀ j a, ∀ x ∈ k.instrs ρ t j a, InstrForm x.1 := by
  induction k with
  | done => intro j a x hx; cases hx
  | set r e k ih =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact instrForm_expr ρ e _ _ i hi
    · exact ih _ _ x hx
  | atom s k ih =>
    intro j a x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact instrForm_atom ρ s
    · exact ih _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihb _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro j a x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact trivial
          · exact ihb _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihe _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk _ _ x hx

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

section rows

variable {limit parties : Nat} {links questions : List Nat} {text : String}

/-- The declarations of the text are those of a header. -/
def Headed (limit parties : Nat) (links questions : List Nat) (text : String) : Prop :=
  ∀ d ∈ declLines text, HeadShape limit parties links questions d

variable (cls : Headed limit parties links questions text)

include cls

theorem Headed.durable : durableOfText text = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.budget (c : Nat) : (Decl.ofText text).budget c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.holdLimit (c : Nat) : (Decl.ofText text).holdLimit c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.random (c : Nat) : (Decl.ofText text).random c = [] :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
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
      | .device dv c ps => some (dv, c, (paramsOf ps).normalize)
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
