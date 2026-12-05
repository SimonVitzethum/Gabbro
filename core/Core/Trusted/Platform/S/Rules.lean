module

public import Core.Trusted.Platform.S.Legs2

/-
  The program rules: for each form of the language a template, a short list of S instructions, each with
  the mark of what it realises, whose jump targets count from the template's own start. A program is
  translated by laying the templates of its forms one after the other and moving each template's targets
  by its offset. Every statement about S is a statement about the code these rules produce from a program,
  never about an image given otherwise. The forms and their templates are the rules of M0.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- An instruction with its jump target moved by `off`. -/
def SInstr.reloc (off : Nat) : SInstr → SInstr
  | .jmp t => .jmp (t + off)
  | .jcc cc t => .jcc cc (t + off)
  | i => i

/-- The rules of the translation to S over the forms `Form` of the language. -/
structure Rules (Form : Type) where
  /-- The forms of a program text, in order; none when the text is not a program. -/
  forms : String → List Form
  /-- The template of a form: its instructions with their marks, jump targets counted from its start. -/
  template : Form → List (SInstr × Option SOp)
  /-- What the program text declares, in S's terms. -/
  decl : String → SDecl

/-- The templates of a list of forms laid one after the other from `off`, each moved by its offset. -/
def layout {Form : Type} (template : Form → List (SInstr × Option SOp)) : Nat → List Form → List (SInstr × Option SOp)
  | _, [] => []
  | off, f :: rest =>
    (template f).map (fun p => (p.1.reloc off, p.2)) ++ layout template (off + (template f).length) rest

/-- The code the rules produce from a program text, starting at address `0`. -/
def Rules.code {Form : Type} (R : Rules Form) (p : String) : List (SInstr × Option SOp) :=
  layout R.template 0 (R.forms p)

/-- The image of a program text under the rules. -/
def Rules.image {Form : Type} (R : Rules Form) (p : String) : SImage where
  code a := ((R.code p)[a]?).map Prod.fst
  ann a := ((R.code p)[a]?).bind Prod.snd
  decl := R.decl p

/-- The goal on S for the rules `R`: every run, from the start at address `0`, of the code the rules produce
    from an accepted program keeps every guarantee, under an operating system within its contract. It is a
    statement about that code alone and names neither machine A nor machine B. -/
def SGoal {Form : Type} (R : Rules Form) (accepts : String → Prop) (contract : Os → Prop) : Prop :=
  ∀ p, accepts p → ∀ os hw, contract os → ∀ s₀ tr s, SInit 0 s₀ → SRun (R.image p) os hw s₀ tr s →
    Guarantees tr (R.image p) ∧ Guarantees2 tr (R.image p)

end Gabbro.Core.S
