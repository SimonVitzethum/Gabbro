module

public import Core.Trusted.Proofs.Satisfied.Takeover
public import Core.Trusted.Proofs.Code.FairAfter

/-
  A driver that waits for its timer. The text selects the rows `messageOrdered` (45) and `lineDelivered` (54), makes
  two pages of device memory, the registers of the timer and the interrupt lines, asks the timer for one tick and reads
  its line. In the run the timer raises the line behind all it did before, and the driver reads the raise and stands
  behind it. The run is one of every model whose code begins with these instructions; that a checker accepts the text
  is not said here.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- A page of device memory. -/
def registers : PageUse := ⟨0, true⟩

/-- The instructions of the driver: two pages of device memory, each with its way out, the shares, the request, the
    start of the timer, the look at the line. -/
def tickInstrs : List Instr :=
  [.const 0 1, .allocP 0 1 0 0 registers, .branch 1 4, .stop, .allocP 1 1 0 0 registers, .branch 1 8, .free 0, .stop,
    .share 1 0, .share 0 0, .const 2 2, .const 3 0, .store 0 3 2 .beforeDevice 0 1 none, .spawn 1 0 1,
    .load 4 1 3 .afterDevice 0 1, .stop]

/-- The declarations of the driver: the timer as context `1` and an interrupt controller as context `2`, each in its own
    domain and confined. -/
def tickDs : List DeclLine :=
  [.row 7, .row 9, .row 13, .row 18, .row 19, .row 21, .row 22, .row 24, .row 25, .row 26, .row 27, .row 28, .row 31,
    .row 32, .row 45, .row 54, .row 56, .domain 0 0, .domain 1 1, .domain 2 2, .device .timer 1 [],
    .device .interruptController 2 []]

/-- The text. -/
@[irreducible] def tickText : String := printDeclText tickDs

theorem tick_lines : declLines tickText = tickDs := by
  unfold tickText
  refine declLines_printDeclText fun d hd => ?_
  simp only [tickDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | exact Nat.zero_le _

/-- What the run needs of a program: its instructions, those of its timer, and its parties. -/
structure Ticks (code : Code) (decl : Decl) : Prop where
  starts : ∀ i, i < 16 → code.instr i = tickInstrs[i]?
  timer : ∀ i, i < 18 → code.instr (2 ^ 40 + i) = ((LibAB.timerProgram 0 true)[i]?).map (LibAB.Instr.shift (2 ^ 40))
  entry : code.entry 0 = 0 ∧ code.entry 1 = 2 ^ 40
  program : decl.outside 0 = false ∧ decl.outside 1 = false

/-- The handle of the interrupt lines. -/
def linePage : Cap := ⟨512, 0, true⟩

/-- What a context does at one instruction besides its effect: its tick and its touch of the timing cell `d`. -/
def beat (c d : Nat) (rd : Bool := false) : List Step := [.tick c 1 rd, .touch c d 0]

/-- What the driver does before the timer runs, in steps, with the labels `s₀` to `s₃` of what the outside sees of it: it writes
    its request at `e`. -/
def askRun (s₀ s₁ s₂ s₃ : Nat) (e : Event) : List Step :=
  beat 0 0 ++ ((.alloc 0 0 (1 * 512) 0 .device 0 1 (rawLayout (1 * 512)) false s₀ :: beat 0 0) ++ (beat 0 0 ++
    ((.alloc 0 512 (1 * 512) 0 .device 0 1 (rawLayout (1 * 512)) false s₁ :: beat 0 0) ++ (beat 0 0 ++
    ((.share 0 1 ⟨512, 0, true⟩ s₂ :: beat 0 0) ++ ((.share 0 1 ⟨0, 0, true⟩ s₃ :: beat 0 0) ++ (beat 0 0 ++ (beat 0 0 ++
    ((.access 0 ⟨0, 0, true⟩ e none 1 :: beat 0 0) ++ ((.spawn 0 1 1 :: beat 0 0) ++ []))))))))))

/-- A value a function takes at a point can be written into it. -/
theorem upd_at_same {β : Type} {f : Nat → β} {a : Nat} {b : β} (h : f a = b) : upd f a b = f := funext fun c => by
  by_cases hc : c = a
  · subst hc
    exact (if_pos rfl).trans h.symm
  · exact if_neg hc

/-- The steps of a list of events, event by event. -/
theorem emitted_step {e : Option CEv} {es : List (Option CEv)} {r rs : List Step} (h : CEv.emit e = r)
    (hs : emitted CEv.emit es = rs) : emitted CEv.emit (e :: es) = r ++ rs := by
  subst h hs
  exact List.flatMap_cons

/-- Two runs one after the other. -/
theorem _root_.Gabbro.Core.Ref.ReachesBy.append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v w : Sys}
    {es es' : List (Option Ev)} (h : ReachesBy step u es v) (h' : ReachesBy step v es' w) :
    ReachesBy step u (es ++ es') w := by
  induction h with
  | refl => exact h'
  | cons _ hs _ ih => exact .cons _ hs (ih h')

/-- The control of the timer at its entry. -/
def timerCtl : Ctl :=
  { pc := 2 ^ 40, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
    rel := fun _ => false }

/-- Both run: the driver and its timer. -/
def Runs (u : CSys) : Prop :=
  (u.ref.started 0 = true ∧ u.ref.ended 0 = false) ∧ u.ref.started 1 = true ∧ u.ref.ended 1 = false

/-- The state in which the driver has asked and the timer has not yet run. -/
structure Asked (e : Event) (u : CSys) : Prop where
  runs : Runs u
  held : u.ref.held 1 = [⟨0, 0, true⟩, linePage]
  word : u.ref.word 0 = 2
  dom : u.ref.dom 0 = 0 ∧ u.ref.dom 1 = 1
  events : u.ref.events = [e]
  timer : u.ctl 1 = timerCtl
  driver : (u.ctl 0).pc = 14 ∧ (u.ctl 0).reg 3 = 0 ∧ (u.ctl 0).cap 1 = linePage

end Gabbro.Core.Goal
