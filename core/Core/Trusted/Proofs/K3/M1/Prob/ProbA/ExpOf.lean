module

public import Core.Trusted.Runs.Prob
public import Core.Trusted.Proofs.K3.M1.Prob.FreshDraw
public import Core.Trusted.Proofs.K3.RunsA
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Gabbro.Core.Ref

/-!
  Generic expectation bounds for the probabilistic semantics and the canonical
  acting/receiving choices used by the schedule adversaries of `M1/ProbA`. If
  every reached history satisfies a bound, its expectation does; if every
  reached history gives one constant value and every draw that can occur has
  positive total weight, the expectation is that constant.
-/

/-- The ranges above `0` shifted by one are the ranges below, with successors. -/
theorem range_succ_comm' (n : Nat) : List.range (n + 1) = 0 :: (List.range n).map Nat.succ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc List.range (n + 1 + 1) = List.range (n + 1) ++ [n + 1] := List.range_succ
      _ = (0 :: (List.range n).map Nat.succ) ++ [n + 1] := by rw [ih]
      _ = 0 :: (List.range (n + 1)).map Nat.succ := by
        rw [List.range_succ, List.map_append]
        simp only [List.map_cons, List.map_nil, List.cons_append, List.append_nil]

/-- The weights of a list, read off at every index below its length, sum to its sum. -/
theorem sum_range_getD : ∀ ws : List Nat,
    ((List.range ws.length).map fun d => ws.getD d 0).sum = ws.sum := by
  intro ws
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    simp only [List.length_cons, List.sum_cons]
    rw [range_succ_comm' ws.length]
    simp only [List.map_cons, List.map_map, Function.comp_def, List.sum_cons]
    have h0 : (a :: ws).getD 0 0 = a := rfl
    have hs : ∀ d, (a :: ws).getD (Nat.succ d) 0 = ws.getD d 0 := fun d => rfl
    rw [h0, List.map_congr_left (fun d _ => hs d)]
    exact congrArg (a + ·) ih

/-- A sum of products with a constant factor. -/
theorem sum_map_mul_const {α : Type} (l : List α) (f : α → ℚ) (b : ℚ) :
    (l.map fun x => f x * b).sum = (l.map f).sum * b := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil, zero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul]

/-- The coefficient sum of one draw step. -/
theorem sum_draw_coeff (ws : List Nat) :
    ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ) / (ws.sum : ℚ)).sum =
      (ws.sum : ℚ) / (ws.sum : ℚ) := by
  have hcastgen : ∀ l : List Nat, (l.map fun n : Nat => (n : ℚ)).sum = (l.sum : ℚ) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih, Nat.cast_add]
  have hcast : ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ)).sum = (ws.sum : ℚ) := by
    calc ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ)).sum
        = (((List.range ws.length).map fun d => ws.getD d 0).map fun n : Nat => (n : ℚ)).sum := by
          rw [List.map_map]
          exact congrArg List.sum (List.map_congr_left (fun d _ => rfl))
      _ = (((List.range ws.length).map fun d => ws.getD d 0).sum : ℚ) := hcastgen _
      _ = (ws.sum : ℚ) := by rw [sum_range_getD]
  have hdiv : ∀ l : List ℚ, (l.map fun x => x / (ws.sum : ℚ)).sum =
      l.sum / (ws.sum : ℚ) := by
    intro l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil, zero_div]
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]
  have hmap : (List.range ws.length).map (fun d => (ws.getD d 0 : ℚ) / (ws.sum : ℚ)) =
      ((List.range ws.length).map fun d => (ws.getD d 0 : ℚ)).map
        fun x => x / (ws.sum : ℚ) :=
    (List.map_congr_left (l := List.range ws.length)
      (f := fun d => (ws.getD d 0 : ℚ) / (ws.sum : ℚ))
      (g := (fun x => x / (ws.sum : ℚ)) ∘ (fun d => (ws.getD d 0 : ℚ))) (fun d _ => rfl)).trans
      (List.map_map).symm
  rw [hmap, hdiv, hcast]

/-- Monotonicity of list sums over the rationals. -/
theorem sum_le_sum_rat {α : Type} (l : List α) {f g : α → ℚ} (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact le_rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- The generic expectation is at most `B` when every reached history satisfies the bound. -/
theorem expOfG_le_of_reached {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ} {B : ℚ} (hB0 : 0 ≤ B)
    (hB : ∀ h, ReachedG rnd fill A h → f h ≤ B) :
    ∀ n h, ReachedG rnd fill A h → expOfG rnd fill A f n h ≤ B := by
  intro n
  induction n with
  | zero =>
    intro h hr
    exact hB h hr
  | succ n ih =>
    intro h hr
    show expOfG rnd fill A f (n + 1) h ≤ B
    simp only [expOfG]
    cases hrnd : rnd h (A h) with
    | none =>
      apply ih
      have hd : Drawable (rnd h (A h)) 0 := by
        intro ws hw
        rw [hrnd] at hw
        cases hw
      have hs := ReachedG.step (rnd := rnd) (fill := fill) (A := A) 0 hd hr
      rw [hrnd] at hs
      exact hs
    | some ws =>
      have hterm : ∀ d ∈ List.range ws.length,
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            expOfG rnd fill A f n (h ++ [fill h (A h) d]) ≤
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B := by
        intro d hdmem
        have hdlt : d < ws.length := List.mem_range.mp hdmem
        have hcoeff : (0 : ℚ) ≤ (ws.getD d 0 : ℚ) / (ws.sum : ℚ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        cases hwd : ws.getD d 0 with
        | zero =>
          simp only [Nat.cast_zero, zero_div, zero_mul]
          exact le_rfl
        | succ m =>
          have hd : Drawable (rnd h (A h)) d := by
            intro ws' hw'
            rw [hrnd] at hw'
            cases hw'
            exact ⟨hdlt, by rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd]; exact Nat.succ_pos m⟩
          have hr' := ReachedG.step (rnd := rnd) (fill := fill) (A := A) d hd hr
          rw [hrnd] at hr'
          rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd] at hcoeff
          exact mul_le_mul_of_nonneg_left (ih _ hr') hcoeff
      calc ((List.range ws.length).map fun d =>
              ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
                expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum
          ≤ ((List.range ws.length).map fun d =>
              ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * B).sum :=
            sum_le_sum_rat _ hterm
        _ = (((List.range ws.length).map fun d =>
              (ws.getD d 0 : ℚ) / (ws.sum : ℚ)).sum) * B :=
            sum_map_mul_const _ _ B
        _ ≤ 1 * B := by
            apply mul_le_mul_of_nonneg_right _ hB0
            rw [sum_draw_coeff]
            cases hws : ws.sum with
            | zero => simp only [Nat.cast_zero, zero_div]; exact zero_le_one
            | succ m =>
              rw [div_self]
              · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        _ = B := one_mul B

/-- The generic expectation is a constant `c` when every reached history gives `c`
    and every draw that occurs has positive total weight. -/
theorem expOfG_eq_of_const {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} {f : List X → ℚ} {c : ℚ}
    (hconst : ∀ h, ReachedG rnd fill A h → f h = c)
    (hsum : ∀ h, ReachedG rnd fill A h → ∀ ws, rnd h (A h) = some ws → 0 < ws.sum) :
    ∀ n h, ReachedG rnd fill A h → expOfG rnd fill A f n h = c := by
  intro n
  induction n with
  | zero =>
    intro h hr
    exact hconst h hr
  | succ n ih =>
    intro h hr
    show expOfG rnd fill A f (n + 1) h = c
    simp only [expOfG]
    cases hrnd : rnd h (A h) with
    | none =>
      apply ih
      have hd : Drawable (rnd h (A h)) 0 := by
        intro ws hw
        rw [hrnd] at hw
        cases hw
      have hs := ReachedG.step (rnd := rnd) (fill := fill) (A := A) 0 hd hr
      rw [hrnd] at hs
      exact hs
    | some ws =>
      show ((List.range ws.length).map fun d =>
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            expOfG rnd fill A f n (h ++ [fill h (A h) d])).sum = c
      have hpos : 0 < ws.sum := hsum h hr ws hrnd
      have hterm : ∀ d ∈ List.range ws.length,
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) *
            expOfG rnd fill A f n (h ++ [fill h (A h) d]) =
          ((ws.getD d 0 : ℚ) / (ws.sum : ℚ)) * c := by
        intro d hdmem
        have hdlt : d < ws.length := List.mem_range.mp hdmem
        cases hwd : ws.getD d 0 with
        | zero =>
          simp only [Nat.cast_zero, zero_div, zero_mul]
        | succ m =>
          have hd : Drawable (rnd h (A h)) d := by
            intro ws' hw'
            rw [hrnd] at hw'
            cases hw'
            exact ⟨hdlt, by rw [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, hwd]; exact Nat.succ_pos m⟩
          have hr' := ReachedG.step (rnd := rnd) (fill := fill) (A := A) d hd hr
          rw [hrnd] at hr'
          rw [ih _ hr']
      rw [List.map_congr_left hterm, sum_map_mul_const, sum_draw_coeff]
      have hsne : (ws.sum : ℚ) ≠ 0 := by
        have hgt : (0 : ℚ) < (ws.sum : ℚ) := by exact_mod_cast hpos
        exact ne_of_gt hgt
      rw [div_self hsne, one_mul]

/-- A prefix of a reached history is reached. -/
theorem reachedG_of_prefix {X : Type} {rnd : List X → X → Option (List Nat)}
    {fill : List X → X → Nat → X} {A : List X → X} :
    ∀ {h : List X}, ReachedG rnd fill A h → ∀ {pre t : List X}, h = pre ++ t →
      ReachedG rnd fill A pre := by
  intro h hr
  induction hr with
  | nil =>
    intro pre t heq
    have hpre : pre = [] := by
      cases pre with
      | nil => rfl
      | cons x xs => cases heq
    rw [hpre]
    exact ReachedG.nil
  | step d hd hr ih =>
    rename_i h0
    intro pre t heq
    have hlen : pre.length ≤ h0.length + 1 := by
      have hl := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at hl
      omega
    by_cases hle : pre.length ≤ h0.length
    · have hpre_eq : pre = h0.take pre.length := by
        have ht : (pre ++ t).take pre.length = pre := List.take_left
        rw [← heq] at ht
        rw [List.take_append_of_le_length hle] at ht
        exact ht.symm
      have hpre : h0 = pre ++ (h0.drop pre.length) :=
        (List.take_append_drop pre.length h0).symm.trans
          (congrArg (· ++ h0.drop pre.length) hpre_eq.symm)
      exact ih hpre
    · have hprelen : pre.length = h0.length + 1 := by omega
      have hpre : pre = h0 ++ [match rnd h0 (A h0) with
          | some _ => fill h0 (A h0) d
          | none => A h0] := by
        have ht : (pre ++ t).take pre.length = pre := List.take_left
        rw [← heq] at ht
        rw [hprelen] at ht
        have hlenle : (h0 ++ [match rnd h0 (A h0) with
            | some _ => fill h0 (A h0) d
            | none => A h0]).length ≤ h0.length + 1 := by
          simp only [List.length_append, List.length_singleton]; omega
        exact ht.symm.trans (List.take_of_length_le hlenle)
      rw [hpre]
      exact ReachedG.step d hd hr

/-- The history before the first hardware step of a reached history is reached. -/
theorem reached_beforeHw {decl : Decl} {u₀ : CSys} {A : Adversary} {h : List Choice}
    (hr : ReachedF true decl u₀ A h) : ReachedF true decl u₀ A (beforeHw h) := by
  have heq : h = beforeHw h ++ h.dropWhile (fun ch => !ch.byHardware) :=
    List.takeWhile_append_dropWhile.symm
  exact reachedG_of_prefix hr heq

/-- The expectation over machine A is at most `B` when every reached history satisfies it. -/
theorem expOf_le_of_reached {decl : Decl} {u₀ : CSys} {A : Adversary} {f : List Choice → ℚ}
    {B : ℚ} (hB0 : 0 ≤ B) (hB : ∀ h, ReachedF true decl u₀ A h → f h ≤ B) :
    ∀ n h, ReachedF true decl u₀ A h → expOf decl u₀ A f n h ≤ B := by
  intro n h hr
  exact expOfG_le_of_reached hB0 hB n h hr

open Classical in
/-- The probability of an event that holds on no reached history is at most any `ε > 0`. -/
theorem probOf_le_of_none_reached {decl : Decl} {u₀ : CSys} {A : Adversary}
    {P : List Choice → Prop} (hP : ∀ h, ReachedF true decl u₀ A h → ¬ P h) :
    ∀ n, probOf decl u₀ A P n ≤ 0 := by
  intro n
  have hle := expOf_le_of_reached (decl := decl) (u₀ := u₀) (A := A)
    (f := fun h => if P h then (1 : ℚ) else 0) (B := 0) le_rfl (by
      intro hh hr
      rw [if_neg (hP hh hr)]) n [] ReachedG.nil
  exact hle

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The canonical choices a schedule adversary makes at a state: the acting step
  of the context at its current address (when it holds one of the instructions
  the probabilistic programs use) and an environment receive.
-/

/-- The reference step an instruction performs, for the instructions the
    probabilistic programs use. -/
def execStepOf (c : Ctx) (s : State) (l : Ctl) : Instr → Option Step
  | .const _ _ => none
  | .arith _ _ _ _ => none
  | .jump _ => none
  | .branch _ _ => none
  | .send q pl lb ch rel au =>
    some (.send c ⟨l.reg q, joinLabel (joinLabel (joinLabel lb (l.lab q))
      (if rel && l.rel pl then 0 else l.lab pl)) l.ctlLab, l.reg pl⟩ ch
      (rel && l.rel pl) (authMsg s c l au))
  | .ask q => some (.ask c (l.reg q))
  | .take _ _ => none
  | .stop => some (.endCtx c)
  | .msgPayload _ _ => none
  | _ => none

/-- The control after an instruction, for the instructions the probabilistic
    programs use. -/
def execCtlOf (s : State) (l : Ctl) : Instr → Ctl
  | .const r n => (l.set r n l.ctlLab).next
  | .arith o r a b => (l.set r (o.eval (l.reg a) (l.reg b))
      (joinLabel (joinLabel (l.lab a) (l.lab b)) l.ctlLab)).next
  | .jump t => { l with pc := t }
  | .branch r t => if l.reg r = 0 then l.branched r (l.pc + 1) else l.branched r t
  | .send _ _ _ _ _ _ => l.next
  | .ask _ => l.next
  | .take m q => { l with
      msg := upd l.msg m (newestReceived s 0 (l.reg q)),
      msgLab := upd l.msgLab m (joinLabel (joinLabel (l.lab q)
        ((newestReceived s 0 (l.reg q)).elim 0 Msg.label)) l.ctlLab),
      taken := upd l.taken m s.received.length,
      pc := l.pc + 1 }
  | .stop => l
  | .msgPayload r m => (l.set r ((l.msg m).elim 0 Msg.payload)
      (joinLabel (joinLabel ((l.msg m).elim 0 Msg.label) (l.msgLab m)) l.ctlLab)).next
  | _ => l.next

/-- The duration machine A charges for an instruction in a state. -/
def actDur (hw : Hw) (u : CSys) (c : Ctx) (i : Instr) : Nat :=
  hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)

/-- The choice that acts at the current address of context `c`: the step and
    successor machine A gives it when the address holds an instruction. -/
noncomputable def actChoice (code : Code) (hw : Hw) (u : CSys) (c : Ctx) : Choice :=
  match code.instr (u.ctl c).pc with
  | some i =>
    let l := (u.ctl c).atJoin code
    let r := execStepOf c u.ref l i
    let l' := execCtlOf u.ref l i
    (some (.act c r (visibleTo u.ref r) (actDur hw u c i) (hw.timingCell (u.ref.dom c))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l' i))
        i.readsArrival),
      ⟨Step.apply (applyOpt u.ref r) (.tick c (actDur hw u c i) i.readsArrival),
        upd u.ctl c l',
        upd u.uarch (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l' i)),
        u.timeline ++ [(c, (applyOpt u.ref r).dom c, actDur hw u c i)]⟩)
  | none => (none, u)

/-- The choice that lets one answer arrive at a context. -/
def recvChoice (u : CSys) (c : Ctx) (m : Msg) : Choice :=
  (some (.env (.recv c m)),
    ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩)

/-- Executing a constant. -/
theorem execOf_const (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (r : Reg) (n : Nat) :
    Exec hw s c l d tl (.const r n) (execStepOf c s l (.const r n))
      (execCtlOf s l (.const r n)) :=
  Exec.const r n

/-- Executing an arithmetic instruction. -/
theorem execOf_arith (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (o : ArithOp) (r a b : Reg) :
    Exec hw s c l d tl (.arith o r a b) (execStepOf c s l (.arith o r a b))
      (execCtlOf s l (.arith o r a b)) :=
  Exec.arith o r a b

/-- Executing a jump. -/
theorem execOf_jump (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (t : Nat) :
    Exec hw s c l d tl (.jump t) (execStepOf c s l (.jump t)) (execCtlOf s l (.jump t)) :=
  Exec.jump t

/-- Executing a branch. -/
theorem execOf_branch (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (r : Reg) (t : Nat) :
    Exec hw s c l d tl (.branch r t) (execStepOf c s l (.branch r t))
      (execCtlOf s l (.branch r t)) := by
  by_cases hr : l.reg r = 0
  · simp only [execStepOf, execCtlOf, hr, ↓reduceIte]
    exact Exec.branchNext r t hr
  · simp only [execStepOf, execCtlOf, hr, ↓reduceIte]
    exact Exec.branchTaken r t hr

/-- Executing a send. -/
theorem execOf_send (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (q pl : Reg) (lb ch : Nat) (rel : Bool) (au : Option Reg) :
    Exec hw s c l d tl (.send q pl lb ch rel au) (execStepOf c s l (.send q pl lb ch rel au))
      (execCtlOf s l (.send q pl lb ch rel au)) :=
  Exec.send q pl lb ch rel au

/-- Executing an ask. -/
theorem execOf_ask (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (q : Reg) :
    Exec hw s c l d tl (.ask q) (execStepOf c s l (.ask q)) (execCtlOf s l (.ask q)) :=
  Exec.ask q

/-- Executing a take, for context `0`. -/
theorem execOf_take (hw : Hw) (s : State) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (m q : Reg) :
    Exec hw s 0 l d tl (.take m q) (execStepOf 0 s l (.take m q))
      (execCtlOf s l (.take m q)) :=
  Exec.take m q

/-- Executing a stop, for context `0`. -/
theorem execOf_stop (hw : Hw) (s : State) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) :
    Exec hw s 0 l d tl .stop (execStepOf 0 s l .stop) (execCtlOf s l .stop) :=
  Exec.stop

/-- Executing a message payload read, for context `0`. -/
theorem execOf_msgPayload (hw : Hw) (s : State) (l : Ctl) (d : Nat)
    (tl : List (Ctx × Nat)) (r m : Reg) :
    Exec hw s 0 l d tl (.msgPayload r m) (execStepOf 0 s l (.msgPayload r m))
      (execCtlOf s l (.msgPayload r m)) :=
  Exec.msgPayload r m

/-- The acting choice is a step of machine A when the execution matches. -/
theorem actChoice_cstep {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {i : Instr} (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
    (hst : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some i)
    (hexec : Exec hw u.ref c ((u.ctl c).atJoin code) (actDur hw u c i) u.wallTimeline i
      (execStepOf c u.ref ((u.ctl c).atJoin code) i)
      (execCtlOf u.ref ((u.ctl c).atJoin code) i)) :
    CStepOrWait code decl hw u (actChoice code hw u c).1 (actChoice code hw u c).2 := by
  left
  simp only [actChoice, hi]
  exact CStep.act hfin hout hst hend hi hexec

/-- A receive choice is a step of machine A. -/
theorem recvChoice_cstep {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx}
    {m : Msg} (hst : u.ref.started c = true) (hlab : m.label = decl.qlabel m.qid)
    (hpay : m.payload < 2 ^ 64) :
    CStepOrWait code decl hw u (recvChoice u c m).1 (recvChoice u c m).2 := by
  left
  have hs : CStep code decl hw u (some (.env (.recv c m)))
      ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩ :=
    CStep.env ⟨hst, hlab, hpay⟩
  exact hs

/-- No acting choice draws. -/
theorem randomDraw_actChoice (decl : Decl) (code : Code) (hw : Hw) (u : CSys) (c : Ctx) :
    randomDraw decl (actChoice code hw u c).1 = none := by
  simp only [actChoice]
  cases code.instr (u.ctl c).pc with
  | none => rfl
  | some i => rfl

/-- The draw of a receive choice. -/
theorem randomDraw_recvChoice (decl : Decl) (u : CSys) (c : Ctx) (m : Msg) :
    randomDraw decl (recvChoice u c m).1 =
      if decl.random m.qid = [] then none else some (c, m, decl.random m.qid) := by
  simp only [recvChoice, randomDraw]

/-- The draw-filled receive choice, for a declared random question. -/
theorem withDraw_recvChoice (decl : Decl) (u : CSys) (c : Ctx) (m : Msg) (d : Nat)
    (hrnd : decl.random m.qid ≠ []) :
    withDraw decl u (recvChoice u c m) d =
      (some (.env (.recv c { m with payload := d })),
        ⟨(Step.recv c { m with payload := d }).apply u.ref, u.ctl, u.uarch, u.timeline⟩) := by
  simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, randomDraw_recvChoice, hrnd, ↓reduceIte]

/-- The draw-filled acting choice is the acting choice. -/
theorem withDraw_actChoice (decl : Decl) (code : Code) (hw : Hw) (u : CSys) (c : Ctx)
    (d : Nat) :
    withDraw decl u (actChoice code hw u c) d = actChoice code hw u c := by
  simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, randomDraw_actChoice]

/-- The draw-filled waiting choice is the waiting choice. -/
theorem withDraw_wait (decl : Decl) (u : CSys) (d : Nat) :
    withDraw decl u (none, u) d = (none, u) := by
  simp only [Gabbro.Core.Goal.M1.ProbFresh.withDrawF_true, withDraw, randomDraw]

end Gabbro.Core.Goal.M1
