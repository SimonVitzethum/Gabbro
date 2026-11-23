module

public import Stage0.Senke.Bild.Mehr.Ort.IRCorrectness
import Grammatik.Zielsatz.Eigenschaften.CoreMasks.KernMaskea

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Senke

variable {D : Deklaration}

/-- A completed thread cannot change its head under GX. The presented
    memory of an atomic step can vary, but finishedness uses only the
    thread's stack and residue. -/
theorem FadenErreichbarX.finished_head {P : Programm D} {O : Orakel D} {passes : Nat}
    {Tg : D.Tab ⊕ D.Glob → Prop} {initial current : FadenMaschine D} {thread : Faden}
    (run : FadenErreichbarX P O passes Tg initial current) (finished : FertigG initial.m thread) :
    current.m.faeden thread = initial.m.faeden thread := by
  induction run with
  | start => rfl
  | schritt before after _ next same =>
    cases next with
    | lauf actor _ _ _ step =>
      by_cases issuing : thread = actor
      · subst actor
        obtain ⟨memory, result, gstep, _⟩ := step
        have stopped : FertigG (mitSpeicher before.m memory) thread := by
          let done (head : RufFadenG D) :=
            head.stapel = [] ∧ head.kopf.rest.2.2.2.2.anRueck = true
          exact (congrArg done same).mpr finished
        exact (fertig_kein_schritt gstep stopped).elim
      · exact (gxSchritt_fremd step thread issuing).trans same
    | start | kind | join => exact same

/-- An ordinary final return is already a completed source result at its
    return head. It cannot be turned into a saved scoped return by
    scheduling additional source steps. -/
theorem plainReturn_head_preserved {P : Programm D} {O : Orakel D} {passes : Nat}
    {Tg : D.Tab ⊕ D.Glob → Prop} {initial current : FadenMaschine D} {thread : Faden}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ}
    {value : ErgExpr D Γ Λ (vertragVon D (initial.m.faeden thread).kopf.f).erg}
    {perm : Λ.Perm (vertragVon D (initial.m.faeden thread).kopf.f).ende}
    (root : (initial.m.faeden thread).stapel = [])
    (atReturn : (initial.m.faeden thread).kopf.rest = ⟨l, Γ, Λ, env, .ende (.ret value perm)⟩)
    (run : FadenErreichbarX P O passes Tg initial current) :
    current.m.faeden thread = initial.m.faeden thread := by
  apply FadenErreichbarX.finished_head run
  refine ⟨root, ?_⟩
  rw [atReturn]
  rfl

/-- The two source guarantees at a normal return discharge the emitted
    postcondition and invariant guards. Their read phases only log
    accesses, leaving the values of all carriers untouched. -/
theorem returnFault_eq_zero [Runner.IR.Kern] {P : Programm D} {f : D.Fn} {initial world : World D}
    {args : Env D (D.params f)} {value : ErgVal D (D.erg f)}
    (postcondition : EnsAmRueck P f initial world args value) (invariants : InvAmRueck P f world) :
    returnFault P f initial world args value = 0 := by
  let read := world.lese (vertragVon D f).ende (P.ensures f).orte
  have postEval : eval initial (P.ensures f) read (ergEnv (D.erg f) value args) =
      eval initial (P.ensures f) world (ergEnv (D.erg f) value args) :=
    eval_spurfrei (P.ensures f) initial initial read world rfl rfl rfl rfl _
  have post : wahr? (eval initial (P.ensures f) read (ergEnv (D.erg f) value args)) = true :=
    (congrArg wahr? postEval).trans postcondition
  have noneOwed : owedFailure P f world = none := by
    unfold owedFailure
    apply List.find?_eq_none.mpr
    intro inv member
    cases owes : schuldet f inv
    · simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    · have holds : wahr? (eval world (P.invariante inv) world .nil) = true := invariants inv member owes
      simp only [holds, Bool.not_true, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  have seen : owedFailure P f (owedWorld P f read) = owedFailure P f world := by
    apply owedFailure_gibt
    · exact (owedWorld_gibt_slots (P := P) (f := f) read world rfl).trans (foldl_lese_slots ..)
    · exact (owedWorld_gibt_globs (P := P) (f := f) read world rfl).trans (foldl_lese_globs ..)
  change (if wahr? (eval initial (P.ensures f) read (ergEnv (D.erg f) value args)) = false
    then 102 else if (owedFailure P f (owedWorld P f read)).isSome then 103 else 0) = 0
  simp only [post, seen, noneOwed, Bool.true_eq_false, Option.isSome_none, ite_false, Bool.false_eq_true]

/-- At an ordinary source return the full GX goal rules out both
    software guard failures emitted by the normal-return epilogue. -/
theorem StartEndeG.plain_returnFault [Runner.IR.Kern] {P : Programm D} {machine : RufMaschineG D}
    (goal : StartEndeG P machine) {thread : Faden} (root : (machine.faeden thread).stapel = [])
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ}
    {expr : ErgExpr D Γ Λ (vertragVon D (machine.faeden thread).kopf.f).erg}
    {perm : Λ.Perm (vertragVon D (machine.faeden thread).kopf.f).ende}
    (atReturn : (machine.faeden thread).kopf.rest = ⟨l, Γ, Λ, env, .ende (.ret expr perm)⟩) :
    let world := (machine.weltVon thread).lese Λ expr.orte
    returnFault P (machine.faeden thread).kopf.f (machine.faeden thread).kopf.s0 world
      (machine.faeden thread).kopf.rho (evalErg world expr world env) = 0 := by
  obtain ⟨post, inv⟩ := goal.1 thread root l Γ Λ env (.ende (.ret expr perm)) expr
    atReturn ⟨perm, .inl rfl⟩
  exact returnFault_eq_zero post inv

end Gabbro.Stage0
