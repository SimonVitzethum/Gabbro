module

public import Stage0.Senke.Bild.Mehr.Ort.IRCorrectness
import Stage0.Senke.Bild.Rest
import Stage0.Senke.Bild.Ruf.StartSite
import Grammatik.Zielsatz.Eigenschaften.CoreMasks.KernMaskea

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg Senke Senke.BildMehr
  Senke.BildLauf Runner Runner.IR Runner.Mach

variable {D : Deklaration}

/-- A spent loop budget has the source's named budget head. An ordinary
    hardware outcome in the image relation has a different head shape. -/
theorem ImageHardwareCause.excludes_budget {O : Orakel D} {passes : Nat} {M : RufMaschineG D}
    {thread : Faden} {cause : Hardware D} (hardware : ImageHardwareCause O passes M thread cause) :
    ¬ HaltBenannt O passes M .budget thread := by
  classical
  intro budget
  obtain ⟨_, _, _, _, ordinary, atOrdinary, _, evaluated⟩ := hardware
  obtain ⟨_, _, _, _, exhausted, atBudget, stopped⟩ := budget
  have ordinaryHead : ordinary.istEwig = false := by
    cases ordinary <;> first | exact rfl | cases evaluated
  have spentHead : exhausted.istEwig = true := restHalt_budget_ewig stopped
  have same := sigmaRest_lies (fun rest => rest.istEwig) (atOrdinary.symm.trans atBudget)
  rw [ordinaryHead, spentHead] at same
  cases same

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

/-- The ordinary-return residue cannot satisfy a terminal condition
    that demands a saved scoped answer in the same source run. -/
theorem plainReturn_no_saved_answer {P : Programm D} {O : Orakel D} {passes : Nat}
    {Tg : D.Tab ⊕ D.Glob → Prop} {initial current : FadenMaschine D} {thread : Faden}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ}
    {expr : ErgExpr D Γ Λ (vertragVon D (initial.m.faeden thread).kopf.f).erg}
    {perm : Λ.Perm (vertragVon D (initial.m.faeden thread).kopf.f).ende}
    (root : (initial.m.faeden thread).stapel = [])
    (atReturn : (initial.m.faeden thread).kopf.rest = ⟨l, Γ, Λ, env, .ende (.ret expr perm)⟩)
    (run : FadenErreichbarX P O passes Tg initial current)
    {l' : Bool} {Γ' : Ctx} {env' : Env D Γ'}
    {result : ErgVal D (vertragVon D (current.m.faeden thread).kopf.f).erg} {world : World D} :
    (current.m.faeden thread).kopf.rest ≠
      ⟨l', Γ', (vertragVon D (current.m.faeden thread).kopf.f).ende, env',
        .zurueckgekehrt (.inl result, world)⟩ := by
  intro saved
  let savedTag {V : Vertrag D} {lc : Bool} {ctx : Ctx} {resources : List (Res D)}
      (r : GRest D V lc ctx resources) : Bool :=
    match r with
    | .zurueckgekehrt _ => true
    | _ => false
  let headTag (head : RufFadenG D) : Bool := savedTag head.kopf.rest.2.2.2.2
  have same := congrArg headTag (plainReturn_head_preserved root atReturn run)
  have right : headTag (current.m.faeden thread) = true := by
    unfold headTag
    rw [saved]
  have left : headTag (initial.m.faeden thread) = false := by
    unfold headTag
    rw [atReturn]
  exact Bool.noConfusion (right.symm.trans (same.trans left))

/-- A nested ordinary return delivers the IR view's typed value to the
    real source caller and preserves the shared storage. -/
theorem plainReturn_pop {P : Programm D} {O : Orakel D} {passes : Nat}
    {Tg : D.Tab ⊕ D.Glob → Prop} {state : FadenMaschine D} {thread : Faden}
    {caller : RufRahmenG D} {stack : List (RufRahmenG D)}
    {resume : ErgVal D (D.erg (state.m.faeden thread).kopf.f) → RufRahmenG D}
    (waiting : PopArt (state.m.faeden thread).kopf.f caller resume)
    (nested : (state.m.faeden thread).stapel = caller :: stack)
    (alive : state.lebt thread = true) (ready : state.wartet thread = [])
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ}
    {expr : ErgExpr D Γ Λ (vertragVon D (state.m.faeden thread).kopf.f).erg}
    {perm : Λ.Perm (vertragVon D (state.m.faeden thread).kopf.f).ende}
    (atReturn : (state.m.faeden thread).kopf.rest = ⟨l, Γ, Λ, env, .ende (.ret expr perm)⟩)
    (held : HeldIn Λ (offen (state.m.faeden thread).spur)) {saved : World D}
    (agree : OrtGleich (fun cell => cell ∈ expr.orte) saved (state.m.weltVon thread)) :
    let read := saved.lese Λ expr.orte
    let answer := evalErg read expr read env
    ∃ machine, FadenSchrittX P O passes Tg state { state with m := machine } ∧
      machine.speicher = state.m.speicher ∧
      GepopptG machine thread (resume answer) stack (state.m.faeden thread).kopf.f
        (state.m.faeden thread).kopf.rho (state.m.faeden thread).kopf.s0 (state.m.faeden thread).log
        answer ((state.m.weltVon thread).lese Λ expr.orte) := by
  intro read answer
  obtain ⟨machine, step, restored⟩ :=
    w_rueckP (P := P) (O := O) (passes := passes) rfl caller stack nested waiting expr perm env atReturn held
  have value := (agree.lese Λ expr.orte).ergebnis expr (fun _ member => member) env
  change answer = _ at value
  let popped (v : ErgVal D (D.erg (state.m.faeden thread).kopf.f)) :=
    GepopptG machine thread (resume v) stack (state.m.faeden thread).kopf.f
      (state.m.faeden thread).kopf.rho (state.m.faeden thread).kopf.s0 (state.m.faeden thread).log
      v ((state.m.weltVon thread).lese Λ expr.orte)
  exact ⟨machine, .lauf state thread machine alive ready (gx_aus_g step), restored.2,
    (congrArg popped value).mpr restored⟩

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

/-- The exact nested return log supplies the postcondition and
    invariant checks of the emitted callee epilogue. -/
theorem GepopptG.returnFault [Kern] {P : Programm D} {machine : RufMaschineG D}
    {thread : Faden} {caller : RufRahmenG D} {stack : List (RufRahmenG D)}
    {fn : D.Fn} {args : Env D (D.params fn)} {entry world : World D}
    {log : List (RufEreignisF D)} {value : ErgVal D (D.erg fn)}
    (popped : GepopptG machine thread caller stack fn args entry log value world)
    (contracts : VertragAmOrtG P machine) (invariants : InvAmOrtG P machine) :
    returnFault P fn entry world args value = 0 := by
  let event := RufEreignisF.rueck fn args value entry world
  have recorded : event ∈ (machine.faeden thread).log := by
    rw [popped.1]
    exact List.mem_cons_self
  exact returnFault_eq_zero
    ((contracts thread event recorded).2 fn args value entry world rfl)
    (invariants thread event recorded fn args value entry world rfl)

/-- The saved IR view passes the normal-return guards when it agrees
    with the source world on every carrier read by those guards. -/
theorem returnFault_saved_eq_zero [Kern] {P : Programm D} {f : D.Fn} {initial saved actual : World D}
    {args : Env D (D.params f)} {value : ErgVal D (D.erg f)} {carriers : D.Tab ⊕ D.Glob → Prop}
    (agree : OrtGleich carriers saved actual)
    (postScope : ∀ cell ∈ (P.ensures f).orte, carriers cell)
    (invScope : ∀ inv ∈ D.invs, schuldet f inv = true → ∀ cell ∈ (P.invariante inv).orte, carriers cell)
    (postcondition : EnsAmRueck P f initial actual args value) (invariants : InvAmRueck P f actual) :
    returnFault P f initial saved args value = 0 := by
  apply returnFault_eq_zero
  · have evaluates := Extraktion.eval_liest_nur_orte (P.ensures f) (P.ensures f).orte
      (fun _ member => member) initial initial saved actual (ergEnv (D.erg f) value args)
      (fun tab member key field => by rw [agree.slots tab (postScope _ member)])
      (fun glob member => agree.globs glob (postScope _ member))
      (fun _ _ _ _ => rfl) (fun _ _ => rfl)
    unfold EnsAmRueck at postcondition ⊢
    rw [evaluates]
    exact postcondition
  · intro inv member owes
    unfold InvHaelt
    rw [agree.wert (P.invariante inv) (invScope inv member owes) .nil]
    exact invariants inv member owes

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

/-- The source return guarantees apply at the matching typed frame,
    with the current thread's world even when its saved view is older. -/
theorem StartEndeG.return_at_frame {P : Programm D} {machine : RufMaschineG D}
    (goal : StartEndeG P machine) {thread : Faden} {fn : D.Fn}
    {args : Env D (D.params fn)} {entry : World D} {log : List (RufEreignisF D)}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ} {current : World D}
    {expr : ErgExpr D Γ Λ (vertragVon D fn).erg}
    {perm : Λ.Perm (vertragVon D fn).ende}
    (body : ZustandG machine thread [] fn args entry log env (.ende (.ret (l := l) expr perm)) current) :
    let observed := current.lese Λ expr.orte
    EnsAmRueck P fn entry observed args (evalErg observed expr observed env) ∧ InvAmRueck P fn observed := by
  have root := goal.1 thread
  rw [body.1] at root
  have checks := root rfl l Γ Λ env (.ende (.ret expr perm)) expr rfl ⟨perm, Or.inl rfl⟩
  rw [body.welt] at checks
  exact checks

/-- The actual exit emitted by the root stub uses the exact typed
    result produced by the return epilogue in the child frame. -/
theorem SoloLauf.startExit_request [kernel : Kern] {Y : Lay D} {f : D.Fn}
    {keep : Bool} {number slots : Nat} {entry start : T} {initial before after : Mem}
    {result : ErgVal D (D.erg f)} {request : Req} {resume : Ans → Res T}
    (path : SoloLauf entry initial (.ask (.sys request) resume) after)
    (reached : @Star kernel.withoutSyscalls entry initial start before)
    (code : CodeAt before start.pc (startExitC f number keep))
    (far : CodeFar start.pc 3 start.fp slots) (frame : FrameOK before start.fp slots)
    (room : startScratch f + 8 ≤ slots) (slotsFit : slots < 2 ^ 31) (numberFits : number < 2 ^ 31)
    (value : ResultAt Y before (slot start.fp (BitVec.ofNat 64 FB))
      (FB + contextWords (D.params f)) (D.erg f) result)
    (mirror : ReturnMirror before (slot start.fp (BitVec.ofNat 64 FB)) (FB + contextWords (D.params f))) :
    request.nr = BitVec.ofNat 64 number ∧ (keep = true → ExitErg Y (D.erg f) result request.a1) ∧
      (keep = false ∨ D.erg f = none → request.a1 = 0) := by
  letI : Kern := kernel.withoutSyscalls
  obtain ⟨_, _, expected, steps, ready, syscall, status, void⟩ :=
    startExit_ok code far frame room slotsFit numberFits value mirror
  have agreed : request = expected := path.terminal_request (kernel := kernel) (reached.trans steps) ready
  rw [agreed]
  exact ⟨syscall, status, void⟩

/-- At a normal unscoped return from the root, the actual host request
    uses the value of the typed result expression in the matched view. -/
theorem SoloLauf.plainRootExit [kernel : Kern] {B : BodyFrame D} {pc : W} {before after : Mem}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ} {world : World D}
    {expr : ErgExpr D Γ Λ (vertragVon D B.f).erg} {perm : Λ.Perm (vertragVon D B.f).ende}
    {keep : Bool} {number slots : Nat} {request : Req} {resume : Ans → Res T}
    (path : SoloLauf ⟨pc, B.fp⟩ before (.ask (.sys request) resume) after)
    (returnAt : B.RandIR (.ret (l := l) expr perm) pc before world env)
    (offset : B.lo = (functionFrame B.P B.f).internalResult)
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords (D.erg B.f) (D.gruende B.f)) = some (B.cens, B.tens))
    (space : WIn B.L B.fp B.Ks B.K) (plain : B.sc = [])
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (exitCode : CodeAt before B.rp (startExitC B.f number keep))
    (far : CodeFar B.rp 3 B.cfp slots) (outside : CodeFar B.rp 3 B.fp B.K)
    (frame : FrameOK before B.cfp slots) (room : startScratch B.f + 8 ≤ slots)
    (slotsFit : slots < 2 ^ 31) (numberFits : number < 2 ^ 31) :
    let read := world.lese Λ expr.orte
    let result := evalErg read expr read env
    returnFault B.P B.f B.σ0 read B.ρ0 result = 0 →
      request.nr = BitVec.ofNat 64 number ∧ (keep = true → ExitErg B.L (D.erg B.f) result request.a1) ∧
        (keep = false ∨ D.erg B.f = none → request.a1 = 0) := by
  intro read result check
  letI : Kern := kernel.withoutSyscalls
  have returned := BodyFrame.randIR_rueck offset postCode space returnAt
  change RetZR B.L B.P B.f B.σ0 B.ρ0 B.fp B.K B.rp B.cfp B.sc ⟨pc, B.fp⟩ before read result at returned
  have noFault : ¬ returnFault B.P B.f B.σ0 read B.ρ0 result ≠ 0 := fun bad => bad check
  simp only [RetZR, if_neg noFault, plain] at returned
  obtain ⟨memory, reached, retained, ⟨value, mirror, _⟩, _⟩ := returned
  have exit := codeAt_agreeWIn space retained.nil exitCode (startExitC_length B.f number keep ▸ outside)
  have available : FrameOK memory B.cfp slots :=
    ⟨frame.lt, fun i inside => by rw [retained.rd]; exact frame.rd i inside,
      fun i inside => by rw [retained.wr]; exact frame.wr i inside⟩
  rw [rootFrame] at value mirror
  exact SoloLauf.startExit_request (kernel := kernel) path reached exit far available room slotsFit numberFits value mirror

/-- The root exit follows the exact value of the ordinary GX return.
    Only the carriers read by the result and its guards need to agree
    with the private IR reference memory. -/
theorem SoloLauf.sourcePlainRootExit [kernel : Kern] {B : BodyFrame D} {pc : W} {before after : Mem}
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} {env : Env D Γ} {saved current : World D}
    {expr : ErgExpr D Γ Λ (vertragVon D B.f).erg} {perm : Λ.Perm (vertragVon D B.f).ende}
    {machine : RufMaschineG D} {thread : Faden} {log : List (RufEreignisF D)}
    (source : ZustandG machine thread [] B.f B.ρ0 B.σ0 log env (.ende (.ret (l := l) expr perm)) current)
    (goal : StartEndeG B.P machine) {carriers : D.Tab ⊕ D.Glob → Prop}
    (agree : OrtGleich carriers saved current) (resultScope : ∀ cell ∈ expr.orte, carriers cell)
    (postScope : ∀ cell ∈ (B.P.ensures B.f).orte, carriers cell)
    (invScope : ∀ inv ∈ D.invs, schuldet B.f inv = true → ∀ cell ∈ (B.P.invariante inv).orte, carriers cell)
    {slots number : Nat} {keep : Bool} {request : Req} {resume : Ans → Res T}
    (path : SoloLauf ⟨pc, B.fp⟩ before (.ask (.sys request) resume) after)
    (returnAt : B.RandIR (.ret (l := l) expr perm) pc before saved env)
    (offset : B.lo = (functionFrame B.P B.f).internalResult)
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords (D.erg B.f) (D.gruende B.f)) = some (B.cens, B.tens))
    (space : WIn B.L B.fp B.Ks B.K) (plain : B.sc = [])
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (exitCode : CodeAt before B.rp (startExitC B.f number keep))
    (far : CodeFar B.rp 3 B.cfp slots) (outside : CodeFar B.rp 3 B.fp B.K)
    (frame : FrameOK before B.cfp slots) (room : startScratch B.f + 8 ≤ slots) (slotsFit : slots < 2 ^ 31)
    (numberFits : number < 2 ^ 31) :
    let observed := current.lese Λ expr.orte
    let result := evalErg observed expr observed env
    request.nr = BitVec.ofNat 64 number ∧ (keep = true → ExitErg B.L (D.erg B.f) result request.a1) ∧
      (keep = false ∨ D.erg B.f = none → request.a1 = 0) := by
  intro observed result
  let read := saved.lese Λ expr.orte
  let savedResult := evalErg read expr read env
  have sameWorld := agree.lese Λ expr.orte
  have sameValue : savedResult = result := sameWorld.ergebnis expr resultScope env
  obtain ⟨post, inv⟩ := StartEndeG.return_at_frame goal source
  have guard := returnFault_saved_eq_zero sameWorld postScope invScope post inv
  have check : returnFault B.P B.f B.σ0 read B.ρ0 savedResult = 0 :=
    (congrArg (returnFault B.P B.f B.σ0 read B.ρ0) sameValue).trans guard
  obtain ⟨number, status, void⟩ := SoloLauf.plainRootExit (kernel := kernel)
    path returnAt offset postCode space plain rootFrame exitCode far outside frame room slotsFit numberFits check
  exact ⟨number, sameValue ▸ status, void⟩

/-- The actual group exit matches an ordinary GX return using the
    expression evaluated in the source thread's current world. -/
theorem ImageStopMatches.of_plain_return [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {O : Orakel (declOf output.compiled.unit)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {history : List Ev}
    {request : Req} {l : Bool} {Γ : Ctx} {Λ : List (Gabbro.Grammatik.Res (declOf output.compiled.unit).mitRuhe)}
    {fn : (declOf output.compiled.unit).mitRuhe.Fn}
    {args : Env _ ((declOf output.compiled.unit).mitRuhe.params fn)}
    {entered current : World (declOf output.compiled.unit).mitRuhe} {log} {env : Env _ Γ}
    {rest : GRest _ (vertragVon _ fn) l Γ Λ} {expr : ErgExpr _ Γ Λ (vertragVon _ fn).erg}
    (source : ZustandG state.m 0 [] fn args entered log env rest current)
    (main : fn = some output.compiled.main)
    (atReturn : RetKopf expr rest) (alive : state.lebt 0 = true)
    (number : request.nr.toNat = NR_EXIT_GROUP)
    (value : let world := current.lese Λ expr.orte
      ExitErg output.image.Y.withIdle _ (evalErg world expr world env) request.a1)
    (void : (declOf output.compiled.unit).erg output.compiled.main = none → request.a1 = 0) :
    ImageStopMatches output O state history [(0, request, none)] (.exit request.a1) := by
  subst fn
  have world : state.m.weltVon 0 = current := by
    unfold RufMaschineG.weltVon
    rw [source.1, source.2]
    cases current
    rfl
  refine ⟨0, request, rfl, number, rfl, .inl ⟨rfl, alive, ?_⟩⟩
  rw [source.1]
  exact ⟨rfl, rfl, _, .inr ⟨l, Γ, Λ, env, rest, expr, rfl, atReturn, by rw [world]⟩, value, void⟩

/-- A scoped GX return uses the saved result and preserves the same
    exit encoding and void case as an ordinary return. -/
theorem ImageStopMatches.of_saved_return [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {O : Orakel (declOf output.compiled.unit)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {history : List Ev} {request : Req}
    (alive : state.lebt 0 = true) (number : request.nr.toNat = NR_EXIT_GROUP) :
    let thread := state.m.faeden 0
    thread.stapel = [] → thread.kopf.f = some output.compiled.main →
    ∀ {l : Bool} {Γ : Ctx} {env : Env _ Γ}
      {value : ErgVal _ (vertragVon _ thread.kopf.f).erg} {world : World _},
      thread.kopf.rest = ⟨l, Γ, (vertragVon _ thread.kopf.f).ende, env, .zurueckgekehrt (.inl value, world)⟩ →
      ExitErg output.image.Y.withIdle _ value request.a1 →
      ((declOf output.compiled.unit).erg output.compiled.main = none → request.a1 = 0) →
      ImageStopMatches output O state history [(0, request, none)] (.exit request.a1) := by
  intro thread empty main l Γ env value world saved status void
  exact ⟨0, request, rfl, number, rfl, .inl
    ⟨rfl, alive, empty, main, value, .inl ⟨l, Γ, env, world, saved⟩, status, void⟩⟩

/-- Connect the ordinary source return and the emitted return tail to
    the process stop relation at the actual Linux exit request. -/
theorem SoloLauf.matchMainReturn [kernel : Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} {O : Orakel (declOf output.compiled.unit)}
    {state : FadenMaschine (declOf output.compiled.unit).mitRuhe} {history : List Ev}
    {B : BodyFrame (declOf output.compiled.unit).mitRuhe} {pc : W} {before after : Mem}
    {l : Bool} {Γ : Ctx} {Λ : List (Gabbro.Grammatik.Res (declOf output.compiled.unit).mitRuhe)}
    {env : Env _ Γ} {saved current : World (declOf output.compiled.unit).mitRuhe}
    {expr : ErgExpr _ Γ Λ (vertragVon _ B.f).erg} {perm : Λ.Perm (vertragVon _ B.f).ende} {log}
    (source : ZustandG state.m 0 [] B.f B.ρ0 B.σ0 log env (.ende (.ret (l := l) expr perm)) current)
    (main : B.f = some output.compiled.main) (layout : B.L = output.image.Y.withIdle)
    (alive : state.lebt 0 = true) (goal : StartEndeG B.P state.m)
    {carriers} (agree : OrtGleich carriers saved current) (resultScope : ∀ cell ∈ expr.orte, carriers cell)
    (postScope : ∀ cell ∈ (B.P.ensures B.f).orte, carriers cell)
    (invScope : ∀ inv ∈ (declOf output.compiled.unit).mitRuhe.invs, schuldet B.f inv = true →
      ∀ cell ∈ (B.P.invariante inv).orte, carriers cell)
    {slots : Nat} {request : Req} {resume : Ans → Res T}
    (path : SoloLauf ⟨pc, B.fp⟩ before (.ask (.sys request) resume) after)
    (returnAt : B.RandIR (.ret (l := l) expr perm) pc before saved env)
    (offset : B.lo = (functionFrame B.P B.f).internalResult)
    (postCode : lowPost B.L (functionFrame B.P B.f) B.P B.f
      (B.lo + returnWords ((declOf output.compiled.unit).mitRuhe.erg B.f) ((declOf output.compiled.unit).mitRuhe.gruende B.f)) =
        some (B.cens, B.tens))
    (space : WIn B.L B.fp B.Ks B.K) (plain : B.sc = [])
    (rootFrame : B.fp = slot B.cfp (BitVec.ofNat 64 FB))
    (exitCode : CodeAt before B.rp (startExitC B.f NR_EXIT_GROUP true))
    (far : CodeFar B.rp 3 B.cfp slots) (outside : CodeFar B.rp 3 B.fp B.K)
    (frame : FrameOK before B.cfp slots) (room : startScratch B.f + 8 ≤ slots) (slotsFit : slots < 2 ^ 31) :
    ImageStopMatches output O state history [(0, request, none)] (.exit request.a1) := by
  obtain ⟨number, value, void⟩ := SoloLauf.sourcePlainRootExit (kernel := kernel)
    source goal agree resultScope postScope invScope path returnAt offset postCode space plain
    rootFrame exitCode far outside frame room slotsFit (by decide)
  have group : request.nr.toNat = NR_EXIT_GROUP := by rw [number]; rfl
  refine ImageStopMatches.of_plain_return source main ⟨perm, .inl rfl⟩ alive group ?_ ?_
  · have exactValue := value rfl
    rwa [layout] at exactValue
  · rw [main] at void
    intro original
    apply void
    right
    change ((declOf output.compiled.unit).erg output.compiled.main).map tyR = none
    rw [original]
    rfl

/-- The idle embedding preserves the exit scratch offset. -/
theorem startScratch_withIdle (fn : D.Fn) :
    startScratch (D := D.mitRuhe) (some fn) = startScratch fn := by
  have params : contextWords (D.mitRuhe.params (some fn)) = contextWords (D.params fn) :=
    contextWords_mapNumbers (· + 1) id _
  have width : returnWords (D.mitRuhe.erg (some fn)) (D.mitRuhe.gruende (some fn)) =
      returnWords (D.erg fn) (D.gruende fn) := returnWords_mapNumbers (· + 1) id _ _
  simp only [startScratch_eq, params, width]

/-- The concrete stub uses the same exit tail under the idle extension
    used by GX. Mapping function numbers leaves result widths intact. -/
theorem startExitC_withIdle (fn : D.Fn) (number : Nat) (keep : Bool) :
    startExitC (D := D.mitRuhe) (some fn) number keep = startExitC fn number keep := by
  have present : (D.mitRuhe.erg (some fn)).isSome = (D.erg fn).isSome := by
    change ((D.erg fn).map tyR).isSome = (D.erg fn).isSome
    cases D.erg fn <;> rfl
  simp only [startExitC, startScratch_withIdle, present]

/-- The saved return pc of a root points into its own serialized exit
    tail, with the frame budget of the emitted stub. -/
theorem ImageStartSite.installed_exit [Kern] {src : String} {reserve : Nat} {options : Profil.Options}
    {output : Emitted src reserve options} (site : ImageStartSite output) {memory : Mem}
    (loaded : BytesAt memory codeBase (output.image.code.flatMap encII))
    (frame : FrameOK memory site.entry.fp output.image.Ks) :
    let rp := (nxt ⟨site.pc + BitVec.ofNat 64 (16 * 4), site.entry.fp⟩).pc
    CodeAt memory rp (startExitC (D := (declOf output.compiled.unit).mitRuhe) (some site.fn) site.exit site.keep) ∧
    CodeFar rp 3 site.entry.fp output.image.Ks ∧
    CodeFar rp 3 (slot site.entry.fp (BitVec.ofNat 64 FB)) (output.image.Ks - FB) ∧
    startScratch (D := (declOf output.compiled.unit).mitRuhe) (some site.fn) + 8 ≤ output.image.Ks ∧
    output.image.Ks < 2 ^ 31 := by
  intro rp
  obtain ⟨code, _, _, room, slots⟩ := site.stub loaded
  let call := [ci 1 2 ((output.image.depth + 1 : Nat) : Int) 0] ++ callTail output.image.A site.fn FB
  have installed : CodeAt memory site.pc (call ++ startExitC site.fn site.exit site.keep) := code
  have size : call.length = 5 := rfl
  have tail := codeAt_right installed
  change CodeAt memory (site.pc + BitVec.ofNat 64 (16 * call.length)) _ at tail
  rw [size] at tail
  have address : rp = site.pc + BitVec.ofNat 64 (16 * 5) := by
    dsimp only [rp, nxt]
    rw [BitVec.add_assoc]
    rfl
  have far := codeFar_right (n := 5) (k := 3) (site.code_far frame)
  have childFits : FB ≤ output.image.Ks := by
    have depthRoom := startScratch_ge site.fn
    omega
  rw [startExitC_withIdle, address, startScratch_withIdle]
  exact ⟨tail, far, codeFar_sub far frame.lt childFits, room, slots⟩

end Gabbro.Stage0
