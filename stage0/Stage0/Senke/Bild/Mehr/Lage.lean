/-
  File:      stage0/Stage0/Senke/Bild/Mehr/Lage.lean
  Subject:   Where one runner thread stands in machine G (multi-thread image theorem, package MT1). `MLage` bundles
             what the single-thread chain needs about one thread: its body frame `B`, its G thread `thr`, the caller
             stack and entry data, the boundary it last passed (`eb` with world `σ` and environment `ρ`, the image's
             `pc` and memory `mb` there, the view machine `M` that corresponds to it) and the end `ebe` of the
             decomposed prefix in front of it. `MLage.Ok` keeps the exact current boundary and proves correspondence
             along the installed prefix. The solo state corresponds to a machine its G thread reaches from `M`,
             or the thread has passed the end of the decomposed prefix.
-/
module
public import Stage0.Senke.Bild.Ruf.KorrespondenzL
public import Stage0.Senke.Bild.Block.Rand
public import Stage0.Senke.Bild.Mehr.Solo
@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Grammatik Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildLauf Runner.IR

set_option linter.unusedSectionVars false

variable {D : Deklaration}

/-- The source residue of an installed position. A regular block keeps
    its continuation, including pending binding and loop scopes. -/
inductive MLageCode (V : Vertrag D) (l : Bool) (Γ : Ctx) (Λ : List (Res D)) where
  | endBlock (body : Endblock D V l Γ Λ)
  | block {out : List (Res D)} (body : Block D V l Γ Λ out) (tail : GRest D V l Γ out)
  | liftedEnd (body : Endblock D V l Γ Λ) (tail : GRest D V l Γ body.alsBlock.1)

/-- **The G position of one runner thread.** -/
structure MLage (D : Deklaration) where
  B : BodyFrame D
  thr : Faden
  stapel : List (RufRahmenG D)
  rho : Env D (D.params B.f)
  s0 : World D
  Agl : D.Lock → Prop
  Cg : D.Fn → Prop
  l : Bool
  Γ : Ctx
  Λ : List (Res D)
  code : MLageCode (vertragVon D B.f) l Γ Λ
  σ : World D
  ρ : Env D Γ
  Γe : Ctx
  Λe : List (Res D)
  codeEnd : MLageCode (vertragVon D B.f) l Γe Λe
  σe : World D
  ρe : Env D Γe
  pc : Runner.W
  mb : Runner.Mem
  M : RufMaschineG D

variable [Kern]

/-- The image state at the boundary of the position. -/
def MLage.start (x : MLage D) : T := ⟨x.pc, x.B.fp⟩

/-- A boundary in the issuing thread's exact view of machine G. -/
def MLage.RandCode (x : MLage D) {Γ : Ctx} {Λ : List (Res D)}
    (code : MLageCode (vertragVon D x.B.f) x.l Γ Λ)
    (pc : Runner.W) (memory : Runner.Mem) (machine : RufMaschineG D) (world : World D) (env : Env D Γ) : Prop :=
  match code with
  | .endBlock body => Rand x.B x.thr x.stapel x.rho x.s0 x.Agl body pc memory machine world env
  | .block body tail => x.B.RandBIR body pc memory world env ∧
      (∃ log, ZustandG machine x.thr x.stapel x.B.f x.rho x.s0 log env (.dann body tail) world) ∧
      HeldB (vertragVon D x.B.f).boden Λ (offen world.spur) ∧ FreiA x.Agl machine x.thr
  | .liftedEnd body tail => x.B.RandIR body pc memory world env ∧
      (∃ log, ZustandG machine x.thr x.stapel x.B.f x.rho x.s0 log env (.dann body.alsBlock.2 tail) world) ∧
      HeldB (vertragVon D x.B.f).boden Λ (offen world.spur) ∧ FreiA x.Agl machine x.thr

/-- A boundary whose source world can differ in its read events. -/
def MLage.RandCodeL (x : MLage D) {Γ : Ctx} {Λ : List (Res D)}
    (code : MLageCode (vertragVon D x.B.f) x.l Γ Λ)
    (pc : Runner.W) (memory : Runner.Mem) (machine : RufMaschineG D) (world : World D) (env : Env D Γ) : Prop :=
  match code with
  | .endBlock body => RandL x.B x.thr x.stapel x.rho x.s0 x.Agl body pc memory machine world env
  | .block body tail => RandDannL x.B x.thr x.stapel x.rho x.s0 x.Agl body tail pc memory machine world env
  | .liftedEnd body tail => x.B.RandIR body pc memory world env ∧
      RandDannGL x.thr x.stapel x.B.f x.rho x.s0 x.Agl body.alsBlock.2 tail machine world env

theorem MLage.RandCode.loose {x : MLage D} {Γ : Ctx} {Λ : List (Res D)}
    {code : MLageCode (vertragVon D x.B.f) x.l Γ Λ}
    {pc : Runner.W} {memory : Runner.Mem} {machine : RufMaschineG D} {world : World D} {env : Env D Γ}
    (boundary : x.RandCode code pc memory machine world env) :
    x.RandCodeL code pc memory machine world env := by
  cases code with
  | endBlock => exact randL_von boundary
  | block => exact ⟨boundary.1, world, WeltGleich.refl world, boundary.2⟩
  | liftedEnd => exact ⟨boundary.1, world, WeltGleich.refl world, boundary.2⟩

/-- Correspondence inside the prefix, or execution beyond its last boundary. -/
def MLage.Correspondence (x : MLage D) (t : T) (m : Runner.Mem) : Prop :=
  (∃ M', RufLaufG x.B.P x.B.O x.B.passes x.thr x.M M' ∧
      KorrespondenzL x.B x.thr x.stapel x.rho x.s0 x.Agl x.l t m M') ∨
  (∃ (pce : Runner.W) (me : Runner.Mem) (Me : RufMaschineG D),
      x.RandCodeL x.codeEnd pce me Me x.σe x.ρe ∧
      RufLaufG x.B.P x.B.O x.B.passes x.thr x.M Me ∧ ∃ k, StarM k ⟨pce, x.B.fp⟩ me t m)

/-- A verified starting boundary and correspondence through the chosen prefix. -/
structure MLage.Ok (x : MLage D) : Prop where
  rand : x.RandCode x.code x.pc x.mb x.M x.σ x.ρ
  geometry : WIn x.B.L x.B.fp x.B.Ks x.B.K
  resultOffset : x.B.lo = (functionFrame x.B.P x.B.f).internalResult
  calls : ∀ f, x.Cg f → FunSpecAt x.B.L x.B.A x.B.C x.B.R x.B.dv x.B.cap f
  corresponds : ∀ {n t m}, StarM n x.start x.mb t m → x.Correspondence t m

theorem MLage.Ok.endBoundary {x : MLage D} (valid : x.Ok)
    {body : Endblock D (vertragVon D x.B.f) x.l x.Γ x.Λ} (located : x.code = .endBlock body) :
    Rand x.B x.thr x.stapel x.rho x.s0 x.Agl body x.pc x.mb x.M x.σ x.ρ := by
  have boundary := valid.rand
  rw [located] at boundary
  exact boundary

/-- Start at a known boundary before selecting the next source prefix. -/
def MLage.atCode (B : BodyFrame D) (thread : Faden) (stack : List (RufRahmenG D)) (args : Env D (D.params B.f))
    (entry : World D) (available : D.Lock → Prop) (callees : D.Fn → Prop)
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} (code : MLageCode (vertragVon D B.f) l Γ Λ)
    (pc : Runner.W) (memory : Runner.Mem) (source : RufMaschineG D) (world : World D) (env : Env D Γ) : MLage D :=
  ⟨B, thread, stack, args, entry, available, callees, l, Γ, Λ, code, world, env,
    Γ, Λ, code, world, env, pc, memory, source⟩

abbrev MLage.atBoundary (B : BodyFrame D) (thread : Faden) (stack : List (RufRahmenG D))
    (args : Env D (D.params B.f)) (entry : World D) (available : D.Lock → Prop) (callees : D.Fn → Prop)
    {l : Bool} {Γ : Ctx} {Λ : List (Res D)} (body : Endblock D (vertragVon D B.f) l Γ Λ)
    (pc : Runner.W) (memory : Runner.Mem) (source : RufMaschineG D) (world : World D) (env : Env D Γ) : MLage D :=
  MLage.atCode B thread stack args entry available callees (.endBlock body) pc memory source world env

theorem MLage.Ok.atCode {B : BodyFrame D} {thread stack args entry available callees l Γ Λ}
    {code : MLageCode (vertragVon D B.f) l Γ Λ} {pc memory source world env}
    (boundary : let x := MLage.atCode B thread stack args entry available callees code pc memory source world env
      x.RandCode x.code x.pc x.mb x.M x.σ x.ρ)
    (geometry : WIn B.L B.fp B.Ks B.K) (resultOffset : B.lo = (functionFrame B.P B.f).internalResult)
    (calls : ∀ f, callees f → FunSpecAt B.L B.A B.C B.R B.dv B.cap f) :
    (MLage.atCode B thread stack args entry available callees code pc memory source world env).Ok := by
  refine ⟨boundary, geometry, resultOffset, calls, ?_⟩
  intro n t m run
  exact .inr ⟨pc, memory, source, boundary.loose, .refl _, n, run⟩

theorem MLage.Ok.atBoundary {B : BodyFrame D} {thread stack args entry available callees l Γ Λ}
    {body : Endblock D (vertragVon D B.f) l Γ Λ} {pc memory source world env}
    (boundary : Rand B thread stack args entry available body pc memory source world env)
    (geometry : WIn B.L B.fp B.Ks B.K) (resultOffset : B.lo = (functionFrame B.P B.f).internalResult)
    (calls : ∀ f, callees f → FunSpecAt B.L B.A B.C B.R B.dv B.cap f) :
    (MLage.atBoundary B thread stack args entry available callees body pc memory source world env).Ok :=
  MLage.Ok.atCode boundary geometry resultOffset calls

/-- A position using the emitted depth-indexed handler inherits its
    call obligation over its closed source call graph. -/
theorem MLage.Ok.of_rufAt {x : MLage D} {depth : Nat}
    {start : Endblock D (vertragVon D x.B.f) x.l x.Γ x.Λ}
    {finish : Endblock D (vertragVon D x.B.f) x.l x.Γe x.Λe}
    (atStart : x.code = .endBlock start) (atFinish : x.codeEnd = .endBlock finish)
    (tor : TorOK x.B.L x.B.O) (sicht : SichtOK x.B.O) (frame : x.B.Ok)
    (handler : x.B.R = rufAt x.B.P x.B.O x.B.passes depth)
    (closed : ∀ f, x.Cg f → EndR x.Agl x.Cg (x.B.P.rumpf f))
    (decomposed : Zerlegung x.B x.Agl x.Cg start x.σ x.ρ finish x.σe x.ρe)
    (boundary : Rand x.B x.thr x.stapel x.rho x.s0 x.Agl start x.pc x.mb x.M x.σ x.ρ) :
    x.Ok := by
  have ruf : RufOkGleich x.B.P x.B.O x.B.passes x.thr x.Agl x.B.R x.Cg := by
    rw [handler]
    exact rufOk_gleich_closed x.thr x.Agl closed depth
  refine ⟨?_, frame.win, frame.lo0, (fun f _ => frame.spec.run f), ?_⟩
  · rw [atStart]
    exact boundary
  · intro n t m run
    unfold MLage.Correspondence
    rw [atFinish]
    exact korrespondenzL_lauf frame ruf decomposed (randL_von boundary) run

/-- **P0-P5 for one thread of several**: at an instruction boundary of its solo run, the thread's state corresponds
    to a machine its G thread reaches from the view machine (`KorrespondenzL`), or it has passed the end of the
    decomposed prefix, whose boundary corresponds to a machine its G thread reaches. -/
theorem MLage.korrespondenz {x : MLage D} (hx : x.Ok) {t : T} {m : Runner.Mem}
    (hs : SoloLauf x.start x.mb (.next t) m) : x.Correspondence t m := by
  obtain ⟨n, hn⟩ := hs.starM
  exact hx.corresponds hn

end Gabbro.Stage0.Senke.BildMehr
