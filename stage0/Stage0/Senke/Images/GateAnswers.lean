module

public import Stage0.Senke.Anweisung.Bindung.Tor
public import Stage0.Senke.Images.ModelExport
public import Runner.IR.Futex

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner Runner.IR

variable {D : Deklaration}

/-- Every actual returning answer must satisfy a gate contract. The
    existential rules for constructing sequential IR runs also need
    this direction before they can characterize arbitrary executions. -/
structure ImageGateAnswers [Kern] (L : Lay D) (O : Orakel D) : Prop where
  plain : ∀ (a : D.Ax) (b : TorB), L.tor a = some b →
    torGut b (D.aparams a).length = true → ptrParam (D.aparams a) = none →
    ∀ (σ : World D) (ρ : Env D (D.aparams a)) (q : Req) (m : Mem),
    q.nr = BitVec.ofNat 64 b.nr → ArgsW L (reqArg q) ρ →
    (∀ i, (D.aparams a).length ≤ i → i < 6 → reqArg q i = 0) → WeltAt m L σ →
    ∀ answer after, Kern.ans q m answer after →
      ∃ word extra, answer = some (word, extra) ∧ KernW L m after ∧
        WeltAt after L (O.wirkt a σ ρ).1 ∧ (O.wirkt a σ ρ).2 = rohW b (D.agruende a) word
  buffer : ∀ (a : D.Ax) (b : TorB), L.tor a = some b → torGut b (D.aparams a).length = true →
    ∀ (j nt : Nat) (writable : Bool) (t : D.Tab) (f : D.Feld t),
    ptrParam (D.aparams a) = some (j, nt, writable) → D.tabNr nt = some t →
    L.byte t = some f → D.typ t f = .int 0 255 →
    ∀ (σ : World D) (ρ : Env D (D.aparams a)) (q : Req) (m : Mem),
    q.nr = BitVec.ofNat 64 b.nr → ArgsW L (reqArg q) ρ →
    (∀ i, (D.aparams a).length ≤ i → i < 6 → reqArg q i = 0) → WeltAt m L σ →
    (∀ i, i < pufW (D.count t).toNat →
      m.rd64 (reqArg q j + BitVec.ofNat 64 (8 * i)) =
        some (packV (fun k => wAt m (L.elem t f k)) (D.count t).toNat i 8)) →
    ∀ answer after, Kern.ans q m answer after →
      ∃ word extra, answer = some (word, extra) ∧ after.rd = m.rd ∧ after.wr = m.wr ∧
        (∀ y, ¬ ((reqArg q j).toNat ≤ y.toNat ∧
          y.toNat < (reqArg q j).toNat + 8 * pufW (D.count t).toNat) → after.b y = m.b y) ∧
        WeltOhne m L (O.wirkt a σ ρ).1 t f ∧
        (∀ k, k < (D.count t).toNat → Enc L (D.typ t f) ((O.wirkt a σ ρ).1.slots t k f)
          (if writable then byteOf after (reqArg q j) k else wAt m (L.elem t f k))) ∧
        (O.wirkt a σ ρ).2 = rohW b (D.agruende a) word
  area : ∀ (a : D.Ax) (b : TorB) (τ : Ty) (he : D.aerg a = some τ) (j : Nat),
    L.tor a = some b → areaGut b (D.aparams a).length j = true →
    ∀ (σ : World D) (ρ : Env D (D.aparams a)) (q : Req) (m : Mem) (fp : W) (base K : Nat),
    FrameOK m fp K → base + valueWords τ ≤ K → LayIn L → fp.toNat + 8 * K ≤ L.lo →
    q.nr = BitVec.ofNat 64 b.nr → ArgsW L (reqArg q) ρ →
    reqArg q j = slot fp (BitVec.ofNat 64 base) →
    (∀ i, (D.aparams a).length ≤ i → i < 6 → i ≠ j → reqArg q i = 0) → WeltAt m L σ →
    ∀ answer after, Kern.ans q m answer after →
      ∃ tag extra, answer = some (tag, extra) ∧ AreaFrame L fp base (base + valueWords τ) m after ∧
        WeltAt after L (O.wirkt a σ ρ).1 ∧ AreaReply L O a b τ he σ ρ after fp base tag

end Gabbro.Stage0.Senke

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Runner Runner.IR Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options}

/-- Raw requests that an image's housekeeping code can issue. A gate
    may use the same transport, so this predicate is only a permission
    to explain a request as internal at its issuing source boundary. -/
def imageCanBeInternal (event : Ev) : Bool :=
  let request := event.2.1
  decide (request = cloneReq ∨ request.nr.toNat = NR_EXIT ∨ request.nr.toNat = NR_EXIT_GROUP ∨
    request = futexReq request.a1 128 request.a3 ∨ request = futexReq request.a1 129 request.a3)

def imageRestHardwareCause {D : Deklaration} {V : Vertrag D} {l : Bool} {Γ : Ctx} {Λ : List (Res D)}
    (O : Orakel D) (passes : Nat) (world : World D) (env : Env D Γ) (cause : Hardware D) :
    GRest D V l Γ Λ → Prop
  | .dann block _ => execBlock O passes keinRuf block world env = .hardware cause
  | .ende block => execEnd O passes keinRuf block world env = .hardware cause
  | _ => False

/-- Identify the exact hardware outcome at the current source head.
    The existing named-stop rule pins the observation to this head.
    Evaluation identifies its cause and therefore the emitted status. -/
def ImageHardwareCause {D : Deklaration} (O : Orakel D) (passes : Nat) (M : RufMaschineG D)
    (i : Faden) (cause : Hardware D) : Prop :=
  ∃ (l : Bool) (Γ : Ctx) (Λ : List (Res D)) (env : Env D Γ)
    (rest : GRest D (vertragVon D (M.faeden i).kopf.f) l Γ Λ),
    (M.faeden i).kopf.rest = ⟨l, Γ, Λ, env, rest⟩ ∧
    RestHalt O passes (M.weltVon i) env .hardware rest ∧
    imageRestHardwareCause O passes (M.weltVon i) env cause rest

/-- The exact exit cause entails the existing source-level named stop. -/
theorem ImageHardwareCause.named {D : Deklaration} {O : Orakel D} {passes : Nat} {M : RufMaschineG D}
    {i : Faden} {cause : Hardware D} (matched : ImageHardwareCause O passes M i cause) :
    HaltBenannt O passes M .hardware i := by
  obtain ⟨l, Γ, Λ, env, rest, head, stopped, _⟩ := matched
  exact ⟨l, Γ, Λ, env, rest, head, stopped⟩

/-- A rejected scalar response identifies the exact hardware stop at the
    source call head. The host event records both returned registers. -/
def ImageRejectedGate (output : Emitted src reserve options)
    (O : Orakel (declOf output.compiled.unit))
    (site : FadenMaschine (declOf output.compiled.unit).mitRuhe) (event : Ev) : Prop :=
  let D := (declOf output.compiled.unit).mitRuhe
  ∃ (routine : D.Ax) (world : World D) (args : Env D (D.aparams routine)) (gate : TorB) (word extra : W),
    site.lebt event.1 = true ∧
    site.m.foreignCallKey event.1 = some ⟨routine, world, args⟩ ∧
    output.image.Y.withIdle.tor routine = some gate ∧ gate.resultArea = none ∧
    event.2.1.nr = BitVec.ofNat 64 gate.nr ∧ ArgsW output.image.Y.withIdle (reqArg event.2.1) args ∧
    event.2.2 = some (word, extra) ∧
    (O.mitRuhe.wirkt routine world args).2 = rohW gate (D.agruende routine) word ∧
    ((D.agruende routine = 0 ∧
        einpassenErg O.mitRuhe.zeiger (D.aerg routine) (rohW gate (D.agruende routine) word) = none) ∨
      sonstPasst O.mitRuhe.zeiger (D.aerg routine) (D.agruende routine)
        (rohW gate (D.agruende routine) word) = none) ∧
    ImageHardwareCause O.mitRuhe output.image.passes site.m event.1 (.annahme routine)

def imageSourceForeignEvents {D : Deklaration} (run : Lauf D) : List (Faden × D.Ax) :=
  run.filterMap fun step => match step.ereignis with
    | .fremd (.inl routine) => some (step.faden, routine)
    | _ => none

inductive ImageForeignTraceAlignment (output : Emitted src reserve options)
    (O : Orakel (declOf output.compiled.unit)) :
    List Ev → List (Faden × (declOf output.compiled.unit).Ax) → Prop
  | nil : ImageForeignTraceAlignment output O [] []
  | internal {event events calls} : imageCanBeInternal event = true →
      ImageForeignTraceAlignment output O events calls → ImageForeignTraceAlignment output O (event :: events) calls
  | gate {event events typed calls actual} : event.1 = typed.1 → output.image.Y.tor typed.2 = some actual →
      event.2.1.nr = BitVec.ofNat 64 actual.nr → ImageForeignTraceAlignment output O events calls →
      ImageForeignTraceAlignment output O (event :: events) (typed :: calls)
  | rejected {event events calls site} : ImageRejectedGate output O site event →
      ImageForeignTraceAlignment output O events calls → ImageForeignTraceAlignment output O (event :: events) calls

/-- Host observations and typed calls align in order. The compiler
    refinement selects the originating gate even when its transport
    also serves internal image operations. -/
def ImageForeignTrace (output : Emitted src reserve options)
    (O : Orakel (declOf output.compiled.unit))
    (history : List Ev) (state : FadenMaschine (declOf output.compiled.unit).mitRuhe) : Prop :=
  ImageForeignTraceAlignment output O history
      (imageSourceForeignEvents (D := (declOf output.compiled.unit).mitRuhe) state.m.lauf)

theorem ImageForeignTraceAlignment.append {output : Emitted src reserve options}
    {O : Orakel (declOf output.compiled.unit)}
    {first last : List Ev} {calls more : List (Faden × (declOf output.compiled.unit).Ax)}
    (head : ImageForeignTraceAlignment output O first calls)
    (suffix : ImageForeignTraceAlignment output O last more) :
    ImageForeignTraceAlignment output O (first ++ last) (calls ++ more) := by
  induction head with
  | nil => exact suffix
  | internal allowed _ ih => exact .internal allowed ih
  | gate thread transport number _ ih => exact .gate thread transport number ih
  | rejected answer _ ih => exact .rejected answer ih

end Gabbro.Stage0
