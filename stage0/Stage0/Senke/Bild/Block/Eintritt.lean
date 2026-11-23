/- One callee-entry proof shared by all direct call forms inside blocks. -/
module
public import Stage0.Senke.Bild.Block.Else
import Stage0.Senke.Bild.Block.Bind
import Stage0.Senke.Bild.Rek.Dann
@[expose] public section

namespace Gabbro.Stage0.Senke.BildLauf

open Gabbro.Grammatik Gabbro.Stage0.Senke Runner.IR Runner.Mem

set_option linter.unusedSectionVars false

variable {D : Deklaration} [Kern]

/-- The installed callee prologue consumes the local call prefix,
    its own checked lowering and the caller's frame geometry. -/
theorem BlockCallSite.enter_checked_callee {B : BodyFrame D}
    (geometry : WIn B.L B.fp B.Ks B.K) {Lm j : Nat}
    (hdv : B.dv = BitVec.ofNat 64 (j + 1)) (hcap : B.cap = (j + 1 + 1) * Lm)
    (hj : j + 1 < 2 ^ 64) {Γ : Ctx} {Λ : List (Res D)} {g : D.Fn}
    {args : Args D Γ Λ (D.params g)} {pc : Runner.W} {m : Runner.Mem}
    {σ : World D} {ρ : Env D Γ}
    (hp : RufPasst D (vertragVon D B.f) (D.signatur g) Λ)
    (h : BlockCallSite B g args pc m σ ρ)
    (lowered : ∃ top, lowFun B.passes B.P B.A B.L g = some (B.C g, top) ∧ top ≤ Lm)
    (address : B.A g < 2 ^ 31) (size : 16 * (B.C g).length < 2 ^ 31)
    (hreq : ReqAmEintritt B.P g (σ.lese Λ args.orte) (rufEnv g σ Λ args ρ)) :
    ∃ (fpc rpc : Runner.W) (Kc Ksc : Nat) (ensc : List II × Nat)
      (pcI : Runner.W) (mI : Runner.Mem),
      Star ⟨pc, B.fp⟩ m ⟨pcI, fpc⟩ mI ∧
      WIn B.L fpc Ksc Kc ∧
      lowPost B.L (functionFrame B.P g) B.P g (functionFrame B.P g).internalStatus = some ensc ∧
      (rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fpc Kc Ksc rpc B.fp
        (rufWelt B.P g σ Λ args) (rufEnv g σ Λ args ρ) B.H ensc).RandIR
        (B.P.rumpf g) pcI mI (σ.lese Λ args.orte) (rufEnv g σ Λ args ρ) := by
  obtain ⟨ca, ta, hca, ht, pre, hu, hw, hH⟩ := h
  have ht' := ht
  rw [hcap] at ht'
  simp only [callTop] at ht'
  have capacity : (j + 1 + 1) * Lm ≤ B.Ks - frei Γ B.reserved := by omega
  obtain ⟨m2, s2, _, hW2, hK2, hF2, hP2, g0, g1, g2, gE, gW, gy⟩ :=
    callC_eintritt address args (σ.lese Λ args.orte) hca (by omega) pre hu geometry hw
  rw [hdv] at g2
  obtain ⟨ensc, pcI, mI, sP, _, post, _, hRand⟩ :=
    prolog_randIR (Y := B.L) (P := B.P) (O := B.O) (passes := B.passes) (A := B.A)
      (C := B.C) (Lm := Lm) lowered size (k := j) hj capacity
      hW2 hK2 hF2 hP2 g0 g1 g2 gE gW gy
      (HeldIn.ruf (V := vertragVon D B.f) hH hp) hreq
  exact ⟨_, _, _, _, ensc, pcI, mI, s2.trans sP, hW2, post, hRand⟩

/-- The callers that have the full function table also get its
    standing call protocol at the callee boundary. -/
theorem BlockCallSite.eintritt {B : BodyFrame D} [TorOK B.L B.O] [SichtOK B.O]
    (hB : B.Ok) {Lm j : Nat} (hc : BildCodes B.L B.P B.passes B.A B.C Lm)
    (hdv : B.dv = BitVec.ofNat 64 (j + 1)) (hcap : B.cap = (j + 1 + 1) * Lm)
    (hj : j + 1 < 2 ^ 64) {Γ : Ctx} {Λ : List (Res D)} {g : D.Fn}
    {args : Args D Γ Λ (D.params g)} {pc : Runner.W} {m : Runner.Mem}
    {σ : World D} {ρ : Env D Γ}
    (hp : RufPasst D (vertragVon D B.f) (D.signatur g) Λ)
    (h : BlockCallSite B g args pc m σ ρ)
    (hreq : ReqAmEintritt B.P g (σ.lese Λ args.orte) (rufEnv g σ Λ args ρ)) :
    ∃ (fpc rpc : Runner.W) (Kc Ksc : Nat) (ensc : List II × Nat)
      (pcI : Runner.W) (mI : Runner.Mem),
      Star ⟨pc, B.fp⟩ m ⟨pcI, fpc⟩ mI ∧
      (rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fpc Kc Ksc rpc B.fp
        (rufWelt B.P g σ Λ args) (rufEnv g σ Λ args ρ) B.H ensc).Ok ∧
      (rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fpc Kc Ksc rpc B.fp
        (rufWelt B.P g σ Λ args) (rufEnv g σ Λ args ρ) B.H ensc).RandIR
        (B.P.rumpf g) pcI mI (rufWelt B.P g σ Λ args) (rufEnv g σ Λ args ρ) := by
  obtain ⟨fp, rp, K, Ks, ens, bodyPC, memory, ran, geometry, post, ready⟩ :=
    h.enter_checked_callee hB.win hdv hcap hj hp (hc.low g) (hc.addr g) (hc.len g) hreq
  have calls := lowFun_spec (P := B.P) (O := B.O) (passes := B.passes)
    hc.fa hc.low hc.addr hc.len j (by omega)
  exact ⟨fp, rp, K, Ks, ens, bodyPC, memory, ran, ⟨calls, hc.addr, rfl, post, (fun _ h => nomatch h), geometry⟩,
    BodyFrame.randIR_lese ready (Signatur.anfang D (D.signatur g)) (B.P.requires g).orte⟩

/-- A callee's first body position and the source stack it starts with. -/
def MatchedCallEntry (B : BodyFrame D) (Lm j : Nat) (g : D.Fn)
    (thread : Faden) (stack : List (RufRahmenG D)) (allowed : D.Lock → Prop)
    (pc : Runner.W) (memory : Runner.Mem) (machine : RufMaschineG D)
    (bodyWorld : World D) (input : Env D (D.params g)) : Prop :=
  ∃ (fp rp : Runner.W) (K Ks : Nat) (ens : List II × Nat) (bodyPC : Runner.W)
    (bodyMemory : Runner.Mem) (sourceAfter : RufMaschineG D) (sourceEntry : World D),
    let frame := rumpfRahmen B.L B.O B.passes B.P B.A B.C Lm j g fp K Ks rp B.fp bodyWorld input B.H ens
    Star ⟨pc, B.fp⟩ memory ⟨bodyPC, fp⟩ bodyMemory ∧
    RufLaufG B.P B.O B.passes thread machine sourceAfter ∧ WIn B.L fp Ks K ∧
    lowPost B.L (functionFrame B.P g) B.P g (functionFrame B.P g).internalStatus = some ens ∧
    RandL frame thread stack input sourceEntry allowed (B.P.rumpf g)
      bodyPC bodyMemory sourceAfter bodyWorld input

/-- The lowered direct call binding and the source machine enter the
    same callee, retaining the caller's exact waiting continuation. -/
theorem randL_bindCall_enter {B : BodyFrame D}
    (geometry : WIn B.L B.fp B.Ks B.K) {Lm j : Nat}
    (depth : B.dv = BitVec.ofNat 64 (j + 1)) (capacity : B.cap = (j + 1 + 1) * Lm)
    (depthFits : j + 1 < 2 ^ 64)
    {Γ : Ctx} {Λ : List (Res D)} {τ : Ty} {g : D.Fn}
    {args : Args D Γ Λ (D.params g)} {he : D.erg g = some τ}
    {hp : RufPasst D (vertragVon D B.f) (D.signatur g) Λ} {hr : D.gruende g = 0}
    {rest : Endblock D (vertragVon D B.f) false (τ :: Γ) (nach D g Λ)}
    {thread : Faden} {stapel : List (RufRahmenG D)} {rho : Env D (D.params B.f)}
    {s0 : World D} {allowed : D.Lock → Prop} {pc : Runner.W} {memory : Runner.Mem}
    {machine : RufMaschineG D} {world : World D} {env : Env D Γ}
    (boundary : RandL B thread stapel rho s0 allowed (.bindCall g args he hp hr rest) pc memory machine world env)
    (lowered : ∃ top, lowFun B.passes B.P B.A B.L g = some (B.C g, top) ∧ top ≤ Lm)
    (address : B.A g < 2 ^ 31) (size : 16 * (B.C g).length < 2 ^ 31)
    (requires : ReqAmEintritt B.P g (world.lese Λ args.orte) (rufEnv g world Λ args env)) :
    let input := rufEnv g world Λ args env
    let bodyWorld := rufWelt B.P g world Λ args
    let waiting : RufRahmenG D := ⟨B.f, rho, s0, ⟨false, Γ, nach D g Λ, env,
      .wartet rest.alsBlock.2 (.abbruch (Λk := Λ) .leer)⟩⟩
    MatchedCallEntry B Lm j g thread (waiting :: stapel) allowed pc memory machine bodyWorld input := by
  intro input bodyWorld waiting
  have site := BodyFrame.randIR_bindCall_site boundary.1
  obtain ⟨fp, rp, K, Ks, ens, bodyPC, bodyMemory, ran, inFrame, post, body⟩ :=
    site.enter_checked_callee geometry depth capacity depthFits hp lowered address size requires
  obtain ⟨sourceAfter, sourceEntry, entered, agrees, callee⟩ :=
    randGL_bindCall_eintritt (P := B.P) (O := B.O) (passes := B.passes) boundary.2
  exact ⟨fp, rp, K, Ks, ens, bodyPC, bodyMemory, sourceAfter, sourceEntry, ran, entered, inFrame,
    post, BodyFrame.randIR_lese body (Signatur.anfang D (D.signatur g)) (B.P.requires g).orte,
    randGL_von_eintritt agrees callee⟩

/-- A fallible call enters the same installed prologue and saves the reason arm
    in the source stack along with the success continuation. -/
theorem randL_bindCallElse_enter {B : BodyFrame D}
    (geometry : WIn B.L B.fp B.Ks B.K) {Lm j : Nat}
    (depth : B.dv = BitVec.ofNat 64 (j + 1)) (capacity : B.cap = (j + 1 + 1) * Lm)
    (depthFits : j + 1 < 2 ^ 64)
    {Γ : Ctx} {Λ : List (Res D)} {τ : Ty} {g : D.Fn}
    {args : Args D Γ Λ (D.params g)} {he : D.erg g = some τ}
    {hp : RufPasst D (vertragVon D B.f) (D.signatur g) Λ} {hr : 0 < D.gruende g}
    {err : Endblock D (vertragVon D B.f) false (.why (D.gruende g) :: Γ) (nach D g Λ)}
    {rest : Endblock D (vertragVon D B.f) false (τ :: Γ) (nach D g Λ)}
    {thread : Faden} {stapel : List (RufRahmenG D)} {rho : Env D (D.params B.f)}
    {s0 : World D} {allowed : D.Lock → Prop} {pc : Runner.W} {memory : Runner.Mem}
    {machine : RufMaschineG D} {world : World D} {env : Env D Γ}
    (boundary : RandL B thread stapel rho s0 allowed (.bindCallElse g args he hp hr err rest)
      pc memory machine world env)
    (lowered : ∃ top, lowFun B.passes B.P B.A B.L g = some (B.C g, top) ∧ top ≤ Lm)
    (address : B.A g < 2 ^ 31) (size : 16 * (B.C g).length < 2 ^ 31)
    (requires : ReqAmEintritt B.P g (world.lese Λ args.orte) (rufEnv g world Λ args env)) :
    let input := rufEnv g world Λ args env
    let bodyWorld := rufWelt B.P g world Λ args
    let waiting : RufRahmenG D := ⟨B.f, rho, s0, ⟨false, Γ, nach D g Λ, env,
      .wartetSonst (D.gruende g) err rest.alsBlock.2 (.abbruch (Λk := Λ) .leer)⟩⟩
    MatchedCallEntry B Lm j g thread (waiting :: stapel) allowed pc memory machine bodyWorld input := by
  intro input bodyWorld waiting
  have site := BodyFrame.randIR_bindCallElse_site boundary.1
  obtain ⟨fp, rp, K, Ks, ens, bodyPC, bodyMemory, ran, inFrame, post, body⟩ :=
    site.enter_checked_callee geometry depth capacity depthFits hp lowered address size requires
  obtain ⟨sourceAfter, sourceEntry, entered, agrees, callee⟩ :=
    randGL_bindCallElse_eintritt (P := B.P) (O := B.O) (passes := B.passes) boundary.2
  exact ⟨fp, rp, K, Ks, ens, bodyPC, bodyMemory, sourceAfter, sourceEntry, ran, entered, inFrame,
    post, BodyFrame.randIR_lese body (Signatur.anfang D (D.signatur g)) (B.P.requires g).orte,
    randGL_von_eintritt agrees callee⟩

/-- A reason answer also passed the entry contract. Failed entry contracts use the
    logic channel and cannot masquerade as a reason returned by the body. -/
theorem rufAt_why_req {P : Programm D} {O : Orakel D} {passes j : Nat} {g : D.Fn}
    {σ σ2 : World D} {ρ : Env D (D.params g)} {r : Fin (D.gruende g)}
    (h : rufAt P O passes (j + 1) g σ ρ = .why σ2 r) : ReqAmEintritt P g σ ρ :=
  Classical.byContradiction fun hn => by
    rw [rufAt_vorbed P O passes j g σ ρ hn] at h
    cases h

#print axioms BlockCallSite.eintritt

end Gabbro.Stage0.Senke.BildLauf
