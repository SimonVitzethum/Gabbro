module

public import Stage0.Senke.Spez
public import Stage0.Senke.Welt.Spans.IdleValue
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSperre.Teil1

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR

variable {D : Deklaration}

private theorem AgreeW.liftIdle {L : Lay D} {fp : Runner.W} {lo K : Nat} {before after : Runner.Mem}
    (agrees : AgreeW L fp lo K before after) : AgreeW L.withIdle fp lo K before after :=
  ⟨agrees.rd, agrees.wr, agrees.b, agrees.sync⟩

/-- A real callee's proved protocol applies to the GX call with the
    translated source world and the same physical arguments, header
    and installed code. -/
theorem FunSpec.run_withIdle [Kern]
    {L : Lay D} {A : D.Fn → Nat} {C : D.Fn → List II}
    {R : ∀ f : D.Fn, World D → Env D (D.params f) → RufAusgang f}
    {R' : ∀ f : D.mitRuhe.Fn, World D.mitRuhe → Env D.mitRuhe (D.mitRuhe.params f) → RufAusgang f}
    {dv : Runner.W} {cap : Nat} (spec : FunSpec L A C R dv cap) (transport : RufRu R R')
    (f : D.Fn) {memory : Runner.Mem} {fp rp caller : Runner.W} {K slots : Nat}
    {world : World D.mitRuhe} {args : Env D.mitRuhe (D.mitRuhe.params (some f))} {held : List D.Lock}
    (capacity : cap ≤ slots) (inside : WIn L fp slots K) (small : K < 2 ^ 31)
    (frame : FrameOK memory fp K) (code : PCode memory A C fp K)
    (ret : memory.rd64 (slot fp (BitVec.ofNat 64 0)) = some rp)
    (callerFrame : memory.rd64 (slot fp (BitVec.ofNat 64 1)) = some caller)
    (depth : memory.rd64 (slot fp (BitVec.ofNat 64 2)) = some dv)
    (params : EnvAt L.withIdle memory fp args)
    (stored : WeltAt memory L.withIdle world)
    (tickets : TicketSync memory L fp slots held)
    (holds : HeldIn held (Signatur.anfang D (D.signatur f)) (D.signatur f).boden) :
    let start : T := ⟨BitVec.ofNat 64 (A f), fp⟩
    let fn : D.mitRuhe.Fn := some f
    let base := FB + contextWords (D.mitRuhe.params fn)
    let words := returnWords (D.mitRuhe.erg fn) (D.mitRuhe.gruende fn)
    match R' fn world args with
    | .ok next value => ∃ finish, Star start memory ⟨rp, caller⟩ finish ∧
        AgreeW L.withIdle fp 2 K memory finish ∧
        (ResultAt L.withIdle finish fp base (D.mitRuhe.erg fn) value ∧ ReturnMirror finish fp base ∧
          ReturnFlag finish fp (contextWords (D.mitRuhe.params fn)) true words) ∧
        WeltAt finish L.withIdle next
    | .logik error => Stops start memory (logikCode error)
    | .hardware error => Stops start memory (hwCode error)
    | .why next reason => RetWhy L.withIdle fn fp K rp caller start memory next reason := by
  dsimp only
  let sourceWorld := worldZ world
  let sourceArgs := envZ (D := D) (Γ := D.params f) args
  have worldBack : worldR sourceWorld = world := worldR_worldZ world
  have argsBack : envR sourceArgs = args := envR_envZ (Γ := D.params f) args
  have outcome : R' (some f) world args = rufR (R f sourceWorld sourceArgs) := by
    calc
      _ = R' (some f) (worldR sourceWorld) args := congrArg (fun w => R' (some f) w args) worldBack.symm
      _ = R' (some f) (worldR sourceWorld) (envR sourceArgs) :=
        congrArg (R' (some f) (worldR sourceWorld)) argsBack.symm
      _ = _ := transport f sourceWorld sourceArgs
  rw [← argsBack] at params
  rw [← worldBack] at stored
  rw [outcome]
  have executed := spec.run f memory fp K slots rp caller sourceWorld sourceArgs held capacity inside small frame code
    ret callerFrame depth params.ofWithIdle (WeltAt.withIdle_iff.mp stored) tickets holds
  have paramWords : contextWords (D.mitRuhe.params (some f)) = contextWords (D.params f) :=
    contextWords_mapNumbers (· + 1) id _
  have resultWords : returnWords (D.mitRuhe.erg (some f)) (D.mitRuhe.gruende (some f)) =
      returnWords (D.erg f) (D.gruende f) := returnWords_mapNumbers (· + 1) id _ _
  cases result : R f sourceWorld sourceArgs with
  | ok next value =>
    rw [result] at executed
    obtain ⟨finish, ran, effect, ⟨storedValue, mirror, flag⟩, nextWorld⟩ := executed
    refine ⟨finish, ran, effect.liftIdle, ⟨?_, ?_, ?_⟩, WeltAt.withIdle_iff.mpr nextWorld⟩
    · rw [paramWords]
      exact storedValue.withIdle
    · rwa [paramWords]
    · rwa [paramWords, resultWords]
  | logik error =>
    rw [result] at executed
    cases error <;> exact executed
  | hardware error =>
    rw [result] at executed
    cases error <;> exact executed
  | why next reason =>
    rw [result] at executed
    obtain ⟨finish, ran, effect, storedValue, mirror, flag, nextWorld⟩ := executed
    refine ⟨finish, ran, effect.liftIdle, ?_, ?_, ?_, WeltAt.withIdle_iff.mpr nextWorld⟩
    · rw [paramWords]
      exact storedValue.withIdle
    · rwa [paramWords]
    · rwa [paramWords, resultWords]

end Gabbro.Stage0.Senke
