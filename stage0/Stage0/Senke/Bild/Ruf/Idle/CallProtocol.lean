module

public import Stage0.Senke.Spez
public import Stage0.Senke.Welt.Spans.IdleValue
import Grammatik.Nebenlaeufigkeit.Sperren.Ruhe.MitRuheSperre.Teil1

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR

variable {D : Deklaration}

/-- An indirect call at a translated signature points to a real
    function. Only signature zero belongs to the synthetic idle entry. -/
theorem idle_pointer_ne_none {n : Nat} (pointer : Wert D.mitRuhe (.fnptr (n + 1))) :
    pointer.1 ≠ none := by
  obtain ⟨target, typed⟩ := pointer
  intro idle
  change target = none at idle
  subst target
  change passtM D none (n + 1) = true at typed
  simp only [passtM, Nat.succ_ne_zero, decide_false, Bool.false_eq_true] at typed

theorem FunSpecAt.of_real_target [Kern]
    {L : Lay D.mitRuhe} {A : D.mitRuhe.Fn → Nat} {C : D.mitRuhe.Fn → List II}
    {R : ∀ f : D.mitRuhe.Fn, World D.mitRuhe → Env D.mitRuhe (D.mitRuhe.params f) → RufAusgang f}
    {dv : Runner.W} {cap : Nat} (real : ∀ f : D.Fn, FunSpecAt L A C R dv cap (some f))
    {target : D.mitRuhe.Fn} (present : target ≠ none) : FunSpecAt L A C R dv cap target := by
  cases target with
  | none => exact (present rfl).elim
  | some f => exact real f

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
    (geometry : LayIn L) (separation : LayDis L) (f : D.Fn) :
    FunSpecAt L.withIdle (fun g => g.elim 0 A) (fun g => g.elim [] C) R' dv cap (some f) := by
  intro memory fp K slots rp caller world args held capacity inside small frame code
    ret callerFrame depth params stored tickets holds
  have sourceInside : WIn L fp slots K := ⟨geometry, separation, inside.top, inside.ord, inside.ks⟩
  have sourceCode : PCode memory A C fp K := fun g => code (some g)
  have sourceTickets : TicketSync memory L fp slots held :=
    ⟨tickets.sb31, tickets.st, tickets.st31, tickets.lo, tickets.room, tickets.band, tickets.lay,
      tickets.sye, tickets.dis, tickets.wr, tickets.zust⟩
  have sourceHolds : HeldIn (D := D) held (Signatur.anfang D (D.signatur f)) (D.signatur f).boden := by
    intro lock member
    rcases holds lock member with static | ranked
    · apply Or.inl
      apply held_mem_map.mp
      rw [anfang_map]
      exact static
    · exact Or.inr ranked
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
  have executed := spec.run f memory fp K slots rp caller sourceWorld sourceArgs held capacity sourceInside small
    frame sourceCode ret callerFrame depth params.ofWithIdle (WeltAt.withIdle_iff.mp stored) sourceTickets sourceHolds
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
