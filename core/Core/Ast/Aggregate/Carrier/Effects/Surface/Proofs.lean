module

public import Core.Ast.Aggregate.Carrier.Effects.Surface.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.SurfaceEffect

open Gabbro.Core.Text Katalog

theorem surfaceEffect_print : SurfaceEffectPrintAussage := by
  intro form tree
  exact seffekt_production_print tree

theorem surfaceEffect_sound : SurfaceEffectSoundAussage := by
  intro form tree scope
  cases tree with
  | reads place =>
      cases hp : scope.place place with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | writes place =>
      cases hp : scope.place place with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | locks place shared =>
      cases hp : scope.place place with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i =>
          simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct,
            true_and, and_self]
  | masks name =>
      cases hp : scope.place name with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | allocs region =>
      cases hp : scope.place region with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | takes place =>
      cases hp : scope.place place with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | posts place =>
      cases hp : scope.place place with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | loops => simp only [resolveSurfaceEffect, SurfaceEffectDuty.correct]
  | pure => simp only [resolveSurfaceEffect, SurfaceEffectDuty.correct]
  | param name =>
      cases hp : scope.group name with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | instanceEffects name =>
      cases hp : scope.group name with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | borrows mark =>
      cases hp : scope.mark mark with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | moves mark =>
      cases hp : scope.mark mark with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]
  | mints mark =>
      cases hp : scope.mark mark with
      | none => simp only [resolveSurfaceEffect, hp, Option.map_none]
      | some i => simp only [resolveSurfaceEffect, hp, Option.map_some, SurfaceEffectDuty.correct]

private def sampleName : Identifier :=
  ⟨['x'], 'x', [], rfl, Or.inl (Or.inl (by decide)),
    fun _ member => (List.not_mem_nil member).elim⟩

private def sampleScope : SurfaceEffectScope :=
  { places := [sampleName.val], groups := [sampleName.val], marks := [sampleName.val] }

private theorem sample_place : sampleScope.place sampleName = some 0 := by
  simp only [SurfaceEffectScope.place, sampleScope, List.idxOf?_cons, beq_self_eq_true, if_true]

private theorem sample_group : sampleScope.group sampleName = some 0 := by
  simp only [SurfaceEffectScope.group, sampleScope, List.idxOf?_cons, beq_self_eq_true, if_true]

private theorem sample_mark : sampleScope.mark sampleName = some 0 := by
  simp only [SurfaceEffectScope.mark, sampleScope, List.idxOf?_cons, beq_self_eq_true, if_true]

theorem surfaceEffect_erfuellbar : SurfaceEffectErfuellbarAussage := by
  intro form
  cases form with
  | reads =>
      refine ⟨.reads sampleName, sampleScope, .readPlace 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | writes =>
      refine ⟨.writes sampleName, sampleScope, .writePlace 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | locks =>
      refine ⟨.locks sampleName true, sampleScope, .holdLock 0 true, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place, true_and, and_self]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | masks =>
      refine ⟨.masks sampleName, sampleScope, .interruptMask 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | allocs =>
      refine ⟨.allocs sampleName, sampleScope, .allocate 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | takes =>
      refine ⟨.takes sampleName, sampleScope, .takeAuthority 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | posts =>
      refine ⟨.posts sampleName, sampleScope, .publish 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_place]
      · simp only [resolveSurfaceEffect, sample_place, Option.map_some]
  | loops =>
      refine ⟨.loops, sampleScope, .loop, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct]
      · rfl
  | pure =>
      refine ⟨.pure, sampleScope, .noEffect, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct]
      · rfl
  | param =>
      refine ⟨.param sampleName, sampleScope, .effectParameter 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_group]
      · simp only [resolveSurfaceEffect, sample_group, Option.map_some]
  | instanceEffects =>
      refine ⟨.instanceEffects sampleName, sampleScope, .instanceEffects 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_group]
      · simp only [resolveSurfaceEffect, sample_group, Option.map_some]
  | borrows =>
      refine ⟨.borrows sampleName, sampleScope, .loanMark 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_mark]
      · simp only [resolveSurfaceEffect, sample_mark, Option.map_some]
  | moves =>
      refine ⟨.moves sampleName, sampleScope, .moveMark 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_mark]
      · simp only [resolveSurfaceEffect, sample_mark, Option.map_some]
  | mints =>
      refine ⟨.mints sampleName, sampleScope, .mintMark 0, ?_, ?_⟩
      · simp only [SurfaceEffectDuty.correct, sample_mark]
      · simp only [resolveSurfaceEffect, sample_mark, Option.map_some]

end Gabbro.Core.Ast.SurfaceEffect
