module

public import Core.Ast.LowLevel.Exec.World.Proofs.Sat
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Waechter

private theorem worldDerivesSymbols {form : WorldForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : WorldTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem worldDerivesTerminals {form : WorldForm} {tree : WorldTree form}
    (ts : List LocatedToken) (prod : tree.production (ts.map LocatedToken.value)) :
    Derives (tokenGrammar (fun tokens (t : WorldTree form) => t.production tokens)) tree ts := by
  refine Derives.production (symbols := ts.map Symbol.terminal) ?_ ?_
  · exact ⟨ts, rfl, prod⟩
  · exact worldDerivesSymbols ts

private theorem worldParseOf {form : WorldForm} {text : RawText} {tree : WorldTree form}
    {pieces : List Piece} (lex : Lexed text pieces)
    (prod : tree.production (canonicalTokens pieces)) : WorldParse text tree := by
  refine ⟨True.intro, pieces, lex, ?_⟩
  exact worldDerivesTerminals (semanticTokens pieces) prod

private theorem worldTreeParsePrint {form : WorldForm} (tree : WorldTree form)
    (prod : tree.production (tree.printPieces.map PrintedToken.value)) :
    WorldParse tree.print tree := by
  obtain ⟨pieces, lex, aligned⟩ := PrintedToken.renderLexed 0 tree.printPieces
  apply worldParseOf (text := tree.print) (tree := tree) lex
  rw [aligned]
  exact prod

theorem worldSyntaxProof : WorldSyntaxAussage := by
  intro form tree
  refine ⟨rfl, ?_⟩
  exact worldTreeParsePrint tree rfl

theorem worldOriginProof : WorldOriginAussage := by
  intro form tree
  rfl

theorem worldMeaningProof : WorldMeaningAussage := by
  intro form tree s result
  exact worldEvaluate_iff_spec tree s result

theorem worldTotalProof : WorldTotalAussage := by
  intro form tree s
  cases h : worldEvaluate tree s with
  | none =>
      right
      refine ⟨rfl, ?_⟩
      rintro ⟨result, hres⟩
      have evaluated : worldEvaluate tree s = some result := hres.1
      rw [h] at evaluated
      cases evaluated
  | some result =>
      left
      exact ⟨result, rfl, (worldEvaluate_iff_spec tree s result).1 h⟩

theorem worldDecisionProof : WorldDecisionAussage := by
  intro form tree s
  unfold worldDecides
  constructor
  · intro h
    cases result : worldEvaluate tree s with
    | none =>
        rw [result] at h
        simp only [Option.isSome_none, Bool.false_eq_true] at h
    | some value =>
        exact ⟨value, (worldEvaluate_iff_spec tree s value).mp result⟩
  · rintro ⟨result, specified⟩
    have evaluated : worldEvaluate tree s = some result := (worldEvaluate_iff_spec tree s result).mpr specified
    rw [evaluated]
    rfl

theorem worldEffectProof : WorldEffectAussage := by
  intro form tree s
  exact worldApply_effect tree s

theorem worldPurityProof : WorldPurityAussage := by
  refine ⟨worldEffectProof, ?_⟩
  intro form tree s
  exact worldApply_preserves tree s

theorem worldElseProof : WorldElseAussage := by
  intro form tree s
  exact worldApply_else tree s

theorem worldIsolationProof : WorldIsolationAussage := by
  intro region world otherwise s span h
  exact world_protect_isolated region world otherwise s span h

theorem worldAussageProof : WorldAussage := by
  refine ⟨worldSyntaxProof, worldOriginProof, worldMeaningProof, worldTotalProof,
    worldPurityProof, worldElseProof, worldDecisionProof, worldIsolationProof,
    worldSatisfiable⟩

def worldEntry (constructor : Lean.Name) : RegistryEntry constructor (worldSchema constructor) :=
  ⟨OriginProofs.surface worldSyntaxProof worldOriginProof worldOriginProof,
    ⟨worldDecisionProof, worldIsolationProof⟩,
    ⟨worldMeaningProof, worldTotalProof⟩,
    worldElseProof,
    ⟨worldPurityProof, worldElseProof⟩,
    ⟨worldPurityProof, worldElseProof⟩,
    worldSatisfiable⟩

def monitorStateEntry : RegistryEntry ``WorldTree.monitorState (worldSchema ``WorldTree.monitorState) :=
  worldEntry ``WorldTree.monitorState

def monitorCallEntry : RegistryEntry ``WorldTree.monitorCall (worldSchema ``WorldTree.monitorCall) :=
  worldEntry ``WorldTree.monitorCall

def returnToWorldEntry : RegistryEntry ``WorldTree.returnToWorld
    (worldSchema ``WorldTree.returnToWorld) := worldEntry ``WorldTree.returnToWorld

def resumeWorldEntry : RegistryEntry ``WorldTree.resumeWorld (worldSchema ``WorldTree.resumeWorld) :=
  worldEntry ``WorldTree.resumeWorld

def protectPhysicalEntry : RegistryEntry ``WorldTree.protectPhysical
    (worldSchema ``WorldTree.protectPhysical) := worldEntry ``WorldTree.protectPhysical

def provideEnvironmentEntry : RegistryEntry ``WorldTree.provideEnvironment
    (worldSchema ``WorldTree.provideEnvironment) := worldEntry ``WorldTree.provideEnvironment

end Gabbro.Core.Ast.LowLevel
