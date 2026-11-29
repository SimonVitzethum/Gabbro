/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/RufZielHatKern.lean
  Subject:   An admitted unit's emitted call instructions name synchronous
             declarations, and every such declaration has a function kernel.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufeHerkunft

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The call sites contributed by one declaration. -/
private def deklSites : Decl before after → List CallSite
  | .function _ _ _ _ _ _ body _ _ _ => body.callSites
  | .asyncFunction args => args.1.body.callSites
  | _ => []

private theorem deklSites_sub {before after} (d : Decl before after) :
    ∀ site ∈ deklSites d, site ∈ (UnitBody.step d (UnitBody.done : UnitBody after after)).callSites := by
  intro site mem
  cases d <;> simp only [deklSites, UnitBody.callSites] at mem ⊢
  all_goals try exact List.mem_append_left _ mem

private theorem functionCodeRufe {result scope} (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) (sites : List CallSite)
    (sub : ∀ site ∈ body.callSites, site ∈ sites) :
    RufeAusQuelle (functionCode result measure body).code sites := by
  change RufeAusQuelle ((measurePrologue measure).code ++ (bracedBlock body).code ++
    [Befehl.rueckVoid]) sites
  rw [RufeAusQuelle.append_iff, RufeAusQuelle.append_iff]
  refine ⟨?_, RufeAusQuelle.mono sub (braced_rufe_herkunft body), ?_⟩
  · cases measure with
    | none => exact RufeAusQuelle.nil sites
    | some m =>
        change RufeAusQuelle ((expr 0 m.expression).code ++ [Befehl.pruefeMass 0]) sites
        rw [RufeAusQuelle.append_iff]
        exact ⟨ausdruck_keinRufe 0 m.expression sites,
          RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)⟩
  · exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)

private theorem asyncPrologue_keinRufe (name : Identifier) (params : List (Ty .value)) (slot : Nat) :
    ∀ b ∈ asyncPollPrologue name params slot, ∀ n a bi, b ≠ Befehl.rufe n a bi := by
  intro b mem
  simp only [asyncPollPrologue, AsyncColdCall.pollCode, AsyncFrameLayout.clearDispatch,
    List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals intro n a bi h; cases h

private theorem asyncFragmentRufe (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat)
    (effects : Option (List CarrierEffect)) (body : Fragment) (sites : List CallSite)
    (hbody : RufeAusQuelle body.code sites) :
    RufeAusQuelle (asyncFunctionFragment name params result globals effects body).code sites := by
  change RufeAusQuelle ([asyncFunctionHeader name params result globals effects
      (asyncPollBody name params body)] ++
    ([Befehl.lesen 0 0, Befehl.blockEnde 1] ++ asyncPollPrologue name params 0 ++
      body.code)) sites
  rw [RufeAusQuelle.append_iff, RufeAusQuelle.append_iff, RufeAusQuelle.append_iff]
  exact ⟨RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites),
    RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites),
    RufeAusQuelle.vonListe (asyncPrologue_keinRufe name params 0), hbody⟩

private theorem declRufe {before after} (d : Decl before after) (sites : List CallSite)
    (sub : ∀ site ∈ deklSites d, site ∈ sites) : RufeAusQuelle (decl d).code sites := by
  cases d with
  | constant name written _ value _ _ =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.anhaengen_code, Fragment.einzel_code,
        RufeAusQuelle.append_iff]
      exact ⟨ausdruck_keinRufe 0 value sites,
        RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)⟩
  | function name ordinary parameters result valid measure body distinct returns effects =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.anhaengen_code, Fragment.einzel_code]
      exact RufeAusQuelle.append_iff.mpr
        ⟨RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites),
          functionCodeRufe measure body sites sub⟩
  | record exported name fields valid distinct =>
      simp only [decl, deklSites, UnitBody.callSites]
      exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  | tagged name first tail _ _ =>
      exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  | table item =>
      exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  | effectGroup item =>
      exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  | environment name abi row _ =>
      exact RufeAusQuelle.einfach (by intro n a bi h; cases h) (sites := sites)
  | asyncFunction args =>
      simp only [decl, deklSites, UnitBody.callSites, Fragment.mitScope_code]
      exact asyncFragmentRufe args.1.name
        (args.1.parameters.map fun p => (Parameter.written p).type)
        (writtenResult args.1.result) (before.length) (declaredEffects args.1.effects)
        (functionCode args.1.result none args.1.body) sites
        (functionCodeRufe none args.1.body sites sub)

private theorem unitBodyRufe {before after} (body : UnitBody before after) :
    RufeAusQuelle (unitBody body).code body.callSites := by
  induction body with
  | done => simp only [unitBody, Fragment.leer, UnitBody.callSites]; exact RufeAusQuelle.nil []
  | step first rest ih =>
      simp only [unitBody, Fragment.anhaengen_code, UnitBody.callSites, RufeAusQuelle.append_iff]
      exact ⟨declRufe first _ (by intro site mem; exact List.mem_append_left _ mem),
        RufeAusQuelle.mono (by intro x mem; exact List.mem_append_right _ mem) ih⟩

private theorem programmRufe (u : Ast.Unit) :
    RufeAusQuelle (programm u).code u.2.callSites := by
  simp only [programm, Fragment.anhaengen_code, Fragment.einzel_code, RufeAusQuelle.append_iff]
  exact ⟨unitBodyRufe u.2, RufeAusQuelle.nil u.2.callSites⟩

mutual

private theorem siteZiel_gewöhnlich {result before after}
    (tree : Stmt result before after) :
    ∀ site ∈ tree.callSites, site.destination = .discard ∨ ∃ ty, site.destination = .value ty := by
  intro site mem
  cases tree with
  | directCall call =>
      simp only [Stmt.callSites, List.mem_singleton] at mem
      subst site
      exact Or.inl rfl
  | bindDirect name ordinary written valid call =>
      simp only [Stmt.callSites, List.mem_singleton] at mem
      subst site
      exact Or.inr ⟨written.type, rfl⟩
  | ite condition yes no =>
      simp only [Stmt.callSites, List.mem_append] at mem
      rcases mem with mem | mem
      · exact blockZiel_gewöhnlich yes site mem
      · exact blockZiel_gewöhnlich no site mem
  | variantMatch value arms =>
      simpa only [Stmt.callSites] using armsZiel_gewöhnlich arms site mem
  | whileBounded condition bound static nonneg overflow body =>
      simpa only [Stmt.callSites] using bracedZiel_gewöhnlich body site mem
  | forRange name ordinary lo hi static overflow body =>
      simpa only [Stmt.callSites] using bracedZiel_gewöhnlich body site mem
  | forever body =>
      simpa only [Stmt.callSites] using bracedZiel_gewöhnlich body site mem
  | _ => simp only [Stmt.callSites] at mem; cases mem

private theorem blockZiel_gewöhnlich {result before after}
    (tree : Block result before after) :
    ∀ site ∈ tree.callSites, site.destination = .discard ∨ ∃ ty, site.destination = .value ty := by
  intro site mem
  cases tree with
  | done => simp only [Block.callSites] at mem; cases mem
  | step first rest =>
      simp only [Block.callSites, List.mem_append] at mem
      rcases mem with mem | mem
      · exact siteZiel_gewöhnlich first site mem
      · exact blockZiel_gewöhnlich rest site mem

private theorem bracedZiel_gewöhnlich {result before}
    (tree : BracedBlock result before) :
    ∀ site ∈ tree.callSites, site.destination = .discard ∨ ∃ ty, site.destination = .value ty := by
  intro site mem
  cases tree with
  | braces body => simpa only [BracedBlock.callSites] using bracedZiel_gewöhnlich body site mem

private theorem armsZiel_gewöhnlich {result scope allowed labels payloads}
    (tree : VariantArms result scope allowed labels payloads) :
    ∀ site ∈ tree.callSites, site.destination = .discard ∨ ∃ ty, site.destination = .value ty := by
  intro site mem
  cases tree with
  | done => simp only [VariantArms.callSites] at mem; cases mem
  | nullary label caseName body rest =>
      simp only [VariantArms.callSites, List.mem_append] at mem
      rcases mem with mem | mem
      · exact bracedZiel_gewöhnlich body site mem
      · exact armsZiel_gewöhnlich rest site mem
  | payload label binder ordinary body rest =>
      simp only [VariantArms.callSites, List.mem_append] at mem
      rcases mem with mem | mem
      · exact bracedZiel_gewöhnlich body site mem
      · exact armsZiel_gewöhnlich rest site mem
  | wildcard body labels handler =>
      simpa only [VariantArms.callSites] using bracedZiel_gewöhnlich body site mem
termination_by
  siteZiel_gewöhnlich tree => tree
  blockZiel_gewöhnlich tree => tree
  bracedZiel_gewöhnlich tree => tree
  armsZiel_gewöhnlich tree => tree
end

private theorem unitBodyZiel_gewöhnlich {before after} (body : UnitBody before after)
    {site} (mem : site ∈ body.callSites) :
    site.destination = .discard ∨ ∃ ty, site.destination = .value ty := by
  induction body with
  | done => simp only [UnitBody.callSites] at mem; cases mem
  | step first rest ih =>
      cases first with
      | function name ordinary params result valid decreases body distinct returns effects =>
          simp only [UnitBody.callSites, List.mem_append] at mem
          rcases mem with mem | mem
          · exact bracedZiel_gewöhnlich body site mem
          · exact ih mem
      | asyncFunction args =>
          simp only [UnitBody.callSites, List.mem_append] at mem
          rcases mem with mem | mem
          · exact bracedZiel_gewöhnlich args.1.body site mem
          · exact ih mem
      | _ => simpa only [UnitBody.callSites] using ih mem

end Gabbro.Core.Beobachtung
