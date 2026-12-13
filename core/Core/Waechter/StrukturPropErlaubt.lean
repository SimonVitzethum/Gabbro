module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Regel S allow-list of `(structure, field)` pairs whose Prop-valued field the review has tied to a
    model definition. Each entry carries a one-line justification naming the binding definition.
    A field with no such entry is reported by `strukturPropInfos`; a field that is really free
    (user input, open obligation) is never listed here.

    Only entries resolving to a structure and field of `core/` live here: the stale entries of
    the frozen model (structures that exist only in `grammatik/`) were removed, and
    `strukturPropErlaubtFehler` in `AussagenErweitert.lean` fails the build on any entry that
    stops resolving, so a future structure of the same name gets no inherited approval. -/
public meta def strukturPropErlaubt : Array (Name × Name) := #[
  -- Grammar: token grammar of `core/Core/Text/Grammar.lean` (structure at line 18).
  (`Gabbro.Core.Text.Grammar, `production),
  (`Gabbro.Core.Text.Grammar, `root),
  -- PrintedToken: fields of `core/Core/Text/Printing.lean` (structure at line 111), bound by `PrintedToken.unquoted`.
  (`Gabbro.Core.Text.PrintedToken, `headNotSpace),
  (`Gabbro.Core.Text.PrintedToken, `reads),
  (`Gabbro.Core.Text.PrintedToken, `separated),
  -- Syntax: fields of `core/Core/Text/Syntax.lean` (structure at line 11), bound by `Category.syntax`.
  (`Gabbro.Core.Text.Syntax, `reads),
  (`Gabbro.Core.Text.Syntax, `unique),
  -- UnquotedStart: `Prop` structure of `core/Core/Text/Printing.lean` (line 12), constructed by `UnquotedStart.ofCodepoint`.
  (`Gabbro.Core.Text.UnquotedStart, `nonchar),
  (`Gabbro.Core.Text.UnquotedStart, `nonslash),
  (`Gabbro.Core.Text.UnquotedStart, `nonspace),
  (`Gabbro.Core.Text.UnquotedStart, `nonstring),
  -- TextValue: `bound` of `core/Core/Ast/TextValue/Bytes.lean` (structure at line 14), bound by `TextValue.literal`.
  (`Gabbro.Core.Ast.TextValue, `bound),
  -- RegistryStatements: skeleton of `core/Core/Waechter/Registry.lean` (structure at line 22);
  -- the registry entries of the `Stmt` family bind every Prop field.
  (`Gabbro.Core.Waechter.RegistryStatements, `acceptanceRule),
  (`Gabbro.Core.Waechter.RegistryStatements, `idealRule),
  (`Gabbro.Core.Waechter.RegistryStatements, `implementationRule),
  (`Gabbro.Core.Waechter.RegistryStatements, `jointlySatisfiable),
  (`Gabbro.Core.Waechter.RegistryStatements, `preservation),
  (`Gabbro.Core.Waechter.RegistryStatements, `unitsAndCommutation)]

end Gabbro.Core.Waechter
