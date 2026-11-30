module

public import Core.Ast.Aggregate.TupleValueProofs
public import Core.Ast.Aggregate.TupleFieldProofs
public import Core.Ast.Aggregate.TupleBindProofs
public import Core.Ast.Aggregate.Types.TupleProofs
public import Core.Ast.Semantik.Kernregister

namespace Gabbro.Core.Ast.Surface

open Gabbro.Core.Text

end Gabbro.Core.Ast.Surface

namespace Gabbro.Core.Ast.Semantik

open Waechter

private theorem tupleValuePacket : TupleValueProofPacket :=
  ⟨Surface.tupleValue_inversion, Surface.tupleValue_suffix, Surface.tupleValue_derivation,
    tupleValue_parse, tupleValue_elaboriert, tupleValue_realisiert, tupleValue_annahme,
    tupleValue_ideal, tupleValue_einheit, tupleValue_impl, tupleValue_erhaltung,
    tupleValue_regelSicher, tupleValue_erfuellbar⟩

private theorem tupleFieldPacket : TupleFieldProofPacket :=
  ⟨Surface.TupleFieldInversion, Surface.TupleFieldSuffix, Surface.TupleFieldDerivation,
    TupleFieldParse, TupleFieldElaboriert, TupleFieldRealisiert, TupleFieldAnnahme,
    TupleFieldIdeal, TupleFieldEinheit, TupleFieldImpl, TupleFieldErhaltung,
    TupleFieldRegelSicher, TupleFieldErfuellbarAm⟩

private theorem tupleBindPacket : TupleBindProofPacket :=
  ⟨Surface.tupleBindInversion, Surface.tupleBind_suffix, Surface.tupleBind_derivation,
    tupleBind_parse, tupleBind_elaboriert, tupleBind_realisiert, tupleBind_annahme,
    tupleBind_ideal, tupleBind_einheit, tupleBind_impl, tupleBind_erhaltung,
    tupleBind_regelSicher, tupleBind_erfuellbar, tupleBind_locals⟩

private theorem tupleTypePacket : TupleTypeProofPacket :=
  ⟨Gabbro.Core.Ast.tupleType_inversion, Gabbro.Core.Ast.tupleType_suffix,
    Gabbro.Core.Ast.tupleType_derivation, Gabbro.Core.Ast.tupleType_index,
    Gabbro.Core.Ast.tupleType_syntax_erfuellbar, tupleType_parse, tupleType_elaboriert,
    tupleType_realisiert, tupleType_annahme, tupleType_ideal, tupleType_einheit,
    tupleType_impl, tupleType_erhaltung, tupleType_regelSicher, tupleType_erfuellbar⟩

public def tupleValueEntry :
    RegistryPacketEntry ``Expr.tupleValue (exprSchema ``Expr.tupleValue) TupleValueProofPacket where
  entry := by
    simp only [exprSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.surface tupleValue_parse tupleValue_elaboriert tupleValue_realisiert, tupleValue_annahme, tupleValue_ideal, tupleValue_einheit, fun scope => ⟨(tupleValue_ideal scope).1, tupleValue_impl scope⟩, tupleValue_erhaltung, tupleValue_erfuellbar⟩
  packetProof := tupleValuePacket

public def tupleFieldEntry :
    RegistryPacketEntry ``Expr.tupleField (exprSchema ``Expr.tupleField) TupleFieldProofPacket where
  entry := by
    simp only [exprSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.surface TupleFieldParse TupleFieldElaboriert TupleFieldRealisiert, TupleFieldAnnahme, TupleFieldIdeal, TupleFieldEinheit, fun scope => ⟨(TupleFieldIdeal scope).1, TupleFieldImpl scope⟩, TupleFieldErhaltung, TupleFieldErfuellbarAm⟩
  packetProof := tupleFieldPacket

public def tupleBindEntry :
    RegistryPacketEntry ``Stmt.tupleBind (stmtSchema ``Stmt.tupleBind) TupleBindProofPacket where
  entry := by
    simp only [stmtSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.surface tupleBind_parse tupleBind_elaboriert tupleBind_realisiert, tupleBind_annahme, tupleBind_ideal, tupleBind_einheit, fun scope => ⟨(tupleBind_ideal scope).1, tupleBind_impl scope⟩, tupleBind_erhaltung, tupleBind_erfuellbar⟩
  packetProof := tupleBindPacket

public def buildTupleEntry :
    RegistryPacketEntry ``Befehl.baueTupel (befehlSchema ``Befehl.baueTupel) TupleValueProofPacket where
  entry := by
    simp only [befehlSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.core ⟨aus_elaborierung, fun scope => (tupleValue_ideal scope).1⟩, tupleValue_annahme, tupleValue_ideal, tupleValue_einheit, fun scope => ⟨(tupleValue_ideal scope).1, tupleValue_impl scope⟩, tupleValue_erhaltung, tupleValue_erfuellbar⟩
  packetProof := tupleValuePacket

public def liesTupleFieldEntry :
    RegistryPacketEntry ``Befehl.liesTupelfeld (befehlSchema ``Befehl.liesTupelfeld) TupleFieldProofPacket where
  entry := by
    simp only [befehlSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.core ⟨aus_elaborierung, fun scope => (TupleFieldIdeal scope).1⟩, TupleFieldAnnahme, TupleFieldIdeal, TupleFieldEinheit, fun scope => ⟨(TupleFieldIdeal scope).1, TupleFieldImpl scope⟩, TupleFieldErhaltung, TupleFieldErfuellbarAm⟩
  packetProof := tupleFieldPacket

public def bindeTupleEntry :
    RegistryPacketEntry ``Befehl.bindeTupel (befehlSchema ``Befehl.bindeTupel) TupleBindProofPacket where
  entry := by
    simp only [befehlSchema, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
    exact ⟨.core ⟨aus_elaborierung, fun ctx => (tupleBind_ideal ctx).1⟩, tupleBind_annahme, tupleBind_ideal, tupleBind_einheit, fun scope => ⟨(tupleBind_ideal scope).1, tupleBind_impl scope⟩, tupleBind_erhaltung, tupleBind_erfuellbar⟩
  packetProof := tupleBindPacket

public theorem tupleTypeEntry : RegistryPacketProof ``WrittenType.tuple TupleTypeProofPacket :=
  ⟨tupleTypePacket⟩

end Gabbro.Core.Ast.Semantik
