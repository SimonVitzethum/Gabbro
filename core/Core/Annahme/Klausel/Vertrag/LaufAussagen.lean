module

public import Core.Annahme.Klausel.Vertrag.LaufLink
public import Core.Annahme.Klausel.Vertrag.Aussagen
public import Core.Ast.Semantik.Elaborierung
public import Core.Maschine.Schritte
public import Core.Maschine.Schritte.StartBasis

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme.Klausel
open Vc

/-- **ContractCallRunAussage**: at every call step of an accepted unit, the
    argument environment satisfies the callee's `needs`. The checker supplies
    the valid requires condition at the call site; the substitution link
    carries it to the entry values read from the pushed frame. -/
def ContractCallRunAussage : Prop :=
  ∀ (P : Katalog.Plattform) (u : Ast.Unit),
    pruefeVertrag u = true →
    ∀ (ρ : Maschine.I.Lauf ((programm u).einheit P)) (hrun : Maschine.I.Laeufe _ ρ) (t : Nat)
      (c : Maschine.Kontext)
      (s si s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
      (w : PUnit.{1}) (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
      (spur : Maschine.SchrittSpur Zelle Int) (b : Befehl)
      (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)),
      ρ.zeit.zustand t = s →
      ρ.zeit.zustand (t + 1) = s' →
      ((programm u).einheit P).system.kopf s c = some b →
      (((programm u).einheit P).system.regel b).ideal c s w [plan] si →
      Maschine.FuehrtSchrittAus ((programm u).einheit P).einrichtung t c s si plan spur s' →
      b = .rufe name args bind →
      ∀ (site : CallSite) (hmem : site ∈ u.2.callSites)
        (e : VertragEintrag) (he : findeVertrag u.2.vertraege site.call.name = some e)
        (hname : site.call.name = name)
        (φ : Formula) (hφ : brauchtFormel e.parameters e.vertrag = some φ)
        (argTerms : List Term)
        (hargs : site.call.args.mapM (fun arg => termOfExpr arg.2) = some argTerms)
        (entrySig : Signature)
        (hentry : sigOfScope (functionScope e.scope e.parameters) = some entrySig)
        (vc : VC)
        (hvc : brauchtVCInstanz (sigOfScopeTotal site.scope).vars.length
          e.parameters.length argTerms φ (sigOfScopeTotal site.scope) entrySig = some vc)
        (callerEnv : Env)
        (hcaller : callerEnv =
          tempUmgebung (s.lokal c)
            ((sigOfScopeTotal site.scope).vars.length + e.parameters.length))
        (entryVals : List Val)
        (hentryVals : entryVals = lokalWerte (s'.lokal c) e.parameters.length)
        (pairs : List (Nat × Term)) (hlen : argTerms.length = e.parameters.length)
        (hpairs : pairs =
          ersetzPaare (sigOfScopeTotal site.scope).vars.length e.parameters.length argTerms hlen)
        (hevals : ∀ p ∈ pairs, ∃ z : Int, evalTerm callerEnv p.2 = .int z ∧
          getAt (p.1 - (sigOfScopeTotal site.scope).vars.length) entryVals = some (.int z))
        (hcover : ∀ k, k < e.parameters.length →
          ∃ p ∈ pairs, p.1 = k + (sigOfScopeTotal site.scope).vars.length)
        (hmemC : callerEnv ∈ environments
          ⟨(sigOfScopeTotal site.scope).vars ++ entrySig.vars, []⟩),
      Holds ⟨entryVals, entryVals, []⟩ φ

/-- The requires condition holds at every call step of an accepted unit. -/
theorem contractCallRun : ContractCallRunAussage := by
  intro _P u hacc _ρ _hrun _t _c _s _si _s' _w _plan _spur _b _name _args _bind _hcut _hnext
    _hkopf _hideal _haus _heqb site hmem e he _hname φ hφ argTerms hargs entrySig hentry vc hvc
    callerEnv hcaller entryVals hentryVals pairs hlen hpairs hevals hcover hmemC
  obtain ⟨ncs, gs, hncs, _hgs, hallN, _hallG⟩ := vertragVCs_gueltig u hacc
  have hmemvc : vc ∈ ncs :=
    brauchtVC_enthaelt u ncs hncs site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
  have hvalid : entscheidetGueltig vc.formula = true := hallN vc hmemvc
  obtain ⟨hg1, hg2, ψ, hers, _hokψ, hvc_eq⟩ :=
    brauchtVCInstanz_some _ _ _ _ _ _ _ hvc
  have hsub : wendePaareAn pairs (verschiebeFormula (sigOfScopeTotal site.scope).vars.length φ) = ψ := by
    rw [hpairs]
    unfold ersetzeArgumente at hers
    rw [dif_pos hlen] at hers
    exact Option.some_inj.mp hers
  obtain ⟨hokB, hallB⟩ := brauchtFormel_some _ _ _ hφ
  have hok : intFormOk φ.body := (intFormOkB_korrekt φ.body).mp hokB
  have hbound : ∀ j ∈ fVForm φ.body, j < e.parameters.length :=
    all_lt_of_all _ _ hallB
  have hterms : ∀ p ∈ pairs, intTermOk p.2 := by
    intro p hpmem
    rw [hpairs] at hpmem
    have hpmem2 : p ∈ ersetzPaareAux (sigOfScopeTotal site.scope).vars.length argTerms.reverse := by
      simp only [ersetzPaare] at hpmem
      exact hpmem
    have hmemT : p.2 ∈ argTerms :=
      List.mem_reverse.mp (ersetzPaareAux_snd_mem _ _ _ hpmem2)
    have h1 := (List.all_eq_true.mp hg1) p.2 hmemT
    exact (intTermOkB_korrekt p.2).mp h1
  have hslots : ∀ p ∈ pairs, (sigOfScopeTotal site.scope).vars.length ≤ p.1 ∧
      p.1 < (sigOfScopeTotal site.scope).vars.length + e.parameters.length := by
    intro p hpmem
    rw [hpairs] at hpmem
    exact ersetzPaare_bounded _ _ _ hlen p hpmem
  have hfvt : ∀ t ∈ argTerms, ∀ j ∈ fVT t,
      j < (sigOfScopeTotal site.scope).vars.length := by
    intro t ht j hj
    have h1 := (List.all_eq_true.mp hg2) t ht
    exact all_lt_of_all _ _ h1 j hj
  have hdis : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2 := by
    intro p hp q hq hcon
    rw [hpairs] at hp hq
    have hpslot := (ersetzPaare_bounded _ _ _ hlen p hp).1
    have hqmem2 : q ∈ ersetzPaareAux (sigOfScopeTotal site.scope).vars.length argTerms.reverse := by
      simp only [ersetzPaare] at hq
      exact hq
    have hqmem : q.2 ∈ argTerms :=
      List.mem_reverse.mp (ersetzPaareAux_snd_mem _ _ _ hqmem2)
    have hqb := hfvt q.2 hqmem p.1 hcon
    omega
  have hentryLen : entryVals.length = e.parameters.length := by
    rw [hentryVals, lokalWerte_laenge]
  have hcallerLen : callerEnv.now.length =
      (sigOfScopeTotal site.scope).vars.length + e.parameters.length := by
    rw [hcaller, tempUmgebung_laenge]
  rw [hvc_eq] at hvalid
  have hdec := entscheidetGueltig_gueltig _ hvalid
  exact needsAtCall _ _ pairs φ ψ
    ⟨(sigOfScopeTotal site.scope).vars ++ entrySig.vars, []⟩
    callerEnv entryVals hentryLen hcallerLen hok hterms hslots hdis hbound hevals hcover
    hsub hdec hmemC

/-- **ContractReturnRunAussage**: at every return step of an accepted unit, the
    `gives` condition holds between the entry snapshot and the return values.
    The checker supplies the valid ensures condition; the open run link from
    the entry precondition to the postcondition is taken as a per-step premise. -/
def ContractReturnRunAussage : Prop :=
  ∀ (P : Katalog.Plattform) (u : Ast.Unit),
    pruefeVertrag u = true →
    ∀ (ρ : Maschine.I.Lauf ((programm u).einheit P)) (hrun : Maschine.I.Laeufe _ ρ) (t : Nat)
      (c : Maschine.Kontext)
      (s si s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
      (w : PUnit.{1}) (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
      (spur : Maschine.SchrittSpur Zelle Int) (b : Befehl)
      (fname : Identifier),
      ρ.zeit.zustand t = s →
      ρ.zeit.zustand (t + 1) = s' →
      ((programm u).einheit P).system.kopf s c = some b →
      (((programm u).einheit P).system.regel b).ideal c s w [plan] si →
      Maschine.FuehrtSchrittAus ((programm u).einheit P).einrichtung t c s si plan spur s' →
      (b = .rueckVoid ∨ ∃ quelle ziel, b = .zurueck quelle ziel) →
      (s.lokal c).funktion = some fname →
      ∀ (saved : Fortsetzung) (stack : List Fortsetzung),
      (s.lokal c).fortsetzungen = saved :: stack →
      ∀ (returnVals : List Val) (n : Nat)
        (hret : returnVals = lokalWerte (s.lokal c) n)
        (braucht gibt pre : Formula) (vc : VC)
        (hsucht : suchtGibt u.2 fname = some (n, braucht, gibt, vc))
        (hform : vc.formula = ⟨braucht.sig, .impF braucht.body pre.body⟩)
        (entryVals : List Val)
        (hmem_entry : (⟨entryVals, entryVals, []⟩ : Env) ∈ environments braucht.sig)
        (hneeds : Holds (⟨entryVals, entryVals, []⟩ : Env) braucht)
        (hwp : Holds (⟨entryVals, entryVals, []⟩ : Env) pre →
          Holds (⟨returnVals, entryVals, []⟩ : Env) gibt),
      Holds (⟨returnVals, entryVals, []⟩ : Env) gibt

/-- The ensures condition holds at every return step of an accepted unit. -/
theorem contractReturnRun : ContractReturnRunAussage := by
  intro _P u hacc _ρ _hrun _t _c _s _si _s' _w _plan _spur _b fname _hcut _hnext _hkopf _hideal
    _haus _heqret _hfun _saved _stack _hsame _returnVals n _hret braucht gibt pre vc hsucht hform
    entryVals hmem_entry hneeds hwp
  obtain ⟨ncs, gs, _hncs, hgs, _hallN, hallG⟩ := vertragVCs_gueltig u hacc
  have hmemvc : vc ∈ gs := suchtGibt_mem u.2 gs hgs fname n braucht gibt vc hsucht
  have hvalid : entscheidetGueltig vc.formula = true := hallG vc hmemvc
  rw [hform] at hvalid
  have hdec := entscheidetGueltig_gueltig _ hvalid
  have himp : Holds (⟨entryVals, entryVals, []⟩ : Env)
      ⟨braucht.sig, .impF braucht.body pre.body⟩ :=
    Gabbro.Core.Annahme.Klausel.decide_sound _ hdec _ hmem_entry
  have hpre : Holds (⟨entryVals, entryVals, []⟩ : Env) pre := by
    unfold Holds at himp hneeds ⊢
    simp only [holdsBool] at himp
    cases hb : holdsBool (⟨entryVals, entryVals, []⟩ : Env) braucht.body with
    | true =>
        simp only [hb, Bool.not_true, Bool.false_or] at himp
        exact himp
    | false =>
        simp only [hb] at hneeds
        cases hneeds
  exact hwp hpre

/-- **KeepsRunAussage**: at every return step of an accepted unit, the values
    named in `keeps` satisfy the frame check, and the caller frame is restored
    to its entry snapshot. The checker supplies the frame check; the machine
    supplies the restore. -/
def KeepsRunAussage : Prop :=
  ∀ (P : Katalog.Plattform) (u : Ast.Unit),
    pruefeVertrag u = true →
    ∀ (ρ : Maschine.I.Lauf ((programm u).einheit P)) (hrun : Maschine.I.Laeufe _ ρ) (t : Nat)
      (c : Maschine.Kontext)
      (s si s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
      (w : PUnit.{1}) (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
      (spur : Maschine.SchrittSpur Zelle Int) (b : Befehl)
      (fname : Identifier),
      ρ.zeit.zustand t = s →
      ρ.zeit.zustand (t + 1) = s' →
      ((programm u).einheit P).system.kopf s c = some b →
      (((programm u).einheit P).system.regel b).ideal c s w [plan] si →
      Maschine.FuehrtSchrittAus ((programm u).einheit P).einrichtung t c s si plan spur s' →
      (b = .rueckVoid ∨ ∃ quelle ziel, b = .zurueck quelle ziel) →
      (s.lokal c).funktion = some fname →
      ∀ (saved : Fortsetzung) (stack : List Fortsetzung) (value : Option Dynamisch),
      (s.lokal c).fortsetzungen = saved :: stack →
      ∀ (geschr : List (List Char)) (geh : List Identifier)
        (hsucht : suchtKeeps u.2 fname = some (geschr, geh)),
      (∀ k ∈ geh, haeltGeprueftVal geschr k.val = true) ∧
        ((saved.eingang = none →
          ∀ (j : Nat), getAt j ((s.lokal c).rueckkehr value).lokale = getAt j saved.lokale) ∧
        (∀ (written : Ty .value), saved.eingang = some written →
          ∀ (j : Nat), getAt (j + 1) ((s.lokal c).rueckkehr value).lokale = getAt j saved.lokale))

/-- Kept values survive every return step of an accepted unit. -/
theorem contractKeepsRun : KeepsRunAussage := by
  intro _P u hacc _ρ _hrun _t c s _si _s' _w _plan _spur _b fname _hcut _hnext _hkopf _hideal
    _haus _heqret _hfun saved stack value hsame geschr geh hsucht
  have hkeeps := vertragKeeps u hacc
  have hstatic : ∀ k ∈ geh, haeltGeprueftVal geschr k.val = true :=
    fun k hmem => suchtKeeps_mem u.2 fname geschr geh hsucht hkeeps k hmem
  have hframe := keepsFrame (s.lokal c) saved stack value hsame
  exact ⟨hstatic, hframe⟩

/-- The gives formula of the example: `x ≤ 10` read from the entry snapshot. -/
def beispielGibtReturn : Formula :=
  ⟨⟨[.int 0 15], []⟩, .leF (.oldIntVar 0) (.intLit 10)⟩

/-- The ensures condition of the example. -/
def beispielVcReturn : VC :=
  ⟨.ensures, ⟨beispielFormel.sig, .impF beispielFormel.body beispielFormel.body⟩⟩

/-- The run statements hold jointly over the accepted unit with its real call:
    the site calls the contracted function, the checker accepts, the requires
    condition is valid, and the precondition holds of the entry values. -/
theorem contractCallRun_erfuellbar :
    (⟨[], beispielRuf 5, .discard⟩ : CallSite) ∈ beispielEinheit.2.callSites ∧
    findeVertrag beispielEinheit.2.vertraege beispielName =
      some ⟨[], [beispielParam], beispielName, beispielVertrag⟩ ∧
    brauchtFormel [beispielParam] beispielVertrag = some beispielFormel ∧
    (beispielRuf 5).args.mapM (fun arg => termOfExpr arg.2) = some [.intLit 5] ∧
    sigOfScope (functionScope [] [beispielParam]) = some ⟨[.int 0 15], []⟩ ∧
    brauchtVCInstanz (sigOfScopeTotal []).vars.length [beispielParam].length [.intLit 5]
      beispielFormel (sigOfScopeTotal []) ⟨[.int 0 15], []⟩ =
      some ⟨.requires, ⟨⟨[.int 0 15], []⟩, beispielInstanz.body⟩⟩ ∧
    pruefeVertrag beispielEinheit = true ∧
    [(0, Term.intLit 5)] =
      ersetzPaare (sigOfScopeTotal []).vars.length [beispielParam].length [.intLit 5]
        (by rfl : [.intLit 5].length = [beispielParam].length) ∧
    beispielUmgebung ∈
      environments ⟨(sigOfScopeTotal []).vars ++ [.int 0 15], []⟩ ∧
    (∀ p ∈ [(0, Term.intLit 5)], ∃ z : Int, evalTerm beispielUmgebung p.2 = .int z ∧
      getAt (p.1 - (sigOfScopeTotal []).vars.length) ([.int 5] : List Val) = some (.int z)) ∧
    (∀ k, k < [beispielParam].length →
      ∃ p ∈ [(0, Term.intLit 5)], p.1 = k + (sigOfScopeTotal []).vars.length) ∧
    Holds (⟨[.int 5], [.int 5], []⟩ : Env) beispielFormel := by
  have hsig : sigOfScope (functionScope [] [beispielParam]) = some ⟨[.int 0 15], []⟩ := by
    simp only [sigOfScope, functionScope, beispielParam, Parameter.binding, WrittenType.binding,
      WrittenType.type, WrittenType.storage, sortOfTy, Option.getD, List.map_cons, List.map_nil,
      List.reverse, List.reverseAux, List.append, HAppend.hAppend, Append.append]
    try rfl
  have hbraucht : brauchtFormel [beispielParam] beispielVertrag = some beispielFormel := by
    simp only [beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, unshiftOldTerm, unshiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or,       Bool.not, beq_self_eq_true, Local.binding, Local.index, List.reverseAux,
      HAppend.hAppend, Append.append]
    try rfl
  refine ⟨List.mem_cons.mpr (Or.inl rfl), rfl, hbraucht, rfl, hsig, rfl, beispielAngenommen, rfl, ?_,
    ?_, ?_, needsAtCall_erfuellbar⟩
  · exact beispielUmgebung_gross
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain rfl := hp
    exact ⟨5, rfl, rfl⟩
  · intro k hk
    have hlen : [beispielParam].length = 1 := rfl
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨_, List.mem_cons.mpr (Or.inl rfl), rfl⟩

/-- The return link holds jointly over the accepted unit: the ensures triple is
    found, the entry satisfies `needs`, and the entry snapshot carries the
    postcondition to the return. -/
theorem contractReturnRun_erfuellbar :
    suchtGibt beispielEinheit.2 beispielName =
      some (1, beispielFormel, beispielGibtReturn, beispielVcReturn) ∧
    beispielVcReturn.formula =
      ⟨beispielFormel.sig, .impF beispielFormel.body beispielFormel.body⟩ ∧
    (⟨[.int 5], [.int 5], []⟩ : Env) ∈ environments beispielFormel.sig ∧
    Holds (⟨[.int 5], [.int 5], []⟩ : Env) beispielFormel ∧
    (Holds (⟨[.int 5], [.int 5], []⟩ : Env) beispielFormel →
      Holds (⟨[.int 5], [.int 5], []⟩ : Env) beispielGibtReturn) ∧
    pruefeVertrag beispielEinheit = true := by
  have hsuch : suchtGibt beispielEinheit.2 beispielName =
      some (1, beispielFormel, beispielGibtReturn, beispielVcReturn) := by
    simp only [suchtGibt, beispielEinheit, beispielFunktion, beispielVertrag, beispielBraucht, beispielRuf, beispielParam, beispielName, beispielX, beispielFormel, beispielGibtReturn, beispielVcReturn, pruefeVertrag, pruefeFolge, sammleVCs, entscheidetGueltig, keepsGehen, pruefeDrops, UnitBody.vertraege, brauchtVCs, gibtVCs, haeltGeprueft, schreibtNamenRumpf, dropsGehen, ruftAufEinheit, findeVertrag, brauchtFormel, gibtFormel, brauchtVCInstanz, gibtVCsGehen, schreibtNamenBlock, istRekursiv, UnitBody.callSites, bedingungFormel, intFormOkB, fVForm, shiftOldForm, unshiftOldTerm, unshiftOldForm, sigOfScopeTotal, sortOfTyTotal, fVT, intTermOkB, ersetzeArgumente, vertragLeer, gibtVC, schreibtNamenAnweisung, erreichbarNamen, sigOfScope, sortOfTy, formOfExprLayer, ersetzPaare, ersetzPaareAux, wendePaareAn, verschiebeFormula, bracedEndLen, bblockEndLen, wpBlock, schreibtNamenArme, schreibtNamenZugriff, verschiebeForm, verschiebeTerm, wpStmt, substFormula, wpCore, wpBraced, formulaOf, substForm, substTerm, termOfExpr, termOfExprLayer, functionScope, Stmt.callSites, Block.callSites, BracedBlock.callSites, VariantArms.callSites, Parameter.binding, WrittenType.binding, WrittenType.type, WrittenType.secret, WrittenType.storage, FnVertrag.leer, mainName, keywordName, Gabbro.Core.Annahme.Klausel.decide, falsifies, environments, evalTerm, holdsBool, List.map, List.filter, List.foldl, List.foldr, List.find?, List.all, List.any, List.append, List.length, List.reverse, List.mapM, List.range, Option.bind, Option.map, Option.isSome, Option.getD, Bool.and, Bool.or,       Bool.not, beq_self_eq_true, BracedBlock.toBase, Block.toBase, Stmt.toBase,
      List.reverseAux, HAppend.hAppend, Append.append]
    try rfl
  refine ⟨hsuch, rfl, ?_, needsAtCall_erfuellbar, ?_, beispielAngenommen⟩
  · have hsig : beispielFormel.sig = ⟨[.int 0 15], []⟩ := rfl
    rw [hsig]
    exact beispielUmgebung_gross
  · intro h
    simp only [Holds, beispielFormel, beispielGibtReturn, holdsBool, evalInt, evalTerm,
      getAt] at h ⊢
    exact h

/-- The keeps link holds jointly over the accepted unit: the walk finds the kept
    name, the frame check passes, and the caller frame is restored at return. -/
theorem contractKeepsRun_erfuellbar :
    suchtKeeps beispielEinheit.2 beispielName = some ([], [beispielX]) ∧
    beispielX ∈ ([beispielX] : List Identifier) ∧
    haeltGeprueftVal [] (beispielX.val) = true ∧
    (let saved : Fortsetzung :=
      ⟨0, fun _ => none, [some ⟨.int 0 15, ⟨5, by omega, by omega⟩⟩],
        fun _ => none, fun _ => none, none, none, none⟩
    let callee : Rahmen := { Rahmen.start [] with
      fortsetzungen := [saved], funktion := some beispielName }
    (saved.eingang = none →
      ∀ (j : Nat), getAt j (callee.rueckkehr none).lokale = getAt j saved.lokale) ∧
    (∀ (written : Ty .value), saved.eingang = some written →
      ∀ (j : Nat), getAt (j + 1) (callee.rueckkehr none).lokale = getAt j saved.lokale)) ∧
    pruefeVertrag beispielEinheit = true := by
  refine ⟨rfl, List.mem_cons.mpr (Or.inl rfl), rfl, ?_, beispielAngenommen⟩
  intro saved callee
  exact keepsFrame callee saved [] none rfl

end Gabbro.Core.Annahme.Klausel.Vertrag
