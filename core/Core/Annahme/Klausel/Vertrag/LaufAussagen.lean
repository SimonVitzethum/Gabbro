module

public import Core.Annahme.Klausel.Vertrag.LaufLink
public import Core.Annahme.Klausel.Vertrag.LaufSchritte
public import Core.Annahme.Klausel.Vertrag.LaufVoll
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
    argument environment satisfies the callee's `needs`. The entry values are
    read off the pushed frame; the call transfer carries the caller
    temporaries over, and the checker supplies the valid requires condition
    at the call site. Every premise is used: the run premises give the entry
    frame, the static premises give the valid condition, and the
    temporary-agreement premise links the two. -/
def ContractCallRunAussage : Prop :=
  ∀ (P : Katalog.Plattform) (u : Ast.Unit),
    pruefeVertrag u = true →
    ∀ (ρ : Maschine.I.Lauf ((programm u).einheit P)) (t : Nat)
      (c : Maschine.Kontext)
      (s si s' : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit.{1})
      (w : PUnit.{1}) (plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1})
      (spur : Maschine.SchrittSpur Zelle Int)
      (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)),
      ρ.zeit.zustand t = s →
      ρ.zeit.zustand (t + 1) = s' →
      ((programm u).einheit P).system.kopf (ρ.zeit.zustand t) c =
        some (Befehl.rufe name args bind) →
      (((programm u).einheit P).system.regel (Befehl.rufe name args bind)).ideal
        c (ρ.zeit.zustand t) w [plan] si →
      Maschine.FuehrtSchrittAus ((programm u).einheit P).einrichtung t c (ρ.zeit.zustand t) si plan spur s' →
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
        (hlen : argTerms.length = e.parameters.length)
        (target : Funktion)
        (htable : Funktion.finde (s.lokal c).funktionen site.call.name = some target)
        (margs : List (Option Dynamisch))
        (hrufok : (s.lokal c).rufArgumente 0 args target.parameter = some margs)
        (hnostopp : (s'.lokal c).stopp = none)
        (hargsEq : args = site.call.args.map Sigma.fst)
        (htemps : ∀ (i : Nat) (hi : i < target.parameter.length) (hiA : i < argTerms.length),
          ∃ v : Dynamisch, ∃ z : Int,
            ((s.lokal c).temp i).bind (fun d => wertIn (target.parameter[i]'hi) d) = some v ∧
            dynamischWert v = .int z ∧
            evalTerm (tempUmgebung (s.lokal c)
              ((sigOfScopeTotal site.scope).vars.length + e.parameters.length))
              (argTerms[i]'hiA) = .int z)
        (hmemC : tempUmgebung (s.lokal c)
          ((sigOfScopeTotal site.scope).vars.length + e.parameters.length) ∈
          environments ⟨(sigOfScopeTotal site.scope).vars ++ entrySig.vars, []⟩),
      Holds ⟨lokalWerte ((ρ.zeit.zustand (t + 1)).lokal c) e.parameters.length,
        lokalWerte ((ρ.zeit.zustand (t + 1)).lokal c) e.parameters.length, []⟩ φ

/-- The requires condition holds at every call step of an accepted unit. -/
theorem contractCallRun : ContractCallRunAussage := by
  intro P u hacc ρ t c s si s' w plan spur name args bind hcut hnext hkopf hideal haus
    site hmem e he hname φ hφ argTerms hargs entrySig hentry vc hvc hlen
    target htable margs hrufok hnostopp hargsEq htemps hmemC
  rw [hcut] at hkopf hideal haus
  have hregel : ((programm u).einheit P).system.regel (Befehl.rufe name args bind) =
      ((Befehl.rufe name args bind).form.mitStapelgrenze none).regel :=
    programmRegelStapel u P _
  rw [hregel] at hideal
  rw [hnext]
  rw [hname] at htable
  have htrans : (s'.lokal c) = ((s.lokal c).ruf name args bind) :=
    rufeUebergang _ s c w plan si t spur s' name args bind hideal haus
  have hns : ((s.lokal c).ruf name args bind).stopp = none := by
    rw [← htrans]
    exact hnostopp
  have hgestalt := Gabbro.Core.Ast.InternalState.ruf_lokale
    (s.lokal c) name args bind target margs htable hrufok hns
  have hlenM := Gabbro.Core.Ast.InternalState.rufArgumente_laenge
    (s.lokal c) 0 args target.parameter margs hrufok
  have hlenS := rufArgumente_gleicheLaenge _ _ _ _ _ hrufok
  have hlenArgs : args.length = argTerms.length := by
    rw [hargsEq, List.length_map]
    exact mapM_laenge _ _ hargs
  have htarN : target.parameter.length = e.parameters.length := by omega
  have hmargsN : margs.length = e.parameters.length := by omega
  set m := (sigOfScopeTotal site.scope).vars.length with hm
  set n := e.parameters.length with hn
  set callerEnv := tempUmgebung (s.lokal c) (m + n) with hCdef
  set entryVals := lokalWerte (s'.lokal c) n with hEdef
  set pairs := ersetzPaare m n argTerms hlen with hPdef
  have hentryLen : entryVals.length = n := by
    rw [hEdef]
    exact lokalWerte_laenge _ _
  have hcallerLen : callerEnv.now.length = m + n := by
    rw [hCdef]
    exact tempUmgebung_laenge _ _
  obtain ⟨ncs, gs, hncs, _hgs, hallN, _hallG⟩ := vertragVCs_gueltig u hacc
  have hmemvc : vc ∈ ncs :=
    brauchtVC_enthaelt u ncs hncs site hmem e he φ hφ argTerms hargs entrySig hentry vc hvc
  have hvalid : entscheidetGueltig vc.formula = true := hallN vc hmemvc
  obtain ⟨hg1, hg2, ψ, hers, _hokψ, hvc_eq⟩ :=
    brauchtVCInstanz_some _ _ _ _ _ _ _ hvc
  have hsub : wendePaareAn pairs (verschiebeFormula m φ) = ψ := by
    rw [hPdef]
    unfold ersetzeArgumente at hers
    rw [dif_pos hlen] at hers
    exact Option.some_inj.mp hers
  obtain ⟨hokB, hallB⟩ := brauchtFormel_some _ _ _ hφ
  have hok : intFormOk φ.body := (intFormOkB_korrekt φ.body).mp hokB
  have hbound : ∀ j ∈ fVForm φ.body, j < n := by
    intro j hj
    have hall := all_lt_of_all _ _ hallB j hj
    omega
  have hterms : ∀ p ∈ pairs, intTermOk p.2 := by
    intro p hpmem
    rw [hPdef] at hpmem
    have hpmem2 : p ∈ ersetzPaareAux m argTerms.reverse := by
      simp only [ersetzPaare] at hpmem
      exact hpmem
    have hmemT : p.2 ∈ argTerms :=
      List.mem_reverse.mp (ersetzPaareAux_snd_mem _ _ _ hpmem2)
    have h1 := (List.all_eq_true.mp hg1) p.2 hmemT
    exact (intTermOkB_korrekt p.2).mp h1
  have hslots : ∀ p ∈ pairs, m ≤ p.1 ∧ p.1 < m + n := by
    intro p hpmem
    rw [hPdef] at hpmem
    have hq := ersetzPaare_bounded m n argTerms hlen p hpmem
    omega
  have hfvt : ∀ t ∈ argTerms, ∀ j ∈ fVT t,
      j < m := by
    intro t ht j hj
    have h1 := (List.all_eq_true.mp hg2) t ht
    exact all_lt_of_all _ _ h1 j hj
  have hdis : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2 := by
    intro p hp q hq hcon
    rw [hPdef] at hp hq
    have hpslot := (ersetzPaare_bounded m n argTerms hlen p hp).1
    have hqmem2 : q ∈ ersetzPaareAux m argTerms.reverse := by
      simp only [ersetzPaare] at hq
      exact hq
    have hqmem : q.2 ∈ argTerms :=
      List.mem_reverse.mp (ersetzPaareAux_snd_mem _ _ _ hqmem2)
    have hqb := hfvt q.2 hqmem p.1 hcon
    omega
  have hcover : ∀ k, k < n → ∃ p ∈ pairs, p.1 = k + m := by
    intro k hk
    obtain ⟨p, hpmem, hpeq⟩ := ersetzPaare_covers m n argTerms hlen k hk
    exact ⟨p, by rw [hPdef]; exact hpmem, by omega⟩
  have hevals : ∀ p ∈ pairs, ∃ z : Int, evalTerm callerEnv p.2 = .int z ∧
      getAt (p.1 - m) entryVals = some (.int z) := by
    intro p hpmem
    have hpmem' : p ∈ ersetzPaareAux m argTerms.reverse := by
      rw [hPdef] at hpmem
      simp only [ersetzPaare] at hpmem
      exact hpmem
    obtain ⟨i, hi, h1, h2⟩ := ersetzPaareAux_get m argTerms.reverse p hpmem'
    have hiN : i < n := by
      have hrev : (argTerms.reverse).length = n := by
        rw [List.length_reverse, hn]
        exact hlen
      omega
    have hjN : n - 1 - i < target.parameter.length := by omega
    have hiA : n - 1 - i < argTerms.length := by omega
    have hsrc : n - 1 - i < args.length := by omega
    have htgt : n - 1 - i < target.parameter.length := by omega
    obtain ⟨v, z, hconv0, hdw, hev0⟩ := htemps (n - 1 - i) hjN hiA
    have hbind : ((s.lokal c).temp (n - 1 - i)).bind
        (fun d => wertIn (target.parameter[n - 1 - i]'htgt) d) = some v := hconv0
    have hargN : n - 1 - i < argTerms.length := by omega
    have hevT : evalTerm callerEnv (argTerms[n - 1 - i]'hargN) = .int z := hev0
    have hpeq : p.2 = (argTerms[n - 1 - i]'hargN) := by
      simp only [h2, List.getElem_reverse hi, hlen]
    have hget := rufArgumente_get (s.lokal c) 0 args target.parameter margs hrufok
      (n - 1 - i) hsrc htgt
    have hval : getAt (p.1 - m) entryVals = some (.int z) := by
      have hpm : p.1 - m = i := by omega
      have hmi : margs.length - 1 - i = n - 1 - i := by omega
      have hslot : 0 + (n - 1 - i) = n - 1 - i := Nat.zero_add _
      rw [hslot] at hget
      rw [hpm, hEdef, lokalWerte_get _ _ _ hiN, htrans, hgestalt,
        List.getElem?_append_left (by simp only [List.length_reverse]; omega),
        List.getElem?_reverse (by omega), ← getAt_eq_getElem? _ margs, hmi, hget, hbind]
      simp only [Option.join_some, Option.map_some, Option.getD_some, hdw]
    exact ⟨z, by rw [hpeq]; exact hevT, hval⟩
  rw [hvc_eq] at hvalid
  have hdec := entscheidetGueltig_gueltig _ hvalid
  exact needsAtCall _ _ pairs φ ψ
    ⟨(sigOfScopeTotal site.scope).vars ++ entrySig.vars, []⟩
    callerEnv entryVals hentryLen hcallerLen hok hterms hslots hdis hbound hevals hcover
    hsub hdec hmemC

end Gabbro.Core.Annahme.Klausel.Vertrag
