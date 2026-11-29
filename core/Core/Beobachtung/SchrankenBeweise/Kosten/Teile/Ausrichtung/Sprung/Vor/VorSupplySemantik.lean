module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.VorSupplyOrt

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A halted frame is not active. -/
private theorem vorHalt_nichtAktiv (r : Rahmen) (reason : Abschluss) : ¬ (r.halt reason).Aktiv := by
  rw [Rahmen.Aktiv]
  simp only [Rahmen.halt, Option.some.injEq, reduceCtorEq, false_and]
  intro h
  cases h

/-- An active forward step reaches one of the command's static targets. A
    command that cannot dispatch halts and therefore has no active successor. -/
theorem vorZiel_ausAktiv (b : Befehl) (art : kostenTaktart b = .vorwaertskante)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv) :
    (b.auswerten r live).pc ∈ Vorziel.vorZiele r.pc b := by
  cases b <;> simp only [kostenTaktart] at art
  all_goals try cases art
  case springeWenn source bei distance =>
      simp only [Befehl.auswerten, Vorziel.vorZiele]
      by_cases taken : (r.temp source).bind alsBoolean = some bei
      · simp only [taken, if_true, List.mem_cons]
        exact Or.inr (Or.inl trivial)
      · simp only [taken, if_false, List.mem_cons, List.mem_singleton, false_or]
        exact Or.inl trivial
  case springe distance =>
      simp only [Befehl.auswerten, Vorziel.vorZiele, List.mem_singleton]
  case definiere name params result globals skip measure calls effects =>
      simp only [Befehl.auswerten, Vorziel.vorZiele, List.mem_singleton]
  case waehleVariante source name labels cases branches =>
      simp only [Befehl.auswerten, Id.run, Vorziel.vorZiele, List.mem_map]
      cases h : (r.temp source).bind (wertAls (variantValueType name labels cases)) with
      | none =>
          simp only [h]
          exfalso
          simp only [Befehl.auswerten, Id.run, h] at active
          exact vorHalt_nichtAktiv r Abschluss.ungueltigerWert active
      | some value =>
          cases g : branches[(variantCase cases value).1]? with
          | none =>
              simp only [h, g]
              exfalso
              simp only [Befehl.auswerten, Id.run, h, g] at active
              exact vorHalt_nichtAktiv r Abschluss.ungueltigerWert active
          | some pair =>
              simp only [h, g]
              have hidx : (variantCase cases value).1 < branches.length := (List.getElem?_eq_some_iff.mp g).1
              have heq : branches[(variantCase cases value).1] = pair := (List.getElem?_eq_some_iff.mp g).2
              have hmem : pair ∈ branches := by rw [← heq]; exact List.getElem_mem hidx
              exact ⟨pair, hmem, rfl⟩

/-- The target of an active forward step lies at least one position behind its
    source, provided the source and target are inside one generated fragment. -/
theorem vorZiel_ausAktiv_vor (b : Befehl) (art : kostenTaktart b = .vorwaertskante)
    (r : Rahmen) (live : Nat → Bool) (active : (b.auswerten r live).Aktiv)
    (code : List Befehl) (pc : Nat) (pcEq : r.pc = pc) (head : code[pc]? = some b)
    (innen : Vorziel.VorZielInnen code) :
    pc + 1 ≤ (b.auswerten r live).pc := by
  subst pc
  have member := vorZiel_ausAktiv b art r live active
  have res := innen r.pc b head art _ member
  exact res.1

end Gabbro.Core.Beobachtung
