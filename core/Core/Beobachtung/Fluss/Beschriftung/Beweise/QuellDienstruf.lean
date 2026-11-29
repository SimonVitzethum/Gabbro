module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Aussenfrage Katalog Maschine

/-- The question class uses the handle selected by the loader for this
    invocation. Its ordinary authority check still runs at issue. -/
def DienstrufForm (dienst : Dienstruf) (griff : Handle) : Schrittform :=
  ⟨.frage, fun _ => { Operand.keiner with frage := some (dienst.frage griff) },
    fun frame _ _ => frame.weiter⟩

/-- The loader's invocation right is the right consumed by the question
    operand. An admitted handoff therefore has an issuing rule on both sides. -/
def QuellDienstrufAnfrageAussage : Prop :=
  ∀ (platform : Plattform) (start : AussenStart) (dienst : Dienstruf)
    (slot : Nat) (griff : Handle) (s : Zustand) (buchung : Sicherheit.Buchung Zelle),
    ladeAussengriff platform start dienst.row dienst.abi slot .invoke s.buchung =
      some (griff, buchung) →
    let vor := { s with buchung := buchung }
    let F := DienstrufForm dienst griff
    let plan := F.plan (vor.lokal eintritt) 0
    let nach := F.zugriffNach eintritt vor 0
    plan.aktion = .frage (dienst.frage griff) ∧
      plan.lesen = [] ∧ plan.fuss = [] ∧
      F.ideal eintritt vor () [plan] nach ∧ F.impl eintritt vor () [plan] nach ∧
      ∀ (einrichtung : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit) t,
        let ereignis := vor.stelleFrage t eintritt (dienst.frage griff)
        FuehrtAus einrichtung t eintritt vor nach plan.aktion [] [.frage ereignis] (nach.frage ereignis)

theorem quellDienstrufAnfrage : QuellDienstrufAnfrageAussage := by
  intro platform start dienst slot griff s buchung loaded
  have rights := quellAussengriffHandoff platform start dienst.row dienst.abi slot
    .invoke s.buchung griff buchung loaded
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun _ _ => FuehrtAus.frage (dienst.frage griff)⟩
  all_goals
    show (DienstrufForm dienst griff).zugriffsschritt eintritt
      { s with buchung := buchung } _ _
    refine Or.inr ⟨⟨dienst.frage griff, rfl, ⟨?_, ?_⟩⟩, 0, Or.inr rfl, rfl, rfl⟩
    · intro access member
      have onlyInvocation : access = ⟨griff, .invoke⟩ := List.mem_singleton.mp member
      rw [onlyInvocation]
      exact rights.2.2.2.1
    · intro h
      exact False.elim h

theorem quellDienstrufAnfrage_erfuellbar :
    ∃ (platform : Plattform) (start : AussenStart) (dienst : Dienstruf)
      (slot : Nat) (griff : Handle) (s : Zustand) (buchung : Sicherheit.Buchung Zelle),
      dienstAngeboten dienst.row.endpunkt dienst.service = true ∧
      Beobachtung.oeffentlich
        ((({ Fragment.leer with geheimeEndpunkte := [dienst.row.endpunkt] } : Fragment).einheit
          platform).etiketten.frage (dienst.frage griff)) = false ∧
      ladeAussengriff platform start dienst.row dienst.abi slot .invoke s.buchung =
        some (griff, buchung) := by
  obtain ⟨_, platform, start, row, abi, slot, griff, buchung, _, loaded, _⟩ :=
    Beobachtung.quellAussengriffHandoff_erfuellbar
  let service : Dienst := match row with
    | .biosServices | .uefi210 => .memoryMap
    | .psci => .cpuOn
    | .sbi => .hartStart
  let dienst : Dienstruf := ⟨row.name, abi, row, service, []⟩
  let s : Zustand := { startzustand [] (fun _ => none) .leer platform start with buchung := .leer }
  refine ⟨platform, start, dienst, slot, griff, s, buchung, ?_, ?_, loaded⟩
  · cases row <;> rfl
  apply (Beobachtung.Etiketten.frage_hoch_iff _ _).2
  refine ⟨0, Or.inl ?_⟩
  change 0 ∈ quellEtikett ([row.endpunkt].contains row.endpunkt)
  simp only [List.contains_cons, beq_self_eq_true, Bool.true_or, quellEtikett, if_true,
    Beobachtung.Pegel.zuEtikett, Finset.mem_singleton_self]

end Gabbro.Core.Ast.Semantik
