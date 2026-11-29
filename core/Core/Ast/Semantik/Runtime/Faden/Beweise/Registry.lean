module

public import Core.Ast.Semantik.Kernregister
public import Core.Ast.Semantik.Runtime.Faden.Beweise.VerbindeFortschritt
public import Core.Ast.Semantik.Runtime.Unterbrechung.Quelllauf

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Waechter
open Maschine Katalog Fortschritt LowLevel
open Lean (Name)

theorem faden_lebenszyklus (z : Fadenform) : (Befehl.faden z).form.Lebenszyklus := by
  cases z <;> simp only [Befehl.form, Befehl.klasse, Fadenform.klasse,
    Schrittform.Lebenszyklus, reduceCtorEq, or_true, true_or, or_false, false_or]

theorem faden_ideal (z : Fadenform) (c : Kontext) (s : Zustand) (w : PUnit)
    (plans : List Plan) (u : Zustand) :
    (Befehl.faden z).ideal c s w plans u ↔ (Befehl.faden z).form.faedenschritt c s plans u := by
  cases z <;> rfl

theorem faden_lokal (p : Fragment) (platform : Plattform) (z : Fadenform) :
    Annahme.RegelLokal (p.einheit platform) (.faden z) := by
  intro c s u w plan step
  have h : (Befehl.faden z).form.ideal c s w [plan] u := step
  obtain ⟨_, _, lesen, fuss⟩ := Schrittform.lebenszyklus_ideal (faden_lebenszyklus z) h
  refine ⟨fun x hx => ?_, fun l hl => ?_⟩
  · rw [fuss] at hx
    exact (List.not_mem_nil hx).elim
  · rw [lesen] at hl
    exact (List.not_mem_nil hl).elim

/-- A checked interrupt entry emits a lifecycle end at the handler's actual instruction head. -/
def fadenCheckedOrigin : Prop :=
  let entry := ExecTree.entryDecl mainName .interrupt .perCore (some 0)
  let scope : ExecScope := ⟨[], [], [], [], [mainName], [], []⟩
  let vectorFor := fun name : Identifier => if name.val = mainName.val then some 0 else none
  ∃ p, interruptHandler .x86_64 scope vectorFor entry (.lit 7) (.lit 1) = some p ∧
    let E := p.einheit .x86_64
    ∃ (ρ : Lauf E) (t : Nat) (ready : Zustand),
      Laeufe E HV ρ ∧ ρ.zeit.zustand t = some ready ∧
        E.system.kopf ready Hv = some (.faden (.beende 0))

theorem faden_checked_origin : fadenCheckedOrigin := by
  obtain ⟨p, origin, ρ, run, _, _, _, _, _, z, entered, ready, returned, resumed,
    _, _, hready, _, _, _, _, _, hhead, _⟩ := quellhandler_rueckkehr_erfuellbar
  exact ⟨p, origin, ρ, 2, ready, run, hready, hhead⟩

/-- A checked origin occurs in a run. Refusal and all four actions have a head, a local
    ideal and implementation step, and an executable plan in the same fragment state. -/
def FadenRegistryJointAussage : Prop :=
  fadenCheckedOrigin ∧
    ∀ a : Aktion Nat PUnit,
      a ∈ [.intern, .starte, .verbinde (.faden 2), .beende, .wechsle 0 (.faden 3)] →
      ∃ (p : Fragment) (platform : Plattform) (z : Fadenform) (s u : Zustand) (c : Kontext)
        (plan : Plan),
        (p.einheit platform).system.kopf s c = some (.faden z) ∧
        Annahme.Befugt (p.einheit platform) s c plan ∧
        (Befehl.faden z).ideal c s () [plan] u ∧
        (Befehl.faden z).impl c s () [plan] u ∧
        plan.aktion = a ∧ a.Ausfuehrbar s u c

theorem fadenRegistry_erfuellbar : FadenRegistryJointAussage := by
  refine ⟨faden_checked_origin, ?_⟩
  intro a ha
  obtain ⟨p, platform, z, s, u, c, plan, head, ideal, action, executable⟩ :=
    fadenKomponierbar_erfuellbar a ha
  exact ⟨p, platform, z, s, u, c, plan, head, faden_lokal p platform z c s u () plan ideal,
    ideal, ideal, action, executable⟩

def fadenStatements (constructor : Name) : RegistryStatements constructor .core where
  realization := .core fadenCheckedOrigin
  acceptanceRule := ∀ (p : Fragment) (platform : Plattform) (z : Fadenform), Annahme.RegelLokal (p.einheit platform) (.faden z)
  idealRule := ∀ z : Fadenform, Ideal.RegelBestimmt (Befehl.faden z).regel ∧
    ∀ c s w plans u, (Befehl.faden z).ideal c s w plans u ↔ (Befehl.faden z).form.faedenschritt c s plans u
  unitsAndCommutation := ∀ (p : Fragment) platform z,
    (p.einheit platform).stotterLaenge (.faden z) = 0 ∧
      ∀ other, Kommutation (Befehl.faden z).vor (Befehl.faden z).danach other
  implementationRule := ∀ (z : Fadenform) c s w plans u,
    (Befehl.faden z).impl c s w plans u ↔ (Befehl.faden z).ideal c s w plans u
  preservation := ∀ (p : Fragment) platform z,
    I.RegelAbgleich (p.einheit platform) (.faden z) ∧
      (∀ c s u w plan, (Befehl.faden z).ideal c s w [plan] u → u.NurFaden s) ∧
      KlassenSicherheitAussage (Befehl.faden z).klasse
  jointlySatisfiable := FadenRegistryJointAussage

def fadenBefehlSchema (constructor : Name) : RegistrySchema constructor :=
  if constructor = ``Befehl.faden then
    ⟨.core, fadenStatements constructor⟩
  else befehlSchema constructor

def fadenBefehlEntry : RegistryPacketEntry ``Befehl.faden
    (fadenBefehlSchema ``Befehl.faden) FadenBefehlAussage where
  entry := by
    rw [fadenBefehlSchema, if_pos rfl]
    refine ⟨.core faden_checked_origin, faden_lokal, ?_,
      fun _ _ z => ⟨rfl, (Befehl.faden z).kommutation⟩, fun _ _ _ _ _ _ => Iff.rfl,
      ?_, fadenRegistry_erfuellbar⟩
    · intro z
      exact ⟨fadenBestimmt _ (faden_lebenszyklus z), faden_ideal z⟩
    · intro p platform z
      exact ⟨(Befehl.faden z).abgleich p platform, fun _ _ _ _ _ h =>
        (Schrittform.lebenszyklus_ideal (faden_lebenszyklus z) h).1, klassenSicherheit _⟩
  packetProof := fadenBefehl_aussage

end Gabbro.Core.Ast.Semantik
