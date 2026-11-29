module

public import Core.Beobachtung.Fluss.Quellregel
public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Runtime.Mehrkontext.System
public import Core.Ast.Semantik.Runtime.Atom.Ausgabe

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment)

theorem ausgabeLokal_rahmen (p : Fragment) (E : Ast.Semantik.Einheit)
    (journal : E.fluss.ausgaben = p.flussdaten.ausgaben)
    (rows : E.fluss.freigabe = p.flussdaten.freigabe)
    (f : Ast.Semantik.Befehl) (control : E.fluss.kontrolle f = ∅)
    (channels : ∀ ch, oeffentlich (E.etiketten.ausgabe ch) = true)
    (c : Kontext) (s : Ast.Semantik.Zustand) (privat : f.Privat) :
    AusgabeLokal E f c s (f.nach c s) := by
  obtain ⟨extra, append⟩ := f.auswerten_ausgabe (s.lokal c) s.regionLive privat
  have next : E.fluss.ausgaben ((f.nach c s).lokal c) =
      E.fluss.ausgaben (s.lokal c) ++ extra.filter p.journalEntry := by
    simp only [journal, Ast.Semantik.Fragment.flussdaten, Ast.Semantik.Befehl.nach,
      Function.update_self, append, List.filter_append]
  have grew : AusgabeZuwachs E c s (f.nach c s) = extra.filter p.journalEntry := by
    simp only [AusgabeZuwachs, Flussdaten.ausgabeZuwachs, next, List.drop_left]
  refine ⟨next.trans (congrArg (E.fluss.ausgaben (s.lokal c) ++ ·) grew.symm), ?_⟩
  intro site label value member
  have valid := (List.mem_filter.mp (grew ▸ member)).2
  cases entry : p.quellFreigabe site with
  | none => simp only [Ast.Semantik.Fragment.journalEntry, entry, Option.any, Bool.false_eq_true] at valid
  | some pair =>
    obtain ⟨channel, row⟩ := pair
    simp only [Ast.Semantik.Fragment.journalEntry, entry, Option.any, Bool.and_eq_true,
      decide_eq_true_eq] at valid
    have same : label = row.quelle := valid.1
    refine ⟨row.freigabe channel, ?_, ?_, channels _⟩
    · simp only [rows, Ast.Semantik.Fragment.flussdaten, Ast.Semantik.Fragment.freigabeDaten, entry, Option.map_some]
    · rw [same, control, Finset.union_empty]
      exact le_rfl

/-- Frame projection retains everything needed to select the next instruction. -/
theorem Fragment.kopf_aus_sicht (p : Fragment) (platform : Plattform)
    {v u : Ast.Semantik.Zustand} (sicht : LokaleGleich (p.einheit platform) v.lokal u.lokal)
    (status : v.status = u.status) (c : Kontext) :
    (p.einheit platform).system.kopf v c = (p.einheit platform).system.kopf u c := by
  have lokal := sicht c
  change ((p.flussdaten).lokal c).gleich (v.lokal c) (u.lokal c) at lokal
  have rahmen := lokal ⟨0, Nat.zero_lt_one⟩ rfl
  change ((if p.hatGeheimeLokale then p.rahmenSicht p.quellBeschriftung (v.lokal c) else v.lokal c) =
    if p.hatGeheimeLokale then p.rahmenSicht p.quellBeschriftung (u.lokal c) else u.lokal c) at rahmen
  by_cases geheim : p.hatGeheimeLokale = true
  · have gleich : p.rahmenSicht p.quellBeschriftung (v.lokal c) =
        p.rahmenSicht p.quellBeschriftung (u.lokal c) := by simpa only [geheim, if_true] using rahmen
    have pc := congrArg Ast.Semantik.Rahmen.pc gleich
    change (v.lokal c).pc = (u.lokal c).pc at pc
    have stopp := congrArg Ast.Semantik.Rahmen.stopp gleich
    change (v.lokal c).stopp = (u.lokal c).stopp at stopp
    have ergebnis : (v.lokal c).rueckgabe = (u.lokal c).rueckgabe := by
      have h := congrArg Ast.Semantik.Rahmen.rueckgabe gleich
      simpa only [Ast.Semantik.Fragment.rahmenSicht, Ast.Semantik.Rahmen.sicht, Ast.Semantik.Fragment.quellBeschriftung,
        Ast.Semantik.oeffentlich_leer, if_true] using h
    change Ast.Semantik.kopf p.code v c = Ast.Semantik.kopf p.code u c
    simp only [Ast.Semantik.kopf, status, pc, stopp, ergebnis]
  · have gleich : v.lokal c = u.lokal c := by simpa only [if_neg geheim] using rahmen
    change Ast.Semantik.kopf p.code v c = Ast.Semantik.kopf p.code u c
    simp only [Ast.Semantik.kopf, status, gleich]

/-- The fragment reads its public region grants at boot. Its forms change only
    the current frame, using the declared local and region-authority inputs. -/
theorem fragment_fluss_lokal (p : Fragment) (plattform : Plattform)
    (rein : ∀ f ∈ p.code, f.Privat)
    (offen : p.hatGeheimeLokale = false := by rfl) : FlussLokal (p.einheit plattform) := by
  have sicht (c : Kontext) : (p.einheit plattform).fluss.lokal c = .ganz ∅ := by
    simp only [Ast.Semantik.Fragment.einheit, Ast.Semantik.Fragment.flussdaten, offen,
      Bool.false_eq_true, if_false, LokaleEtiketten.ganz]
  constructor
  · intro s₁ s₂ gleich
    have regionen : s₁.regions = s₂.regions := congrArg (fun proj => proj.2.2.1) gleich
    have kanaele : p.oeffentlicheKanaele s₁ = p.oeffentlicheKanaele s₂ := by
      have h := congrArg (fun proj => proj.2.2.2.2) gleich
      unfold Ast.Semantik.Fragment.oeffentlicheKanaele
      exact congrArg (fun v => v.2.1) h
    refine ⟨?_, fun _ => rfl, fun _ => rfl, ?_, rfl, fun _ => rfl⟩
    · intro c _ _
      simp only [I.startzustand, Ast.Semantik.Fragment.einheit, Ast.Semantik.startdaten, Zustand.start,
        regionen, kanaele]
    · simp only [I.startzustand, Ast.Semantik.Fragment.einheit, Ast.Semantik.startdaten, Zustand.start,
        regionen, kanaele]
  · intro f
    constructor
    · intro c v w plan u step
      have frameOnly := rein f (Ast.Semantik.kopf_mem (code := p.code) step.1)
      have transfer := ((f.ideal_privat frameOnly c v w [plan] u).mp step.2).2
      subst u
      refine ⟨ausgabeLokal_rahmen p _ rfl rfl f rfl (fun _ => Ast.Semantik.oeffentlich_leer) c v frameOnly, fun privat => ?_⟩
      exact (Bool.false_ne_true privat.symm).elim
    · intro _ c v₁ w₁ p₁ u₁ v₂ w₂ p₂ u₂ gleich links rechts
      have transfer₁ : [p₁] = [f.plan (v₁.lokal c) 0] ∧ u₁ = f.nach c v₁ := (f.ideal_privat (rein f (Ast.Semantik.kopf_mem (code := p.code) links.1)) c v₁ w₁ [p₁] u₁).1 links.2
      have transfer₂ : [p₂] = [f.plan (v₂.lokal c) 0] ∧ u₂ = f.nach c v₂ :=
        (f.ideal_privat (rein f (Ast.Semantik.kopf_mem (code := p.code) rechts.1)) c v₂ w₂ [p₂] u₂).1 rechts.2
      rw [(List.cons.inj transfer₁.1).1, (List.cons.inj transfer₂.1).1, transfer₁.2, transfer₂.2]
      obtain ⟨lokale, ende, initial, rechte, leihen, antwort⟩ := gleich
      have lokal : v₁.lokal = v₂.lokal :=
        funext fun d => by
          have gleich := lokale d
          rw [sicht d] at gleich
          exact gleich ⟨0, Nat.zero_lt_succ _⟩ rfl
      have region : Ast.Semantik.Zustand.regionLive v₁ = Ast.Semantik.Zustand.regionLive v₂ := by
        funext slot
        simp only [Ast.Semantik.Zustand.regionLive, rechte, leihen]
      have hplan : f.plan (v₁.lokal c) 0 = f.plan (v₂.lokal c) 0 := by rw [lokal]
      refine ⟨⟨?_, ende, initial, rechte, leihen, antwort⟩, by rw [hplan], ?_⟩
      · intro d
        change ((p.einheit plattform).fluss.lokal d).gleich _ _
        rw [sicht d]
        intro _ _
        change Function.update v₁.lokal c (f.auswerten (v₁.lokal c) (Ast.Semantik.Zustand.regionLive v₁)) d =
          Function.update v₂.lokal c (f.auswerten (v₂.lokal c) (Ast.Semantik.Zustand.regionLive v₂)) d
        rw [lokal, region]
      · simp only [AusgabeSicht, AusgabeZuwachs, Ast.Semantik.Befehl.nach, lokal, region]

end Gabbro.Core.Beobachtung
