module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageUebertragEnde
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.EintritteLeer
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenBeweis
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem laderPcUnit_null (u : Ast.Unit) : LaderPcUnit u 0 := by
  cases u with
  | mk after body =>
      cases body with
      | done =>
          refine ⟨(0, 1), ?_, by simp, by simp⟩
          simp only [LaderSpans, List.mem_cons, List.mem_singleton, or_false, true_or, or_true]
      | step first rest =>
          refine ⟨(0, (LaderDeclCode first).length), ?_, by simp, ?_⟩
          · simp only [LaderSpans, List.mem_append, List.mem_singleton, Nat.zero_add, true_or, or_true]
          · have hpos := LaderDeclCode.laenge_pos first
            omega

private theorem laderLage_startRahmen (u : Ast.Unit) (scope : Scope) (platform : Plattform)
    (regions : List Strecke) :
    LaderLage u ({ Rahmen.start scope with platform := platform, arrivalRegions := regions } : Rahmen) := by
  constructor
  · intro f
    simp only [Rahmen.start] at f ⊢
    exact laderPcUnit_null u
  · intro k mem
    simp only [Rahmen.start] at mem
    cases mem

private theorem laderLage_startZustand {P : Plattform} {u : UnitMitSchranken} {a : AussenStart} :
    ∀ c, LaderLage u.baum ((I.startzustand (einheitMitSchranken P u) a).2.lokal c) := by
  intro c
  unfold I.startzustand
  dsimp only [einheitMitSchranken, elaborieren, Fragment.einheit]
  rw [show (fragment .unit u.baum).eintritte = (programm u.baum).eintritte from rfl]
  simp only [startdaten, Zustand.start]
  rw [programm_eintritte_none u.baum c]
  simp only [Option.getD_none]
  by_cases hc : c = eintritt
  · simp only [hc, if_true]
    exact laderLage_startRahmen u.baum (fragment .unit u.baum).eingang P a.regions
  · simp only [hc, if_false]
    exact laderLage_startRahmen u.baum (fragment .unit u.baum).eingang P []

private theorem laderLage_halt (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    (reason : Abschluss) : LaderLage u (r.halt reason) := by
  simpa only [LaderLage, Rahmen.halt] using here

private theorem laderLage_weiter (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    {b : Befehl} (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) : LaderLage u r.weiter := by
  constructor
  · intro f
    exact laderPcUnit_succVonLage u (here.1 f) lookup noDef notEnde
  · intro k mem
    exact here.2 k mem

private theorem laderLage_schreibe (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    (dst : Nat) (value : Option Dynamisch) {b : Befehl}
    (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) : LaderLage u (r.schreibe dst value) := by
  constructor
  · intro f
    simp only [Rahmen.schreibe] at f ⊢
    exact laderPcUnit_succVonLage u (here.1 f) lookup noDef notEnde
  · intro k mem
    simpa only [Rahmen.schreibe] using here.2 k mem

private theorem laderLage_verbraucheSchreibe (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    (dst : Nat) (q : Frage) (a : Antwort) {b : Befehl}
    (lookup : (programm u).code[r.pc]? = some b)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) :
    LaderLage u (verbraucheSchreibe dst q r a) := by
  unfold verbraucheSchreibe
  split
  · exact laderLage_schreibe u here dst _ lookup noDef notEnde
  · exact laderLage_halt u here _

private theorem laderLage_transferGrenze (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    {b : Befehl} (lookup : (programm u).code[r.pc]? = some b) (live : Nat → Bool)
    (stapel : Option Nat) (v : Int) :
    LaderLage u ((b.form.mitStapelgrenze stapel).uebertrag r live v) := by
  unfold Schrittform.mitStapelgrenze
  cases stapel with
  | none =>
      change LaderLage u (b.uebertrag r live v)
      exact LaderLage.uebertrag u here lookup (v := v)
  | some n =>
      change LaderLage u (r.begrenzeStapel (b.uebertrag r live v) n)
      unfold Rahmen.begrenzeStapel
      split
      · exact LaderLage.uebertrag u here lookup (v := v)
      · exact laderLage_halt u here _

private theorem laderLage_update (u : Ast.Unit) {frames : Kontext → Rahmen} {r : Rahmen} {c : Kontext}
    (ok : ∀ d, LaderLage u (frames d)) (new : LaderLage u r) :
    ∀ d, LaderLage u (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem laderLage_nach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat) (v : Int) :
    ∀ d, LaderLage u (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) := by
  unfold Schrittform.nach
  exact laderLage_update u ok
    (laderLage_transferGrenze u (ok c) lookup s.regionLive stapel v)

private theorem laderLage_verbraucheNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat)
    (noDef : ∀ name ps res g skip m calls eff, b ≠ .definiere name ps res g skip m calls eff)
    (notEnde : b ≠ .ende) :
    ∀ d, LaderLage u (((b.form.mitStapelgrenze stapel).verbraucheNach c s).lokal d) := by
  unfold Schrittform.verbraucheNach
  cases hna : s.naechsteAntwort c with
  | none =>
      simpa only [hna] using laderLage_nach u ok lookup stapel 0
  | some a =>
      simp only [hna]
      by_cases hg : AntwortEreignis.gueltigBeiCommit (s.lokal c).platform a
      · rw [if_pos hg]
        cases htr : Antwort.uebersetzt a.question a.reply with
        | none =>
            change ∀ d, LaderLage u (Function.update s.lokal c ((s.lokal c).weiter) d)
            exact laderLage_update u ok (laderLage_weiter u (ok c) (by simpa only [Zustand.verbrauche] using lookup) noDef notEnde)
        | some v =>
            change ∀ d, LaderLage u (Function.update s.lokal c
              (verbraucheSchreibe (b.operand (s.lokal c)).ziel a.question (s.lokal c) a.reply) d)
            exact laderLage_update u ok (laderLage_verbraucheSchreibe u (ok c)
              (b.operand (s.lokal c)).ziel a.question a.reply
              (by simpa only [Zustand.verbrauche] using lookup) noDef notEnde)
      · rw [if_neg hg]
        change ∀ d, LaderLage u (Function.update s.lokal c ((s.lokal c).halt Abschluss.ungueltigerWert) d)
        exact laderLage_update u ok (laderLage_halt u (ok c) _)

private theorem laderLage_faedenNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat) :
    ∀ d, LaderLage u (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have source := fragment_quellklassenrein .unit u b (List.mem_of_getElem? lookup)
  have notStarte : b.klasse ≠ .starte := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notBeende : b.klasse ≠ .beende := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notVerbinde : b.klasse ≠ .verbinde := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  cases stapel with
  | none =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact laderLage_nach u ok lookup none 0
  | some n =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact laderLage_nach u ok lookup (some n) 0

private theorem laderLage_ideal (u : UnitMitSchranken) {b : Befehl}
    {c : Kontext} {s u' : Zustand} {plans : List Plan}
    (ok : ∀ d, LaderLage u.baum (s.lokal d))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some b)
    (step : (b.form.mitStapelgrenze (schrankenAusDeklaration u.deklaration).stapel).ideal
      c s PUnit.unit plans u') :
    ∀ d, LaderLage u.baum (u'.lokal d) := by
  unfold Schrittform.ideal at step
  cases hk : b.klasse <;>
    simp only [Befehl.form, Schrittform.mitStapelgrenze, hk] at step
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    have hk' : b.klasse = .verbrauche := hk
    have notDef : ∀ n ps res g skip m calls eff, b ≠ .definiere n ps res g skip m calls eff := by
      intro n ps res g skip m calls eff eq
      rw [eq] at hk'
      simp only [Befehl.klasse] at hk'
      cases hk'
    have notEnd : b ≠ .ende := by
      intro eq
      rw [eq] at hk'
      simp only [Befehl.klasse] at hk'
      cases hk'
    exact laderLage_verbraucheNach u.baum ok lookup
      (schrankenAusDeklaration u.deklaration).stapel notDef notEnd
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, w, ⟨_, ⟨_, rfl⟩⟩⟩
        exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel w
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, w, ⟨_, ⟨_, rfl⟩⟩⟩
        exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel w
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, w, ⟨_, ⟨_, rfl⟩⟩⟩
        exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel w
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, w, ⟨_, ⟨_, rfl⟩⟩⟩
        exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel w
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, w, ⟨_, ⟨_, rfl⟩⟩⟩
        exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel w
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_faedenNach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_faedenNach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_faedenNach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel
  · cases step with
    | inl refused =>
        rcases refused with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_update u.baum ok (laderLage_halt u.baum (ok c) _)
    | inr allowed =>
        rcases allowed with ⟨_, ⟨_, rfl⟩⟩
        exact laderLage_faedenNach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0
  · obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact laderLage_nach u.baum ok lookup (schrankenAusDeklaration u.deklaration).stapel 0

private theorem laderLage_lauf {P : Plattform} {u : UnitMitSchranken} {h : Katalog.Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    ∀ c, LaderLage u.baum (s.lokal c) := by
  induction t generalizing s with
  | zero =>
      rw [((fragment .unit u.baum).laden_start P (schrankenAusDeklaration u.deklaration)
        (run.anfang.symm.trans cut)).1]
      exact laderLage_startZustand
  | succ t ih =>
      have tick := ρ.zeit.takt t
      rw [cut] at tick
      cases before : ρ.zeit.zustand t with
      | none =>
          rw [before] at tick
          cases tick with
          | wartet _ same _ => cases same
          | schritt _ step => cases step
      | some prev =>
          rw [before] at tick
          have ok := ih before
          cases tick with
          | wartet _ same _ => cases same; exact ok
          | schritt label step =>
              cases step with
              | schritt step =>
                  cases step with
                  | kontext _ _ rule effect =>
                      obtain ⟨b, head, instruction⟩ := rule
                      obtain ⟨_, _, _, v, protocol, _, after⟩ := effect
                      rw [after]
                      intro d
                      change LaderLage u.baum (v.lokal d)
                      rw [protokoll_lokal protocol]
                      have headPos := kopf_position head
                      exact laderLage_ideal u ok
                        (by simpa only [show (fragment .unit u.baum).code = (programm u.baum).code from rfl]
                          using headPos) instruction d
                  | antwort _ answer =>
                      obtain ⟨_, _, _, after⟩ := answer
                      rw [after]
                      exact ok
                  | interrupt _ interrupt =>
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, after⟩ := interrupt
                      rw [after]
                      exact ok
                  | absturz crash =>
                      obtain ⟨_, _, _, _, rfl⟩ := crash
                      intro d
                      unfold Zustand.wiederanlauf
                      dsimp only [einheitMitSchranken, elaborieren, Fragment.einheit, einrichtung,
                        Zustand.start]
                      rw [show (fragment .unit u.baum).eintritte = (programm u.baum).eintritte from rfl]
                      simp only [startdaten]
                      rw [programm_eintritte_none u.baum d]
                      simp only [Option.getD_none]
                      by_cases hd : d = eintritt
                      · simp only [hd, if_true]
                        exact laderLage_startRahmen u.baum (fragment .unit u.baum).eingang .x86_64 []
                      · simp only [hd, if_false]
                        exact laderLage_startRahmen u.baum (fragment .unit u.baum).eingang .x86_64 []
                  | iommu dma => rw [dma.lokal]; exact ok

theorem RueckkantenTaktBenanntBeweis : RueckkantenTaktBenanntAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered installed art
  by_contra hex
  have funNone : (s.lokal c).funktion = none := by
    cases hfun : (s.lokal c).funktion with
    | none => rfl
    | some name => exact False.elim (hex ⟨name, hfun⟩)
  obtain ⟨spurv, seen⟩ := tick.spur
  have lage := laderLage_lauf (P := P) (u := u) (h := h) (ρ := ρ) run t tick.erster c
  have pcUnit : LaderPcUnit u.baum (s.lokal c).pc := lage.1 funNone
  have noBack := laderPcUnit_keinRuecken u.baum pcUnit tick.kopf
  have edge : ∃ d, Rueckkantenbefehl d b := by
    cases b <;> simp only [kostenTaktart, reduceCtorEq] at art
    all_goals first
      | exact ⟨_, Or.inl rfl⟩
      | exact ⟨_, Or.inr ⟨_, rfl⟩⟩
      | cases art
  rcases edge with ⟨d, edge⟩
  exact noBack d edge

theorem kostenRestRueckkante : KostenRestRueckkanteAussage := by
  exact kostenRestRueckkante_ausBenannt RueckkantenTaktBenanntBeweis

end Gabbro.Core.Beobachtung
