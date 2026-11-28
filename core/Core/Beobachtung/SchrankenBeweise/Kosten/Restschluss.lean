module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Fenster

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem kostenEinrichtung_ausTeilen
    (loops : KostenSchleifenEinrichtungAussage) (mass : KostenMassEinrichtungAussage)
    (P : Plattform) (u : UnitMitSchranken) (accepted : Akzeptiert (einheitMitSchranken P u))
    {h : Katalog.Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) (s : Zustand) (c : Kontext) (b : Befehl)
    (first : ρ.zeit.zustand t = some s) (good : (kostenGrenzen u.baum).ZustandGut s)
    (head : (programm u.baum).code[(s.lokal c).pc]? = some b)
    (tick : ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) :
    KostenEinrichtung u.baum b (s.lokal c) := by
  cases b
  all_goals first
    | exact (loops P u accepted run t s c _ first good head tick rfl).gueltig
    | exact (mass P u accepted run t s c _ first good head tick rfl).gueltig
    | exact True.intro

theorem kostenSchrittKorrespondenz_ausTeilen
    (loops : KostenSchleifenEinrichtungAussage) (mass : KostenMassEinrichtungAussage) :
    KostenSchrittKorrespondenzAussage :=
  kostenSchrittKorrespondenz_ausEinrichtung (fun P u accepted {_h} {_ρ} run t s c b first good head tick =>
    kostenEinrichtung_ausTeilen loops mass P u accepted run t s c b first good (kopf_position head) tick)

private theorem kostenRestTakt_ausTeilen
    (assign : KostenRestZuweisungAussage) (linear : KostenRestLinearAussage)
    (access : KostenRestZugriffAussage) (jump : KostenRestVorwaertskanteAussage)
    (setup : KostenRestSchleifenStartAussage) (test : KostenRestSchleifenTestAussage)
    (back : KostenRestRueckkanteAussage) (call : KostenRestRufAussage)
    (measure : KostenRestMassAussage) (ret : KostenRestRueckkehrAussage) :
    ∀ art, kostenRestTaktPflicht art := by
  intro art
  cases art
  · exact assign
  · exact linear
  · exact access
  · exact jump
  · exact setup
  · exact test
  · exact back
  · exact call
  · exact measure
  · exact ret

private theorem ohneZustand {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) {t : Nat} (missing : ρ.zeit.zustand t = none) :
    ρ.zeit.zustand (t + 1) = none ∧ ρ.zeit.spur t = none := by
  have step := ρ.zeit.takt t
  rw [missing] at step
  cases step with
  | wartet label same _ => exact ⟨same, label⟩
  | schritt _ step => cases step

/-- A local debit and a funded start imply the invariant at every loaded
    cut of a crash-free interval. The foreign tick uses exactly the same
    row and continuation budgets. -/
theorem FensterOhneAbsturzAussage.restbudget {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext}
    (window : FensterOhneAbsturzAussage P u ρ a b)
    {start : Zustand} (loaded : ρ.zeit.zustand a = some start)
    {E : Nat} (initial : KostenRestInvariant u.baum c start E 0)
    (step : ∀ t, a ≤ t → t < b → ∀ s after b, KostenEigentakt ρ t c s after b →
      KostenRestAbnahme u.baum c s after) :
    ∀ n, a + n ≤ b → ∃ s, ρ.zeit.zustand (a + n) = some s ∧
      KostenRestInvariant u.baum c s E (Kontextkosten ρ c a n) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨start, loaded, initial⟩
  | succ n ih =>
    intro upper
    have inside : a + n < b := by omega
    have lower : a ≤ a + n := Nat.le_add_right _ _
    obtain ⟨s, first, rest, budget, spent⟩ := ih (Nat.le_of_lt inside)
    obtain ⟨after, last⟩ := geladenerSchnitt_bleibt first 1
    refine ⟨after, ?_, ?_⟩
    · simpa only [Nat.add_assoc] using last
    · by_cases acting : ∃ spurv, ρ.zeit.spur (a + n) = some (.kontext c (), spurv)
      · obtain ⟨spurv, tick⟩ := acting
        obtain ⟨_, instruction, _, _, _, lookup, _, _, _⟩ := kostenKopf_imTakt first tick
        obtain ⟨next, value, debit⟩ := step _ lower inside s after instruction
          ⟨first, last, ⟨spurv, tick⟩, lookup⟩ rest budget
        rw [kontextkosten_schritt_gleich rfl tick]
        exact ⟨next, value, by omega⟩
      · have foreign := fun spurv tick => acting ⟨spurv, tick⟩
        rw [kontextkosten_fremderTakt ρ foreign]
        have same := kostenRestFremdtakt P u ρ a b (a + n) c s after
          window lower inside first last foreign
        exact ⟨rest, same.trans budget, spent⟩

private theorem kontextkosten_ohneZustand {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) {a : Nat} {c : Kontext}
    (missing : ρ.zeit.zustand a = none) (n : Nat) :
    ρ.zeit.zustand (a + n) = none ∧ Kontextkosten ρ c a n = 0 := by
  induction n with
  | zero => exact ⟨missing, rfl⟩
  | succ n ih =>
    obtain ⟨last, tick⟩ := ohneZustand ρ ih.1
    have foreign (spurv : SchrittSpur Zelle Int) :
        ρ.zeit.spur (a + n) ≠ some (.kontext c (), spurv) := by rw [tick]; exact fun e => nomatch e
    rw [kontextkosten_fremderTakt ρ foreign]
    exact ⟨by simpa only [Nat.add_assoc] using last, ih.2⟩

private theorem kostenRestAbschnitt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext} {E : Nat}
    (segment : EintrittSegmentAussage P u ρ a b)
    (initial : ∀ s, ρ.zeit.zustand a = some s → KostenRestInvariant u.baum c s E 0)
    (step : ∀ t s after b, KostenEigentakt ρ t c s after b → KostenRestAbnahme u.baum c s after) :
    Kontextkosten ρ c a (b - a) ≤ E := by
  cases cut : ρ.zeit.zustand a with
  | none =>
    rw [(kontextkosten_ohneZustand (c := c) ρ cut (b - a)).2]
    exact Nat.zero_le _
  | some start =>
    have upper : a + (b - a) ≤ b :=
      (Nat.add_sub_of_le (Nat.le_of_lt segment.1)).le
    obtain ⟨_, _, rest, _, spent⟩ := segment.2.1.restbudget cut (initial _ cut)
      (fun t _ _ => step t) (b - a) upper
    exact (Nat.le_add_right _ rest).trans spent

private theorem kostenAufruf_ausAbschnitt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext} {f : Identifier} {E : Nat}
    (window : AufrufFensterAussage P u ρ c f a b)
    (bound : ∀ i, EintrittSegmentAussage P u ρ i b → Kontextkosten ρ c i (b - i) ≤ E) :
    Kontextkosten ρ c a (b - a) ≤ E := by
  obtain ⟨_, _, _, _, _, _, _, _, nonempty, _, inner⟩ := window
  obtain ⟨i, lower, outer, first⟩ := eintrittAbschnitt_existiert ρ a
  have full : FensterOhneAbsturzAussage P u ρ i b := by
    intro t it tb
    by_cases ta : t < a
    · exact outer t it ta
    · exact inner t (Nat.le_of_not_gt ta) tb
  have edge : i = 0 ∨ ∃ spurv : SchrittSpur Zelle Int,
      0 < i ∧ ρ.zeit.spur (i - 1) = some (.absturz, spurv) := by
    rcases first with zero | ⟨k, spurv, rfl, tick⟩
    · exact Or.inl zero
    · exact Or.inr ⟨spurv, Nat.zero_lt_succ k, by simpa only [Nat.add_sub_cancel] using tick⟩
  have sum := kontextkosten_segmente ρ c i (a - i) (b - a)
  rw [Nat.add_sub_of_le lower, show a - i + (b - a) = b - i by omega] at sum
  have total := bound i ⟨lower.trans_lt nonempty, full, edge⟩
  omega

/-- The estimator proof needs only the fixed debit, installation and
    startup obligations. An invocation is a suffix of a crash-free boot
    segment, regardless of which cut its depth predicate chooses. -/
theorem kostenSchaetzerKorrekt_ausRestbudget
    (assign : KostenRestZuweisungAussage) (linear : KostenRestLinearAussage)
    (access : KostenRestZugriffAussage) (jump : KostenRestVorwaertskanteAussage)
    (setup : KostenRestSchleifenStartAussage) (test : KostenRestSchleifenTestAussage)
    (back : KostenRestRueckkanteAussage) (call : KostenRestRufAussage)
    (measure : KostenRestMassAussage) (ret : KostenRestRueckkehrAussage)
    (loops : KostenSchleifenEinrichtungAussage) (install : KostenMassEinrichtungAussage)
    (loader : KostenRestLaderAussage) (restart : KostenRestNeustartAussage) :
    KostenSchaetzerKorrektAussage := by
  intro P u tab z E accepted estimate h ρ run
  have good {t : Nat} {s : Zustand} (cut : ρ.zeit.zustand t = some s) :=
    KostenGrenzen.lauf (g := kostenGrenzen u.baum) (fragment .unit u.baum) P
      (schrankenAusDeklaration u.deklaration) (ρ := ρ) (h := h) run
      (fun t s c b first ok head tick =>
        (kostenEinrichtung_ausTeilen loops install P u accepted.1 run t s c b first ok
          (kopf_position head) tick).gueltig) t cut
  have debit (t : Nat) (c : Kontext) (s after : Zustand) (b : Befehl)
      (tick : KostenEigentakt ρ t c s after b) : KostenRestAbnahme u.baum c s after :=
    kostenRestTakt_ausTeilen assign linear access jump setup test back call measure ret
      (kostenTaktart b) P u tab z E accepted estimate run t c s after b tick (good tick.erster)
      (massOrdnung_lauf (fragment .unit u.baum) P (schrankenAusDeklaration u.deklaration)
        (ρ := ρ) (h := h) run tick.erster c)
      (kostenEinrichtung_ausTeilen loops install P u accepted.1 run t s c b
        tick.erster (good tick.erster) tick.kopf tick.spur) rfl
  have bound (c : Kontext) {a b : Nat} (segment : EintrittSegmentAussage P u ρ a b) :
      Kontextkosten ρ c a (b - a) ≤ E := by
    refine kostenRestAbschnitt segment ?_ (fun t => debit t c)
    intro s cut
    rcases segment.2.2 with initial | ⟨_, positive, _⟩
    · exact loader P u tab z E accepted estimate run a b s c segment initial cut
    · exact restart P u tab z E accepted estimate run a b s c segment positive cut
  exact ⟨fun c _ _ _ window => kostenAufruf_ausAbschnitt window (fun _ => bound c),
    fun _ _ => bound eintritt⟩

/-- Once the step and estimator roots are supplied, the checked ceiling
    discharges the cost and hold legs of the finite-bound root. -/
theorem kostenEndlichWurzel_ausBeweisen (steps : KostenSchrittKorrespondenzAussage)
    (estimate : KostenSchaetzerKorrektAussage) : KostenEndlichWurzelAussage :=
  ⟨steps, estimate, gebundenKHEndlich_ausKorrekt estimate⟩

end Gabbro.Core.Beobachtung
