module

public import Core.Beobachtung.SchrankenBeweise.KostenEndlichBeweise
public import Core.Beobachtung.SchrankenBeweise.BindungKosten
import Core.Ast.Semantik.Runtime.Atom.Klassenrein
import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every counted tick reaches an instruction of the source program at the
    active frame's position. Its successor frame is the one chosen by that
    instruction, with stack enforcement and the actual memory choice. -/
theorem kostenKopf_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int}
    (cut : ρ.zeit.zustand t = some s) (tick : ρ.zeit.spur t = some (.kontext c (), spurv)) :
    ∃ (after : Zustand) (b : Befehl) (plans : List Plan) (u' : Zustand),
      ρ.zeit.zustand (t + 1) = some after ∧
      (programm u.baum).code[(s.lokal c).pc]? = some b ∧
      (s.lokal c).Aktiv ∧
      (b.form.mitStapelgrenze (schrankenAusDeklaration u.deklaration).stapel).ideal
        c s () plans u' ∧ after.lokal = u'.lokal := by
  have step := ρ.zeit.takt t
  rw [cut, tick] at step
  generalize next : ρ.zeit.zustand (t + 1) = after at step ⊢
  cases step with
  | wartet label _ _ => cases label
  | schritt label step =>
    cases step with
    | schritt step =>
      cases step with
      | kontext _ _ rule effect =>
        cases label
        obtain ⟨b, head, instruction⟩ := rule
        obtain ⟨_, _, _, v, protocol, _, committed⟩ := effect
        refine ⟨_, b, _, _, rfl, kopf_position head,
          Ziel.Korrektheit.WaechterAnalyse.kopf_aktiv head, instruction, ?_⟩
        rw [committed]
        change v.lokal = _
        exact protokoll_lokal protocol
      | antwort _ _ | interrupt _ _ | absturz _ | iommu _ => cases label

theorem kontextkosten_fremderTakt {P : Plattform} {u : UnitMitSchranken}
    (ρ : Lauf (einheitMitSchranken P u)) {a n : Nat} {c : Kontext}
    (foreign : ∀ spurv, ρ.zeit.spur (a + n) ≠ some (.kontext c (), spurv)) :
    Kontextkosten ρ c a (n + 1) = Kontextkosten ρ c a n := by
  unfold Kontextkosten
  rw [I.zaehle]
  cases event : ρ.zeit.spur (a + n) with
  | none => simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
  | some label =>
    obtain ⟨kind, spurv⟩ := label
    cases kind with
    | kontext d w =>
      cases w
      have different : c ≠ d := fun same => foreign spurv (same ▸ event)
      simp only [decide_eq_false different, Bool.false_eq_true, ite_false, Nat.add_zero]
    | antwort _ | interrupt _ | absturz | iommu _ _ =>
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero]

/-- The tick cost of a crash-free interval follows from a potential consumed
    by counted ticks and preserved or reduced by all other ticks. The initial
    potential pays for every prefix, with the residual potential left over. -/
theorem FensterOhneAbsturzAussage.kontextkosten_potenzial {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext}
    (window : FensterOhneAbsturzAussage P u ρ a b) (budget : Nat → Nat)
    (own : ∀ t, a ≤ t → t < b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) → budget (t + 1) + 1 ≤ budget t)
    (other : ∀ t, a ≤ t → t < b →
      (∀ spurv, ρ.zeit.spur t ≠ some (.absturz, spurv)) →
      (¬ ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) → budget (t + 1) ≤ budget t) :
    ∀ n, a + n ≤ b → Kontextkosten ρ c a n + budget (a + n) ≤ budget a := by
  intro n
  induction n with
  | zero =>
    intro _
    simp only [Kontextkosten, I.zaehle, Nat.add_zero, Nat.zero_add, Nat.le_refl]
  | succ n ih =>
    intro upper
    have before : a + n < b := by omega
    have inside : a ≤ a + n := Nat.le_add_right _ _
    have spent := ih (Nat.le_of_lt before)
    change Kontextkosten ρ c a (n + 1) + budget (a + (n + 1)) ≤ budget a
    rw [← Nat.add_assoc a n 1]
    by_cases counted : ∃ spurv, ρ.zeit.spur (a + n) = some (.kontext c (), spurv)
    · obtain ⟨spurv, tick⟩ := counted
      rw [kontextkosten_schritt_gleich rfl tick]
      have drop := own (a + n) inside before ⟨spurv, tick⟩
      omega
    · have foreign := fun spurv tick => counted ⟨spurv, tick⟩
      rw [kontextkosten_fremderTakt ρ foreign]
      exact (Nat.add_le_add_left (other (a + n) inside before (window _ inside before) counted) _).trans spent


private theorem quellform_rahmen {b : Befehl} {c : Kontext} {s u : Zustand}
    {plans : List Plan} {stapel : Option Nat}
    (source : (b.klasse = .lokal ∨ b.klasse = .ruf) ∨ ∃ z, b = .zugriff z)
    (step : (b.form.mitStapelgrenze stapel).ideal c s () plans u) :
    let transfer := (b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive
    (∃ value, u.lokal = Function.update s.lokal c (transfer value)) ∨
      u.lokal = Function.update s.lokal c ((s.lokal c).halt .ungueltigerBereich) := by
  intro transfer
  rcases source with plain | ⟨z, rfl⟩
  · let f := b.form.mitStapelgrenze stapel
    have privateClass : f.klasse = .lokal ∨ f.klasse = .ruf ∨ f.klasse = .maskiere ∨
        f.klasse = .prioritaet ∨ f.klasse = .sendeUnterbrechung ∨ f.klasse = .leiteLeitung :=
      plain.elim Or.inl (fun call => .inr (.inl call))
    have transferred := ((f.ideal_privat privateClass c s () plans u).mp step).2
    exact .inl ⟨0, congrArg Zustand.lokal transferred⟩
  · have access : ((Befehl.zugriff z).form.mitStapelgrenze stapel).zugriffsschritt c s plans u := by
      cases z <;> exact step
    rcases access with ⟨_, _, refused⟩ | ⟨_, value, _, _, transferred⟩
    · exact .inr (congrArg Zustand.lokal refused)
    · exact .inl ⟨value, congrArg Zustand.lokal transferred⟩

/-- The frame transfer at a counted source tick changes only its acting
    frame. It either performs the instruction with the chosen read value
    or records a refused access. -/
theorem kostenRahmen_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv)) :
    ∃ b, (programm u.baum).code[(s.lokal c).pc]? = some b ∧ (s.lokal c).Aktiv ∧
      ((∃ value, after.lokal = Function.update s.lokal c
        ((b.form.mitStapelgrenze (schrankenAusDeklaration u.deklaration).stapel).uebertrag
          (s.lokal c) s.regionLive value)) ∨
        after.lokal = Function.update s.lokal c ((s.lokal c).halt .ungueltigerBereich)) := by
  obtain ⟨next, b, _, _, cut, lookup, active, step, locals⟩ := kostenKopf_imTakt first tick
  have same := Option.some.inj (last.symm.trans cut)
  subst next
  refine ⟨b, lookup, active, ?_⟩
  rw [locals]
  have source := fragment_quellklassenrein .unit u.baum b (List.mem_of_getElem? lookup)
  exact quellform_rahmen source step

/-- A counted instruction with a value-independent transfer reaches its
    proposed frame, or stops the context on refusal or stack overflow. -/
theorem kostenUebertrag_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int} {b : Befehl} {proposed : Rahmen}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some b)
    (transfer : ∀ value, b.uebertrag (s.lokal c) s.regionLive value = proposed) :
    ¬ (after.lokal c).Aktiv ∨ after.lokal c = proposed := by
  obtain ⟨executed, atHead, _, moved | refused⟩ := kostenRahmen_imTakt first last tick
  have same : executed = b := Option.some.inj (atHead.symm.trans lookup)
  subst executed
  · obtain ⟨value, frames⟩ := moved
    rw [frames, Function.update_self]
    cases cap : (schrankenAusDeklaration u.deklaration).stapel with
    | none =>
      exact .inr (by simpa only [Schrittform.mitStapelgrenze, cap, Befehl.form] using transfer value)
    | some limit =>
      simp only [Schrittform.mitStapelgrenze, Befehl.form, transfer, Rahmen.begrenzeStapel]
      split
      · exact .inr rfl
      · exact .inl fun active => by cases active.1
  · rw [refused, Function.update_self]
    exact .inl fun active => by cases active.1

/-- On a real prologue check, a fresh invocation either stops after this
    tick or consumes one activation of its declared function. The measure
    sequences of other functions and the saved stack stay unchanged. -/
theorem kostenMass_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t slot : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some (.pruefeMass slot))
    (fresh : (s.lokal c).mass = none) :
    let before := s.lokal c
    let out := after.lokal c
    ¬ out.Aktiv ∨ ∃ name value, before.funktion = some name ∧
      out.fortsetzungen = before.fortsetzungen ∧
      ∀ wanted, out.aktiveMasse wanted =
        if wanted = name.val then value :: before.aktiveMasse wanted else before.aktiveMasse wanted := by
  dsimp only
  have transfer : ∀ v, (Befehl.pruefeMass slot).uebertrag (s.lokal c) s.regionLive v =
      (s.lokal c).setzeMass slot := fun _ => rfl
  rcases kostenUebertrag_imTakt first last tick lookup transfer with halted | moved
  · exact .inl halted
  · rw [moved]
    by_cases active : ((s.lokal c).setzeMass slot).Aktiv
    · exact .inr ((s.lokal c).setzeMass_aktiveMasse slot fresh active)
    · exact .inl active

/-- Once the installed value has its source interval, a successful prologue
    consumes exactly one unit of the source declaration's depth allowance. -/
theorem kostenMassTiefenbudget_imTakt {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {t slot : Nat}
    {s after : Zustand} {c : Kontext} {spurv : SchrittSpur Zelle Int} {name : Identifier}
    {kern : FunktionsKern} {lo hi : Int}
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some (.pruefeMass slot))
    (fresh : (s.lokal c).mass = none) (named : (s.lokal c).funktion = some name)
    (found : findeKern u.baum.2 name = some kern) (interval : kern.massIntervall = some (lo, hi))
    (typed : (kostenGrenzen u.baum).RahmenGut (after.lokal c)) :
    ¬ (after.lokal c).Aktiv ∨
      kern.aktivierungen - ((after.lokal c).aktiveMasse name.val).length + 1 =
        kern.aktivierungen - ((s.lokal c).aktiveMasse name.val).length := by
  rcases kostenMass_imTakt first last tick lookup fresh with stopped | ⟨actual, value, owner, _, count⟩
  · exact .inl stopped
  · cases Option.some.inj (owner.symm.trans named)
    have ordered := massOrdnung_lauf (fragment .unit u.baum) P
      (schrankenAusDeklaration u.deklaration) (ρ := ρ) run last c
    have bounded := kostenMassAktivierungen_le typed ordered found interval
    have added := count name.val
    simp only [if_true, List.length_cons] at added
    have length := congrArg List.length added
    simp only [List.length_cons] at length
    exact .inr (by omega)

/-- A counted direct call, if it continues, carries all installed measures
    into the callee unchanged. Its prologue is charged separately. -/
theorem kostenRufMasse_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int} {name : Identifier} {args : List (Ty .value)}
    {bind : Option (Ty .value)}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some (.rufe name args bind)) :
    ¬ (after.lokal c).Aktiv ∨ ∀ wanted, (after.lokal c).aktiveMasse wanted = (s.lokal c).aktiveMasse wanted := by
  have transfer : ∀ v, (Befehl.rufe name args bind).uebertrag (s.lokal c) s.regionLive v =
      (s.lokal c).ruf name args bind := fun _ => rfl
  rcases kostenUebertrag_imTakt first last tick lookup transfer with halted | moved
  · exact .inl halted
  · rw [moved]
    exact .inr ((s.lokal c).ruf_aktiveMasse name args bind)

/-- Idle ticks, replies, interrupts and other contexts' ticks preserve this
    context's frame. Crash ticks are excluded by the enclosing window. -/
theorem FensterOhneAbsturzAussage.fremd_lokal {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b t : Nat} {c : Kontext} {s after : Zustand}
    (window : FensterOhneAbsturzAussage P u ρ a b) (lower : a ≤ t) (upper : t < b)
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (foreign : ∀ spurv, ρ.zeit.spur t ≠ some (.kontext c (), spurv)) :
    after.lokal c = s.lokal c := by
  have step := ρ.zeit.takt t
  rw [first, last] at step
  cases step with
  | wartet _ same _ => cases same; rfl
  | schritt label step =>
    cases step with
    | schritt step =>
      cases step with
      | @kontext _ _ _ _ d w _ _ _ _ =>
        cases w
        have different : c ≠ d := fun same => foreign _ (same ▸ label)
        obtain ⟨b, _, _, update | update⟩ := kostenRahmen_imTakt first last label
        · obtain ⟨_, update⟩ := update
          rw [update, Function.update_of_ne different]
        · rw [update, Function.update_of_ne different]
      | antwort _ answer =>
        obtain ⟨_, _, _, committed⟩ := answer
        rw [committed]
        rfl
      | interrupt _ interrupt =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, committed⟩ := interrupt
        rw [committed]
        rfl
      | absturz _ => exact False.elim (window t lower upper _ label)
      | iommu dma => rw [dma.lokal]


private theorem bindetGelesen_weiter_oder_halt (r : Rahmen) (dst : Nat)
    (ty : Ty .value) (value : Int) :
    (r.bindeGelesen dst ty value).pc = r.pc + 1 ∨
      ¬ (r.bindeGelesen dst ty value).Aktiv := by
  unfold Rahmen.bindeGelesen
  split
  · exact .inl rfl
  · exact .inr (fun active => by cases active.1)

private theorem endlicherZugriff_weiter_oder_halt (form : Zugriffsform)
    (finite : endlicherBefehl (.zugriff form) = true) (r : Rahmen) (value : Int) :
    (form.uebertrag r value).pc = r.pc + 1 ∨ ¬ (form.uebertrag r value).Aktiv := by
  cases form <;> first
    | exact .inl rfl
    | exact bindetGelesen_weiter_oder_halt r _ _ value
    | cases finite

/-- An access admitted by a successful finite estimate either advances by
    one instruction or halts the active frame. A confirming read that could
    retry is excluded at the reached instruction. -/
theorem schaetzeZugriff_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int} {z : Wirkungsklasse → KlassenKostenzeile}
    {tab : KostenTabelle} {E : Nat} {form : Zugriffsform}
    (estimated : schaetzeEinheit z tab u.baum = some E)
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some (.zugriff form)) :
    (after.lokal c).pc = (s.lokal c).pc + 1 ∨ ¬ (after.lokal c).Aktiv := by
  obtain ⟨b, head, _, transfer | refusal⟩ := kostenRahmen_imTakt first last tick
  have same := Option.some.inj (head.symm.trans lookup)
  subst b
  · obtain ⟨value, frames⟩ := transfer
    have finite := (schaetzeEinheit_gepruefteBefehle estimated (List.mem_of_getElem? lookup)).1
    rw [frames, Function.update_self]
    have next := endlicherZugriff_weiter_oder_halt form finite (s.lokal c) value
    cases limit : (schrankenAusDeklaration u.deklaration).stapel with
    | none => simpa only [Schrittform.mitStapelgrenze, limit, Befehl.form, Befehl.uebertrag] using next
    | some limitValue =>
      let proposed := form.uebertrag (s.lokal c) value
      change ((s.lokal c).begrenzeStapel proposed limitValue).pc = (s.lokal c).pc + 1 ∨
        ¬ ((s.lokal c).begrenzeStapel proposed limitValue).Aktiv
      rw [Rahmen.begrenzeStapel]
      by_cases fits : proposed.fortsetzungen.length ≤ limitValue
      · simpa only [if_pos fits] using next
      · rw [if_neg fits]
        exact .inr (fun active => by cases active.1)
  · rw [refusal, Function.update_self]
    exact .inr (fun active => by cases active.1)


theorem geladenerSchnitt_bleibt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a : Nat} {s : Zustand}
    (start : ρ.zeit.zustand a = some s) (n : Nat) :
    ∃ frameState, ρ.zeit.zustand (a + n) = some frameState := by
  induction n with
  | zero => exact ⟨s, start⟩
  | succ n ih =>
    obtain ⟨before, first⟩ := ih
    change ∃ frameState, ρ.zeit.zustand (a + n + 1) = some frameState
    have step := ρ.zeit.takt (a + n)
    rw [first] at step
    generalize next : ρ.zeit.zustand (a + n + 1) = after at step ⊢
    cases step with
    | wartet _ same _ => exact ⟨before, same⟩
    | schritt _ step =>
      cases step
      exact ⟨_, rfl⟩

/-- An active endpoint of a crash-free interval projects to the local walk
    of its counted instructions. The projection can stop at an operand
    prefix when every counted instruction stays inside that prefix and uses
    ordinary local evaluation. Refusal cannot lead to an active endpoint. -/
theorem FensterOhneAbsturzAussage.rahmenLauf_induktion {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext} {start : Zustand}
    {prefixCode suffix : List Befehl}
    (window : FensterOhneAbsturzAussage P u ρ a b)
    (loaded : ρ.zeit.zustand a = some start)
    (code : (programm u.baum).code = prefixCode ++ suffix)
    (localStep : ∀ t, a ≤ t → t < b → ∀ {s : Zustand} {spurv instruction},
      ρ.zeit.zustand t = some s → ρ.zeit.spur t = some (.kontext c (), spurv) →
      (programm u.baum).code[(s.lokal c).pc]? = some instruction →
      (s.lokal c).pc < prefixCode.length ∧
        ∀ value, instruction.uebertrag (s.lokal c) s.regionLive value = instruction.auswerten (s.lokal c))
    {Evidence : Rahmen → Prop}
    (initial : Evidence (start.lokal c))
    (extend : ∀ t {s after : Zustand} {spurv},
      ρ.zeit.zustand t = some s → ρ.zeit.spur t = some (.kontext c (), spurv) →
      Rahmen.Schritt prefixCode (s.lokal c) (after.lokal c) →
      Evidence (s.lokal c) → Evidence (after.lokal c))
    {n : Nat} (upper : a + n ≤ b) {out : Zustand}
    (last : ρ.zeit.zustand (a + n) = some out) (active : (out.lokal c).Aktiv) :
    Evidence (out.lokal c) := by
  induction n generalizing out with
  | zero =>
    cases Option.some.inj (loaded.symm.trans last)
    exact initial
  | succ n ih =>
    obtain ⟨before, first⟩ := geladenerSchnitt_bleibt loaded n
    have lower : a ≤ a + n := Nat.le_add_right _ _
    have inside : a + n < b := by omega
    by_cases own : ∃ spurv, ρ.zeit.spur (a + n) = some (.kontext c (), spurv)
    · obtain ⟨spurv, tick⟩ := own
      obtain ⟨instruction, lookup, running, _⟩ := kostenRahmen_imTakt first last tick
      obtain ⟨position, transfer⟩ := localStep (a + n) lower inside first tick lookup
      rcases kostenUebertrag_imTakt first last tick lookup transfer with halted | moved
      · exact False.elim (halted active)
      · have prefixLookup := lookup
        rw [code, List.getElem?_append_left position] at prefixLookup
        exact extend (a + n) (after := out) first tick
          ⟨instruction, running.1, running.2, prefixLookup, moved⟩
          (ih (Nat.le_of_lt inside) first running)
    · have same := window.fremd_lokal lower inside first last (fun spurv tick => own ⟨spurv, tick⟩)
      rw [same] at active ⊢
      exact ih (Nat.le_of_lt inside) first active

/-- An active interval endpoint is reached by the projected frame walk. -/
theorem FensterOhneAbsturzAussage.rahmenLauf {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {c : Kontext} {start : Zustand}
    {prefixCode suffix : List Befehl}
    (window : FensterOhneAbsturzAussage P u ρ a b)
    (loaded : ρ.zeit.zustand a = some start)
    (code : (programm u.baum).code = prefixCode ++ suffix)
    (localStep : ∀ t, a ≤ t → t < b → ∀ {s : Zustand} {spurv instruction},
      ρ.zeit.zustand t = some s → ρ.zeit.spur t = some (.kontext c (), spurv) →
      (programm u.baum).code[(s.lokal c).pc]? = some instruction →
      (s.lokal c).pc < prefixCode.length ∧
        ∀ value, instruction.uebertrag (s.lokal c) s.regionLive value = instruction.auswerten (s.lokal c))
    {n : Nat} (upper : a + n ≤ b) {out : Zustand}
    (last : ρ.zeit.zustand (a + n) = some out) (active : (out.lokal c).Aktiv) :
    Rahmen.Lauf prefixCode (start.lokal c) (out.lokal c) :=
  window.rahmenLauf_induktion loaded code localStep
    (Evidence := Rahmen.Lauf prefixCode (start.lokal c)) .start
    (fun _ {_ _ _} _ _ step walk => walk.schritt step) upper last active

/-- A frame budget needs a decrease proof only for the observed context's
    own steps. The rest of the run preserves its budget automatically. -/
theorem FensterOhneAbsturzAussage.kontextkosten_rahmenbudget {P : Plattform}
    {u : UnitMitSchranken} {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat}
    {c : Kontext} {start : Zustand}
    (window : FensterOhneAbsturzAussage P u ρ a b)
    (loaded : ρ.zeit.zustand a = some start) (budget : Rahmen → Nat)
    (step : ∀ t, a ≤ t → t < b → ∀ {s after spurv},
      ρ.zeit.zustand t = some s → ρ.zeit.zustand (t + 1) = some after →
      ρ.zeit.spur t = some (.kontext c (), spurv) →
      budget (after.lokal c) + 1 ≤ budget (s.lokal c))
    {n : Nat} (upper : a + n ≤ b) {last : Zustand}
    (final : ρ.zeit.zustand (a + n) = some last) :
    Kontextkosten ρ c a n + budget (last.lokal c) ≤ budget (start.lokal c) := by
  let rest (t : Nat) := ((ρ.zeit.zustand t).map (fun s => budget (s.lokal c))).getD 0
  have cut (t : Nat) (lower : a ≤ t) : ∃ s, ρ.zeit.zustand t = some s := by
    rw [← Nat.add_sub_of_le lower]
    exact geladenerSchnitt_bleibt loaded (t - a)
  have own (t : Nat) (lower : a ≤ t) (upper : t < b)
      (tick : ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) :
      rest (t + 1) + 1 ≤ rest t := by
    obtain ⟨s, before⟩ := cut t lower
    obtain ⟨after, next⟩ := cut (t + 1) (Nat.le_trans lower (Nat.le_succ _))
    obtain ⟨spurv, seen⟩ := tick
    simpa only [rest, before, next, Option.map_some, Option.getD_some] using
      step t lower upper before next seen
  have other (t : Nat) (lower : a ≤ t) (upper : t < b)
      (_ : ∀ spurv, ρ.zeit.spur t ≠ some (.absturz, spurv))
      (foreign : ¬ ∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) :
      rest (t + 1) ≤ rest t := by
    obtain ⟨s, before⟩ := cut t lower
    obtain ⟨after, next⟩ := cut (t + 1) (Nat.le_trans lower (Nat.le_succ _))
    have same := window.fremd_lokal lower upper before next (fun spurv seen => foreign ⟨spurv, seen⟩)
    simp only [rest, before, next, Option.map_some, Option.getD_some, same, Nat.le_refl]
  simpa only [rest, loaded, final, Option.map_some, Option.getD_some] using
    window.kontextkosten_potenzial rest own other n upper


/-- Both ways of opening an entry segment provide a fresh source frame.
    Startup inputs may affect the platform and the arrival grants. -/
theorem EintrittSegmentAussage.startRahmen {P : Plattform} {u : UnitMitSchranken}
    {h : Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b)
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (cut : ρ.zeit.zustand a = some s) :
    ∃ platform regions kanaele, s.lokal eintritt =
      { Rahmen.start (fragment .unit u.baum).eingang with
        platform := platform, arrivalRegions := regions, kanaele := kanaele } := by
  let p := fragment .unit u.baum
  let limits := schrankenAusDeklaration u.deklaration
  rcases segment.2.2 with initial | ⟨spurv, positive, crash⟩
  · subst a
    have started := (p.laden_start P limits (run.anfang.symm.trans cut)).1
    refine ⟨P, ρ.start.regions, p.oeffentlicheKanaele ρ.start, ?_⟩
    rw [started]
    rfl
  · have nextTime : a - 1 + 1 = a := by omega
    have nextCut : ρ.zeit.zustand (a - 1 + 1) = some s := by rw [nextTime]; exact cut
    have step := ρ.zeit.takt (a - 1)
    rw [nextCut, crash] at step
    generalize previous : ρ.zeit.zustand (a - 1) = before at step
    cases step with
    | wartet label _ _ => cases label
    | schritt label step =>
      cases step with
      | schritt step =>
        cases step with
        | absturz reset =>
          cases label
          obtain ⟨_, _, _, _, rfl⟩ := reset
          exact ⟨_, _, _, rfl⟩
        | kontext _ _ _ _ | antwort _ _ | interrupt _ _ | iommu _ => cases label

end Gabbro.Core.Beobachtung
