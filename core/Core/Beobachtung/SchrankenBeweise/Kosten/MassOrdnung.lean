module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

def massEintrag (name : List Char) (owner : Option Identifier) (value : Option Nat) : Option Nat :=
  if (owner.map Subtype.val) == some name then value else none

def gespeicherteMasse (name : List Char) (stack : List Fortsetzung) : List Nat :=
  stack.filterMap (fun k => massEintrag name k.funktion k.mass)

/-- Installed measures for one function, innermost activation first. -/
def Rahmen.aktiveMasse (r : Rahmen) (name : List Char) : List Nat :=
  (massEintrag name r.funktion r.mass).toList ++ gespeicherteMasse name r.fortsetzungen

/-- A recursive entry installs a strictly smaller value than the nearest
    activation of its own function. -/
def Rahmen.MassOrdnung (r : Rahmen) : Prop :=
  ∀ name : List Char, (r.aktiveMasse name).Pairwise (· < ·)

private theorem gespeicherteMasse_ohneTreffer {name : List Char} {stack : List Fortsetzung}
    (missing : stack.find? (fun k => (k.funktion.map Subtype.val) == some name) = none) :
    gespeicherteMasse name stack = [] := by
  induction stack with
  | nil => rfl
  | cons k rest ih =>
    by_cases sameName : (k.funktion.map Subtype.val == some name) = true
    · simp only [List.find?_cons, sameName] at missing
      cases missing
    · have different := Bool.of_not_eq_true sameName
      simp only [List.find?_cons, different] at missing
      simp only [gespeicherteMasse, List.filterMap_cons, massEintrag, if_neg sameName]
      exact ih missing

private theorem gespeicherteMasse_ersterWert {name : List Char} {stack : List Fortsetzung}
    {k : Fortsetzung} {value : Nat}
    (found : stack.find? (fun k => (k.funktion.map Subtype.val) == some name) = some k)
    (measure : k.mass = some value) :
    ∃ tail, gespeicherteMasse name stack = value :: tail := by
  induction stack with
  | nil => cases found
  | cons head rest ih =>
    by_cases sameName : (head.funktion.map Subtype.val == some name) = true
    · simp only [List.find?_cons, sameName] at found
      cases found
      exact ⟨gespeicherteMasse name rest, by
        simp only [gespeicherteMasse, List.filterMap_cons, massEintrag, if_pos sameName, measure]⟩
    · have different := Bool.of_not_eq_true sameName
      simp only [List.find?_cons, different] at found
      obtain ⟨tail, eq⟩ := ih found
      exact ⟨tail, by
        simpa only [gespeicherteMasse, List.filterMap_cons, massEintrag, if_neg sameName] using eq⟩

private theorem Rahmen.MassOrdnung.gespeichert {r : Rahmen} (ordered : r.MassOrdnung) (name : List Char) :
    (gespeicherteMasse name r.fortsetzungen).Pairwise (· < ·) := by
  have old := ordered name
  cases eq : massEintrag name r.funktion r.mass with
  | none => simpa only [Rahmen.aktiveMasse, eq, Option.toList_none, List.nil_append] using old
  | some value =>
    simp only [Rahmen.aktiveMasse, eq, Option.toList_some, List.singleton_append] at old
    exact (List.pairwise_cons.mp old).2

private theorem Rahmen.MassOrdnung.eintragen {r : Rahmen} (ordered : r.MassOrdnung)
    {name : Identifier} (named : r.funktion = some name) (value : Nat)
    (less : match r.fortsetzungen.find? (fun k => (k.funktion.map Subtype.val) == some name.val) with
      | none => True
      | some k => ∃ old, k.mass = some old ∧ value < old) :
    { r with mass := some value : Rahmen }.MassOrdnung := by
  intro wanted
  by_cases same : wanted = name.val
  · subst wanted
    have saved := ordered.gespeichert name.val
    have below (n : Nat) (member : n ∈ gespeicherteMasse name.val r.fortsetzungen) : value < n := by
      cases found : r.fortsetzungen.find? (fun k => (k.funktion.map Subtype.val) == some name.val) with
      | none => rw [gespeicherteMasse_ohneTreffer found] at member; cases member
      | some k =>
        rw [found] at less
        obtain ⟨old, measure, smaller⟩ := less
        obtain ⟨tail, layout⟩ := gespeicherteMasse_ersterWert found measure
        rw [layout] at member saved
        rcases List.mem_cons.mp member with rfl | deeper
        · exact smaller
        · exact smaller.trans ((List.pairwise_cons.mp saved).1 n deeper)
    have selected : massEintrag name.val r.funktion (some value) = some value := by
      rw [named]
      change (if (some name.val == some name.val) = true then some value else none) = some value
      simp only [beq_self_eq_true, if_true]
    simpa only [Rahmen.aktiveMasse, selected, Option.toList_some, List.singleton_append] using
      List.pairwise_cons.mpr ⟨below, saved⟩
  · have different : ((r.funktion.map Subtype.val) == some wanted) = false := by
      rw [named]
      change (some name.val == some wanted) = false
      exact beq_eq_false_iff_ne.mpr (fun eq => same (Option.some.inj eq).symm)
    simpa only [Rahmen.aktiveMasse, massEintrag, different, Bool.false_eq_true, if_false,
      Option.toList_none, List.nil_append] using ordered.gespeichert wanted

private theorem pureRahmen (r : Rahmen) : (pure r : Id Rahmen) = r := rfl

private theorem Rahmen.setzeMass_fall (r : Rahmen) (slot : Nat) :
    (∃ reason, r.setzeMass slot = r.halt reason) ∨
      ∃ name value, r.funktion = some name ∧
        (match r.fortsetzungen.find? (fun k => (k.funktion.map Subtype.val) == some name.val) with
        | none => True
        | some k => ∃ old, k.mass = some old ∧ value < old) ∧
        r.setzeMass slot = { r with pc := r.pc + 1, mass := some value } := by
  cases named : r.funktion with
  | none =>
    exact .inl ⟨.ungueltigerWert, by simp only [Rahmen.setzeMass, Id.run, named, pureRahmen]⟩
  | some name =>
    cases read : r.zahl slot with
    | none =>
      exact .inl ⟨.abstieg name, by simp only [Rahmen.setzeMass, Id.run, named, read, pureRahmen]⟩
    | some value =>
      by_cases negative : value.zahl.wert < 0
      · exact .inl ⟨.abstieg name, by
          simp only [Rahmen.setzeMass, Id.run, named, read, if_pos negative, pureRahmen]⟩
      · cases previous : r.fortsetzungen.find? (fun k => (k.funktion.map Subtype.val) == some name.val) with
        | none =>
          refine .inr ⟨name, value.zahl.wert.toNat, rfl, ?_, ?_⟩
          · rw [previous]
            trivial
          · simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative, previous, pureRahmen]
        | some saved =>
          cases measure : saved.mass with
          | none =>
            exact .inl ⟨.abstieg name, by simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative,
              previous, measure, pureRahmen]⟩
          | some old =>
            by_cases excessive : old ≤ value.zahl.wert.toNat
            · exact .inl ⟨.abstieg name, by simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative,
                previous, measure, if_pos excessive, pureRahmen]⟩
            · refine .inr ⟨name, value.zahl.wert.toNat, rfl, ?_, ?_⟩
              · rw [previous]
                exact ⟨old, measure, Nat.lt_of_not_ge excessive⟩
              · simp only [Rahmen.setzeMass, Id.run, named, read, if_neg negative, previous, measure,
                  if_neg excessive, pureRahmen]

private theorem Rahmen.MassOrdnung.setzeMass {r : Rahmen} (ordered : r.MassOrdnung) (slot : Nat) :
    (r.setzeMass slot).MassOrdnung := by
  rcases r.setzeMass_fall slot with ⟨_, halted⟩ | ⟨_, value, named, smaller, installed⟩
  · rw [halted]
    exact ordered
  · rw [installed]
    exact ordered.eintragen named value smaller

/-- A successful check in a fresh activation prepends just that activation's
    measure to its function's sequence. Other functions retain their sequence. -/
theorem Rahmen.setzeMass_aktiveMasse (r : Rahmen) (slot : Nat)
    (fresh : r.mass = none) (active : (r.setzeMass slot).Aktiv) :
    ∃ name value, r.funktion = some name ∧
      (r.setzeMass slot).fortsetzungen = r.fortsetzungen ∧
      ∀ wanted, (r.setzeMass slot).aktiveMasse wanted =
        if wanted = name.val then value :: r.aktiveMasse wanted else r.aktiveMasse wanted := by
  rcases r.setzeMass_fall slot with ⟨_, halted⟩ | ⟨name, value, named, _, installed⟩
  · rw [halted] at active
    cases active.1
  · refine ⟨name, value, named, by rw [installed], ?_⟩
    intro wanted
    rw [installed]
    change (massEintrag wanted r.funktion (some value)).toList ++ gespeicherteMasse wanted r.fortsetzungen = _
    have empty : massEintrag wanted r.funktion r.mass = none := by
      simp only [fresh, massEintrag, ite_self]
    simp only [Rahmen.aktiveMasse, empty, Option.toList_none, List.nil_append]
    by_cases same : wanted = name.val
    · subst wanted
      have current : massEintrag name.val r.funktion (some value) = some value := by
        rw [named]
        change (if (some name.val == some name.val) = true then some value else none) = some value
        simp only [beq_self_eq_true, if_true]
      simp only [current, if_true, Option.toList_some, List.singleton_append]
    · have other : (some name.val == some wanted) = false :=
        beq_eq_false_iff_ne.mpr fun eq => same (Option.some.inj eq).symm
      have current : massEintrag wanted r.funktion (some value) = none := by
        rw [named]
        change (if (some name.val == some wanted) = true then some value else none) = none
        simp only [other, Bool.false_eq_true, if_false]
      simp only [current, if_neg same, Option.toList_none, List.nil_append]

/-- Pushing a call saves the caller's measure and installs no measure for
    the callee. A refused call also leaves the installed sequence intact. -/
theorem Rahmen.ruf_aktiveMasse (r : Rahmen)
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ∀ wanted, (r.ruf name args bind).aktiveMasse wanted = r.aktiveMasse wanted := by
  intro wanted
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals repeat' first | rfl | split
  all_goals
    have empty : massEintrag wanted (some name) none = none := by
      simp only [massEintrag, ite_self]
    cases measure : massEintrag wanted r.funktion r.mass <;>
      simp only [pureRahmen, Rahmen.aktiveMasse, gespeicherteMasse, List.filterMap_cons, empty, measure,
        Option.toList_none, Option.toList_some, List.nil_append, List.singleton_append]

private theorem Rahmen.MassOrdnung.ruf {r : Rahmen} (ordered : r.MassOrdnung)
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).MassOrdnung := by
  intro wanted
  rw [r.ruf_aktiveMasse name args bind wanted]
  exact ordered wanted

private theorem Rahmen.MassOrdnung.eintrittArgumente {r entry : Rahmen} {types : List (Ty .value)}
    (ordered : r.MassOrdnung) (prepared : r.eintrittArgumente types = some entry) :
    entry.MassOrdnung := by
  unfold Rahmen.eintrittArgumente at prepared
  split at prepared
  · cases prepared; exact ordered
  · split at prepared
    · cases prepared; exact ordered
    · cases prepared

/-- Returning to a caller removes the current activation from the measured
    sequence and leaves exactly the previously saved measures. -/
theorem Rahmen.rueckkehr_aktiveMasse (r : Rahmen) (value : Option Dynamisch)
    (hasCaller : r.fortsetzungen ≠ []) (name : List Char) :
    (r.rueckkehr value).aktiveMasse name = gespeicherteMasse name r.fortsetzungen := by
  cases layout : r.fortsetzungen with
  | nil => exact False.elim (hasCaller layout)
  | cons saved stack =>
    rw [Rahmen.rueckkehr, layout]
    cases measure : massEintrag name saved.funktion saved.mass <;>
      simp only [Rahmen.aktiveMasse, gespeicherteMasse, List.filterMap_cons, measure,
        Option.toList_none, Option.toList_some, List.singleton_append, List.nil_append]

private theorem Rahmen.MassOrdnung.rueckkehr {r : Rahmen} (ordered : r.MassOrdnung)
    (value : Option Dynamisch) : (r.rueckkehr value).MassOrdnung := by
  intro name
  by_cases empty : r.fortsetzungen = []
  · rw [Rahmen.rueckkehr, empty]
    simpa only [Rahmen.aktiveMasse, empty] using ordered name
  · rw [r.rueckkehr_aktiveMasse value empty name]
    exact ordered.gespeichert name

private theorem Rahmen.MassOrdnung.zugriff {r : Rahmen} (ordered : r.MassOrdnung)
    (form : Zugriffsform) (v : Int) : (form.uebertrag r v).MassOrdnung := by
  cases form <;> simp only [Zugriffsform.uebertrag]
  all_goals repeat' first | exact ordered | split | unfold Rahmen.bindeGelesen

private theorem Rahmen.MassOrdnung.faden {r : Rahmen} (ordered : r.MassOrdnung)
    (form : Fadenform) (v : Int) : (form.uebertrag r v).MassOrdnung := by
  cases form <;> simp only [Fadenform.uebertrag]
  all_goals repeat' first | exact ordered | split | unfold Rahmen.bindeGelesen

private theorem Rahmen.MassOrdnung.auswerten {r : Rahmen} (ordered : r.MassOrdnung)
    (b : Befehl) (live : Nat → Bool) : (b.auswerten r live).MassOrdnung := by
  cases b <;> simp only [Befehl.auswerten, Id.run]
  all_goals try exact ordered
  case rufe => exact ordered.ruf _ _ _
  case zurueck => exact ordered.rueckkehr _
  case rueckVoid => exact ordered.rueckkehr _
  case pruefeMass => exact ordered.setzeMass _
  case zugriff => exact ordered.zugriff _ _
  case faden => exact ordered.faden _ _
  case starte =>
    repeat' first
    | exact ordered
    | exact (ordered.eintrittArgumente (by assumption)).ruf _ _ _
    | split
  case whileTest =>
    repeat' first | exact ordered | split | unfold Rahmen.pass
  case forTest =>
    repeat' first | exact ordered | split | unfold Rahmen.pass
  case bindeRegion =>
    simp only [Rahmen.bindeRegion, Id.run]
    repeat' first | exact ordered | split
  all_goals repeat' first | exact ordered | split

private theorem Rahmen.MassOrdnung.uebertrag {r : Rahmen} (ordered : r.MassOrdnung)
    (b : Befehl) (live : Nat → Bool) (v : Int) : (b.uebertrag r live v).MassOrdnung := by
  cases b <;> simp only [Befehl.uebertrag] <;>
    first | exact ordered.auswerten _ _ | exact ordered.zugriff _ _ | exact ordered.faden _ _

/-- Every active or suspended chain in an admitted run orders its installed
    measures strictly by activation, across context switches and crash resets. -/
theorem massOrdnung_lauf (p : Fragment) (platform : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {h : Katalog.Umgebung} {ρ : Lauf (p.einheit platform bounds)}
    (run : Laeufe (p.einheit platform bounds) h ρ) {t : Nat} {s : Zustand}
    (cut : ρ.zeit.zustand t = some s) (c : Kontext) : (s.lokal c).MassOrdnung := by
  refine rahmenInvariant_lauf p platform bounds run ?_ ?_ ?_ (fun _ ok _ => ok) (fun _ _ ok => ok)
    (fun _ _ _ => List.Pairwise.nil) t cut c
  · intro scope pc platform regions kanaele name
    exact List.Pairwise.nil
  · intro _ _ acting b _ ordered _ _ v
    exact (ordered acting).uebertrag b _ v
  · intro r ordered dst q a
    unfold verbraucheSchreibe
    split <;> exact ordered

/-- A per-frame measure bound covers every measure of that function in the
    active chain, including values read from saved continuations. -/
theorem KostenGrenzen.aktiveMasse {g : KostenGrenzen} {r : Rahmen} (good : g.RahmenGut r)
    (name : Identifier) {n : Nat} (member : n ∈ r.aktiveMasse name.val) :
    g.mass (some name) n := by
  have gelesen {owner : Option Identifier} {value : Option Nat}
      (stored : massEintrag name.val owner value = some n) :
      owner = some name ∧ value = some n := by
    unfold massEintrag at stored
    split at stored
    · rename_i same
      have selected : owner.map Subtype.val = some name.val := beq_iff_eq.mp same
      cases owner with
      | none => cases selected
      | some actual =>
        change some actual.val = some name.val at selected
        have eq : actual = name := Subtype.ext (Option.some.inj selected)
        subst actual
        exact ⟨rfl, stored⟩
    · cases stored
  simp only [Rahmen.aktiveMasse, List.mem_append, Option.mem_toList, gespeicherteMasse,
    List.mem_filterMap] at member
  rcases member with active | ⟨saved, present, selected⟩
  · obtain ⟨owner, value⟩ := gelesen active
    exact owner ▸ good.1.2.2 n value
  · obtain ⟨owner, value⟩ := gelesen selected
    exact owner ▸ (good.2 saved present).2.2 n value

/-- Strictly ordered measures inside an integer interval occupy at most one
    activation per integer. The interval premise includes saved activations. -/
theorem Rahmen.MassOrdnung.aktivierungen_le {r : Rahmen} (ordered : r.MassOrdnung)
    (name : List Char) {lo hi : Int}
    (range : ∀ n ∈ r.aktiveMasse name, lo ≤ (n : Int) ∧ (n : Int) ≤ hi) :
    (r.aktiveMasse name).length ≤ (hi - lo).toNat + 1 := by
  have count (values : List Nat) (sorted : values.Pairwise (· < ·)) (lower : Int)
      (inside : ∀ n ∈ values, lower ≤ (n : Int) ∧ (n : Int) ≤ hi) :
      (values.length : Int) ≤ max 0 (hi + 1 - lower) := by
    induction values generalizing lower with
    | nil => exact le_max_left _ _
    | cons value rest ih =>
      obtain ⟨deeper, tailSorted⟩ := List.pairwise_cons.mp sorted
      obtain ⟨low, high⟩ := inside value List.mem_cons_self
      have tailCount := ih tailSorted ((value : Int) + 1) (by
        intro n mem
        have lt := deeper n mem
        exact ⟨by omega, (inside n (List.mem_cons_of_mem _ mem)).2⟩)
      simp only [List.length_cons] at *
      omega
  have bounded := count _ (ordered name) lo range
  omega

end Gabbro.Core.Ast.Semantik
