module

public import Core.Annahme.Klausel.Wirkung.Pruefer
public import Core.Annahme.Klausel.Wirkung.Aufruf
public import Core.Annahme.Klausel.Wirkung.GutErhaltung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine



/-- `effs E`: every step of the call of `f` — the head in the body of `f`
    or in the body of a direct callee — carries a class index admitted by
    `E`. A function whose callee uses an undeclared class is rejected. -/
def pruefeEffs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v => (huelleKoerper p.code f).all fun b => decide ((klassenIndex b.klasse) ∈ v.effs)

theorem pruefeEffs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeEffs p f = true)
    {b : Befehl} (hmem : b ∈ huelleKoerper p.code f) : klassenIndex b.klasse ∈ v.effs := by
  simp only [pruefeEffs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  have hall := decide_eq_true_eq.mp hall
  exact hall

/-- `refs R`: every memory or authority access of the call hull stays
    inside `R`. -/
def pruefeRefs (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      (huelleKoerper p.code f).all fun b => (befehlRessourcen b).all fun r => decide (r ∈ v.refs)

theorem pruefeRefs_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeRefs p f = true)
    {b : Befehl} (hmem : b ∈ huelleKoerper p.code f) :
    ∀ r ∈ befehlRessourcen b, r ∈ v.refs := by
  simp only [pruefeRefs, hvertrag] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  intro r hr
  have hall2 := (List.all_eq_true.mp hall) r hr
  exact decide_eq_true_eq.mp hall2

/-- Without `moves` the function hands no authority of the caller away: no
    transferring step occurs in the call hull. -/
def pruefeMovesWeg (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | some ign => false
      | none => (huelleKoerper p.code f).all fun b => decide (uebertraegt b = false)

theorem pruefeMovesWeg_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hmoves : v.moves = none)
    (hok : pruefeMovesWeg p f = true)
    {b : Befehl} (hmem : b ∈ huelleKoerper p.code f) : uebertraegt b = false := by
  simp only [pruefeMovesWeg, hvertrag, hmoves] at hok
  have hall := (List.all_eq_true.mp hok) b hmem
  have hall := decide_eq_true_eq.mp hall
  exact hall

/-- With `moves` the handover is realised in the hull: a transferring step is
    present in the body of `f` or of a direct callee. -/
def pruefeMovesVorhanden (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      match v.moves with
      | none => false
      | some ign => (huelleKoerper p.code f).any uebertraegt

theorem pruefeMovesVorhanden_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeMovesVorhanden p f = true) :
    ∃ b ∈ huelleKoerper p.code f, uebertraegt b = true := by
  simp only [pruefeMovesVorhanden, hvertrag] at hok
  cases hm : v.moves with
  | none =>
      simp only [hm] at hok
      cases hok
  | some m =>
      simp only [hm] at hok
      exact List.any_eq_true.mp hok

/-- The defined function names of flat code. -/
def definierteNamen (code : List Befehl) : List (List Char) :=
  code.filterMap Befehl.funktionsname

/-- Every call and start target of flat code. -/
def rufZieleAlle (code : List Befehl) : List Identifier :=
  code.flatMap fun b => (rufName b).toList ++ (starteName b).toList

/-- `load M`: every call in the hull and the entry target go to a defined
    function or a declared interface. -/
def pruefeLoad (p : Programm9) (f : Identifier) : Bool :=
  match vertragVon p f with
  | none => false
  | some v =>
      let definiert := definierteNamen p.code
      ((rufZieleAlle (huelleKoerper p.code f)) ++ (starteZiel p.code).toList).all fun z =>
        decide (z.val ∈ definiert) || decide (String.mk z.val ∈ v.load)

theorem pruefeLoad_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeLoad p f = true)
    {z : Identifier}
    (hmem : z ∈ rufZieleAlle (huelleKoerper p.code f) ∨ z ∈ (starteZiel p.code).toList) :
    z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load := by
  simp only [pruefeLoad, hvertrag] at hok
  have hmem' : z ∈ (rufZieleAlle (huelleKoerper p.code f) ++ (starteZiel p.code).toList) := by
    rcases hmem with h | h
    · exact List.mem_append.mpr (Or.inl h)
    · exact List.mem_append.mpr (Or.inr h)
  have hall := (List.all_eq_true.mp hok) z hmem'
  simp only [Bool.or_eq_true] at hall
  rcases hall with hall | hall
  · exact Or.inl (decide_eq_true_eq.mp hall)
  · exact Or.inr (decide_eq_true_eq.mp hall)

/-- The shared witness name for the transitive counter-programs. -/
def transF : Identifier :=
  keywordName 'f' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

/-- The callee of the transitive counter-programs. -/
def transG : Identifier :=
  keywordName 'g' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

/-- The undeclared target of the transitive load counter-program. -/
def transH : Identifier :=
  keywordName 'h' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

/-- A caller `f` whose callee `g` carries an effect class outside `v.effs`
    is rejected: the hull check sees the callee body. -/
def EffsCalleeAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ v.effs = [0, 1] ∧ pruefeEffs p f = false

theorem effs_callee_abgelehnt : EffsCalleeAbgelehntAussage :=
  ⟨⟨[.definiere transF [] none 0 3 false [] none, .rufe transG [] none, .rueckVoid,
      .definiere transG [] none 0 2 false [] none, .maskiere 0 false,
      .starte transF, .ende],
    [(transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩,
    rfl, rfl, rfl⟩

/-- A caller `f` whose callee `g` touches an undeclared resource is
    rejected. -/
def RefsCalleeAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ v.refs = [] ∧ pruefeRefs p f = false

theorem refs_callee_abgelehnt : RefsCalleeAbgelehntAussage :=
  ⟨⟨[.definiere transF [] none 0 3 false [] none, .rufe transG [] none, .rueckVoid,
      .definiere transG [] none 0 2 false [] none, .emit 0 0,
      .starte transF, .ende],
    [(transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩,
    rfl, rfl, rfl⟩

/-- A caller `f` without a `moves` clause whose callee `g` hands authority
    away is rejected. -/
def MovesCalleeAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ v.moves = none ∧ pruefeMovesWeg p f = false

theorem moves_callee_abgelehnt : MovesCalleeAbgelehntAussage :=
  ⟨⟨[.definiere transF [] none 0 3 false [] none, .rufe transG [] none, .rueckVoid,
      .definiere transG [] none 0 2 false [] none, .faden (.beende 0),
      .starte transF, .ende],
    [(transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩,
    rfl, rfl, rfl⟩

/-- A caller `f` whose callee `g` calls an undeclared target is rejected. -/
def LoadCalleeAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ v.load = [] ∧ pruefeLoad p f = false

theorem load_callee_abgelehnt : LoadCalleeAbgelehntAussage :=
  ⟨⟨[.definiere transF [] none 0 3 false [] none, .rufe transG [] none, .rueckVoid,
      .definiere transG [] none 0 2 false [] none, .rufe transH [] none,
      .starte transF, .ende],
    [(transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    transF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩,
    rfl, rfl, rfl⟩

/-- The chain law of the call hull (Kettengesetz): a hull member lies in the
    watched body or in the body of a direct callee. -/
theorem huelle_kette {code : List Befehl} {f : Identifier} {b : Befehl} :
    b ∈ huelleKoerper code f ↔
      b ∈ koerperVon code f ∨ ∃ g ∈ direkteRufe code f, b ∈ koerperVon code g := by
  simp only [huelleKoerper, List.mem_append, List.mem_flatMap]

/-- Call sites vanish with the call targets: an empty recorded call table
    leaves no call instruction in the body. -/
theorem rufStellenAux_filterMap {body : List Befehl} {k : Nat}
    (h : rufStellenAux body k = []) :
    body.filterMap rufName = [] := by
  induction body generalizing k with
  | nil => rfl
  | cons hd tl ih =>
      cases hhd : rufName hd with
      | some name =>
          simp only [rufStellenAux, hhd] at h
          cases h
      | none =>
          simp only [rufStellenAux, hhd] at h
          have iht := ih (k := k + 1) h
          simp only [List.filterMap, hhd]
          exact iht

/-- A body without recorded call sites calls nothing. -/
theorem direkteRufe_leer {code : List Befehl} {h : Identifier}
    (hempty : rufStellen (koerperVon code h) = []) :
    direkteRufe code h = [] := by
  unfold direkteRufe rufStellen at hempty ⊢
  exact rufStellenAux_filterMap hempty

/-- Collapse of the call hull (Kollaps): under the one-level discipline the
    hull of a non-entry function is its own body, since every other body is
    call-free. -/
theorem huelle_kollaps {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt g : Identifier} (hfakten : StrukturFakten code tab haupt)
    {start len : Nat} (hmem : (g, start, len) ∈ tab) (hne : g.val ≠ haupt.val) :
    huelleKoerper code g = koerperVon code g := by
  have hempty : direkteRufe code g = [] := by
    rcases hfakten.blaetter _ hmem with hval | hleer
    · exact (hne hval).elim
    · exact direkteRufe_leer hleer
  apply List.ext
  intro b
  rw [huelle_kette]
  constructor
  · intro h
    rcases h with h | ⟨g, hg, _⟩
    · exact h
    · rw [hempty] at hg
      cases hg
  · intro h
    exact Or.inl h

end Gabbro.Core.Annahme.Klausel.Wirkung
