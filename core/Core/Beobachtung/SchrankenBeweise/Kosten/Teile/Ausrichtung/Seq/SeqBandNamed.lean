module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Seq.SeqBand
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Orte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A one-tick release between two consecutive named reservation rows. -/
def SeqSprung (p p' : KostenRestOrt) (counts : Nat → Option Nat) : Prop :=
  p'.name.map Subtype.val = p.name.map Subtype.val ∧
  p'.zeile.wert counts + 1 ≤ p.zeile.wert counts

/-- A sequential band whose rows carry their owner per position. At every
    sequential instruction with a named row and a successor in the band, the
    successor row keeps the owner and releases one tick. A last instruction has
    no successor and therefore no obligation. -/
def SeqBandNamed (code : List Befehl) (places : List (Option KostenRestOrt)) : Prop :=
  places.length = code.length ∧
  ∀ i b counts, i + 1 < code.length → code[i]? = some b → sequentialArt b →
    places[i]? = some (some p) →
      ∃ p', places[i + 1]? = some (some p') ∧ SeqSprung p p' counts

theorem SeqBand.named {code : List Befehl} {rows : KostenRestProfil}
    {top footer : KostenRestZeile} {owner : Option Identifier}
    (band : SeqBand code rows top footer owner) :
    SeqBandNamed code (rows.map (fun r => some ⟨owner, r⟩)) := by
  obtain ⟨len, folge, _, _⟩ := band
  refine ⟨by simpa only [List.length_map] using len, ?_⟩
  intro i b counts hi head seq place
  obtain ⟨row, next, hrow, hnext, drop⟩ := folge i b counts hi head seq
  rw [List.getElem?_map, hrow, Option.some.injEq] at place
  cases place
  refine ⟨⟨owner, next⟩, ?_, ?_, ?_⟩
  · rw [List.getElem?_map, hnext]
    rfl
  · rfl
  · simpa only [KostenRestOrt.zeile] using drop

theorem SeqBandNamed.nil : SeqBandNamed [] [] := by
  refine ⟨rfl, ?_⟩
  intro i b counts hi
  simp only [List.length_nil] at hi
  omega

/-- A band with no named row needs no successor at any position. -/
theorem SeqBandNamed.keinNamed {code : List Befehl} {places : List (Option KostenRestOrt)}
    (len : places.length = code.length)
    (allNone : ∀ i, i < places.length → places[i]? = some none) :
    SeqBandNamed code places := by
  refine ⟨len, ?_⟩
  intro i b counts hi head seq here
  have inside : i < places.length := by omega
  rw [allNone i inside] at here
  cases here

/-- Composition with an explicit seam at the boundary. -/
theorem SeqBandNamed.append {c1 c2 : List Befehl}
    {p1 p2 : List (Option KostenRestOrt)}
    (v1 : SeqBandNamed c1 p1) (v2 : SeqBandNamed c2 p2)
    (seam : ∀ b counts, c1[c1.length - 1]? = some b → sequentialArt b →
      p1[p1.length - 1]? = some (some p) →
      ∃ p', p2[0]? = some (some p') ∧ SeqSprung p p' counts) :
    SeqBandNamed (c1 ++ c2) (p1 ++ p2) := by
  obtain ⟨len1, folge1⟩ := v1
  obtain ⟨len2, folge2⟩ := v2
  refine ⟨by simp only [List.length_append, len1, len2], ?_⟩
  intro i b counts hi head seq place
  rw [List.length_append] at hi
  by_cases left : i < c1.length
  · have head1 : c1[i]? = some b := by
      rwa [List.getElem?_append_left left] at head
    by_cases strict : i + 1 < c1.length
    · obtain ⟨p', next, sprung⟩ := folge1 i b counts strict head1 seq place
      refine ⟨p', ?_, sprung⟩
      rw [List.getElem?_append_left (by rw [len1]; exact left)]
      simpa only [len1] using (show p1[i + 1]? = some (some p') from next)
    · have isLast : i = c1.length - 1 := by omega
      have atLast : c1[c1.length - 1]? = some b := by simpa only [isLast] using head1
      have placeLast : p1[p1.length - 1]? = some (some p) := by
        have idx : i = p1.length - 1 := by omega
        simpa only [idx] using place
      obtain ⟨p', atFirst, sprung⟩ := seam b counts atLast seq placeLast
      refine ⟨p', ?_, sprung⟩
      rw [show i + 1 = p1.length by omega, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self]
      simpa only [len1] using atFirst
  · have lower : c1.length ≤ i := Nat.le_of_not_gt left
    have lowerRows : p1.length ≤ i := by omega
    have head2 : c2[i - c1.length]? = some b := by
      rw [List.getElem?_append_right lower] at head
      simpa only [len1] using head
    have place2 : p2[i - p1.length]? = some (some p) := by
      rw [List.getElem?_append_right lowerRows] at place
      simpa only [len1] using place
    obtain ⟨p', next, sprung⟩ := folge2 (i - c1.length) b counts (by omega) head2 seq place2
    refine ⟨p', ?_, sprung⟩
    rw [List.getElem?_append_right (by omega)]
    have idx : i + 1 - p1.length = (i - c1.length) + 1 := by omega
    simpa only [len1, idx] using next

/-- A seam whose left end is not sequential asks for no successor. -/
theorem SeqBandNamed.append_ende {c1 c2 : List Befehl}
    {p1 p2 : List (Option KostenRestOrt)}
    (v1 : SeqBandNamed c1 p1) (v2 : SeqBandNamed c2 p2)
    (nonempty1 : c1 ≠ []) (nonempty2 : c2 ≠ [])
    (lastNichtSeq : ∀ b, c1[c1.length - 1]? = some b → ¬ sequentialArt b) :
    SeqBandNamed (c1 ++ c2) (p1 ++ p2) := by
  apply SeqBandNamed.append v1 v2
  intro b counts last seq
  exact (lastNichtSeq b last seq).elim

/-- A named band of the whole program supplies the one-tick release at any
    aligned sequential instruction that has a successor in the code. -/
theorem seqBandNamed_release {u : Ast.Unit} {depth pc : Nat} {name : Option Identifier}
    {counts : Nat → Option Nat} {current : Nat} {b : Befehl}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows)
    (band : SeqBandNamed (programm u).code rows)
    (here : kostenRestAmOrt u depth pc name counts = some current)
    (head : (programm u).code[pc]? = some b) (seq : sequentialArt b)
    (pcBound : pc + 1 < (programm u).code.length) :
    ∃ next, kostenRestAmOrt u depth (pc + 1) name counts = some next ∧ next + 1 ≤ current := by
  unfold kostenRestAmOrt at here
  rw [profile] at here
  simp only [Option.bind_eq_bind, Option.bind_some] at here
  obtain ⟨place, atPlace, nameEq⟩ : ∃ place, rows[pc]? = some (some place) ∧
      place.name.map Subtype.val = name.map Subtype.val := by
    cases hrow : rows[pc]? with
    | none => simp only [hrow, Option.join_none, Option.bind_none] at here; cases here
    | some slot =>
        cases slot with
        | none => simp only [hrow, Option.join_none, Option.bind_none] at here; cases here
        | some place =>
            rw [hrow] at here
            simp only [Option.join_some, Option.bind_some] at here
            by_cases eqn : place.name.map Subtype.val = name.map Subtype.val
            · simp only [if_pos eqn, Option.some.injEq] at here
              exact ⟨place, hrow, eqn⟩
            · simp only [if_neg eqn] at here
              cases here
  obtain ⟨p', atNext, sprung⟩ := band.2 pc b counts pcBound head seq atPlace
  refine ⟨p'.zeile.wert counts, ?_, ?_⟩
  · unfold kostenRestAmOrt
    rw [profile]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.join_some]
    rw [atNext]
    simp only [Option.join_some, Option.bind_some]
    rw [sprung.1, nameEq]
  · rw [← here]
    exact sprung.2

end Gabbro.Core.Beobachtung
