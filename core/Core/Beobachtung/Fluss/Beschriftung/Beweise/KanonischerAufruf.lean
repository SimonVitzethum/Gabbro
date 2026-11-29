module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellFortsetzung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Beobachtung Katalog

/-- Source comparison uses the call-site labels of saved registers and
    locals. The fragment's machine and execution rules are shared. -/
def Fragment.quellEinheit (p : Fragment) (platform : Plattform)
    (grenzen : Beobachtung.Schrankendaten Nat Rahmen := .leer) : Einheit :=
  { p.einheit platform grenzen with
    fluss := { p.flussdaten with
      lokal := fun _ => ⟨1, fun _ => ∅, fun r _ => r.quellSicht p.quellBeschriftung⟩ } }

end Gabbro.Core.Ast.Semantik

namespace Gabbro.Core.Beobachtung

open Ast.Semantik

/-- Source comparison hides saved values using the labels at their call sites. -/
def QuellKanonischerAufrufAussage : Prop :=
  ∀ (p : Fragment) platform grenzen c (frame : Rahmen),
    (((p.quellEinheit platform grenzen).fluss.lokal c).lesen frame ⟨0, Nat.zero_lt_one⟩).fortsetzungen =
      frame.fortsetzungen.map (quellFortsetzungSicht p.quellBeschriftung)

theorem quellKanonischerAufruf : QuellKanonischerAufrufAussage := by
  intro p platform grenzen c frame
  rfl

private def geheimerAufruf : Fragment :=
  { Fragment.leer with ausgangPegel := some [true] }

private def gesicherterRahmen (bit : Bool) : Rahmen :=
  { Rahmen.start [] with
    fortsetzungen := [⟨1, fun _ => none, [some ⟨.bool, bit⟩],
      fun _ => none, fun _ => none, none, none, none⟩] }

private theorem geheimerAufruf_pegel :
    _root_.Gabbro.Core.Beobachtung.oeffentlich (geheimerAufruf.quellBeschriftung.lokal 0 0) = false :=
  pegel_secret_verborgen

/-- Two different saved values disappear from the source comparison, while
    the old frame view continues to retain the saved local. -/
theorem quellKanonischerAufruf_erfuellbar :
    ∃ (p : Fragment) (platform : Katalog.Plattform) (c : Maschine.Kontext) (left right : Rahmen),
      p.hatGeheimeLokale = true ∧ left.fortsetzungen ≠ right.fortsetzungen ∧
      ((p.quellEinheit platform).fluss.lokal c).lesen left ⟨0, Nat.zero_lt_one⟩ =
        ((p.quellEinheit platform).fluss.lokal c).lesen right ⟨0, Nat.zero_lt_one⟩ := by
  refine ⟨geheimerAufruf, .x86_64, eintritt, gesicherterRahmen false, gesicherterRahmen true,
    rfl, ?_, ?_⟩
  · intro same
    have eq := congrArg Fortsetzung.lokale (List.cons.inj same).1
    cases eq
  · change (gesicherterRahmen false).quellSicht geheimerAufruf.quellBeschriftung =
      (gesicherterRahmen true).quellSicht geheimerAufruf.quellBeschriftung
    simp only [gesicherterRahmen, Rahmen.quellSicht, Rahmen.maskiereFortsetzungen,
      List.map_cons, List.map_nil, quellFortsetzungSicht, Nat.sub_self,
      maskiereLokal, geheimerAufruf_pegel, Bool.false_eq_true, if_false]

/-- The older statement refers to the unmasked continuation stack of the
    original fragment observation. Its unrestricted high case is false. -/
theorem quellAufrufGeheim_widerlegt : ¬ QuellAufrufGeheimAussage := by
  intro behauptet
  have stack := behauptet geheimerAufruf .x86_64 eintritt (gesicherterRahmen true) rfl
  have values := congrArg (fun ks => ks.head?.map Fortsetzung.lokale) stack
  simp only [Fragment.einheit, Fragment.flussdaten, (show geheimerAufruf.hatGeheimeLokale = true from rfl),
    if_true, Rahmen.sicht, gesicherterRahmen, List.map_cons, List.map_nil,
    List.head?_cons, Option.map_some, quellFortsetzungSicht, Nat.sub_self,
    maskiereLokal, geheimerAufruf_pegel, Bool.false_eq_true, if_false] at values
  cases values

theorem quellAufrufEtikett_widerlegt : ¬ QuellAufrufEtikettAussage :=
  fun alt => quellAufrufGeheim_widerlegt (fun p platform c frame _ => alt p platform c frame)

end Gabbro.Core.Beobachtung
