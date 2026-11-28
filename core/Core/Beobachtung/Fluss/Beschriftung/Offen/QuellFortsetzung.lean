module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Quellanschluss
public import Core.Beobachtung.Fluss.Beschriftung.Offen.Ruf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik

def QuellAufrufGeheimAussage : Prop :=
  ∀ (p : Fragment) platform c (frame : Rahmen), p.hatGeheimeLokale = true →
    (((p.einheit platform).fluss.lokal c).lesen frame ⟨0, Nat.zero_lt_one⟩).fortsetzungen =
      frame.fortsetzungen.map (quellFortsetzungSicht p.quellBeschriftung)

private theorem ohne_geheime_lokale (p : Fragment) (publicLocals : p.hatGeheimeLokale = false)
    (pc : Nat) : (p.lokalePegelBei pc).any id = false := by
  have flags := Bool.or_eq_false_iff.mp publicLocals
  have spans := Bool.or_eq_false_iff.mp flags.2
  have incoming : (p.eingang.map Ast.Binding.secret).any id = false := by
    simpa only [List.any_map, id_comp] using flags.1
  unfold Fragment.lokalePegelBei
  split
  · cases output : p.ausgangPegel with
    | none => exact incoming
    | some _ => exact (by simpa only [output, Option.getD_some] using spans.2)
  · cases found : p.lokalePegel.find? (fun (start, stop, _) => start ≤ pc && pc < stop) with
    | some row =>
      change row.2.2.any id = false
      apply Bool.eq_false_iff.mpr
      intro secret
      exact Bool.false_ne_true (spans.1.symm.trans
        (List.any_eq_true.mpr ⟨row, List.mem_of_find?_eq_some found, secret⟩))
    | none => exact incoming

private theorem quellFortsetzung_oeffentlich (p : Fragment)
    (publicLocals : p.hatGeheimeLokale = false) (k : Fortsetzung) :
    quellFortsetzungSicht p.quellBeschriftung k = k := by
  have localPublic (slot : Nat) :
      oeffentlich (p.quellBeschriftung.lokal (k.pc - 1) slot) = true := by
    have noSecret := ohne_geheime_lokale p publicLocals (k.pc - 1)
    unfold Fragment.quellBeschriftung
    cases entry : (p.lokalePegelBei (k.pc - 1))[slot]? with
    | none => simp only [entry, Option.getD_none, quellEtikett, Bool.false_eq_true,
        if_false, Pegel.zuEtikett, oeffentlich_leer]
    | some b =>
      cases b with
      | false => simp only [entry, Option.getD_some, quellEtikett, Bool.false_eq_true,
          if_false, Pegel.zuEtikett, oeffentlich_leer]
      | true =>
        exact (Bool.false_ne_true (noSecret.symm.trans
          (List.any_eq_true.mpr ⟨true, List.mem_of_getElem? entry, rfl⟩))).elim
  change { k with
    temp := fun slot => if oeffentlich (∅ : Etikett) then k.temp slot else none
    lokale := maskiereLokal (p.quellBeschriftung.lokal (k.pc - 1)) 0 k.lokale } = k
  simp only [oeffentlich_leer, if_true, maskiereLokal_allesOeffentlich localPublic]

theorem quellAufruf_zusammensetzen (high : QuellAufrufGeheimAussage) : QuellAufrufEtikettAussage := by
  intro p platform c frame
  cases publicLocals : p.hatGeheimeLokale with
  | true => exact high p platform c frame publicLocals
  | false =>
    change
      (if p.hatGeheimeLokale then frame.sicht p.quellBeschriftung else frame).fortsetzungen = _
    rw [publicLocals, if_neg Bool.false_ne_true]
    have same : quellFortsetzungSicht p.quellBeschriftung = id :=
      funext (quellFortsetzung_oeffentlich p publicLocals)
    rw [same, List.map_id]

end Gabbro.Core.Beobachtung
