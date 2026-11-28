module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.Quellanschluss
public import Core.Beobachtung.Fluss.Beschriftung.Offen.Ruf
public import Core.Beobachtung.Fluss.Beschriftung.Beweise.QuellSprung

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
    simpa only [List.any_map, Function.comp_def, id_eq] using flags.1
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

/-- A saved temporary or local can become visible at return only if it was visible
    at the call. A result binding occupies the new top slot. -/
def QuellFortsetzungKante (β : Beschriftung) (k : Fortsetzung) : Prop :=
  (∀ slot, oeffentlich (β.temp k.pc slot) = true →
    oeffentlich (β.temp (k.pc - 1) slot) = true) ∧
  ∀ i, oeffentlich (β.lokal k.pc (i + (if k.eingang.isSome then 1 else 0))) = true →
    oeffentlich (β.lokal (k.pc - 1) i) = true

theorem quellFortsetzung_gepruefterAufruf (p : Fragment) (k : Fortsetzung)
    {binding : Option (Ast.Ty .value)} (code : p.code[pc]? = some (.rufe name args binding))
    (checked : p.pruefeFluss p.quellFlusszeilen = true) (resume : k.pc = pc + 1) :
    QuellFortsetzungKante p.quellBeschriftung k := by
  have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
  rw [p.quellFlusszeilen_deutung] at flow
  have call := flow pc (.rufe name args binding) code
  have saved : k.pc - 1 = pc := by omega
  exact ⟨fun slot _ => saved.symm ▸ call.1 slot, fun i _ => saved.symm ▸ call.2 i⟩

/-- Return restores precisely the public part of the caller, with a new result
    binding when present and public. -/
def QuellFortsetzungRueckkehrAussage : Prop :=
  ∀ (β : Beschriftung) (k₁ k₂ : Fortsetzung) (r₁ r₂ : Rahmen) result₁ result₂,
    QuellFortsetzungKante β k₁ →
    quellFortsetzungSicht β k₁ = quellFortsetzungSicht β k₂ →
    (oeffentlich (β.lokal k₁.pc 0) = true → result₁ = result₂) →
    let left := (({ r₁ with fortsetzungen := [k₁] }).rueckkehr result₁).sicht β
    let right := (({ r₂ with fortsetzungen := [k₂] }).rueckkehr result₂).sicht β
    left.temp = right.temp ∧ left.lokale = right.lokale

theorem quellFortsetzungRueckkehr : QuellFortsetzungRueckkehrAussage := by
  intro β k₁ k₂ r₁ r₂ result₁ result₂ edge view resultEq
  have pc := congrArg Fortsetzung.pc view
  change k₁.pc = k₂.pc at pc
  have binds := congrArg Fortsetzung.eingang view
  change k₁.eingang = k₂.eingang at binds
  have temps := congrArg Fortsetzung.temp view
  have locals := congrArg Fortsetzung.lokale view
  simp only [quellFortsetzungSicht] at temps locals
  rw [← pc] at temps locals
  refine ⟨?_, ?_⟩
  · change (fun s => if oeffentlich (β.temp k₁.pc s) then k₁.temp s else none) =
      (fun s => if oeffentlich (β.temp k₂.pc s) then k₂.temp s else none)
    rw [← pc]
    funext slot
    by_cases publicSlot : oeffentlich (β.temp k₁.pc slot) = true
    · simpa only [publicSlot, edge.1 slot publicSlot, if_true] using congrFun temps slot
    · simp only [if_neg publicSlot]
  · change maskiereLokal (β.lokal k₁.pc) 0
      (match k₁.eingang with
       | none => k₁.lokale
       | some target => result₁.bind (wertIn target) :: k₁.lokale) =
      maskiereLokal (β.lokal k₂.pc) 0
      (match k₂.eingang with
       | none => k₂.lokale
       | some target => result₂.bind (wertIn target) :: k₂.lokale)
    rw [← pc, ← binds]
    cases binding : k₁.eingang with
    | none =>
      exact maskiereLokal_gleich_mono (fun i => by
        simpa only [binding, Option.isSome_none, Bool.false_eq_true, if_false, Nat.add_zero] using
          edge.2 i) 0 _ _ locals
    | some target =>
      apply maskiere_einschieben _ (fun publicSlot => congrArg (·.bind (wertIn target)) (resultEq publicSlot))
        locals
      intro i
      simpa only [binding, Option.isSome_some, if_true] using edge.2 i

def QuellFortsetzungRueckkehrErfuellbarAussage : Prop :=
  ∃ (β : Beschriftung) (k₁ k₂ : Fortsetzung),
    k₁.lokale ≠ k₂.lokale ∧ k₁.eingang = some .bool ∧
    oeffentlich (β.lokal (k₁.pc - 1) 0) = false ∧
    oeffentlich (β.lokal k₁.pc 0) = true ∧
    QuellFortsetzungKante β k₁ ∧ quellFortsetzungSicht β k₁ = quellFortsetzungSicht β k₂

theorem quellFortsetzungRueckkehr_erfuellbar : QuellFortsetzungRueckkehrErfuellbarAussage := by
  let β : Beschriftung := { lokal := fun pc i => quellEtikett (if pc = 0 then i == 0 else i == 1) }
  let left : Fortsetzung := ⟨1, fun _ => none, [some ⟨.bool, false⟩], fun _ => none, fun _ => none,
    none, none, some .bool⟩
  let right : Fortsetzung := { left with lokale := [some ⟨.bool, true⟩] }
  refine ⟨β, left, right, ?_, rfl, pegel_secret_verborgen, oeffentlich_leer, ⟨?_, ?_⟩, rfl⟩
  · intro same
    cases same
  · exact fun _ _ => oeffentlich_leer
  · intro i
    cases i with
    | zero => exact fun exposed => (Bool.false_ne_true (pegel_secret_verborgen.symm.trans exposed)).elim
    | succ _ => exact fun _ => oeffentlich_leer

end Gabbro.Core.Beobachtung
