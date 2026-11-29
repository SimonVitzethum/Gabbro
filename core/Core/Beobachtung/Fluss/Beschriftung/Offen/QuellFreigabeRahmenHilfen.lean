module

public import Core.Beobachtung.Fluss.Beschriftung.Beweise.QuellFreigabeLauf
public import Core.Beobachtung.Fluss.Beschriftung.Offen.Ruf

@[expose] public section

namespace Gabbro.Core.Beobachtung

namespace QuellFreigabeRahmenHilfen

open Ast Ast.Semantik Katalog Maschine

/-- The public source view of the classified release unit is preserved by every instruction of its
    fixed code. The classified local is visible only at the release and the following scope end;
    its release uses a constant projection, so two frames with equal views stay equal after it. -/
abbrev P := fragment .unit quellFreigabeEinheit
abbrev B := P.quellBeschriftung

abbrev Code : List Befehl :=
  [.definiere mainName [] none 0 6 false [] none, .literal 0 7, .bindeWert 0 (.int 0 7) false,
    .release 0 0 true 0 7, .blockEnde 1, .rueckVoid, .starte mainName, .ende]

theorem hcode : P.code = Code := quellFreigabeCode

theorem codeAnyRelease : P.code.any Befehl.istFreigabe = true := by
  rw [hcode]
  rfl

theorem tempPub (pc s : Nat) : oeffentlich (B.temp pc s) = true := by
  simp only [B, P, Fragment.quellBeschriftung, oeffentlich_leer]

theorem ergebnisPub : oeffentlich B.ergebnis = true := by
  simp only [B, P, Fragment.quellBeschriftung, oeffentlich_leer]

theorem quellEtikett_false : quellEtikett false = ∅ := by
  simp only [quellEtikett, if_false, Bool.false_eq_true, Pegel.zuEtikett]

theorem pegel0 : P.lokalePegelBei 0 = [] := by rfl
theorem pegel1 : P.lokalePegelBei 1 = [] := by rfl
theorem pegel2 : P.lokalePegelBei 2 = [] := by rfl
theorem pegel3 : P.lokalePegelBei 3 = [true] := by rfl
theorem pegel4 : P.lokalePegelBei 4 = [true] := by rfl
theorem pegel5 : P.lokalePegelBei 5 = [] := by rfl
theorem pegel6 : P.lokalePegelBei 6 = [] := by rfl
theorem pegel7 : P.lokalePegelBei 7 = [] := by rfl

theorem lokal_leer (pc) (hp : P.lokalePegelBei pc = []) : B.lokal pc = fun _ => ∅ := by
  funext s
  simp only [B, P, Fragment.quellBeschriftung, hp, List.getElem?_nil, Option.getD_none, quellEtikett_false]

theorem maskiere_leer_pc (pc) (hp : P.lokalePegelBei pc = []) (xs) :
    maskiereLokal (B.lokal pc) 0 xs = xs := by
  rw [lokal_leer pc hp]
  exact maskiereLokal_leer 0 xs

theorem lokal3_kopf : oeffentlich (B.lokal 3 0) = false := by
  simp only [B, P, Fragment.quellBeschriftung, pegel3, List.getElem?_cons, Option.getD_some,
    quellEtikett, pegel_secret_verborgen, if_true, Bool.true_eq_false, Option.getD_some]
theorem lokal4_kopf : oeffentlich (B.lokal 4 0) = false := by
  simp only [B, P, Fragment.quellBeschriftung, pegel4, List.getElem?_cons, Option.getD_some,
    quellEtikett, pegel_secret_verborgen, if_true, Bool.true_eq_false, Option.getD_some]

theorem lokal3_positive (n : Nat) (hn : n ≠ 0) : oeffentlich (B.lokal 3 n) = true := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
      simp only [B, P, Fragment.quellBeschriftung, pegel3, List.getElem?_cons, List.getElem?_nil,
        Nat.succ_ne_zero, Bool.false_eq_true, if_false, Option.getD_none, quellEtikett_false, oeffentlich_leer]

theorem lokal4_positive (n : Nat) (hn : n ≠ 0) : oeffentlich (B.lokal 4 n) = true := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
      simp only [B, P, Fragment.quellBeschriftung, pegel4, List.getElem?_cons, List.getElem?_nil,
        Nat.succ_ne_zero, Bool.false_eq_true, if_false, Option.getD_none, quellEtikett_false, oeffentlich_leer]

theorem maskiere3_tail (i : Nat) (xs) :
    maskiereLokal (B.lokal 3) (i + 1) xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [maskiereLokal]
      have hp : oeffentlich (B.lokal 3 (i + 1)) = true := lokal3_positive (i + 1) (Nat.succ_ne_zero i)
      simp only [hp, if_true]
      exact congrArg (fun l => x :: l) (ih (i + 1))

theorem maskiere4_tail (i : Nat) (xs) :
    maskiereLokal (B.lokal 4) (i + 1) xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [maskiereLokal]
      have hp : oeffentlich (B.lokal 4 (i + 1)) = true := lokal4_positive (i + 1) (Nat.succ_ne_zero i)
      simp only [hp, if_true]
      exact congrArg (fun l => x :: l) (ih (i + 1))

theorem maskiere3_tails {xs ys} (h : maskiereLokal (B.lokal 3) 0 xs = maskiereLokal (B.lokal 3) 0 ys) :
    xs.tail = ys.tail := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp only [maskiereLokal] at h; cases h
  | cons x xs =>
      cases ys with
      | nil => simp only [maskiereLokal] at h; cases h
      | cons y ys =>
          simp only [maskiereLokal, lokal3_kopf, Bool.false_eq_true, if_false] at h
          have ht := (List.cons.inj h).2
          rw [maskiere3_tail 0 xs, maskiere3_tail 0 ys] at ht
          exact ht

theorem maskiere4_tails {xs ys} (h : maskiereLokal (B.lokal 4) 0 xs = maskiereLokal (B.lokal 4) 0 ys) :
    xs.tail = ys.tail := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp only [maskiereLokal] at h; cases h
  | cons x xs =>
      cases ys with
      | nil => simp only [maskiereLokal] at h; cases h
      | cons y ys =>
          simp only [maskiereLokal, lokal4_kopf, Bool.false_eq_true, if_false] at h
          have ht := (List.cons.inj h).2
          rw [maskiere4_tail 0 xs, maskiere4_tail 0 ys] at ht
          exact ht

theorem view_pc {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) : l.pc = r.pc := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.pc h

theorem view_temp {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) : l.temp = r.temp := by
  funext s
  simpa only [Fragment.rahmenSicht, Rahmen.sicht, tempPub, if_true] using congrFun (congrArg Rahmen.temp h) s

theorem view_rueckgabe {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.rueckgabe = r.rueckgabe := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht, ergebnisPub, if_true] using congrArg Rahmen.rueckgabe h

theorem view_fortsetzungen {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.fortsetzungen = r.fortsetzungen := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.fortsetzungen h

theorem view_funktionen {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.funktionen = r.funktionen := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.funktionen h

theorem view_globale {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.globale = r.globale := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.globale h

theorem view_stopp {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.stopp = r.stopp := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.stopp h

theorem view_zaehler {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.zaehler = r.zaehler := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.zaehler h

theorem view_obergrenzen {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.obergrenzen = r.obergrenzen := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.obergrenzen h

theorem view_funktion {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.funktion = r.funktion := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.funktion h

theorem view_mass {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.mass = r.mass := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.mass h

theorem view_arrival {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.arrivalRegions = r.arrivalRegions := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.arrivalRegions h

theorem view_platform {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.platform = r.platform := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.platform h

theorem view_environment {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    l.environment = r.environment := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg Rahmen.environment h

theorem view_maskiere {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    maskiereLokal (B.lokal l.pc) 0 l.lokale = maskiereLokal (B.lokal r.pc) 0 r.lokale := by
  simpa only [Fragment.rahmenSicht, Rahmen.sicht] using congrArg (fun v : Rahmen => v.lokale) h

theorem view_freigabeSicht {l r} (h : P.rahmenSicht B l = P.rahmenSicht B r) :
    P.freigabeSicht l = P.freigabeSicht r := by
  simpa only [Fragment.rahmenSicht, codeAnyRelease, if_true] using congrArg (fun v : Rahmen => v.ausgaben) h

private theorem pure_kanaele (frame : Rahmen) : (pure frame : Id Rahmen).kanaele = frame.kanaele := rfl

private theorem zugriff_kanaele (z : Zugriffsform) (r : Rahmen) (gelesen : Int) :
    (z.uebertrag r gelesen).kanaele = r.kanaele := by
  have gebunden (ziel : Nat) (typ : Ty .value) :
      (r.bindeGelesen ziel typ gelesen).kanaele = r.kanaele := by
    unfold Rahmen.bindeGelesen
    split <;> rfl
  cases z with
  | erwarte ziel region index erwartet typ modus =>
    simp only [Zugriffsform.uebertrag]
    split
    · exact gebunden ziel typ
    · rfl
  | speichere _ _ _ _ => rfl
  | veroeffentliche _ _ _ _ => rfl
  | zaun _ => rfl
  | lade ziel _ _ typ _ => exact gebunden ziel typ
  | tausche ziel _ _ _ typ _ => exact gebunden ziel typ
  | vergleicheTausche ziel _ _ _ _ typ _ => exact gebunden ziel typ
  | holeUndAddiere ziel _ _ _ typ _ => exact gebunden ziel typ

private theorem faden_kanaele (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).kanaele = r.kanaele := by
  have gebunden (ziel : Nat) (typ : Ty .value) :
      (r.bindeGelesen ziel typ v).kanaele = r.kanaele := by
    unfold Rahmen.bindeGelesen
    split <;> rfl
  cases z with
  | starte ziel eintritt typ uebergabe => exact gebunden ziel typ
  | beende quelle => rfl
  | verbinde ziel kind typ => exact gebunden ziel typ
  | wechsle kern kind => rfl
  | kernStart kern kind => rfl

private theorem ruf_kanaele (frame : Rahmen) (name : Identifier) (sources : List (Ty .value))
    (bind : Option (Ty .value)) :
    (frame.ruf name sources bind).kanaele = frame.kanaele := by
  simp only [Rahmen.ruf, Id.run]
  repeat
    first
    | rfl
    | split

private theorem eintrittArgumente_kanaele {frame : Rahmen} {types : List (Ty .value)}
    {entry : Rahmen} (h : frame.eintrittArgumente types = some entry) :
    entry.kanaele = frame.kanaele := by
  unfold Rahmen.eintrittArgumente at h
  split at h
  · cases h
    rfl
  · split at h
    · cases h
      rfl
    · cases h

theorem auswerten_kanaele (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).kanaele = r.kanaele := by
  cases b <;>
    simp only [Befehl.auswerten, Rahmen.schreibe, Rahmen.installSchema, Rahmen.halt,
      Rahmen.pass, Rahmen.setzeMass, ruf_kanaele, Rahmen.rueckkehr,
      Rahmen.bindeRegion, Id.run]
  all_goals
    repeat
      first
      | rfl
      | split
      | rw [ruf_kanaele]
      | rw [pure_kanaele]
      | exact zugriff_kanaele _ _ _
      | exact faden_kanaele _ _ _
      | apply eintrittArgumente_kanaele
        assumption

theorem view_eq {a b : Rahmen}
    (hkan : a.kanaele = b.kanaele)
    (hpc : a.pc = b.pc) (htemp : a.temp = b.temp)
    (hlok : maskiereLokal (B.lokal a.pc) 0 a.lokale = maskiereLokal (B.lokal b.pc) 0 b.lokale)
    (hrueck : a.rueckgabe = b.rueckgabe) (hstopp : a.stopp = b.stopp)
    (hzaehler : a.zaehler = b.zaehler) (hob : a.obergrenzen = b.obergrenzen)
    (hglob : a.globale = b.globale) (hfun : a.funktionen = b.funktionen)
    (hfort : a.fortsetzungen = b.fortsetzungen) (hfunk : a.funktion = b.funktion)
    (hmass : a.mass = b.mass) (harr : a.arrivalRegions = b.arrivalRegions)
    (hplat : a.platform = b.platform) (henv : a.environment = b.environment)
    (hF : P.freigabeSicht a = P.freigabeSicht b) :
    P.rahmenSicht B a = P.rahmenSicht B b := by
  have hlok' : maskiereLokal (B.lokal b.pc) 0 a.lokale = maskiereLokal (B.lokal b.pc) 0 b.lokale := by
    simpa only [hpc] using hlok
  unfold Fragment.rahmenSicht
  congr 1 <;> simp only [Rahmen.sicht, tempPub, ergebnisPub, if_true, codeAnyRelease, hpc, htemp,
    hlok', hrueck, hstopp, hzaehler, hob, hglob, hfun, hfort, hfunk, hmass, harr, hplat, henv, hF, hkan]

def journal (r : Rahmen) : List (Ausgabe Int) :=
  (r.ausgaben.filter P.journalEntry).map P.journalSicht

theorem freigabeSicht_form (r : Rahmen) :
    P.freigabeSicht r = (P.freigabeJetzt r).getD (.wert 0 0) :: journal r := rfl

theorem journal_gleich {l r} (h : P.freigabeSicht l = P.freigabeSicht r) :
    journal l = journal r := by
  simpa only [Fragment.freigabeSicht, journal] using (List.cons.inj h).2

theorem freigabeSicht_ausJournal {a b : Rahmen}
    (hja : P.freigabeJetzt a = none) (hjb : P.freigabeJetzt b = none)
    (hj : journal a = journal b) :
    P.freigabeSicht a = P.freigabeSicht b := by
  simp only [freigabeSicht_form, hja, hjb, Option.getD_none, hj]

theorem freigabeJetzt_none {r : Rahmen} (hr : r.pc = 0 ∨ r.pc = 1 ∨ r.pc = 2 ∨
    r.pc = 4 ∨ r.pc = 5 ∨ r.pc = 6 ∨ r.pc = 7) : P.freigabeJetzt r = none := by
  unfold Fragment.freigabeJetzt
  rcases hr with h0 | h1 | h2 | h4 | h5 | h6 | h7
  · rw [h0, hcode]; rfl
  · rw [h1, hcode]; rfl
  · rw [h2, hcode]; rfl
  · rw [h4, hcode]; rfl
  · rw [h5, hcode]; rfl
  · rw [h6, hcode]; rfl
  · rw [h7, hcode]; rfl

theorem releaseValue_gleich {l r : Rahmen} (hlok : l.lokale = r.lokale)
    (s : Nat) (lo hi : Int) : l.releaseValue s lo hi = r.releaseValue s lo hi := by
  simp only [Rahmen.releaseValue, hlok]

theorem freigabeJetzt_gleich {l r : Rahmen} (hpc : l.pc = r.pc)
    (hlok : l.lokale = r.lokale) : P.freigabeJetzt l = P.freigabeJetzt r := by
  unfold Fragment.freigabeJetzt
  rw [hpc]
  simp only [releaseValue_gleich hlok]

theorem maskiere_public {a b : Rahmen} (hpc : a.pc = b.pc)
    (hp : P.lokalePegelBei a.pc = []) (hlok : a.lokale = b.lokale) :
    maskiereLokal (B.lokal a.pc) 0 a.lokale = maskiereLokal (B.lokal b.pc) 0 b.lokale := by
  rw [← hpc]
  rw [maskiere_leer_pc a.pc hp a.lokale, maskiere_leer_pc a.pc hp b.lokale]
  exact hlok

theorem lokal3_eq_lokal4 : B.lokal 3 = B.lokal 4 := by
  funext s
  simp only [B, P, Fragment.quellBeschriftung, pegel3, pegel4]

theorem fSichtNR {a b l r : Rahmen}
    (ha : a.ausgaben = l.ausgaben) (hb : b.ausgaben = r.ausgaben)
    (hj : journal l = journal r)
    (haPC : a.pc = 0 ∨ a.pc = 1 ∨ a.pc = 2 ∨ a.pc = 4 ∨ a.pc = 5 ∨ a.pc = 6 ∨ a.pc = 7)
    (hbPC : b.pc = 0 ∨ b.pc = 1 ∨ b.pc = 2 ∨ b.pc = 4 ∨ b.pc = 5 ∨ b.pc = 6 ∨ b.pc = 7) :
    P.freigabeSicht a = P.freigabeSicht b := by
  apply freigabeSicht_ausJournal
  · exact freigabeJetzt_none haPC
  · exact freigabeJetzt_none hbPC
  · simpa only [journal, ha, hb] using hj

theorem quellFreigabe3 :
    P.quellFreigabe 3 = some (0, ⟨3, Pegel.geheim.zuEtikett, ∅, quellFreigabeProjektion⟩) := by
  rfl

theorem projektion0 (v : Int) (hv : 0 ≤ v ∧ v ≤ 7) :
    quellFreigabeProjektion.auswerten v = some 0 := by
  unfold ReleaseProjektion.auswerten
  rw [dif_pos (show quellFreigabeProjektion.eingang.1 ≤ v ∧ v ≤ quellFreigabeProjektion.eingang.2 from hv)]
  simp only [quellFreigabeProjektion, Expr.wert, Zahl.literal]
  rfl

theorem releaseValue_range {r : Rahmen} {v : Int}
    (hv : r.releaseValue 0 0 7 = some v) : 0 ≤ v ∧ v ≤ 7 := by
  unfold Rahmen.releaseValue at hv
  cases hget : r.lokale[0]?.join.bind alsGanzzahl with
  | none => simp only [hget, Option.bind_none] at hv; cases hv
  | some z =>
      simp only [hget, Option.bind_some] at hv
      split at hv
      · next hp =>
          have eq : z.zahl.wert = v := Option.some.inj hv
          subst v
          exact hp
      · cases hv

theorem fj3_some (r : Rahmen) (hr : r.pc = 3) (v : Int)
    (hv : r.releaseValue 0 0 7 = some v) :
    P.freigabeJetzt r = some (.freigabe 3 Pegel.geheim.zuEtikett 0) := by
  unfold Fragment.freigabeJetzt
  rw [hr, hcode]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  rw [quellFreigabe3]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hv]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [projektion0 v (releaseValue_range hv)]
  simp only [Option.bind_eq_bind, Option.bind_some]

theorem fj3_none (r : Rahmen) (hr : r.pc = 3)
    (hv : r.releaseValue 0 0 7 = none) : P.freigabeJetzt r = none := by
  unfold Fragment.freigabeJetzt
  rw [hr, hcode]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some]
  rw [quellFreigabe3]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hv]
  simp only [Option.bind_none]

theorem journalSicht_release3 (v : Int) (hv : 0 ≤ v ∧ v ≤ 7) :
    P.journalSicht (.freigabe 3 Pegel.geheim.zuEtikett v) =
      .freigabe 3 Pegel.geheim.zuEtikett 0 := by
  simp only [Fragment.journalSicht, Ausgabe.projizieren]
  rw [show P.freigabeDaten 3 = some ⟨Pegel.geheim.zuEtikett, 0,
      fun w : Int => (quellFreigabeProjektion.auswerten w).getD 0⟩ from by
    simp only [Fragment.freigabeDaten, quellFreigabe3, Option.map_some]
    rfl]
  simp only [Option.getD_some]
  rw [projektion0 v hv]
  simp only [Option.getD_some]

theorem journalEntry_release3 (v : Int) (hv : 0 ≤ v ∧ v ≤ 7) :
    P.journalEntry (.freigabe 3 Pegel.geheim.zuEtikett v) = true := by
  simp only [Fragment.journalEntry, quellFreigabe3, Option.any_some, Bool.and_eq_true,
    decide_eq_true_eq, Option.isSome_some, Option.isSome_some]
  rw [projektion0 v hv]
  simp only [true_and, Option.isSome_some]

theorem journal_append_release (l : Rahmen) (pc : Nat) (v : Int) (hv : 0 ≤ v ∧ v ≤ 7) :
    journal ({ l with pc := pc, ausgaben := l.ausgaben ++ [.freigabe 3 Pegel.geheim.zuEtikett v] } : Rahmen) =
      journal l ++ [.freigabe 3 Pegel.geheim.zuEtikett 0] := by
  simp only [journal, List.filter_append, List.map_append, journalEntry_release3 v hv,
    List.filter_cons_of_pos, List.filter_nil, List.map_singleton, journalSicht_release3 v hv]

theorem drop1 (xs : List (Option Dynamisch)) : xs.drop 1 = xs.tail := by
  cases xs <;> rfl

