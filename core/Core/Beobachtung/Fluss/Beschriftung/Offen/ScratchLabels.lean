module

public import Core.Beobachtung.Fluss.Beschriftung.Beweise.QuellFreigabeLauf
public import Core.Beobachtung.Fluss.Beschriftung.Offen.Ruf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik Katalog Maschine

abbrev PB := fragment .unit quellFreigabeEinheit
abbrev BB := PB.quellBeschriftung

private theorem quellEtikett_false : quellEtikett false = ∅ := by
  simp only [quellEtikett, if_false, Bool.false_eq_true, Pegel.zuEtikett]

private theorem pegel0 : PB.lokalePegelBei 0 = [] := by decide
private theorem pegel1 : PB.lokalePegelBei 1 = [] := by decide
private theorem pegel2 : PB.lokalePegelBei 2 = [] := by decide
private theorem pegel3 : PB.lokalePegelBei 3 = [true] := by decide
private theorem pegel4 : PB.lokalePegelBei 4 = [true] := by decide
private theorem pegel5 : PB.lokalePegelBei 5 = [] := by decide
private theorem pegel6 : PB.lokalePegelBei 6 = [] := by decide
private theorem pegel7 : PB.lokalePegelBei 7 = [] := by decide

private theorem lokal_leer (pc) (hp : PB.lokalePegelBei pc = []) : BB.lokal pc = fun _ => ∅ := by
  funext s
  simp only [BB, PB, Fragment.quellBeschriftung, hp, List.getElem?_nil, Option.getD_none, quellEtikett_false]

private theorem maskiere_leer_pc (pc) (hp : PB.lokalePegelBei pc = []) (xs) :
    maskiereLokal (BB.lokal pc) 0 xs = xs := by
  rw [lokal_leer pc hp]
  exact maskiereLokal_leer 0 xs

private theorem lokal3_kopf : oeffentlich (BB.lokal 3 0) = false := by decide
private theorem lokal4_kopf : oeffentlich (BB.lokal 4 0) = false := by decide

private theorem lokal3_positive (n : Nat) (hn : n ≠ 0) : oeffentlich (BB.lokal 3 n) = true := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
      simp only [BB, PB, Fragment.quellBeschriftung, pegel3, List.getElem?_cons, List.getElem?_nil,
        Nat.succ_ne_zero, Bool.false_eq_true, if_false, Option.getD_none, quellEtikett_false, oeffentlich_leer]

private theorem lokal4_positive (n : Nat) (hn : n ≠ 0) : oeffentlich (BB.lokal 4 n) = true := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ n =>
      simp only [BB, PB, Fragment.quellBeschriftung, pegel4, List.getElem?_cons, List.getElem?_nil,
        Nat.succ_ne_zero, Bool.false_eq_true, if_false, Option.getD_none, quellEtikett_false, oeffentlich_leer]

private theorem maskiere_geheim3_tail (i : Nat) (xs) :
    maskiereLokal (BB.lokal 3) (i + 1) xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [maskiereLokal]
      have hp : oeffentlich (BB.lokal 3 (i + 1)) = true := lokal3_positive (i + 1) (Nat.succ_ne_zero i)
      simp only [hp, if_true]
      exact congrArg (fun l => x :: l) (ih (i + 1))

private theorem maskiere_geheim4_tail (i : Nat) (xs) :
    maskiereLokal (BB.lokal 4) (i + 1) xs = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
      simp only [maskiereLokal]
      have hp : oeffentlich (BB.lokal 4 (i + 1)) = true := lokal4_positive (i + 1) (Nat.succ_ne_zero i)
      simp only [hp, if_true]
      exact congrArg (fun l => x :: l) (ih (i + 1))

private theorem maskiere_geheim3_tails {xs ys} (h : maskiereLokal (BB.lokal 3) 0 xs = maskiereLokal (BB.lokal 3) 0 ys) :
    xs.tail = ys.tail := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [maskiereLokal] at h
          cases h
  | cons x xs =>
      cases ys with
      | nil =>
          simp only [maskiereLokal] at h
          cases h
      | cons y ys =>
          simp only [maskiereLokal, lokal3_kopf, Bool.false_eq_true, if_false] at h
          have ht := (List.cons.inj h).2
          rw [maskiere_geheim3_tail 0 xs, maskiere_geheim3_tail 0 ys] at ht
          exact ht

private theorem maskiere_geheim4_tails {xs ys} (h : maskiereLokal (BB.lokal 4) 0 xs = maskiereLokal (BB.lokal 4) 0 ys) :
    xs.tail = ys.tail := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [maskiereLokal] at h
          cases h
  | cons x xs =>
      cases ys with
      | nil =>
          simp only [maskiereLokal] at h
          cases h
      | cons y ys =>
          simp only [maskiereLokal, lokal4_kopf, Bool.false_eq_true, if_false] at h
          have ht := (List.cons.inj h).2
          rw [maskiere_geheim4_tail 0 xs, maskiere_geheim4_tail 0 ys] at ht
          exact ht

end Gabbro.Core.Beobachtung
