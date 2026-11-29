module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.ProfilUpperFest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorZielBau
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Rueckkante.ProfilLaenge
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.ErsteZeile

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The condition band of an `ite` ends in a conditional jump whose only
    forward target is the first row of the else branch. Its countdown band
    supplies both the internal expression edges and that jump. -/
theorem iteKopf_supplyFest (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle)
    (condition : Expr before .bool) (yes no : BracedBlock result before)
    (pc : Nat) (tail : KostenRestZeile) {yesRows noRows : KostenRestProfil}
    {yesCost noCost : Nat}
    (yesProfile : bracedRestProfil oracle
      (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yes = some yesRows)
    (noProfile : bracedRestProfil oracle
      (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no = some noRows)
    (estimatedYes : schaetzeBracedBlock oracle yes = some yesCost)
    (estimatedNo : schaetzeBracedBlock oracle no = some noCost)
    (suffix : KostenRestProfil) (unter : UnterProfilFest suffix tail) :
    VorSupplySuffixFest
      ((expr 0 condition).code ++ [.springeWenn 0 false ((bracedBlock yes).code.length + 2)])
      ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1))
      (yesRows ++ [tail.zahle 1] ++ noRows ++ suffix) pc := by
  let condLen := (expr 0 condition).code.length
  let yesLen := (bracedBlock yes).code.length
  let head := condLen + 1
  have yesLenEq : yesRows.length = yesLen := bracedRestProfil_laenge oracle _ _ yes yesProfile
  refine ⟨by simp only [List.length_append, List.length_singleton, KostenRestZeile.laengeVor], ?_⟩
  intro i b target row headLookup art member advance here
  have iBelow : i < head := by
    simpa only [head, List.length_append, List.length_singleton] using
      (List.getElem?_eq_some_iff.mp headLookup).1
  rw [KostenRestZeile.vor_get?, if_pos iBelow] at here
  have rowEq : (tail.zahle (yesCost + 1 + noCost)).zahle (head - i) = row := Option.some.inj here
  subst row
  by_cases inCond : i < condLen
  · have member' : target ∈ (Vorziel.vorZiele i b).map (fun z => pc + z) := by
      rw [← Vorziel.vorZiele_shift]
      exact member
    obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp member'
    have condLookup : (expr 0 condition).code[i]? = some b := by
      rw [← List.getElem?_append_left inCond]
      exact headLookup
    have innen := (Vorziel.exprVorZielInnen 0 condition) i b condLookup art z hz
    have targetEq : target = pc + z := by omega
    rw [targetEq]
    rw [show pc + z - pc = z by omega]
    have zBelow : z < head := by omega
    refine ⟨(tail.zahle (yesCost + 1 + noCost)).zahle (head - z), ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa only [KostenRestZeile.laengeVor] using zBelow),
        KostenRestZeile.vor_get?, if_pos zBelow]
    · simp only [KostenRestZeile.zahle]
      omega
    · simp only [KostenRestZeile.zahle]
  · have iEq : i = condLen := by omega
    subst i
    have bEq : b = .springeWenn 0 false ((bracedBlock yes).code.length + 2) := by
      simpa only [condLen, List.getElem?_append_right (Nat.le_refl (expr 0 condition).code.length),
        Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] using headLookup.symm
    subst b
    simp only [Vorziel.vorZiele, List.mem_cons, List.mem_singleton] at member
    have yesFirst : yesRows[0]? = some ((tail.zahle 1).zahle yesCost) :=
      bracedRestProfil_ersteZeile oracle oracleBound
        (pc + head) (tail.zahle 1) yes yesProfile estimatedYes
    have noFirst : noRows[0]? = some (tail.zahle noCost) :=
      bracedRestProfil_ersteZeile oracle oracleBound
        (pc + head + yesRows.length + 1) tail no noProfile estimatedNo
    have yesPos : 0 < yesRows.length := (List.getElem?_eq_some_iff.mp yesFirst).1
    have noPos : 0 < noRows.length := (List.getElem?_eq_some_iff.mp noFirst).1
    have bandLen : ((tail.zahle (yesCost + 1 + noCost)).vor head).length = head :=
      KostenRestZeile.laengeVor _ _
    rcases member with take | skip
    · have targetEq : target = pc + condLen + 1 := by omega
      subst target
      refine ⟨(tail.zahle 1).zahle yesCost, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by
            simp only [KostenRestZeile.laengeVor]
            omega : ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1)).length ≤
              pc + condLen + 1 - pc),
          show pc + condLen + 1 - pc = head by omega, bandLen, Nat.sub_self]
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_left yesPos]
        exact yesFirst
      · simp only [KostenRestZeile.zahle]
        omega
      · simp only [KostenRestZeile.zahle]
    · have targetEq : target = pc + condLen + ((bracedBlock yes).code.length + 2) := by
        rcases skip with hskip | hskip
        · omega
        · cases hskip
      subst target
      refine ⟨tail.zahle noCost, ?_, ?_, ?_⟩
      · have hidx : (pc + condLen + ((bracedBlock yes).code.length + 2) - pc) -
            ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1)).length =
            yesRows.length + 1 := by
          simp only [KostenRestZeile.laengeVor, condLen, yesLen, yesLenEq]
          omega
        rw [List.getElem?_append_right (by
              simp only [KostenRestZeile.laengeVor, condLen, yesLen]
              omega : ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1)).length ≤
                pc + condLen + ((bracedBlock yes).code.length + 2) - pc),
          hidx, List.append_assoc, List.append_assoc,
          List.getElem?_append_right (by omega : yesRows.length ≤ yesRows.length + 1),
          List.getElem?_append_right (by
            simp only [List.length_singleton]
            omega : [tail.zahle 1].length ≤ yesRows.length + 1 - yesRows.length),
          show yesRows.length + 1 - yesRows.length - [tail.zahle 1].length = 0 by
            simp only [List.length_singleton]
            omega,
          List.getElem?_append_left noPos]
        exact noFirst
      · simp only [KostenRestZeile.zahle]
        omega
      · simp only [KostenRestZeile.zahle]

/-- The exit jump of the then branch targets the suffix behind the else branch
    and pays one tick from its own reservation row. -/
theorem iteSprung_supplyFest (pc : Nat) (tail : KostenRestZeile)
    (noRows suffix : KostenRestProfil)
    (unter : UnterProfilFest suffix tail) (nonempty : 0 < suffix.length) :
    VorSupplySuffixFest [.springe (noRows.length + 1)] [tail.zahle 1]
      (noRows ++ suffix) pc := by
  refine ⟨rfl, ?_⟩
  intro i b target row head art member advance here
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at head
      subst b
      have rowEq : tail.zahle 1 = row := Option.some.inj here
      subst row
      simp only [Vorziel.vorZiele, List.mem_singleton] at member
      have targetEq : target = pc + (noRows.length + 1) := by omega
      subst target
      have idx : pc + (noRows.length + 1) - pc = noRows.length + 1 := by omega
      have suffixFound : suffix[0]? = some suffix[0] := by
        rw [List.getElem?_eq_some_iff]
        exact ⟨nonempty, rfl⟩
      refine ⟨suffix[0], ?_, ?_, ?_⟩
      · rw [show pc + 0 + (noRows.length + 1) - pc = noRows.length + 1 by omega]
        rw [List.getElem?_append_right (by
          simp only [List.length_singleton]
          omega : [tail.zahle 1].length ≤ noRows.length + 1)]
        rw [show noRows.length + 1 - [tail.zahle 1].length = noRows.length by
          simp only [List.length_singleton]
          omega]
        rw [List.getElem?_append_right (Nat.le_refl noRows.length), Nat.sub_self]
        exact suffixFound
      · simp only [UnterProfilFest] at unter
        obtain ⟨fest, _⟩ := unter 0 (suffix[0]) suffixFound
        simp only [KostenRestZeile.zahle]
        omega
      · simp only [UnterProfilFest] at unter
        obtain ⟨_, paesse⟩ := unter 0 (suffix[0]) suffixFound
        exact paesse
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at head

end Gabbro.Core.Beobachtung
