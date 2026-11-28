module

public import Core.Beobachtung.Unentscheidbar.Simulation.Substrat
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.PrecBlockBeweis
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.Beweise.RfindBlockBeweis

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

open Ast.Semantik

theorem verschiebbarAppend (A B : List Befehl)
    (hA : VerschiebbaresProgramm A) (hB : VerschiebbaresProgramm B) :
    VerschiebbaresProgramm (A ++ B) :=
  (verschiebbarVonNull _).mp
    (verschiebbarVonAppend 0 A B (verschiebbarVonLift _ _ hA) (verschiebbarVonLift _ _ hB))

theorem verschiebbarSucc (ein aus frei : Nat) : VerschiebbaresProgramm (succBlk ein aus frei) := by
  unfold succBlk
  refine verschiebbarAppend _ _ (verschiebbarAppend _ _ (verschiebbarKopie _ _) ?_)
    (verschiebbarKopie _ _)
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> exact ⟨_, rfl, trivial, fun _ h => by cases h⟩

/-- The explicit tests and jumps of the search fit in its nine-instruction tail. -/
theorem rfindRestPc (cfBlk : List Befehl) (aus frei base j : Nat) (r : Rahmen) (b : Befehl)
    (hpc : r.pc = base + j) (hj : j < (rfindRest cfBlk aus frei).length)
    (hb : (rfindRest cfBlk aus frei)[j]? = some b) :
    (b.auswerten r).pc ≤ base + (rfindRest cfBlk aus frei).length := by
  have hlength : (rfindRest cfBlk aus frei).length = 9 := by unfold rfindRest; rfl
  rw [hlength] at hj ⊢
  interval_cases j <;>
    simp only [rfindRest, rfindNullTest, rfindRueck, kopie, List.cons_append, List.nil_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ] at hb <;>
    injection hb with h <;> subst b <;>
    simp only [Befehl.auswerten, Rahmen.schreibe, hpc] <;> (try split) <;> omega

/-- The emitted block has a reachable exit only through its boundary, admits relocation,
    and contains no early return instruction. -/
structure BlockForm (blk : List Befehl) : Prop where
  nonempty : 0 < blk.length
  localPc : BleibtImBlock blk
  relocatable : VerschiebbaresProgramm blk
  noReturn : .ende ∉ blk

theorem BlockForm.append {A B : List Befehl} (hA : BlockForm A) (hB : BlockForm B) :
    BlockForm (A ++ B) where
  nonempty := by rw [List.length_append]; have := hA.nonempty; omega
  localPc := bleibtImBlockAppend _ _ hA.localPc hB.relocatable hB.localPc
  relocatable := verschiebbarAppend _ _ hA.relocatable hB.relocatable
  noReturn := fun h => (List.mem_append.mp h).elim hA.noReturn hB.noReturn

theorem blockFormZero (ein aus frei : Nat) : BlockForm (zeroBlk ein aus frei) := by
  refine ⟨by rw [zeroBlkLaenge]; omega, bleibtImBlockZero _ _ _, ?_, ?_⟩
  · intro j hj
    rw [zeroBlkLaenge] at hj
    have heq : j = 0 := by omega
    subst j
    exact ⟨_, rfl, trivial, fun _ h => by cases h⟩
  · simp only [zeroBlk, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, not_false_eq_true]

theorem blockFormSucc (ein aus frei : Nat) : BlockForm (succBlk ein aus frei) :=
  ⟨by rw [succBlkLaenge]; omega, bleibtImBlockSucc _ _ _, verschiebbarSucc _ _ _,
    by simp only [succBlk, kopie, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, or_false, not_false_eq_true]⟩

theorem blockFormLeft (ein aus frei : Nat) : BlockForm (leftBlk ein aus frei) :=
  ⟨by rw [leftBlkLaenge]; omega, bleibtImBlockLeft _ _ _, verschiebbarLeft _ _ _,
    by simp only [leftBlk, leftSel, sqrtPrefix, sqrtInit, sqrtLoop, kopie, List.mem_append,
      List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, not_false_eq_true]⟩

theorem blockFormRight (ein aus frei : Nat) : BlockForm (rightBlk ein aus frei) :=
  ⟨by rw [rightBlkLaenge]; omega, bleibtImBlockRight _ _ _, verschiebbarRight _ _ _,
    by simp only [rightBlk, rightSel, sqrtPrefix, sqrtInit, sqrtLoop, kopie, List.mem_append,
      List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, not_false_eq_true]⟩

theorem blockFormPair (mitA mitB aus frei : Nat) : BlockForm (paarBerechnung mitA mitB aus frei) :=
  ⟨by rw [paarBerechnungLaenge]; omega, bleibtImBlockPaarBerechnung _ _ _ _,
    verschiebbarPaarBerechnung _ _ _ _,
    by simp only [paarBerechnung, kopie, List.mem_append, List.mem_cons, List.not_mem_nil,
      reduceCtorEq, false_or, or_false, not_false_eq_true]⟩

theorem blockFormPrec (A B : List Befehl) (ein aus frei freiL freiCf : Nat)
    (hA : BlockForm A) (hB : BlockForm B) : BlockForm (precBlk A B ein aus frei freiL freiCf) := by
  have hInit : BlockForm [(.literal (frei + 2) 0 : Befehl)] := blockFormZero 0 (frei + 2) 0
  have hLoop : BlockForm (precSchleife B aus frei) :=
    ⟨by rw [precSchleifeLaenge]; omega,
      bleibtImBlockPrecSchleife _ _ _ hB.localPc hB.relocatable,
      verschiebbarPrecSchleife _ _ _ hB.relocatable,
      by simp only [precSchleife, precCheck, precRumpf, precEnde, (blockFormPair _ _ _ _).noReturn,
        kopie, List.mem_append, List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, not_false_eq_true, hB.noReturn]⟩
  exact ((((blockFormLeft _ _ _).append (blockFormRight _ _ _)).append hA).append hInit).append hLoop

theorem blockFormRfind (A : List Befehl) (ein aus frei freiL : Nat)
    (hA : BlockForm A) : BlockForm (rfindBlk A ein aus frei freiL) := by
  have hPrefix : BlockForm (rfindPaarVorne A frei) := (blockFormPair _ _ _ _).append hA
  have hLoop : BlockForm (rfindSchleife A aus frei) := by
    refine ⟨by rw [rfindSchleifeLaenge]; omega, ?_,
      verschiebbarRfindSchleife _ _ _ hA.relocatable, ?_⟩
    · rw [rfindSchleifeAlsAnhang, rfindPaar, ← rfindPaarVorne]
      intro r b hlt hb
      by_cases hpc : r.pc < (rfindPaarVorne A frei).length
      · rw [getAnhangLinks _ _ _ hpc] at hb
        have h := hPrefix.localPc r b hpc hb
        rw [List.length_append]
        omega
      · let p := (rfindPaarVorne A frei).length
        let j := r.pc - p
        have heq : r.pc = p + j := by dsimp only [p, j]; omega
        have hj : j < (rfindRest A aus frei).length := by
          rw [List.length_append, heq] at hlt
          exact Nat.lt_of_add_lt_add_left hlt
        rw [heq, getNachPrefix _ _ j hj] at hb
        rw [List.length_append]
        exact rfindRestPc A aus frei p j r b heq hj hb
    · rw [rfindSchleifeAlsAnhang, rfindPaar, ← rfindPaarVorne]
      simp only [rfindRest, rfindNullTest, rfindRueck, kopie, List.mem_append, List.mem_cons,
        List.not_mem_nil, reduceCtorEq, false_or, or_false, not_false_eq_true, hPrefix.noReturn]
  have hCopy : BlockForm (kopie (frei + 2) (frei + 1)) :=
    ⟨by rw [kopieLaenge]; omega, bleibtImBlockKopie _ _, verschiebbarKopie _ _,
      by simp only [kopie, List.mem_cons, List.not_mem_nil, reduceCtorEq, false_or, or_false, not_false_eq_true]⟩
  exact (((blockFormLeft _ _ _).append (blockFormRight _ _ _)).append hCopy).append hLoop

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer
