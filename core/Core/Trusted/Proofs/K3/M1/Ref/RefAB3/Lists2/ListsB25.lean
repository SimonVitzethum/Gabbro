module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB24
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuter (NV:230) on the crash text `r13`: the one-event
  execution consisting of a crash, on hardware with crashes enabled
  (`CrashConsistent`, index `16`). The durable contents at the crash
  are all zero, violating the declared recovery invariant.
-/

/-- The crash-only execution of `r13`, with its durable region. -/
def xCrash13 : Execution :=
  Execution.ofList [Ev.crash] (fun _ => 0) (some (0, 512))

/-- The only event of the crash list is the crash at index `0`. -/
theorem crash13_cases {i : Nat} {e : Ev} (h : [Ev.crash][i]? = some e) :
    i = 0 ∧ e = Ev.crash := by
  have hi : i < 1 := (List.getElem_of_getElem? h).1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h
  exact ⟨rfl, h.symm⟩

/-- NV:230 index `16` (`CrashConsistent`): at the crash of `r13` the
    durable contents are all zero, violating the recovery invariant
    `img 0 = 7`. -/
theorem k3m1_nv230_j16 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r13 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ x, M.execsB p h x ∧ ¬ (M.BList p h x).getD 16 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, hdurE, htouchE, _, htcellE, _,
      hmcaE, hholds⟩ :=
    refHwExists
  set h' : Hw := { h with crashes := true } with hh'def
  have hplat' : h'.PlatformOk :=
    platformOk_with hplat false false true false false (fun _ => true)
  have hblind' : h'.blindHost = false := hblind
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32, 18] : List Nat), (catalogue i).holds h' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 32 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hrow : ∀ i ∈ rowsOfText r13, (catalogue i).holds h' := by
    intro i hi
    have h1 : rowsOfText r13 = [] := by
      show rowsOfText (printTextOf r13D r13S) = []
      rw [rowsOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
      simp only [r13D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r13 = 0 := by
    show osOfText (printTextOf r13D r13S) = 0
    rw [osOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have hrowsH : M.rowsHold r13 h' :=
    rowsHold_printHeader hE r13_declPrintable r13_textOk r13_ne hplat' hblind'
      hholds' hrow hos
  have hdoms : ∀ c, M.initDom r13 c = 0 := by
    intro c
    show domainsOfText r13 c = 0
    rw [show r13 = printTextOf r13D r13S from rfl,
      domainsOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have hdurable : durableOfText r13 = some (0, 512) := by
    rw [show r13 = printTextOf r13D r13S from rfl,
      durableOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have houtall : ∀ c, (M.decl r13).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf r13D r13S)).outside c = false
    rw [decl_outside_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have hcase : ∀ {k : Nat} {e : Ev}, xCrash13.event k = some e → k = 0 ∧ e = Ev.crash :=
    fun hk => crash13_cases hk
  have hruntime : Runtime xCrash13 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · constructor
      · intro a b s g o l kd p hc
        obtain ⟨c, du, ly, _, ha⟩ := hc
        have hce := (hcase ha).2
        simp only [reduceCtorEq] at hce
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1
        obtain ⟨c, du, ly, _, ha⟩ := hc1
        have hce := (hcase ha).2
        simp only [reduceCtorEq] at hce
    · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _
      have hce := (hcase ha).2
      simp only [reduceCtorEq] at hce
    · intro j hh e a d w hj
      have hce := (hcase hj).2
      simp only [reduceCtorEq] at hce
    · intro j hh e a d w hj
      have hce := (hcase hj).2
      simp only [reduceCtorEq] at hce
    · intro i j c c' l r r' hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro j hh e a d hj
      have hce := (hcase hj).2
      simp only [reduceCtorEq] at hce
    · intro k i hk hi1 hik
      obtain ⟨rfl, -⟩ := hcase hk
      have hi0 : i = 0 := by
        have hlt : i < 1 := hi1
        omega
      exact (hik hi0).elim
    · intro i j c c' l hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro w₁ w₂ a₂ c₁ c₂ l r₂ hw1
      have hce := (hcase hw1).2
      simp only [reduceCtorEq] at hce
    · refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h,
        fun i j k h1 h2 => Nat.lt_trans h1 h2, ?_,
        fun i j _ _ hb => ofList_wellFormed_any.hbForward i j hb, ?_⟩
      · intro i j _ _ hij
        rcases Nat.lt_trichotomy i j with h | h | h
        · exact Or.inl h
        · exact absurd h hij
        · exact Or.inr h
      · intro j hh e a d w v hj
        have hce := (hcase hj).2
        simp only [reduceCtorEq] at hce
    · intro j c c' hj
      have hce := (hcase hj).2
      simp only [reduceCtorEq] at hce
    · intro a c l r ha
      have hce := (hcase ha).2
      simp only [reduceCtorEq] at hce
    · intro w₁ w₂ c l hw1
      have hce := (hcase hw1).2
      simp only [reduceCtorEq] at hce
  have hevents : ∀ c, xCrash13.EventsOf c [(0, Ev.crash)] := by
    intro c
    refine ⟨?_, ?_, ?_⟩
    · intro i e hi _
      have hc := hcase hi
      obtain ⟨rfl, rfl⟩ := hc
      exact List.mem_cons_self
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨rfl, Or.inr rfl⟩
    · apply List.Pairwise.cons
      · intro p hp
        exact absurd hp List.not_mem_nil
      · exact List.Pairwise.nil
  have hexecs : M.execsB r13 h' xCrash13 := by
    refine ⟨⟨?_, ?_, hruntime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact ofList_wellFormed_any
    · funext c
      show (0 : Nat) = M.initDom r13 c
      exact (hdoms c).symm
    · intro i l v hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i _
      rfl
    · intro hm
      have hmca' : h'.mca = false := hmcaE
      rw [hmca'] at hm
      cases hm
    · intro i cell w hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i l hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i l hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i hh e hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro c
      refine ⟨[(0, Ev.crash)], hevents c, ?_, ?_⟩
      · intro _
        refine ⟨Thread.crash (Thread.done _), ?_, ?_, ?_⟩
        · intro _ p hp hpne
          have hpeq : p = (0, Ev.crash) := List.mem_singleton.mp hp
          subst hpeq
          exact (hpne rfl).elim
        · intro j c₀ hs hj
          have hce := (hcase hj).2
          simp only [reduceCtorEq] at hce
        · intro j c₀ hs hj
          have hce := (hcase hj).2
          simp only [reduceCtorEq] at hce
      · intro hout
        rw [houtall c] at hout
        cases hout
    · show some (0, 512) = durableOfText r13
      exact hdurable.symm
    · intro i c m hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i hh e a d hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i l v hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
    · intro i c base size gen owner label kind purpose du ly shp hi
      have hce := (hcase hi).2
      simp only [reduceCtorEq] at hce
  refine ⟨r13, h', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r13_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), xCrash13, hexecs, ?_⟩
  intro hg
  have h16 : CrashConsistent xCrash13 (M.decl r13).recover := hg
  have himg : xCrash13.DurableImage 0 (fun _ => 0) := by
    intro l
    refine Or.inr ⟨rfl, fun u hu => ?_⟩
    unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults at hu
    refine Or.elim hu (fun h => ?_) (fun h => ?_)
      · unfold Execution.WritesAt at h
        refine Or.elim h (fun ha => ?_) (fun hd => ?_)
        · obtain ⟨hh, e, a, d, he, -, -⟩ := ha
          have hce := (hcase he).2
          simp only [reduceCtorEq] at hce
        · obtain ⟨l', w, hh, e, he, -, hew, -, -, -⟩ := hd
          have hce := (hcase he).2
          simp only [reduceCtorEq] at hce
      · refine Or.elim h (fun hz => ?_) (fun hf => ?_)
        · unfold Execution.Zeroes at hz
          refine Or.elim hz (fun ha => ?_) (fun he2 => ?_)
          · obtain ⟨c, base, size, gen, owner, label, kind, purpose, du, ly, _shp, he, -, -, -⟩ := ha
            have hce := (hcase he).2
            simp only [reduceCtorEq] at hce
          · obtain ⟨c, hh, he, -⟩ := he2
            have hce := (hcase he).2
            simp only [reduceCtorEq] at hce
        · obtain ⟨v, hf⟩ := hf
          have hce := (hcase hf).2
          simp only [reduceCtorEq] at hce
  have h0 : (M.decl r13).recover (fun _ => 0) = true := h16 0 rfl (fun _ => 0) himg
  have hrec : (M.decl r13).recover (fun _ => 0) = false := r13_recover_zero
  rw [hrec] at h0
  cases h0

end Gabbro.Core.Goal.M1.RefAB3    unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults at hu
    rcases hu with ha | hd | h1 | h2 | hff
    · obtain ⟨hh, e, a, d, he, -, -⟩ := ha
      have hce := (hcase he).2
      simp only [reduceCtorEq] at hce
    · obtain ⟨l', w, hh, e, he, -, hew, -, -, -⟩ := hd
      have hce := (hcase he).2
      simp only [reduceCtorEq] at hce
    · obtain ⟨c, base, size, gen, owner, label, kind, purpose, du, ly, _shp, he, -, -, -⟩ := h1
      have hce := (hcase he).2
      simp only [reduceCtorEq] at hce
    · obtain ⟨c, hh, he, -⟩ := h2
      have hce := (hcase he).2
      simp only [reduceCtorEq] at hce
    · obtain ⟨v, hf⟩ := hff
      have hce := (hcase hf).2
      simp only [reduceCtorEq] at hce

