module
public import Core.Trusted.Proofs.Code
public import Core.Trusted.Proofs.Satisfied.Raise.Program
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public import Core.Trusted.Proofs.Axiomatic.IndepSpatial
import Mathlib.Tactic.IntervalCases
import Init.Omega

/- A stray read of device memory without row 56. A text declares a confined outside party and selects the row against
   undeclared accesses, but not row 56. The party makes a cell of device memory; then a predicted load or a prefetch
   the program never made reaches a register in it, and the register changes. On A and on B this is a run on hardware
   that keeps every row of the text, and it breaks the memory safety of A and the typed accesses of B. So a text whose
   runs may hold device memory needs row 56. -/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB

/-- One domain for the program and one for a confined outside party: row 24 without row 56. -/
@[expose] def strayDs : List DeclLine := [.row 7, .row 24, .row 32, .domain 0 0, .domain 1 1, .outside 1 0]

@[irreducible, expose] def strayText : String := printDeclText strayDs

theorem stray_lines : declLines strayText = strayDs := by
  unfold strayText
  refine declLines_printDeclText fun d hd => ?_
  simp only [strayDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact True.intro | exact Nat.zero_le _

theorem stray_rows : rowsOfText strayText = [7, 24, 32, 29, 30] := by
  rw [rowsOfText, stray_lines]; rfl

theorem stray_decl (M : CodeModel) : (M.decl strayText).outside 1 = true ∧ (M.decl strayText).clearance 1 = 0 ∧
    durableOfText strayText = none ∧ M.initDom strayText 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [CodeModel.decl, Decl.ofText, stray_lines]; rfl
  · simp only [CodeModel.decl, Decl.ofText, stray_lines]; rfl
  · rw [durableOfText, stray_lines]; rfl
  · simp only [CodeModel.initDom, domainsOfText, headOfText, familiesOfText, stray_lines]; rfl

/-- Hardware that keeps every row but row 56: a load the program did not make may reach device memory. -/
def strayHw (h : Hw) (blind : Bool) (lvl rev : Nat → Nat) : Hw :=
  { goodHw h blind lvl rev with deviceReadsQuiet := false, pool := none }

theorem stray_hold (M : CodeModel) (hP : M.pool strayText = none) :
    ∃ h blind lvl rev, M.rowsHold strayText (strayHw h blind lvl rev) := by
  obtain ⟨h, hc⟩ := Hw.CryptoOk_erfuellbar
  refine ⟨h, ((S.osCatalogue (osOfText strayText)).map fun c => c.io.blind).getD false, (M.decl strayText).level,
    (M.decl strayText).reveal, fun i hi => ?_, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl,
        hP.symm⟩
  have hi : i ∈ rowsOfText strayText := hi
  rw [stray_rows] at hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact rfl
  · exact ⟨rfl, rfl, by show (512 : Nat) ≠ 0; omega⟩
  · exact rfl
  · exact rfl

/-- The party makes one page of device memory at address 0. -/
@[expose] def strayMake : Step := .alloc 1 0 512 0 .device 0 0 (rawLayout 512) false 0

theorem stray_cell (s : State) : ∃ x, (strayMake.apply s).cells 0 = some x ∧ x.kind = .device ∧ x.size = 512 :=
  ⟨{ size := 512, owner := s.dom 1, gen := (s.cells 0).elim 0 fun x => x.gen + 1, label := 0, kind := .device,
     purpose := 0, state := .live, layout := rawLayout 512, exec := false }, by
    show upd s.cells 0 _ 0 = _
    exact if_pos rfl, rfl, rfl⟩

theorem stray_zero {s : State} (h : s.word 0 = 0) : (strayMake.apply s).word 0 = 0 := by
  show (if _ then 0 else s.word 0) = 0
  split
  · rfl
  · exact h

/-- **On A a stray read changes a register.** The word is 0 before it and 7 after it, although no party wrote it. -/
theorem stray_run (M : CodeModel) {h : Hw} {blind : Bool} {lvl rev : Nat → Nat} : ∃ u,
    ReachesBy (M.step strayText (strayHw h blind lvl rev)) (M.init strayText)
      [some (.env strayMake), some (.env (.undWrite 0 7))] u ∧
    (strayMake.apply (M.start strayText)).word 0 = 0 ∧ u.ref.word 0 = 7 ∧
    ¬ MemorySafe (M.start strayText) (emitted CEv.emit [some (.env strayMake), some (.env (.undWrite 0 7))]) := by
  obtain ⟨h1, h2, h3, h4⟩ := stray_decl M
  refine ⟨_, .cons _ (.env ?_ ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩)
    (.cons _ (.env ?_ ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) (.refl _)), ?_, ?_, fun hs => (hs 1 _ rfl : False)⟩
  · exact ⟨h1, rfl, rfl, .inr rfl, by omega, rfl, h2.symm,
      fun b n hd => absurd ((show durableOfText strayText = some (b, n) from hd).symm.trans h3) nofun,
      fun _ _ hd => absurd hd nofun, fun _ hd => absurd hd nofun, rfl, Nat.zero_mod _,
      Nat.mod_self 512, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Hw.offPool_none rfl⟩
  · obtain ⟨x, h5, h6, h7⟩ := stray_cell (M.init strayText).ref
    exact ⟨.inr ⟨rfl, 0, x, h5, h6, Nat.zero_le _, by rw [h7]; exact Nat.succ_pos _⟩, Nat.le_of_ble_eq_true rfl,
      Nat.le_of_ble_eq_true rfl⟩
  · exact stray_zero rfl
  · show upd (strayMake.apply (M.init strayText).ref).word 0 7 0 = 7
    exact if_pos rfl

/-- The events of that run on B. -/
@[expose] def strayEvs : List Ev := [.alloc 1 0 512 0 1 0 .device 0 0 (rawLayout 512) 0, .undWrite 0 7]

@[expose] def strayX (dom : Ctx → Nat) : Execution := Execution.ofList strayEvs dom

variable {dom : Ctx → Nat}

theorem stray_cases {i : Nat} {e : Ev} (h : (strayX dom).event i = some e) :
    (i = 0 ∧ e = .alloc 1 0 512 0 1 0 .device 0 0 (rawLayout 512) 0) ∨ (i = 1 ∧ e = .undWrite 0 7) := by
  have h' : strayEvs[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact .inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact .inr ⟨rfl, (Option.some.inj h').symm⟩

/-- Closes a clause about an event the execution does not have. -/
local macro "none_such" h:ident : tactic => `(tactic| (rcases stray_cases $h with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'))

theorem strayX_wf : (strayX dom).WellFormed :=
  ofList_wellFormed _ _ (noSw_of_lone fun k e hk => by rcases stray_cases hk with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl)

theorem strayX_noSc (outside : Ctx → Bool) (i : Nat) : ¬ (strayX dom).IsScOrOutside outside i := by
  rintro (⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _, _⟩) <;> none_such hi

theorem strayX_runtime : Runtime (strayX dom) := by
  have one : ∀ {a b s g o l k p}, (strayX dom).Created a b s g o l k p → a = 0 ∧ b = 0 ∧ s = 512 := by
    rintro a b s g o l k p (⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩) <;>
      rcases stray_cases hc with ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨⟨fun a b s g o l k p hc => ?_, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 => ?_⟩, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, rfl, rfl⟩ := one hc
    exact ⟨by omega, by omega⟩
  · exact absurd ((one h1).1.trans (one h2).1.symm) h3
  · intro a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab ha hb
    rcases stray_cases ha with ⟨h1, -⟩ | ⟨-, h⟩
    · rcases stray_cases hb with ⟨h2, -⟩ | ⟨-, h⟩
      · exact hab (h1.trans h2.symm)
      · cases h
    · cases h
  · intro j h e a d i hj; none_such hj
  · intro j h e a d w hj; none_such hj
  · intro i j c c' l r r' hi; none_such hi
  · intro j h e a d hj; none_such hj
  · rintro k i (hk | hk) <;> none_such hk
  · intro i j c c' l hi; none_such hi
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hi; none_such hi
  · refine ⟨fun i j => i < j, fun i => Nat.lt_irrefl i, fun _ _ _ => Nat.lt_trans,
      fun i j hs => absurd (Or.inl hs) (strayX_noSc (fun _ => false) i),
      fun i j hs => absurd (Or.inl hs) (strayX_noSc (fun _ => false) i), ?_, ?_⟩
    · intro j h e a d w v hj; none_such hj
    · intro j h e a d v hj; none_such hj
  · intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi; none_such hi
  · intro j c c' hj; none_such hj
  · intro a c l r ha; none_such ha
  · intro w₁ w₂ c l hi; none_such hi
  · refine ⟨?_, ?_, ?_⟩
    · intro j h e a d hj; none_such hj
    · intro i j _ _ _ _ _ _ _ _ hi; none_such hi
    · intro j h e a d w u hj; none_such hj
  · intro k hk; rcases hk with hk | hk <;> none_such hk

/-- The events are an execution of any code beside an outside party 1. -/
theorem strayX_execution {code : Code} {h : Hw} {blind : Bool} {lvl rev : Nat → Nat} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} (h1 : outside 1 = true) (h2 : clearance 1 = 0) (h3 : dom 1 = 1) :
    ExecutionOf code (strayHw h blind lvl rev) outside device clearance dom (strayX dom) := by
  refine ⟨rfl, rfl, strayX_wf, rfl, strayX_runtime, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro i l v hi; none_such hi
  · intro i l v hi; none_such hi
  · intro i l v hi
    rcases stray_cases hi with ⟨_, h'⟩ | ⟨rfl, h'⟩ <;> cases h'
    exact ⟨.inr ⟨rfl, 0, 1, 0, 512, 0, 1, 0, 0, 0, rawLayout 512, 0, by omega, by omega, by omega, .inl rfl⟩, by omega,
      by show 7 < 2 ^ 64; omega⟩
  · intro i c pc r v h npc hi; none_such hi
  · intro i c r v hi; none_such hi
  · intro i vp ps sz hi; none_such hi
  · intro i l v hi; none_such hi
  · intro i l v hi; none_such hi
  · intro i c pc nxt hi; none_such hi
  · intro i hi; none_such hi
  · intro i hi; none_such hi
  · intro i k v hi; none_such hi
  · intro i hi; none_such hi
  · intro i hi; none_such hi
  · intro _
    refine ⟨fun i j => i < j, fun i => Nat.lt_irrefl i, fun _ _ _ => Nat.lt_trans,
      fun i j hs => absurd hs (strayX_noSc outside i), fun i j hs => absurd hs (strayX_noSc outside i), ?_, ?_⟩
    · intro j h e a d w v hj; none_such hj
    · intro j h e a d v hj; none_such hj
  · intro i cell w hi; none_such hi
  · intro i l hi; none_such hi
  · intro i c d hi; none_such hi
  · intro i d hi; none_such hi
  · intro i l hi; none_such hi
  · intro i h e v hi; none_such hi
  · intro i h e hi; none_such hi
  · intro c
    have he := eventsOf_evsFrom (x := strayX dom) strayX_wf c
    refine ⟨_, he, fun hc => ?_, fun _ p hp => ?_⟩
    · have hn : evsFrom (strayX dom) c 0 = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
        obtain ⟨h4, h5⟩ := he.2.1 p hp
        rcases stray_cases h4 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h5 <;>
          rcases h5 with ⟨h5, h6⟩ | h5 | h5 <;> first | cases h5; done | cases h6; done | skip
        rw [← show 1 = c from h5, h1] at hc
        cases hc
      rw [hn]
      refine ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, ?_, ?_⟩
      · intro j c0 hs shp hj; none_such hj
      · intro j c0 hs shp hj; none_such hj
    · obtain ⟨h4, h5⟩ := he.2.1 p hp
      obtain ⟨i, e⟩ := p
      rcases stray_cases h4 with ⟨h6, h'⟩ | ⟨_, h'⟩ <;> change e = _ at h' <;> subst h'
      · change i = 0 at h6
        subst h6
        obtain rfl : 1 = c := h5.elim And.left fun h => h.elim nofun nofun
        exact .inr (.inr (.inr (.inr (.inr (.inl ⟨0, 512, 0, 1, 0, .device, 0, .inr rfl, rfl, fun _ _ => nofun,
          Hw.offPool_none rfl, by omega,
          Nat.zero_mod _, Nat.mod_self 512, Nat.le_of_ble_eq_true rfl, rfl, h2.symm, h3.symm,
          Nat.le_of_ble_eq_true rfl⟩)))))
      · exact False.elim (h5.elim (fun h => nomatch h.2) fun h => h.elim nofun nofun)

/-- **On B a stray read changes a register.** On hardware that keeps every row of the text, row 24 among them, the word
    of the device cell changes at an event of no party, and the execution is not typed. -/
theorem stray_executionB (M : CodeModel) (hP : M.pool strayText = none) :
    ∃ h x, 24 ∈ rowsOfText strayText ∧ 56 ∉ rowsOfText strayText ∧
    M.rowsHold strayText h ∧ h.noUndeclaredAccess = true ∧ M.execsB strayText h x ∧
    x.event 1 = some (.undWrite 0 7) ∧ DeviceWord x.event 1 0 ∧ ¬ Typed x := by
  obtain ⟨h, blind, lvl, rev, hh⟩ := stray_hold M hP
  obtain ⟨h1, h2, h3, h4⟩ := stray_decl M
  refine ⟨_, strayX (M.initDom strayText), ?_, ?_, hh, rfl, ⟨strayX_execution h1 h2 h4, h3.symm, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩, rfl, ⟨0, 1, 0, 512, 0, 1, 0, 0, 0, rawLayout 512, 0, by omega, by omega, by omega, .inl rfl⟩,
    fun ht => ht.2.2.2.2.2.2.1 1 0 7 rfl⟩
  · rw [stray_rows]; exact .tail _ (.head _)
  · rw [stray_rows]
    intro hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  · intro i c m hi; none_such hi
  · intro _ i c m hi; none_such hi
  · intro i h e a d hi; none_such hi
  · intro i l v hi; none_such hi
  · intro i c base size gen owner label kind purpose dur ly shp hi _
    rcases stray_cases hi with ⟨_, h'⟩ | ⟨_, h'⟩ <;> cases h'
    exact ⟨h2.symm, h4.symm⟩
  · intro i c base size gen owner label kind purpose dur ly shp content hi; none_such hi
  · intro i c d h a shp hi; none_such hi
  · intro i c d h shp hi; none_such hi

/-- **On A the same**: the hardware keeps every row of the text, and a run of it is not memory safe. -/
theorem stray_runA (M : CodeModel) (hP : M.pool strayText = none) :
    ∃ h es u, 24 ∈ rowsOfText strayText ∧ 56 ∉ rowsOfText strayText ∧
    M.rowsHold strayText h ∧ h.noUndeclaredAccess = true ∧ ReachesBy (M.step strayText h) (M.init strayText) es u ∧
    u.ref.word 0 = 7 ∧ ¬ MemorySafe (M.start strayText) (emitted CEv.emit es) := by
  obtain ⟨-, -, h1, h2, -⟩ := stray_executionB M hP
  obtain ⟨h, blind, lvl, rev, hh⟩ := stray_hold M hP
  obtain ⟨u, h4, -, h5, h6⟩ := stray_run M (h := h) (blind := blind) (lvl := lvl) (rev := rev)
  exact ⟨_, _, u, h1, h2, hh, rfl, h4, h5, h6⟩

end Gabbro.Core.Goal
