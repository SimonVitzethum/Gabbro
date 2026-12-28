module
public import Core.Trusted.Proofs.Satisfied.Raise.Program
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremMain
public import Core.Trusted.Proofs.Satisfied.Raise.IdleRun
/- A program that only loops, beside an interrupt controller that is never started: on B its runs go on fairly for ever. -/
public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB
@[expose] def idleInstrs : List Instr := [.jump 0]
@[expose] def idleDs : List DeclLine :=
  [.row 7, .row 9, .row 13, .row 18, .row 19, .row 21, .row 22, .row 24, .row 25, .row 26, .row 27, .row 28, .row 31,
    .row 32, .row 54, .row 56, .domain 0 0, .domain 1 1, .device .interruptController 1 []]
@[irreducible, expose] def idleText : String := printDeclText idleDs

theorem idle_lines : declLines idleText = idleDs := by
  unfold idleText
  refine declLines_printDeclText fun d hd => ?_
  simp only [idleDs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> first | exact True.intro | exact Nat.zero_le _

/-- Nothing passes over an update in the idle chain: it has none, and no event looks at a word. -/
theorem idle_settles (dom : Ctx → Nat) : Settles fun n => idleX dom n := by
  have no : ∀ {n i : Nat} {e : Ev}, (idleX dom n).event i = some e → e.looks = [] := fun h => by
    rcases idleX_event_cases dom h with rfl | rfl | rfl <;> rfl
  have upd : ∀ {n i l : Nat}, ¬ (idleX dom n).Updates i l := by
    rintro n i l ((⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) |
      (⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩) | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, h⟩) <;> rcases idleX_event_cases dom h with h | h | h <;> cases h
  refine ⟨fun _ (i j : Nat) => i < j, fun n => ⟨fun _ i => Nat.lt_irrefl i, fun _ _ _ _ => Nat.lt_trans,
    fun _ i j h => (upd h).elim, fun l i j p q u s hi => ?_, fun j h e a d he => ?_, fun j h e a d he => ?_⟩,
    fun u => ⟨0, fun m _ h => ?_⟩⟩
  · rcases hi with ⟨e, he, h⟩ | ⟨h, -⟩
    · rw [no he] at h
      cases h
    · exact (upd h).elim
  · rcases idleX_event_cases dom he with h | h | h <;> cases h
  · rcases idleX_event_cases dom he with h | h | h <;> cases h
  · obtain ⟨-, e, l, p, s, h1, h2, -⟩ := h
    rw [no h1] at h2
    cases h2

theorem idleX_extends_succ (dom : Ctx → Nat) (n : Nat) :
    (idleX dom n).Extends (idleX dom (n + 1)) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [idleX_size, idleX_size]; omega
  · intro i hi
    rw [idleX_size] at hi
    rw [idleX_event_lt dom hi, idleX_event_lt dom (Nat.lt_succ_of_lt hi)]
  · intro i j hi hj
    rw [idleX_size] at hi hj
    refine ⟨?_, ?_⟩
    · rw [idleX_po_iff dom (n + 1) i j, idleX_po_iff dom n i j]
      constructor
      · rintro ⟨hij, -, -, hctx, h1, h2⟩; exact ⟨hij, hi, hj, hctx, h1, h2⟩
      · rintro ⟨hij, -, -, hctx, h1, h2⟩
        exact ⟨hij, Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj, hctx, h1, h2⟩
    · constructor <;> intro hh <;> exact absurd hh (idleX_handoff_false dom _ i j)

theorem idle_chainEvent (dom : Ctx → Nat) (n : Nat) :
    chainEvent (fun m => idleX dom m) n = some (idleEv n) := by
  show (idleX dom (n + 1)).event (idleX dom n).size = some (idleEv n)
  rw [idleX_size]
  exact idleX_event_lt dom (Nat.lt_succ_self n)

theorem idle_acts_ofHw {e : Ev} (h : e.acts = true) : e.ofHw = false := by
  cases e <;> first | rfl | cases h

theorem idle_code_facts (M : CodeModel)
    (hM : M.elaborate idleText = ⟨fun pc => idleInstrs[pc]?, fun _ => 0⟩) :
    (M.code idleText).entry 0 = 0 ∧ (M.code idleText).instr 0 = some (.jump 0) := by
  have hbase : deviceBaseOfText idleText = 2 ^ 40 := by
    rw [deviceBaseOfText, idle_lines]; rfl
  have hord : messageOrderedText idleText = false := by
    rw [messageOrderedText, idle_lines]; rfl
  have hdevs : devicesOfText idleText =
      [(.interruptController, 1, { (paramsOf []).normalize with ordered := false })] := by
    rw [devicesOfText, hord, idle_lines]; rfl
  obtain ⟨dev, hdev⟩ : ∃ dev : List Instr, M.code idleText = LibAB.link
      ⟨fun pc => idleInstrs[pc]?, fun _ => 0⟩ (LibAB.Code.ofList dev fun _ => 0) (2 ^ 40)
        fun c => c == 1 := by
    rw [CodeModel.code, hM, hdevs, hbase, LibAB.withDevices, LibAB.withDevices]
    exact ⟨_, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [hdev]
    rfl
  · rw [hdev]
    rfl

theorem idle_decl_facts (M : CodeModel) :
    (M.initDom idleText) 0 = 0 ∧ (M.decl idleText).outside 0 = false ∧
      (M.decl idleText).outside (busSide 1) = true ∧
      (∀ c, (M.decl idleText).outside c = true → c = busSide 1) ∧
      (M.decl idleText).delivers 1 = true ∧ (M.decl idleText).faults = none ∧
      durableOfText idleText = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [CodeModel.initDom, domainsOfText, headOfText, familiesOfText, idle_lines]; rfl
  · simp only [CodeModel.decl, Decl.ofText, idle_lines]; rfl
  · simp only [CodeModel.decl, Decl.ofText, idle_lines]; rfl
  · intro c hc
    simp only [CodeModel.decl, Decl.ofText, idle_lines] at hc
    obtain ⟨d, hd, hdv⟩ := List.any_eq_true.mp hc
    simp only [idleDs, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> first | cases hdv | exact (beq_iff_eq.mp hdv).symm
  · simp only [CodeModel.decl, Decl.ofText, idle_lines]; rfl
  · simp only [CodeModel.decl, Decl.ofText, idle_lines]; rfl
  · rw [durableOfText, idle_lines]; rfl

theorem idle_fairB (M : CodeModel) (hM : M.elaborate idleText = ⟨fun pc => idleInstrs[pc]?, fun _ => 0⟩) :
    ∃ h xs, M.rowsHold idleText h ∧ h.lineDelivered = true ∧ (M.decl idleText).delivers 1 = true ∧
      ChainB (InEnvelopeB (M.decl idleText) (M.execsB idleText h)) xs ∧
      FairChainB (InEnvelopeB (M.decl idleText) (M.execsB idleText h)) xs (M.decl idleText).delivers h.lineDelivered := by
  obtain ⟨h0, hc⟩ := Hw.CryptoOk_erfuellbar
  have hk : ∀ i ∈ rowsOfText idleText, Kept i := by
    have hr : rowsOfText idleText = [7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 28, 31, 32, 54, 56, 29, 30] := by
      rw [rowsOfText, idle_lines]; rfl
    rw [hr]
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact ⟨nofun, nofun, nofun⟩
  obtain ⟨hentry, hinstr⟩ := idle_code_facts M hM
  obtain ⟨hdom0, hout0, houtBus, houtChar, hdelivers, hfaults, hdurNone⟩ := idle_decl_facts M
  have hexecOf : ∀ n, ExecutionOf (M.code idleText)
      (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
          false)
        (M.decl idleText).level (M.decl idleText).reveal)
      (M.decl idleText).outside (M.decl idleText).device (M.decl idleText).clearance
      (M.initDom idleText) (idleX (M.initDom idleText) n) :=
    fun n => idle_executionOf hentry hinstr hdom0 hout0 houtBus n
  have hExecs : ∀ n, M.execsB idleText
        (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
            false)
          (M.decl idleText).level (M.decl idleText).reveal) (idleX (M.initDom idleText) n) ∧
      WithinEnvelopeB (M.decl idleText) (idleX (M.initDom idleText) n) := by
    intro n
    refine ⟨⟨hexecOf n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show (idleX (M.initDom idleText) n).durRegion = durableOfText idleText
      rw [hdurNone]; rfl
    · intro i c m hi; rcases idleX_event_cases _ hi with h | h | h <;> cases h
    · intro _ i c m hi; rcases idleX_event_cases _ hi with h | h | h <;> cases h
    · intro i h e a d hi; rcases idleX_event_cases _ hi with h' | h' | h' <;> cases h'
    · intro i l v hi; rcases idleX_event_cases _ hi with h | h | h <;> cases h
    · intro i c base size gen owner label kind purpose dur ly shp hi
      rcases idleX_event_cases _ hi with h | h | h <;> cases h
    · intro i c base size gen owner label kind purpose dur ly shp content hi
      rcases idleX_event_cases _ hi with h | h | h <;> cases h
    · intro i c d h a shp hi; rcases idleX_event_cases _ hi with h' | h' | h' <;> cases h'
    · intro i c d h shp hi; rcases idleX_event_cases _ hi with h' | h' | h' <;> cases h'
    · intro k pt hf; rw [hfaults] at hf; cases hf
  have hChain : ChainB (InEnvelopeB (M.decl idleText) (M.execsB idleText
        (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
            false)
          (M.decl idleText).level (M.decl idleText).reveal)))
      (fun n => idleX (M.initDom idleText) n) := by
    intro n
    exact ⟨hExecs n, idleX_extends_succ _ n, by rw [idleX_size, idleX_size]⟩
  have hEnabledOther : ∀ m c, c ≠ 0 → c ≠ busSide 1 →
      ¬ EnabledB (InEnvelopeB (M.decl idleText) (M.execsB idleText
        (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
            false)
          (M.decl idleText).level (M.decl idleText).reveal))) (idleX (M.initDom idleText) m) c := by
    intro m c hc0 hcbus hEn
    obtain ⟨y, e, hEy, hext, -, hev, hctx, hact⟩ := hEn
    rw [idleX_size] at hev
    have hExec := hEy.1.1
    obtain ⟨_, _, hwf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAll, _⟩ := hExec
    obtain ⟨evs, hevOf, houtBr, -⟩ := hAll c
    have houtc : (M.decl idleText).outside c = false := by
      by_contra hb
      exact hcbus (houtChar c (Bool.eq_true_of_not_eq_false hb))
    obtain ⟨-, hspawn, -, -⟩ := houtBr houtc
    have hofHw : e.ofHw = false := by
      rcases hact with h | ⟨_, _, rfl⟩
      · exact idle_acts_ofHw h
      · rfl
    have hne : e ≠ .crash ∧ e ≠ .crashWarm := by
      rcases hact with h | ⟨_, _, hh⟩
      · constructor <;> intro heq <;> subst heq <;> cases h
      · constructor <;> intro heq <;> rw [hh] at heq <;> cases heq
    have hmem : (m, e) ∈ evs := hevOf.1 m e hev (Or.inl ⟨hctx, hofHw⟩)
    obtain ⟨s, c0, d, hspawnEv, hHb, -⟩ := hspawn hc0 (m, e) hmem hne
    have hslt : s < m := hwf.hbForward s m hHb
    have hseq := hext.2.2.1 s (by rw [idleX_size]; exact hslt)
    have hxev : (idleX (M.initDom idleText) m).event s = some (.spawn c0 c d) :=
      hseq.symm.trans hspawnEv
    rcases idleX_event_cases _ hxev with h | h | h <;> cases h
  have hFair : FairChainB (InEnvelopeB (M.decl idleText) (M.execsB idleText
        (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
            false)
          (M.decl idleText).level (M.decl idleText).reveal)))
      (fun n => idleX (M.initDom idleText) n) (M.decl idleText).delivers
      (goodHw { h0 with pool := M.pool idleText } (((S.osCatalogue (osOfText idleText)).map fun c => c.io.blind).getD
          false)
        (M.decl idleText).level (M.decl idleText).reveal).lineDelivered := by
    refine ⟨?_, idle_settles _, ?_⟩
    · intro _ n i c hs shp _ hev
      rcases idleX_event_cases _ hev with h | h | h <;> cases h
    · intro c _ hEnAll n
      by_cases hc0 : c = 0
      · subst hc0
        by_cases hn0 : n % 3 = 0
        · exact ⟨n, .tick 0 1 false, Nat.le_refl n, by
            rw [idle_chainEvent _ n, idleEv_mod0 hn0], rfl, Or.inl rfl⟩
        · by_cases hn1 : n % 3 = 1
          · have hmod : (n + 2) % 3 = 0 := by rw [Nat.add_mod, hn1]
            exact ⟨n + 2, .tick 0 1 false, Nat.le_add_right n 2, by
              rw [idle_chainEvent _ (n + 2), idleEv_mod0 hmod], rfl, Or.inl rfl⟩
          · have hn2 : n % 3 = 2 := idle_mod_three_two hn0 hn1
            have hmod : (n + 1) % 3 = 0 := by rw [Nat.add_mod, hn2]
            exact ⟨n + 1, .tick 0 1 false, Nat.le_add_right n 1, by
              rw [idle_chainEvent _ (n + 1), idleEv_mod0 hmod], rfl, Or.inl rfl⟩
      · by_cases hcbus : c = busSide 1
        · subst hcbus
          by_cases hn2 : n % 3 = 2
          · exact ⟨n, .flushDev (busSide 1) 0 0, Nat.le_refl n, by
              rw [idle_chainEvent _ n, idleEv_mod2 hn2], rfl, Or.inl rfl⟩
          · by_cases hn0 : n % 3 = 0
            · have hmod : (n + 2) % 3 = 2 := by rw [Nat.add_mod, hn0]
              exact ⟨n + 2, .flushDev (busSide 1) 0 0, Nat.le_add_right n 2, by
                rw [idle_chainEvent _ (n + 2), idleEv_mod2 hmod], rfl, Or.inl rfl⟩
            · have hn1 : n % 3 = 1 := idle_mod_three_one hn0 hn2
              have hmod : (n + 1) % 3 = 2 := by rw [Nat.add_mod, hn1]
              exact ⟨n + 1, .flushDev (busSide 1) 0 0, Nat.le_add_right n 1, by
                rw [idle_chainEvent _ (n + 1), idleEv_mod2 hmod], rfl, Or.inl rfl⟩
        · exfalso
          obtain ⟨m, -, hEn⟩ := hEnAll n
          exact hEnabledOther m c hc0 hcbus hEn
  exact ⟨_, _, rowsHold_good hc M idleText hk, rfl, hdelivers, hChain, hFair⟩

end Gabbro.Core.Goal
