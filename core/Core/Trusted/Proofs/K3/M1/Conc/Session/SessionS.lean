module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Pair
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Platform.S.Contract

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The S image of the session pair (assignment K3-W5): both texts are one form whose
  template asks once (`rax=0` input call at `2`, answer into `rdx`), then loops the
  take-and-send segment (`rdi/rsi/rcx/r8=0`, `rax=1` output call at `9`, jump to `0`,
  the input segment). Under
  the form/template hypotheses on a model, the image code, the hardware choice the
  rows `[7,7,3]` admit, the generic host, and the two-move prefix trace on which both
  threads stand at the input call are proved here (the waiting group over S, NV:171).
-/

/-- The S template of `p_sessA` and of `p_sessB`: the ask segment, then the
    take-and-send loop (input segment, payload move, output segment, jump back
    to the input segment), so each loop round takes as it sends. -/
def sessTemplate : List (S.SInstr × Option S.SOp) :=
  [(S.SInstr.movRI .rax 0, none), (S.SInstr.movRI .rdi 0, none), (S.SInstr.syscall, none),
   (S.SInstr.movRR .rdx .rax, none), (S.SInstr.movRI .rdi 0, none),
   (S.SInstr.movRI .rsi 0, none), (S.SInstr.movRI .rcx 0, none),
   (S.SInstr.movRI .r8 0, none), (S.SInstr.movRI .rax 1, none), (S.SInstr.syscall, none),
   (S.SInstr.jmp 0, none)]

/-- The one S link of the session pair: channel `0` of program `0` to channel `0` of
    program `1`. -/
def sessSLink : S.SLink := ⟨0, 0, 1, 0⟩

/-- The code the rules produce for a session text whose one form has the session
    template: the template itself, relocations by `0`. -/
theorem sess_srules_code {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) :
    M.srules.code p = sessTemplate := by
  simp only [S.Rules.code, hf, ht, S.layout, S.SInstr.reloc, List.map_cons, List.map_nil,
    List.append_nil, Nat.add_zero, sessTemplate]

/-- The image code of a session text is the session template read off at each address. -/
theorem sess_simage_code {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) (a : Nat) :
    (M.simage p).code a = (sessTemplate[a]?).map Prod.fst := by
  show ((M.srules.code p)[a]?).map Prod.fst = (sessTemplate[a]?).map Prod.fst
  rw [sess_srules_code hf ht]

/-- The image code of `p_sessA` at the ask-segment addresses. -/
theorem sessA_simage_code012 {M : CodeModel}
    (hf : M.srules.forms p_sessA = [p_sessA]) (ht : M.srules.template p_sessA = sessTemplate) :
    (M.simage p_sessA).code 0 = some (.movRI .rax 0) ∧
      (M.simage p_sessA).code 1 = some (.movRI .rdi 0) ∧
      (M.simage p_sessA).code 2 = some .syscall := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sess_simage_code hf ht] <;> rfl

/-- The image code of `p_sessB` at the ask-segment addresses. -/
theorem sessB_simage_code012 {M : CodeModel}
    (hf : M.srules.forms p_sessB = [p_sessB]) (ht : M.srules.template p_sessB = sessTemplate) :
    (M.simage p_sessB).code 0 = some (.movRI .rax 0) ∧
      (M.simage p_sessB).code 1 = some (.movRI .rdi 0) ∧
      (M.simage p_sessB).code 2 = some .syscall := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sess_simage_code hf ht] <;> rfl

/-- No image instruction of a session text stands at or above `11`. -/
theorem sess_simage_code_none {M : CodeModel} {p : String}
    (hf : M.srules.forms p = [p]) (ht : M.srules.template p = sessTemplate) {a : Nat}
    (ha : 11 ≤ a) : (M.simage p).code a = none := by
  rw [sess_simage_code hf ht]
  have hlen : sessTemplate.length = 11 := rfl
  have hnone : sessTemplate[a]? = none :=
    List.getElem?_eq_none_iff.mpr (by rw [hlen]; exact ha)
  rw [hnone]
  rfl

/-- The session declaration of the image of a text is its text declaration. -/
theorem sess_simage_decl_session {M : CodeModel} {p : String} :
    (M.simage p).decl.session = (Decl.ofText p).session := rfl

/-- The host contract of `p_sessA`: the generic contract. -/
theorem pSessA_scontract {M : CodeModel} : M.scontract p_sessA = S.genericContract := by
  simp only [CodeModel.scontract, pSessA_text.2.1, pSessA_text.2.2.1, pSessA_text.2.2.2.2,
    S.osCatalogue, Option.getD_some]
  rfl

/-- The host contract of `p_sessB`: the generic contract. -/
theorem pSessB_scontract {M : CodeModel} : M.scontract p_sessB = S.genericContract := by
  simp only [CodeModel.scontract, pSessB_text.2.1, pSessB_text.2.2.1, pSessB_text.2.2.2.2,
    S.osCatalogue, Option.getD_some]
  rfl

/-- The generic host keeps the contract of both session texts. -/
theorem sess_osOk {M : CodeModel} :
    S.OsOk (M.scontract p_sessA) S.genericOs ∧ S.OsOk (M.scontract p_sessB) S.genericOs := by
  rw [pSessA_scontract, pSessB_scontract]
  exact ⟨Gabbro.Core.S.osOk_genericOs.1, Gabbro.Core.S.osOk_genericOs.1⟩

/-- One S hardware choice admitted by the rows `[7,7,3]` of both session texts, with a
    one-store buffer bound and no faults, crashes or cpu faults. -/
theorem sess_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate) :
    ∃ hw, M.hwOkS p_sessA hw ∧ M.hwOkS p_sessB hw ∧ hw.bufLimit = some 0 ∧
      hw.crashes = false ∧ hw.faults = false ∧ hw.cpuFaults = false := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have key : ∀ {txt : String}, M.rowsOfS txt = [7, 3, 18] →
      (∀ a, 11 ≤ a → (M.simage txt).code a = none) → M.hwOkS txt hw := by
    intro txt hrowsS hcode11
    refine ⟨h, fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
      (fun hc => by cases hc), (fun hc => by cases hc),
      fun i => Nat.mod_lt i (by omega), fun i j hi hj hij => ?_,
      fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, (fun _ => rfl),
      fun hcon => ?_, ⟨0, rfl⟩,
      fun c => ?_, rfl⟩
    · rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · show (4096 : Nat) = 8 * h.pageWords
      rw [hpage]
    · have hi11 : i < 11 := by
        by_contra hcon
        rw [hcode11 i (by omega)] at hi
        cases hi
      have hj11 : j < 11 := by
        by_contra hcon
        rw [hcode11 j (by omega)] at hj
        cases hj
      show i % 2 ^ 32 < j % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)]
      omega
    · obtain ⟨i, hi, hi5⟩ := hcon
      rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi10⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi15⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi12⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hm⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> first | rfl | exact absurd hm (by omega)
    · constructor
      · intro hc
        cases hc
      · intro hcon
        obtain ⟨i, hi, hi0, -⟩ := hcon
        rw [hrowsS] at hi
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
  refine ⟨hw, key (pSessA_rowsOfS hE) (fun a ha => sess_simage_code_none hfA htA ha),
    key (pSessB_rowsOfS hE) (fun a ha => sess_simage_code_none hfB htB ha), rfl, rfl, rfl, rfl⟩

/-- The starting thread on S. -/
def sessThread0 : S.Thread :=
  S.Thread.start S.genericOs.startRegs S.genericOs.startFlags

/-- The thread after the first move. -/
def sessThread1 : S.Thread := (sessThread0.set .rax 0).next

/-- The thread after the second move, standing at the input call. -/
def sessThread2 : S.Thread := (sessThread1.set .rdi 0).next

/-- The state after the first move. -/
def sessState1 : S.SState :=
  ⟨fun j => if j = 0 then some sessThread1 else (S.SState.start S.genericOs).threads j,
   (S.SState.start S.genericOs).mem, (S.SState.start S.genericOs).durable,
   (S.SState.start S.genericOs).stale, (S.SState.start S.genericOs).starts,
   (S.SState.start S.genericOs).quot, (S.SState.start S.genericOs).flushing,
   (S.SState.start S.genericOs).mapped, (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩

/-- The state after the second move. -/
def sessState2 : S.SState :=
  ⟨fun j => if j = 0 then some sessThread2 else sessState1.threads j,
   sessState1.mem, sessState1.durable, sessState1.stale, sessState1.starts, sessState1.quot,
   sessState1.flushing, sessState1.mapped, sessState1.offer, sessState1.hist, sessState1.stopping⟩

/-- The two-move prefix trace of a session image. -/
def sessTrace : S.STrace :=
  [(S.SState.start S.genericOs, .exec 0 0), (sessState1, .exec 0 1)]

/-- The first move step on S. -/
theorem sess_step0 {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode0 : img.code 0 = some (.movRI .rax 0)) :
    S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0) sessState1 := by
  have hstep : S.SStep img.code S.genericOs hw (S.SState.start S.genericOs) (.exec 0 0)
      ⟨fun j => if j = 0 then some sessThread1 else (S.SState.start S.genericOs).threads j,
       (S.SState.start S.genericOs).mem, (S.SState.start S.genericOs).durable,
       (S.SState.start S.genericOs).stale, (S.SState.start S.genericOs).starts,
       (S.SState.start S.genericOs).quot, (S.SState.start S.genericOs).flushing,
       (S.SState.start S.genericOs).mapped, (S.SState.start S.genericOs).offer, (S.SState.start S.genericOs).hist, (S.SState.start S.genericOs).stopping⟩ :=
    S.SStep.exec rfl rfl rfl hcode0 (by
      simp only [S.SInstr.encodable, decide_eq_true_eq]
      exact pow_pos (show (0 : Nat) < 2 by omega) 64) (S.Exec.movRI .rax 0)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show sessThread1.buf.length ≤ 1
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h)
      (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping; decide)
  exact hstep

/-- The second move step on S. -/
theorem sess_step1 {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode1 : img.code 1 = some (.movRI .rdi 0))
    (hrip1 : sessThread1.rip = 1) :
    S.SStep img.code S.genericOs hw sessState1 (.exec 0 1) sessState2 := by
  have hcode : img.code sessThread1.rip = some (.movRI .rdi 0) := by
    rw [hrip1]
    exact hcode1
  have hstep : S.SStep img.code S.genericOs hw sessState1 (.exec 0 sessThread1.rip)
      ⟨fun j => if j = 0 then some sessThread2 else sessState1.threads j,
       sessState1.mem, sessState1.durable, sessState1.stale, sessState1.starts,
       sessState1.quot, sessState1.flushing, sessState1.mapped, sessState1.offer, sessState1.hist, sessState1.stopping⟩ :=
    S.SStep.exec rfl rfl rfl hcode (by
      simp only [S.SInstr.encodable, decide_eq_true_eq]
      exact pow_pos (show (0 : Nat) < 2 by omega) 64) (S.Exec.movRI .rdi 0)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show sessThread2.buf.length ≤ 1
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h)
      (by show (0 : Nat) ∉ sessState1.stopping; decide)
  rw [hrip1] at hstep
  exact hstep

/-- The two-move trace is a run on S of a session image. -/
theorem sess_run {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some (.movRI .rdi 0)) :
    S.SRun img S.genericOs hw (S.SState.start S.genericOs) sessTrace sessState2 := by
  have hrip1 : sessThread1.rip = 1 := rfl
  exact S.SRun.cons (sess_step0 hbuf hcode0)
    (S.SRun.cons (sess_step1 hbuf hcode1 hrip1) (S.SRun.nil _))

/-- The end thread of the two-move trace stands at address `2`, not done, holding the
    input call `0` on question `0`. -/
theorem sessThread2_facts :
    sessThread2.rip = 2 ∧ sessThread2.done = false ∧ sessThread2.reg .rax = 0 ∧
      sessThread2.reg .rdi = 0 ∧ sessThread2.buf = [] := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- No send stands on the two-move trace. -/
theorem sessTrace_noSends {img : S.SImage} (i ch v : Nat) :
    ¬ S.SendsOn img sessTrace i ch v := by
  rintro ⟨k, q, s, n, args, r, ps, htr, -⟩
  by_cases hi0 : i = 0
  · subst hi0
    simp only [sessTrace, List.getElem?_cons_zero] at htr
    cases htr
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at htr
      cases htr
    · have hnone : sessTrace[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [sessTrace, List.length_cons, List.length_nil]; omega)
      rw [hnone] at htr
      cases htr

/-- No receive stands on the two-move trace. -/
theorem sessTrace_noRecvs {img : S.SImage} (j ch v : Nat) :
    ¬ S.RecvsOn img sessTrace j ch v := by
  rintro ⟨k, l, s, n, args, r, ps, htr, -, -, -⟩
  by_cases hj0 : j = 0
  · subst hj0
    simp only [sessTrace, List.getElem?_cons_zero] at htr
    cases htr
  · by_cases hj1 : j = 1
    · subst hj1
      simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at htr
      cases htr
    · have hnone : sessTrace[j]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [sessTrace, List.length_cons, List.length_nil]; omega)
      rw [hnone] at htr
      cases htr

/-- The pair of traces for the system run: the two-move trace inside the pair, empty
    outside it. -/
def sessPairTrace (k : Nat) : S.STrace := if k < 2 then sessTrace else []

/-- The two-move trace has no outside step, so it keeps every window. -/
theorem sessOutsideKeeps {img : S.SImage} {hw : S.SHw} :
    S.OutsideKeeps sessTrace img hw hw.confined := by
  refine ⟨fun i s party a v hi => ?_, fun i s party a hi => ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [sessTrace, List.getElem?_cons_zero] at hi
      cases hi
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hi
        cases hi
      · have hnone : sessTrace[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            have hlen : sessTrace.length = 2 := rfl
            rw [hlen]; omega)
        rw [hnone] at hi
        cases hi
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [sessTrace, List.getElem?_cons_zero] at hi
      cases hi
    · by_cases hi1 : i = 1
      · subst hi1
        simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hi
        cases hi
      · have hnone : sessTrace[i]? = none :=
          List.getElem?_eq_none_iff.mpr (by
            have hlen : sessTrace.length = 2 := rfl
            rw [hlen]; omega)
        rw [hnone] at hi
        cases hi

/-- A system run of the session pair over the two-move traces, with no deliveries. -/
theorem sessSysRun {M : CodeModel}
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    {hw : S.SHw} (hbuf : hw.bufLimit = some 0) :
    S.SysRun (fun k => M.simage (sessPair.getD k "")) (fun _ => S.genericOs) (fun _ => hw)
      2 [sessSLink] sessPairTrace (fun _ _ => none) := by
  obtain ⟨hA0, hA1, -⟩ := sessA_simage_code012 hfA htA
  obtain ⟨hB0, hB1, -⟩ := sessB_simage_code012 hfB htB
  refine ⟨fun k hk => ?_, fun k hk => ⟨?_, fun i => rfl⟩, fun l hl e he => ⟨?_, ?_, ?_⟩,
    ⟨fun k i => i, fun k i j _ hij _ => hij, fun l _ e _ i j _ hd _ => by cases hd⟩⟩
  · have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨⟨sessState2, sess_run hbuf hA0 hA1⟩, sessOutsideKeeps⟩
    · exact ⟨⟨sessState2, sess_run hbuf hB0 hB1⟩, sessOutsideKeeps⟩
  · simp only [sessPairTrace]
    have h2 : ¬ (k < 2) := by omega
    simp only [h2, ↓reduceIte, if_false]
  · intro i j v hd
    cases hd
  · intro i i' j' v v' _ _ _ hd
    cases hd
  · intro j v hrec
    rw [List.mem_singleton] at hl
    subst hl
    simp only [sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl
    · exact absurd hrec (sessTrace_noRecvs j _ v)
    · exact absurd hrec (sessTrace_noRecvs j _ v)

/-- Each end of the session pair waits on the other at the end of the two-move traces. -/
theorem sessWaitsOnS {M : CodeModel}
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    {hw : S.SHw} (hbuf : hw.bufLimit = some 0) {k k' : Nat}
    (hk : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) :
    S.WaitsOnS (fun k => M.simage (sessPair.getD k "")) (fun _ => S.genericOs) (fun _ => hw)
      [sessSLink] sessPairTrace (fun _ _ => none) k k' 0 := by
  obtain ⟨hA0, hA1, hA2⟩ := sessA_simage_code012 hfA htA
  obtain ⟨hB0, hB1, hB2⟩ := sessB_simage_code012 hfB htB
  have hrun : ∀ img : S.SImage, img.code 0 = some (.movRI .rax 0) →
      img.code 1 = some (.movRI .rdi 0) →
      S.SRun img S.genericOs hw (S.SState.start S.genericOs) sessTrace sessState2 :=
    fun img h0 h1 => sess_run hbuf h0 h1
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨sessThread2, 0, ⟨sessState2, hrun _ hA0 hA1, rfl⟩, rfl, ?_, ?_, sessSLink,
      List.mem_singleton_self _, ⟨0, 0, 1, 0⟩, by
        show (⟨0, 0, 1, 0⟩ : Nat × Nat × Nat × Nat) ∈ S.SLink.ends sessSLink
        exact List.mem_cons_self, rfl, rfl, rfl, fun i v hs =>
        absurd hs (sessTrace_noSends i 0 v)⟩
    · show (M.simage p_sessA).code sessThread2.rip = some .syscall
      rw [sessThread2_facts.1]
      exact hA2
    · show ((M.simage p_sessA).io.input (sessThread2.reg .rax) sessThread2.args) = some 0
      simp only [CodeModel.simage, pSessA_scontract, sessThread2_facts.2.2.1]
      rfl
  · refine ⟨sessThread2, 0, ⟨sessState2, hrun _ hB0 hB1, rfl⟩, rfl, ?_, ?_, sessSLink,
      List.mem_singleton_self _, ⟨1, 0, 0, 0⟩, by
        show (⟨1, 0, 0, 0⟩ : Nat × Nat × Nat × Nat) ∈ S.SLink.ends sessSLink
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl, rfl,
        fun i v hs => absurd hs (sessTrace_noSends i 0 v)⟩
    · show (M.simage p_sessB).code sessThread2.rip = some .syscall
      rw [sessThread2_facts.1]
      exact hB2
    · show ((M.simage p_sessB).io.input (sessThread2.reg .rax) sessThread2.args) = some 0
      simp only [CodeModel.simage, pSessB_scontract, sessThread2_facts.2.2.1]
      rfl

/-- Satisfiable over S (NV:171, third conjunct): a waiting group on S — both threads
    stand at the input call after two moves, every peer send (none) delivered. -/
theorem sessWaitsGroupWitnessS {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessS := by
  obtain ⟨hw, hwA, hwB, hbuf, -, -, -⟩ := sess_hwOkS_exists hE hfA htA hfB htB
  obtain ⟨hosA, hosB⟩ := sess_osOk (M := M)
  have hdual : ∀ l ∈ ([sessSLink] : List S.SLink),
      S.DualLink (fun k => M.simage (sessPair.getD k "")) l := by
    intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨0, 0, false, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessA).decl.session 0 = _
      rw [sess_simage_decl_session, pSessA_sessionIf]
      simp only [↓reduceIte, if_true]
    · show (M.simage p_sessB).decl.session 0 = _
      rw [sess_simage_decl_session, pSessB_sessionIf]
      simp only [↓reduceIte, if_true, Bool.not_false]
  have hcallers : S.CallersBelow (fun k => M.simage (sessPair.getD k "")) [sessSLink] := by
    intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨by show (0 : Nat) < 1; omega, 0, 0, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessA).decl.session 0 = _
      rw [sess_simage_decl_session, pSessA_sessionIf]
      simp only [↓reduceIte, if_true]
    · show (M.simage p_sessB).decl.session 0 = _
      rw [sess_simage_decl_session, pSessB_sessionIf]
      simp only [↓reduceIte, if_true]
  refine ⟨sessPair, fun _ => S.genericOs, fun _ => hw, [sessSLink], sessPairTrace,
    fun _ _ => none, [(0, 0), (1, 0)], ?_, ?_, ?_, hdual, sessSysRun hfA htA hfB htB hbuf,
    ?_, hcallers, ?_, ?_⟩
  · intro hh
    cases hh
  · intro p hp
    simp only [sessPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨hwA, hosA⟩
    · exact ⟨hwB, hosB⟩
  · intro k i s hcrash
    by_cases hk2 : k < 2
    · have htr : sessPairTrace k = sessTrace := by
        simp only [sessPairTrace, hk2, ↓reduceIte, if_true]
      rw [htr] at hcrash
      by_cases hi0 : i = 0
      · subst hi0
        simp only [sessTrace, List.getElem?_cons_zero] at hcrash
        cases hcrash
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hcrash
          cases hcrash
        · have hnone : sessTrace[i]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              simp only [sessTrace, List.length_cons, List.length_nil]; omega)
          rw [hnone] at hcrash
          cases hcrash
    · have htr : sessPairTrace k = [] := by
        simp only [sessPairTrace, hk2, ↓reduceIte, if_false]
      rw [htr] at hcrash
      simp only [List.getElem?_nil] at hcrash
      cases hcrash
  · intro hh
    cases hh
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by show (0 : Nat) < 2; omega, (1, 0),
        List.mem_cons_of_mem _ (List.mem_singleton_self _),
        sessWaitsOnS hfA htA hfB htB hbuf (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨by show (1 : Nat) < 2; omega, (0, 0), List.mem_cons_self,
        sessWaitsOnS hfA htA hfB htB hbuf (Or.inr ⟨rfl, rfl⟩)⟩

/-- NV:171 over S for the session pair, under elaboration pinning, the session template
    hypotheses and acceptance of both texts. -/
theorem k3m1_sess_waitsGroupS {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessS :=
  sessWaitsGroupWitnessS hE hfA htA hfB htB ha hb

end Gabbro.Core.Goal.M1.Session
