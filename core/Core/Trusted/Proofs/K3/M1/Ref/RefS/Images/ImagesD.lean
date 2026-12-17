module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesC
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuter (NV:235, index `8`): the first clause of `SharesKept`
  for the declared share of domain `0`, against the looping thread.
-/

/-- NV:235 index `8` (`SharesKept`): the start thread of domain `0` with share
`1` neither waits for the outside nor advances within one step. -/
theorem ref235_8 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.share 0 1, .switch 20008 20008]) = false)
    (hforms : M.srules.forms (rText [.share 0 1, .switch 20008 20008]) = [rText [.share 0 1, .switch 20008 20008]])
    (hT : M.srules.template (rText [.share 0 1, .switch 20008 20008]) =
      [(S.SInstr.jmp 0, none)]) :
    ∃ os hw, ¬ M.accepts (rText [.share 0 1, .switch 20008 20008]) ∧
      WellFormedText (rText [.share 0 1, .switch 20008 20008]) ∧
      M.hwOkS (rText [.share 0 1, .switch 20008 20008]) hw ∧
      S.OsOk (M.scontract (rText [.share 0 1, .switch 20008 20008])) os ∧
      ¬ (sImageList (M.simage (rText [.share 0 1, .switch 20008 20008])) os hw).getD 8 True := by
  have hprint : ∀ d ∈ ([.share 0 1, .switch 20008 20008] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hdev : ∀ d ∈ ([.share 0 1, .switch 20008 20008] : List DeclLine), ∀ dv c ps,
      d ≠ DeclLine.device dv c ps := by
    intro d hd dv c ps h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hos : ∀ d ∈ ([.share 0 1, .switch 20008 20008] : List DeclLine), ∀ n, d ≠ DeclLine.os n := by
    intro d hd n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hdur : ∀ d ∈ ([.share 0 1, .switch 20008 20008] : List DeclLine), ∀ b n,
      d ≠ DeclLine.durable b n := by
    intro d hd b n h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentry : ∀ d ∈ ([.share 0 1, .switch 20008 20008] : List DeclLine), ∀ c l,
      d ≠ DeclLine.entry c l := by
    intro d hd c l h
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> cases h
  have hentries : entriesOfText (rText [.share 0 1, .switch 20008 20008]) = [] :=
    rText_entries hprint hentry
  have hrowsText : rowsOfText (rText [.share 0 1, .switch 20008 20008]) = [] := by
    show rowsOfText (printTextOf [.share 0 1, .switch 20008 20008] [p0Send]) = []
    rw [rowsOfText_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.filterMap_cons, List.filterMap_nil]
  have hfaultsNone : (Decl.ofText (rText [.share 0 1, .switch 20008 20008])).faults = none := by
    show (Decl.ofText (printTextOf [.share 0 1, .switch 20008 20008] [p0Send])).faults = none
    rw [decl_faults_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil]
  have hrows : M.rowsOfS (rText [.share 0 1, .switch 20008 20008]) = [7, 7, 3] := by
    rw [rText_rowsOfS hE hprint hdev hos, hrowsText]
    simp only [CodeModel.decl, hfaultsNone, ↓reduceIte, List.nil_append, List.cons_append]
  obtain ⟨hw, hhw, hcrashes, hfaults, -, hcpu, hsamp, -, hspec, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) hrows
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hcode0 : (M.simage (rText [.share 0 1, .switch 20008 20008])).code 0 = some (.jmp 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.share 0 1, .switch 20008 20008])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have ht0rip : t0.rip = 0 := rfl
  have hdone0 : t0.done = false := thread_start_facts.2.1
  have hPstart : ∀ j, (S.SState.start S.genericOs).threads j =
      if j = 0 then some t0 else none := by
    intro j
    show (if j = 0 then some t0 else none) = if j = 0 then some t0 else none
    by_cases hj : j = 0
    · subst hj
      rfl
    · simp only [if_neg hj]
  have hrunsNil : S.Runs (M.simage (rText [.share 0 1, .switch 20008 20008])) S.genericOs hw [] :=
    ⟨⟨S.SState.start S.genericOs, S.SRun.nil _⟩,
      outsideKeeps_none (fun p hp => absurd hp List.not_mem_nil)⟩
  have hshareImg : (M.simage (rText [.share 0 1, .switch 20008 20008])).decl.share 0 = some 1 := by
    show (Decl.ofText (printTextOf [.share 0 1, .switch 20008 20008] [p0Send])).share 0 = some 1
    rw [decl_share_printTextOf hprint rText_textOk (rText_ne _)]
    simp only [List.foldl_cons, List.foldl_nil, ↓reduceIte]
  have hctx0 : (M.simage (rText [.share 0 1, .switch 20008 20008])).decl.ctxOf t0.entry = some 0 := by
    have ht0entry : t0.entry = 0 := rfl
    rw [ht0entry, image_ctxOf_of hentries]
    simp only [↓reduceIte]
  have hdomain0 : (M.simage (rText [.share 0 1, .switch 20008 20008])).decl.domain0 0 = 0 := by
    show domainsOfText (rText [.share 0 1, .switch 20008 20008]) 0 = 0
    simp only [domainsOfText, rText_declLines hprint, List.foldl_cons, List.foldl_nil]
  have hdom : S.DomainAtEnd [] (M.simage (rText [.share 0 1, .switch 20008 20008])) 0 t0 0 := by
    right
    exact ⟨fun w d' hw _ _ => by
      simp only [List.length_nil] at hw
      omega, 0, hctx0, hdomain0⟩
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true,
    rText_wellFormed hprint
      (declsWF_switch_append (ds := [.share 0 1]) (n := 20008) hprint hentry (by omega) declsWF_share)
      (rText_entries hprint hentry), hhw,
    rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  change S.SharesKept (M.simage (rText [.share 0 1, .switch 20008 20008])) S.genericOs hw at hget
  rcases hget.1 [] (S.SState.start S.genericOs) 0 t0 0 1 (S.SRun.nil _) hrunsNil ht0
      hdone0 hshareImg hdom with
    hwait | ⟨tr', s', m, hrun', -, -, -, -, -, hm2, hadv⟩
  · obtain ⟨t, ht, -, hcode, -⟩ := hwait
    rw [ht0] at ht
    obtain rfl : t = t0 := (Option.some.inj ht).symm
    rw [ht0rip, hcode0] at hcode
    cases hcode
  · have hm2' : m < tr'.length := by
      simp only [List.length_nil, Nat.zero_add] at hm2
      exact hm2
    have hne : tr'[m]? ≠ none := by
      intro hn
      rw [List.getElem?_eq_none_iff] at hn
      omega
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hne
    obtain ⟨st_m, e_m⟩ := x
    have htrm : tr'[m]? = some (st_m, e_m) := hx.symm
    obtain ⟨hPinv, hnotcall⟩ := jmp_inv hcode0 hcrashes hfaults hcpu hsamp hspec hrun'
      hPstart rfl m st_m e_m htrm
    have hx2 : (([] : S.STrace) ++ tr')[m]? = some (st_m, e_m) := by
      rw [List.nil_append]
      exact htrm
    rcases hadv with ⟨n, args, r, ps, hlb, -⟩ | ⟨t, o, -, ht, hann, -, -⟩
    · have hlb' : (fun j => ((([] : S.STrace) ++ tr')[j]?).elim S.SEv.crash Prod.snd) m =
          e_m := by
        show ((([] : S.STrace) ++ tr')[m]?).elim S.SEv.crash Prod.snd = e_m
        rw [hx2]
        rfl
      rw [hlb'] at hlb
      exact hnotcall n args r ps hlb
    · have hstFun : (fun j => ((([] : S.STrace) ++ tr')[j]?).elim s' Prod.fst) m = st_m := by
        show ((([] : S.STrace) ++ tr')[m]?).elim s' Prod.fst = st_m
        rw [hx2]
        rfl
      rw [hstFun] at ht
      have ht0eq : t = t0 := by
        have h0 := hPinv 0
        simp only [↓reduceIte] at h0
        rw [h0] at ht
        exact (Option.some.inj ht).symm
      subst ht0eq
      rw [ht0rip, hann0] at hann
      cases hann

end Gabbro.Core.Goal.M1.RefS
