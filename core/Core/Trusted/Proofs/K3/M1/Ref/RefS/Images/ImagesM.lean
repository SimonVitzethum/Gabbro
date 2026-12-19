module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Images.ImagesL

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `ProbSecure` refuter (NV:235, index `2`): the labelled gadget with the two
  blind adversaries of `ImagesK`/`ImagesL` answering the input call `1` and
  `0`. At level `0` both are valid and mutually blind, yet at depth `7` the
  probability of showing the output payload `word 1` is `1` under the first
  and `0` under the second.
-/

/-- No declaration of the labelled gadget text draws a random answer. -/
theorem label_decl_random {M : CodeModel} {n : Nat}
    (hprint : ∀ d ∈ ([.label 0 1, .switch n n] : List DeclLine), DeclPrintable d) :
    ∀ q, (M.simage (rText [.label 0 1, .switch n n])).decl.random q = [] := by
  intro q
  show (Decl.ofText (printTextOf [.label 0 1, .switch n n] [p0Send, .stop])).random q = []
  rw [decl_random_printTextOf hprint rText_textOk (rText_ne _)]
  simp only [List.foldl_cons, List.foldl_nil]

/-- The observation probability at depth `7` of the payload `word 1` for a
    gadget adversary answering `v ∈ {0, 1}`. -/
theorem inOutAdv_probS {img : S.SImage} {hw : S.SHw}
    (hio : img.io = S.genericContract.io) (hql : img.decl.qlabel 0 = 1)
    (hrandom : ∀ q, img.decl.random q = [])
    (hann : ∀ a, img.ann a = none)
    (hcode0 : img.code 0 = some (.movRI .rax 0))
    (hcode1 : img.code 1 = some .syscall)
    (hcode2 : img.code 2 = some (.movRR .rdx .rax))
    (hcode3 : img.code 3 = some (.movRI .rax 1))
    (hcode4 : img.code 4 = some .syscall)
    (hcode5 : ∀ a, 5 ≤ a → img.code a = none)
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true)
    (hdoit : hw.doit = true) (hfixed : hw.fixedFreq = true)
    (hvalpref : hw.valPrefetch = false)
    {v : Nat} (hv01 : v = 1 ∨ v = 0) :
    S.probS img S.genericOs hw (inOutAdv hw v)
      (fun h => (fun p : List S.SObs × List (Nat → Prop) =>
        ∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈ p.1)
        (S.observe img hw 0 (S.traceOf S.genericOs h), S.enabledSeenS img S.genericOs hw h)) 7 =
      if v = 1 then 1 else 0 := by
  rcases hv01 with rfl | rfl
  · exact inOutAdv_probS_one hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
      hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref
  · exact inOutAdv_probS_zero hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
      hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref

/-- NV:235 index `2` (`ProbSecure`): the labelled gadget at level `0` with the
    two blind adversaries answering the input call `1` and `0`. -/
theorem ref235_2 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.label 0 1, .switch 20002 20002]) = false)
    (hforms : M.srules.forms (rText [.label 0 1, .switch 20002 20002]) =
      [rText [.label 0 1, .switch 20002 20002]])
    (hT : M.srules.template (rText [.label 0 1, .switch 20002 20002]) = inOutTemplate) :
    ∃ os hw, ¬ M.accepts (rText [.label 0 1, .switch 20002 20002]) ∧
      WellFormedText (rText [.label 0 1, .switch 20002 20002]) ∧
      M.hwOkS (rText [.label 0 1, .switch 20002 20002]) hw ∧
      S.OsOk (M.scontract (rText [.label 0 1, .switch 20002 20002])) os ∧
      ¬ (sImageList (M.simage (rText [.label 0 1, .switch 20002 20002])) os hw).getD 2 True := by
  obtain ⟨hprint, -, hos, hdur, hentry⟩ := label_tag_facts (n := 20002)
  obtain ⟨hw, hhw, hcrashes, hfaults, hcpu, hsamp, hspec, -, hdoit, hfixed, hvalpref,
    hio, hql, hann, hcode0, hcode1, hcode2, hcode3, hcode4, hcode5⟩ :=
    ref235_secure_setup hE (by omega) hforms hT
  have hrandom : ∀ q, (M.simage (rText [.label 0 1, .switch 20002 20002])).decl.random q = [] :=
    label_decl_random hprint
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, rText_wellFormed hprint
    (declsWF_switch_append (ds := [.label 0 1]) (n := 20002) hprint hentry (by omega) declsWF_label)
    (rText_entries hprint hentry), hhw, rText_osOk_generic hprint hos hdur, ?_⟩
  intro hget
  have hprob := hget 0 (inOutAdv hw 1) (inOutAdv hw 0)
    (inOutAdv_valid hio hrandom hcode0 hcode1 hcode2 hcode3 hcode4 pow64_pair.2)
    (inOutAdv_valid hio hrandom hcode0 hcode1 hcode2 hcode3 hcode4 pow64_pair.1)
    (inOutAdv_blind hio hrandom hql 1 1) (inOutAdv_blind hio hrandom hql 0 0)
    (inOutAdv_blind hio hrandom hql 1 0) 7
    (fun p : List S.SObs × List (Nat → Prop) =>
      ∃ b t, S.SObs.out 0 0 (S.word 1) b t ∈ p.1)
  have he1 := inOutAdv_probS hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
    hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref (v := 1) (Or.inl rfl)
  have he0 := inOutAdv_probS hio hql hrandom hann hcode0 hcode1 hcode2 hcode3 hcode4 hcode5
    hcrashes hfaults hcpu hsamp hspec hdoit hfixed hvalpref (v := 0) (Or.inr rfl)
  rw [if_pos rfl] at he1
  rw [if_neg (by omega : ¬ (0 : Nat) = 1)] at he0
  exact one_ne_zero (he1.symm.trans (hprob.trans he0))

end Gabbro.Core.Goal.M1.RefS
