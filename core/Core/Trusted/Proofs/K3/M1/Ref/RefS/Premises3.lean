module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.PremisesB
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Premises2
public import Core.Trusted.Proofs.K3.M1.Programs
public import Core.Trusted.Proofs.K3.M1.Programs2
public import Core.Trusted.Proofs.K3.M1.ProgramsB
public import Core.Trusted.Proofs.K3.M1.Big
public import Core.Trusted.Proofs.K3.M1.Model.Model
public import Core.Trusted.Proofs.K3.Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- All refuter premises hold of the one model `refSModel`: trusted elaboration,
    refusal of every refuter text, its single form, and its gadget template. -/
theorem refS_premises_erfuellbar :
    ∃ M : CodeModel, (∀ p, M.elaborate p = elaborateText p) ∧
      ∀ pr ∈ refPairs, M.accepts pr.1 = false ∧ M.srules.forms pr.1 = [pr.1] ∧
        M.srules.template pr.1 = pr.2 := by
  refine ⟨refSModel, fun p => rfl, ?_⟩
  intro pr hpr
  simp only [refPairs, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rfl, rfl, refTemplate_232_0⟩
  · exact ⟨rfl, rfl, refTemplate_232_1⟩
  · exact ⟨rfl, rfl, refTemplate_232_2⟩
  · exact ⟨rfl, rfl, refTemplate_232_3⟩
  · exact ⟨rfl, rfl, refTemplate_232_4⟩
  · exact ⟨rfl, rfl, refTemplate_232_5⟩
  · exact ⟨rfl, rfl, refTemplate_232_6⟩
  · exact ⟨rfl, rfl, refTemplate_232_7⟩
  · exact ⟨rfl, rfl, refTemplate_232_8⟩
  · exact ⟨rfl, rfl, refTemplate_232_9⟩
  · exact ⟨rfl, rfl, refTemplate_232_10⟩
  · exact ⟨rfl, rfl, refTemplate_232_11⟩
  · exact ⟨rfl, rfl, refTemplate_232_12⟩
  · exact ⟨rfl, rfl, refTemplate_232_13⟩
  · exact ⟨rfl, rfl, refTemplate_232_14⟩
  · exact ⟨rfl, rfl, refTemplate_232_15⟩
  · exact ⟨rfl, rfl, refTemplate_232_16⟩
  · exact ⟨rfl, rfl, refTemplate_232_17⟩
  · exact ⟨rfl, rfl, refTemplate_232_18⟩
  · exact ⟨rfl, rfl, refTemplate_232_19⟩
  · exact ⟨rfl, rfl, refTemplate_232_20⟩
  · exact ⟨rfl, rfl, refTemplate_232_21⟩
  · exact ⟨rfl, rfl, refTemplate_232_22⟩
  · exact ⟨rfl, rfl, refTemplate_232_23⟩
  · exact ⟨rfl, rfl, refTemplate_232_24⟩
  · exact ⟨rfl, rfl, refTemplate_232_25⟩
  · exact ⟨rfl, rfl, refTemplate_232_26⟩
  · exact ⟨rfl, rfl, refTemplate_232_27⟩
  · exact ⟨rfl, rfl, refTemplate_232_28⟩
  · exact ⟨rfl, rfl, refTemplate_235_3⟩
  · exact ⟨rfl, rfl, refTemplate_235_4⟩
  · exact ⟨rfl, rfl, refTemplate_235_7⟩
  · exact ⟨rfl, rfl, refTemplate_235_8⟩
  · exact ⟨rfl, rfl, refTemplate_235_9⟩
  · exact ⟨rfl, rfl, refTemplate_235_11⟩
  · exact ⟨rfl, rfl, refTemplate_235_12⟩
  · exact ⟨rfl, rfl, refTemplate_235_0⟩
  · exact ⟨rfl, rfl, refTemplate_235_1⟩
  · exact ⟨rfl, rfl, refTemplate_235_2⟩
  · exact ⟨rfl, rfl, refTemplate_235_6⟩

/-- `true` exactly when `d` is no same-domain switch with a tag of at least `10000`:
    the bound is a property of the line itself, so adding a non-switch header line
    (or a switch with a small tag) to a program header keeps the check of that header
    `true` without touching the proofs below. -/
def smallSwitchB : DeclLine → Bool
  | .switch a b => decide (a < 10000) && decide (b < 10000)
  | .constTime n => true
  | .budget d n => true
  | .memLimit d n => true
  | .holdLimit l n => true
  | .outside c n => true
  | .domain c d => true
  | .row i => true
  | .recover atoms => true
  | .release c ch => true
  | .level d n => true
  | .deterministic => true
  | .random q ws => true
  | .ends c n p r => true
  | .terminates c => true
  | .expected c b => true
  | .privacy q p r => true
  | .guess q p r k => true
  | .protocol ch ts => true
  | .share d n => true
  | .device dev c params => true
  | .deviceBase b => true
  | .session ch q side ts => true
  | .sends c chs => true
  | .asks c qs => true
  | .faults k pt => true
  | .os n => true
  | .label q n => true
  | .durable base size => true
  | .entry c line => true

/-- A line passing `smallSwitchB` is no same-domain switch with a large tag. -/
theorem smallSwitchB_ne {d : DeclLine} (hd : smallSwitchB d = true) {N : Nat}
    (hN : 10000 ≤ N) : d ≠ DeclLine.switch N N := by
  intro heq
  cases d with
  | switch a b =>
      injection heq with ha hb
      simp only [smallSwitchB, Bool.and_eq_true, decide_eq_true_eq] at hd
      obtain ⟨hlo, -⟩ := hd
      omega
  | constTime n => cases heq
  | budget d n => cases heq
  | memLimit d n => cases heq
  | holdLimit l n => cases heq
  | outside c n => cases heq
  | domain c d => cases heq
  | row i => cases heq
  | recover atoms => cases heq
  | release c ch => cases heq
  | level d n => cases heq
  | deterministic => cases heq
  | random q ws => cases heq
  | ends c n p r => cases heq
  | terminates c => cases heq
  | expected c b => cases heq
  | privacy q p r => cases heq
  | guess q p r k => cases heq
  | protocol ch ts => cases heq
  | share d n => cases heq
  | device dev c params => cases heq
  | deviceBase b => cases heq
  | session ch q side ts => cases heq
  | sends c chs => cases heq
  | asks c qs => cases heq
  | faults k pt => cases heq
  | os n => cases heq
  | label q n => cases heq
  | durable base size => cases heq
  | entry c line => cases heq

/-- A header whose lines all pass `smallSwitchB` contains no large-tag switch. -/
theorem no_large_switch_of_all {ds : List DeclLine} (hall : ds.all smallSwitchB = true)
    {N : Nat} (hN : 10000 ≤ N) : DeclLine.switch N N ∉ ds := by
  intro hmem
  exact smallSwitchB_ne (List.all_eq_true.mp hall _ hmem) hN rfl

/-- A text whose declarations are `ds` with `ds.all smallSwitchB = true` declares no
    large-tag switch. For a concrete header the `all` check is `rfl`, so a header
    change by a non-switch line (or a small switch) needs no proof change. -/
theorem no_large_switch_of_declLines_eq {q : String} {ds : List DeclLine}
    (hdecl : declLines q = ds) (hall : ds.all smallSwitchB = true)
    {N : Nat} (hN : 10000 ≤ N) : DeclLine.switch N N ∉ declLines q := by
  rw [hdecl]
  exact no_large_switch_of_all hall hN

/-- No program text of `L` (the model list itself) declares a same-domain switch with
    a large tag: every header line passes `smallSwitchB`. -/
theorem no_large_switch_declLines :
    ∀ q ∈ L, ∀ N, 10000 ≤ N → DeclLine.switch N N ∉ declLines q := by
  intro q hq
  simp only [L, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro N _ hmem
    rw [p0_declLines] at hmem
    simp only [List.mem_nil_iff] at hmem
  · intro N hN
    exact no_large_switch_of_declLines_eq pDet_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pFault_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pShare_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pSecret_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pBlind_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pInout_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pMem_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pBig_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pSpawnJoin_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pPreempt_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pSessA_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pSessB_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq Session2.pSessC_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pEnds_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pTerm_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pPriv_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pGuess_text.1 rfl hN
  · intro N hN
    exact no_large_switch_of_declLines_eq pOut_text.1 rfl hN

/-- A switch-tagged refuter text is no program text of `M1`: its declarations
    contain its large switch tag, which no program header does. -/
theorem refS_text_ne_L {ds : List DeclLine} {N : Nat} (hN : 10000 ≤ N)
    (hds : ∀ d ∈ ds ++ [DeclLine.switch N N], DeclPrintable d) {q : String}
    (hq : q ∈ L) : rText (ds ++ [DeclLine.switch N N]) ≠ q := by
  intro heq
  have hmem : DeclLine.switch N N ∈ declLines q := by
    rw [← heq, rText_declLines hds]
    simp only [List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  exact no_large_switch_declLines q hq N hN hmem

/-- No refuter text is a program text of `M1`. -/
theorem refS_refTexts_ne_L :
    ∀ p ∈ refPairs.map Prod.fst, ∀ q ∈ L, p ≠ q := by
  intro p hp q hq
  simp only [refPairs, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at hp
  obtain ⟨pr, hmem, rfl⟩ := hp
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10000) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10001) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10002) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10003) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10004) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10005) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10006) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10007) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_memLimit 10008) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10009) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10010) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10011) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10012) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10013) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10014) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_constTime 10015) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_budget 10016) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_holdLimit 10017) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_durableRecover 10018) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_protocol 10019) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_sendsAsks 10020) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10021) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10022) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10023) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10024) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10025) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faults 10026) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 10027) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outside 10028) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_expected 20003) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_outsideDet 20004) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20007) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_share 20008) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20009) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20011) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_faultsSome 20012) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_label 20000) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_label 20001) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_label 20002) hq
  · exact refS_text_ne_L (by omega) (printable_refBase_nil 20006) hq

end Gabbro.Core.Goal.M1.RefS
