module

public import Core.Trusted.Proofs.K3.M1.Model.EmptyRefuters

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The bundled discharge for `M1` (assignment K3-W16a): every assumption the already
  merged K3 theorems make of a model — acceptance of the nineteen texts, refusal of
  every refuter text, the form and template hypotheses of the session S theorems and
  of `p0`, the entry splits, and the elaboration and site pinnings — holds at the one
  model `M1`. No two merged theorems assume incompatible facts of a model: the only
  template assumed for a text is `p0Template` at `p0`, `Session.sessTemplate` at
  `p_sessA`/`p_sessB` and `Session2.sessCTemplate` at `p_sessC`, and no refuter text
  is one of the nineteen.
-/

/-- `M1` refuses every text outside `L`. -/
theorem m1_accepts_false_of_not_mem {r : String} (h : r ∉ L) : M1.accepts r = false := by
  simp only [show M1.accepts r = decide (r ∈ L) from rfl, h, decide_false]

/-- All assumptions discharged at `M1` in one bundle: the acceptance criterion, the
    acceptance of the nineteen texts, the refusal of the twenty refuter texts the
    merged theorems assume refused, the form and template facts of `p0` and the
    session pair, the forms of the entry programs, and the pinnings and splits. -/
theorem m1_premises_erfuellbar :
    (∀ p, M1.accepts p = true ↔ p ∈ L) ∧
    (∀ p ∈ L, M1.accepts p = true) ∧
    M1.accepts r277 = false ∧ M1.accepts r280 = false ∧
    M1.accepts r286 = false ∧ M1.accepts r290e = false ∧
    M1.accepts r290t = false ∧ M1.accepts r290x = false ∧
    M1.accepts r294 = false ∧ M1.accepts r305 = false ∧
    M1.accepts r327 = false ∧ M1.accepts r334 = false ∧
    M1.accepts r335 = false ∧ M1.accepts r336 = false ∧
    M1.accepts r337 = false ∧ M1.accepts r338 = false ∧
    M1.accepts r340 = false ∧ M1.accepts r342 = false ∧
    M1.accepts r344 = false ∧ M1.accepts r345 = false ∧
    M1.accepts r264 = false ∧ M1.accepts r265 = false ∧
    (M1.srules.forms p0 = [p0] ∧ M1.srules.template p0 = p0Template) ∧
    (M1.srules.forms p_sessA = [p_sessA] ∧
      M1.srules.template p_sessA = Session.sessTemplate) ∧
    (M1.srules.forms p_sessB = [p_sessB] ∧
      M1.srules.template p_sessB = Session.sessTemplate) ∧
    (M1.srules.forms Session2.p_sessC = [Session2.p_sessC] ∧
      M1.srules.template Session2.p_sessC = Session2.sessCTemplate) ∧
    M1.srules.forms p_spawnjoin = [spawnJoinSegHead, spawnJoinSegTail] ∧
    M1.srules.forms p_preempt = [preemptSegHead, preemptSegTail] ∧
    (∀ p, M1.elaborate p = elaborateText p) ∧
    (∀ p, M1.srules.Splits p) ∧
    (∀ p pc, M1.siteOf p pc = siteOfAddr p pc) := by
  refine ⟨m1_accepts_iff, fun _ hp => m1_accepts_of_mem hp,
    m1_accepts_false_of_not_mem r277_not_mem_L,
    m1_accepts_false_of_not_mem r280_not_mem_L,
    m1_accepts_false_of_not_mem r286_not_mem_L,
    m1_accepts_false_of_not_mem r290e_not_mem_L,
    m1_accepts_false_of_not_mem r290t_not_mem_L,
    m1_accepts_false_of_not_mem r290x_not_mem_L,
    m1_accepts_false_of_not_mem r294_not_mem_L,
    m1_accepts_false_of_not_mem r305_not_mem_L,
    m1_accepts_false_of_not_mem r327_not_mem_L,
    m1_accepts_false_of_not_mem r334_not_mem_L,
    m1_accepts_false_of_not_mem r335_not_mem_L,
    m1_accepts_false_of_not_mem r336_not_mem_L,
    m1_accepts_false_of_not_mem r337_not_mem_L,
    m1_accepts_false_of_not_mem r338_not_mem_L,
    m1_accepts_false_of_not_mem r340_not_mem_L,
    m1_accepts_false_of_not_mem r342_not_mem_L,
    m1_accepts_false_of_not_mem r344_not_mem_L,
    m1_accepts_false_of_not_mem r345_not_mem_L,
    m1_accepts_false_of_not_mem r264_not_mem_L,
    m1_accepts_false_of_not_mem r265_not_mem_L,
    ⟨m1_forms_p0, m1_template_p0⟩, m1_sessA_srules, m1_sessB_srules, m1_sessC_srules,
    srules1_forms_spawnjoin, m1_forms_preempt,
    m1_elaborate_pin, m1_splits, m1_site_pin⟩

end Gabbro.Core.Goal.M1
