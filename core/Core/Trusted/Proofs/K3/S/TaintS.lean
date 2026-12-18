module

public import Core.Trusted.Proofs.K3.S.Taint.TaintSCall
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- One classified step preserves the taint invariant. -/
theorem taintInv_step {s : S.SState} {e : S.SEv} (hinv : p0Inv s)
    (hex : (s.threads 0).isSome = true)
    (hclass : sClassP0 e) {τ : S.Taint} (hτ : taintInv τ) :
    taintInv (S.Taint.step (M0.simage p0) τ (s, e)) := by
  obtain ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans, hflagAns, hmemAns, hdurAns,
    htaken, hshape⟩ := hτ
  have hann : ∀ r, (M0.simage p0).ann r = none := by
    intro r
    show ((srules0.code p0)[r]?).bind Prod.snd = none
    rw [srules0_code_p0]
    by_cases hr : r < 8
    · interval_cases r <;> rfl
    · have hnone : p0Template[r]? = none :=
        List.getElem?_eq_none_iff.mpr (by
          simp only [p0Template, List.length_cons, List.length_nil]; omega)
      rw [hnone]
      rfl
  obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.1 hex
  cases e with
  | exec k rip =>
      obtain ⟨rfl, hclass2⟩ := hclass
      rcases hclass2 with ⟨d, imm, hcode⟩ | ⟨-, hcode⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          · first
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                by_cases h1 : k' = 0 ∧ q = d <;> (first | rw [if_pos h1] | rw [if_neg h1]) <;>
                (first
                  | (show ((τ.pcs 0).filter (fun e => e.2.2.1 != some rip)).foldl
                      (fun l e => l ||| e.1) 0 = 0;
                      exact or_fold_zero _ _ (fun e he => (hpcs 0 e (List.mem_filter.mp he).1).1))
                  | exact hreg k' q))
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                by_cases h1 : k' = 0 ∧ q = d <;> (first | rw [if_pos h1] | rw [if_neg h1]) <;>
                (first
                  | (show ((τ.pcs 0).filter (fun e => e.2.2.1 != some rip)).flatMap
                      (fun e => e.2.1) = [];
                      exact flatMap_nil_of_forall _ _ (fun e he => (hpcs 0 e (List.mem_filter.mp he).1).2))
                  | exact hans k' q))
            | (intro k' e he; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at he;
                by_cases hk' : k' = 0 <;> first
                  | (subst hk'; rw [if_pos rfl] at he; exact hpcs 0 e (List.mem_filter.mp he).1)
                  | (rw [if_neg hk'] at he; exact hpcs k' e he))
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflag k')
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbuf k' x hx)
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbufAns k' x hx)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmem x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdur x)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflagAns k')
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmemAns x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdurAns x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                exact htaken k' q)
            | (simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hshape)
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          · first
            | (intro k' e he; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at he;
                by_cases hk' : k' = 0 <;> first
                  | (subst hk'; rw [if_pos rfl] at he; exact hpcs 0 e (List.mem_filter.mp he).1)
                  | (rw [if_neg hk'] at he; exact hpcs k' e he))
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hreg k' q)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflag k')
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbuf k' x hx)
            | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann] at hx;
                exact hbufAns k' x hx)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmem x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdur x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hans k' q)
            | (intro k'; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hflagAns k')
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hmemAns x)
            | (intro x; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hdurAns x)
            | (intro k' q; simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann];
                exact htaken k' q)
            | (simp only [S.Taint.step, S.Taint.step0, ht0, hcode, hann]; exact hshape)
  | call k n args r ps =>
      exact taintInv_step_call hinv hex hclass ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem,
        hdur, hans, hflagAns, hmemAns, hdurAns, htaken, hshape⟩
  | spec k sc obs =>
      have hspec : ∀ (τ' : S.Taint), τ'.reg = τ.reg → τ'.flag = τ.flag → τ'.pcs = τ.pcs →
          τ'.buf = τ.buf → τ'.bufAns = τ.bufAns → τ'.mem = τ.mem → τ'.dur = τ.dur →
          τ'.ans = τ.ans → τ'.flagAns = τ.flagAns → τ'.memAns = τ.memAns →
          τ'.durAns = τ.durAns → τ'.taken = τ.taken → τ'.shape = τ.shape → taintInv τ' := by
        intro τ' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
        unfold taintInv
        rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
        exact ⟨hreg, hflag, hpcs, hbuf, hbufAns, hmem, hdur, hans, hflagAns, hmemAns, hdurAns,
          htaken, hshape⟩
      by_cases hcond : (obs.any fun o => o.1 == 1) = true
      · simp only [S.Taint.step, S.Taint.step0, if_pos hcond]
        exact hspec _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      · simp only [S.Taint.step, S.Taint.step0, if_neg hcond]
        exact hspec _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  | sampled src v =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | crash =>
      have hdur_none : (M0.simage p0).decl.durable = none := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -, -⟩ :=
          p0_sdeclOf
        rw [p0_simage_decl]
        exact hdurable
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k'
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k' e he
        simp only [S.Taint.step, S.Taint.step0] at he
        cases he
      · intro k' x hx
        simp only [S.Taint.step, S.Taint.step0] at hx
        cases hx
      · intro k' x hx
        simp only [S.Taint.step, S.Taint.step0] at hx
        cases hx
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none, ↓reduceIte]
        rfl
      · intro x
        simp only [S.Taint.step, S.Taint.step0]
        exact hdur x
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro k'
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.memAnsCrash, hdur_none]
      · intro x
        simp only [S.Taint.step, S.Taint.step0, S.Taint.memAnsCrash, hdur_none]
      · intro k' q
        simp only [S.Taint.step, S.Taint.step0]
        rfl
      · simp only [S.Taint.step, S.Taint.step0]
        exact hshape
  | outside party a v =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; by_cases hx : x = a <;>
              (first | rw [if_pos hx] | rw [if_neg hx]) <;>
              (first | exact p0_partyLabel_zero party | exact hmem x))
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; by_cases hx : x = a <;>
              (first | rw [if_pos hx] | rw [if_neg hx]) <;> (first | rfl | exact hmemAns x))
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | outsideRead party a =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
  | evict w =>
      have hdur_none : (M0.simage p0).decl.durable = none := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable, -, -⟩ :=
          p0_sdeclOf
        rw [p0_simage_decl]
        exact hdurable
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · first
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hreg k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflag k')
          | (intro k' e he; simp only [S.Taint.step, S.Taint.step0] at he; exact hpcs k' e he)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbuf k' x hx)
          | (intro k' x hx; simp only [S.Taint.step, S.Taint.step0] at hx; exact hbufAns k' x hx)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmem x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdur x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact hans k' q)
          | (intro k'; simp only [S.Taint.step, S.Taint.step0]; exact hflagAns k')
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hmemAns x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0]; exact hdurAns x)
          | (intro k' q; simp only [S.Taint.step, S.Taint.step0]; exact htaken k' q)
          | (simp only [S.Taint.step, S.Taint.step0]; exact hshape)
          | (intro x; simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none];
              rw [if_neg (fun hc => by simp only [Bool.false_eq_true] at hc; exact hc.2.2.elim)];
              exact hdur x)
          | (intro x; simp only [S.Taint.step, S.Taint.step0, S.Taint.inDurable, hdur_none];
              rw [if_neg (fun hc => by simp only [Bool.false_eq_true] at hc; exact hc.2.2.elim)];
              exact hdurAns x)
  | _ =>
      simp only [sClassP0] at hclass

/-- Every prefix of a run of the image of `p0` from its start satisfies the taint invariant. -/
theorem taintInv_take {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M0.scontract p0) os)
    (hhw : M0.hwOkS p0 hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M0.simage p0) os hw (S.SState.start os) tr s) (i : Nat) :
    taintInv (tr.taint (M0.simage p0) i) := by
  induction i with
  | zero => exact taintInv_zero
  | succ i ih =>
      have htake : tr.take (i + 1) = tr.take i ++ (tr[i]?).toList := List.take_succ
      cases hi : tr[i]? with
      | none =>
          show taintInv ((tr.take (i + 1)).foldl (S.Taint.step (M0.simage p0)) S.Taint.zero)
          rw [htake, hi]
          simp only [Option.toList_none, List.append_nil]
          exact ih
      | some p =>
          obtain ⟨st, e⟩ := p
          obtain ⟨hinvst, hclass⟩ := (s_trace_class hos hhw hrun).2 i st e hi
          have hexst : (st.threads 0).isSome = true :=
            (s_trace_thread0 hos hhw hrun).2 i st e hi
          show taintInv ((tr.take (i + 1)).foldl (S.Taint.step (M0.simage p0)) S.Taint.zero)
          rw [htake, hi]
          simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
          exact taintInv_step hinvst hexst hclass ih

end Gabbro.Core.Goal
