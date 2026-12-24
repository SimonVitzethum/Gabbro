module

public import Core.Trusted.Platform.S.Rules

/-
  The probabilistic leg of S speaks of the runs in which the result of a revealed comparison is free. Every step of the
  processor is one of those runs, and an adversary whose told results come from what the observer sees agrees with
  itself.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hw : SHw} {f : Nat → Nat × Nat → Bool}

/-- An instruction of the processor is one where more comparison results are free. -/
theorem Exec.freed {st : Nat} {m m' : Bytes} {t t' : Thread} {i : SInstr}
    (hf : ∀ r e, f r e = false → hw.freeTold r e = false) (h : Exec hw st m t i t' m') :
    Exec { hw with freeTold := f } st m t i t' m' := by
  cases h with
  | setcc d cc v hv he => exact .setcc d cc v hv fun h => he (hf _ _ h)
  | _ => constructor <;> assumption

/-- Whether an instruction can run, and which word it leaves where it leaves bits undefined, does not depend on which
    results are free. -/
theorem Exec.unfreed {st : Nat} {m m' : Bytes} {t t' : Thread} {i : SInstr}
    (h : Exec { hw with freeTold := f } st m t i t' m') : ∃ t'' m'', Exec hw st m t i t'' m'' ∧
      i.undef t''.free = i.undef t'.free := by
  have h0 : (∃ d cc, i = .setcc d cc) ∨ ∀ d cc, i ≠ .setcc d cc := by cases i <;> simp only [reduceCtorEq, ne_eq,
    not_false_eq_true, implies_true, or_true, SInstr.setcc.injEq, exists_eq', exists_and_left, exists_eq_left', true_or]
  rcases h0 with ⟨d, cc, rfl⟩ | h0
  · exact ⟨_, _, .setcc d cc _ (by split <;> omega) fun _ => rfl, rfl⟩
  · refine ⟨t', m', ?_, rfl⟩
    cases h with
    | setcc d cc => exact (h0 d cc rfl).elim
    | _ => constructor <;> assumption

/-- A transient run computes every result, so it is the same whichever are free. -/
theorem Transient.freed {code : Nat → Option SInstr} {src : Option Nat → Src → Option Nat} {st : Nat}
    {t : Thread} {m : Bytes}
    {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} (h : Transient code hw src st t m sc obs) :
    Transient code { hw with freeTold := f } src st t m sc obs := by
  induction h with
  | divFault qs vs q v h1 h2 h3 h4 h5 h6 _ ih => exact .divFault qs vs q v h1 h2 h3 h4 h5 h6 ih
  | @squash _ _ ch _ h1 =>
    refine .squash fun h => h1 ?_
    cases ch with
    | exec =>
      obtain ⟨i, _, _, hi, he, hl, hs, hx, hu⟩ := h
      obtain ⟨t', m', hx', hu'⟩ := hx.unfreed
      exact ⟨i, t', m', hi, he, hl, hs, hx', hu'.trans hu⟩
    | _ => exact h
  | _ => constructor <;> assumption

/-- Every step of the processor is a step of the runs in which more comparison results are free. -/
theorem SStep.freed {code : Nat → Option SInstr} {os : Os} {s s' : SState} {e : SEv}
    (hf : ∀ r e, f r e = false → hw.freeTold r e = false) (h : SStep code os hw s e s') :
    SStep code os { hw with freeTold := f } s e s' := by
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact .exec h1 h2 h3 h4 h5 (h6.freed hf) h7 h8 h9 h10
  | call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => exact .call h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | spec h1 h2 h3 h4 h5 =>
    exact .spec (hw := { hw with freeTold := f }) h1 h2 h3 (h4.imp Transient.freed fun ⟨a, b⟩ => ⟨a, b.freed⟩) h5
  | splitTrap h1 h2 h3 h4 h5 h6 h7 h8 => exact .splitTrap h1 h2 h3 h4 h5 h6 h7 h8
  | udTrap h1 h2 h3 h4 h5 => exact .udTrap h1 h2 h3 h4 h5
  | memTrap h1 h2 h3 h4 h5 h6 h7 => exact .memTrap h1 h2 h3 h4 h5 h6 h7
  | _ => constructor <;> assumption

/-- An adversary that decides from what the observer sees, the told results included, agrees with itself. -/
theorem toldAlikeS_self {img : SImage} {os : Os} {ℓ : Nat} {A : SAdversary}
    (τ : List (Option SEv) → List SObs → Nat × Option Nat)
    (ht : ∀ h, ReachedSF img os hw A h → ∀ x ∈ toldS img os h (A h),
      x = τ (h.map fun ch => viewS img ℓ ch.1) (observe img hw ℓ (traceOf os h))) : ToldAlikeS img os hw ℓ A A :=
  fun h h' hr hr' hv _ ho x hx y hy => by rw [ht h hr x hx, ht h' hr' y hy, hv, ho]

/-- Satisfiable: a comparison in constant time as it is written, `cmp` and then `setcc`, marked as its bracket, reveals
    its result to a context that declares it, for a thread that starts there. -/
theorem reveals_erfuellbar (img : SImage) (x y d : GReg) (c : Nat)
    (hc : ∀ a, img.code a = if a = 0 then some (.cmp x y) else if a = 1 then some (.setcc d .e) else none)
    (hb : img.ann 0 = some .ctBegin) (he : img.ann 1 = some .ctEnd) (hx : img.decl.ctxOf 0 = some c)
    (hr : img.decl.reveal c ≠ 0) : img.reveals 1 0 = true := by
  have h1 : img.code 1 = some (.setcc d .e) := by rw [hc, if_neg (Nat.succ_ne_zero 0), if_pos rfl]
  have hk : img.ctCompared 1 0 := by
    refine ⟨0, 0, Nat.le_refl 0, Nat.one_pos, hb, fun i _ hi h => ?_, ⟨x, y, by rw [hc, if_pos rfl]⟩,
      fun i h0 hi => absurd hi (Nat.not_lt.2 h0), fun k h0 _ => ⟨Nat.ne_of_gt h0, fun a h => ?_⟩⟩
    · cases Nat.lt_one_iff.1 hi
      cases hb.symm.trans h
    · rw [hc] at h
      split at h
      · cases h
      · split at h <;> cases h
  unfold SImage.reveals
  rw [he, h1]
  refine Bool.and_eq_true_iff.2 ⟨?_, @decide_eq_true _ (Classical.propDecidable _) hk⟩
  rw [hx]
  exact bne_iff_ne.2 hr

end Gabbro.Core.S
