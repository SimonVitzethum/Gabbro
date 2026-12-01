module

public import Core.Annahme.Klausel.Vertrag.Daten
public import Core.Annahme.Klausel.Vertrag.Ersetzung
public import Core.Annahme.Klausel.Vertrag.Vereinbarung

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Vertrag

open Gabbro.Core.Ast
open Vc

      rw [evalTerm_verschiebe E' E k hagree a ha, evalTerm_verschiebe E' E k hagree b hb]
  | memF _ _ => intro hok; exact hok.elim
  | forallIntF _ _ _ _ => intro hok; exact hok.elim
  | forallIndexF _ _ _ => intro hok; exact hok.elim
  | forallSetF _ _ _ => intro hok; exact hok.elim

/-- Evaluation is stable under replacement of an unread slot. -/
theorem evalTerm_stable (env : Env) (i : Nat) (t : Term) (v : Val)
    (hi : i < env.now.length) (hfree : i ∉ fVT t) :
    evalTerm (setEnv env i v) t = evalTerm env t := by
  induction t with
  | intLit _ => exact rfl
  | intVar j =>
      simp only [fVT, List.mem_singleton] at hfree
      simp only [evalTerm, setEnv]
      have hne : i ≠ j := fun h => hfree h.symm
      rw [getAt_setAt_eq i j env.now v hi hne]
  | oldIntVar _ =>
      simp only [evalTerm, setEnv]
  | intAdd a b iha ihb =>
      simp only [fVT, List.mem_append, not_or] at hfree
      simp only [evalTerm]
      rw [iha hfree.1, ihb hfree.2]
  | intNeg a ih =>
      simp only [evalTerm]
      rw [ih hfree]
  | intMulConst _ a ih =>
      simp only [evalTerm]
      rw [ih hfree]
  | boolLit _ => exact rfl
  | boolVar j =>
      simp only [fVT, List.mem_singleton] at hfree
      simp only [evalTerm, setEnv]
      have hne : i ≠ j := fun h => hfree h.symm
      rw [getAt_setAt_eq i j env.now v hi hne]
  | bitLit _ _ => exact rfl
  | bitVar j =>
      simp only [fVT, List.mem_singleton] at hfree
      simp only [evalTerm, setEnv]
      have hne : i ≠ j := fun h => hfree h.symm
      rw [getAt_setAt_eq i j env.now v hi hne]
  | bitAdd a b iha ihb =>
      simp only [fVT, List.mem_append, not_or] at hfree
      simp only [evalTerm]
      rw [iha hfree.1, ihb hfree.2]
  | bitNot a ih =>
      simp only [evalTerm]
      rw [ih hfree]
  | arrVar j =>
      simp only [fVT, List.mem_singleton] at hfree
      simp only [evalTerm, setEnv]
      have hne : i ≠ j := fun h => hfree h.symm
      rw [getAt_setAt_eq i j env.now v hi hne]
  | arrSelect a b iha ihb =>
      simp only [fVT, List.mem_append, not_or] at hfree
      simp only [evalTerm]
      rw [iha hfree.1, ihb hfree.2]
  | arrStore a b c iha ihb ihc =>
      simp only [fVT, List.mem_append, not_or] at hfree
      obtain ⟨hab, hc⟩ := hfree
      simp only [List.mem_append, not_or] at hab
      simp only [evalTerm]
      rw [iha hab.1, ihb hab.2, ihc hc]
  | ufApp _ _ a ih =>
      simp only [evalTerm]
      rw [ih hfree]
  | setVar j =>
      simp only [fVT, List.mem_singleton] at hfree
      simp only [evalTerm, setEnv]
      have hne : i ≠ j := fun h => hfree h.symm
      rw [getAt_setAt_eq i j env.now v hi hne]
  | setEmpty => exact rfl
  | setInsert a b iha ihb =>
      simp only [fVT, List.mem_append, not_or] at hfree
      simp only [evalTerm]
      rw [iha hfree.1, ihb hfree.2]
  | setCard a ih =>
      simp only [evalTerm]
      rw [ih hfree]
  | intMul a b iha ihb =>
      simp only [fVT, List.mem_append, not_or] at hfree
      simp only [evalTerm]
      rw [iha hfree.1, ihb hfree.2]

/-- Substitution preserves integer-precision of terms. -/
theorem intTermOk_subst (i : Nat) (t : Term) (ht : intTermOk t) :
    ∀ (u : Term), intTermOk u → intTermOk (substTerm i t u) := by
  intro u
  induction u with
  | intLit _ => intro; exact trivial
  | intVar j =>
      intro hok
      by_cases same : j = i
      · subst same
        simp only [substTerm, eq_self_iff_true, if_true]
        exact ht
      · simp only [substTerm, if_neg same]
        exact trivial
  | oldIntVar _ => intro hok; exact hok.elim
  | intAdd a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [substTerm]
      exact ⟨iha ha, ihb hb⟩
  | intNeg a ih =>
      intro hok
      simp only [substTerm]
      exact ih hok
  | intMulConst _ a ih =>
      intro hok
      simp only [substTerm]
      exact ih hok
  | boolLit _ => intro; exact trivial
  | boolVar _ => intro hok; exact hok.elim
  | bitLit _ _ => intro; exact trivial
  | bitVar _ => intro hok; exact hok.elim
  | bitAdd _ _ => intro hok; exact hok.elim
  | bitNot _ => intro hok; exact hok.elim
  | arrVar _ => intro hok; exact hok.elim
  | arrSelect _ _ _ => intro hok; exact hok.elim
  | arrStore _ _ _ _ => intro hok; exact hok.elim
  | ufApp _ _ _ => intro hok; exact hok.elim
  | setVar _ => intro hok; exact hok.elim
  | setEmpty => intro; exact trivial
  | setInsert _ _ => intro hok; exact hok.elim
  | setCard _ => intro hok; exact hok.elim
  | intMul a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      simp only [substTerm]
      exact ⟨iha ha, ihb hb⟩


/-- Substitution preserves integer-precision when the replacement does. -/
theorem intFormOk_subst (i : Nat) (t : Term) (ht : intTermOk t) :
    ∀ (f : Form), intFormOk f → intFormOk (substForm i t f) := by
  intro f
  induction f with
  | truth => intro; exact trivial
  | falsity => intro; exact trivial
  | notF f ih => intro hok; exact ih hok
  | andF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | orF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | impF a b iha ihb =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨iha ha, ihb hb⟩
  | eqF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_subst i t ht a ha, intTermOk_subst i t ht b hb⟩
  | leF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_subst i t ht a ha, intTermOk_subst i t ht b hb⟩
  | ltF a b =>
      intro hok
      obtain ⟨ha, hb⟩ := hok
      exact ⟨intTermOk_subst i t ht a ha, intTermOk_subst i t ht b hb⟩
  | memF _ _ => intro hok; exact hok.elim
  | forallIntF _ _ _ _ => intro hok; exact hok.elim
  | forallIndexF _ _ _ => intro hok; exact hok.elim
  | forallSetF _ _ _ => intro hok; exact hok.elim


theorem intFormOk_wende : ∀ (pairs : List (Nat × Term)) (φ : Formula),
    intFormOk φ → (∀ p ∈ pairs, intTermOk p.2) → intFormOk (wendePaareAn pairs φ) := by
  intro pairs
  induction pairs with
  | nil =>
      intro φ hok _
      simp only [wendePaareAn, List.foldr_nil]
      exact hok
  | cons hd tl ih =>
      intro φ hok hterms
      obtain ⟨i, t⟩ := hd
      simp only [wendePaareAn, List.foldr_cons]
      apply ih
      · exact intFormOk_subst i t (hterms _ List.mem_cons_self) _ hok
      · intro p mem
        exact hterms p (List.mem_cons_of_mem _ mem)

/-- One un-substitution step: from the substituted instance back to the premise. -/
theorem holdsUnsubstStep (env : Env) (i : Nat) (t : Term) (v : Val)
    (φ : Formula) (hv : evalTerm env t = v) (hvInt : ∃ z : Int, v = .int z)
    (hi : i < env.now.length) (hok : intFormOk φ)
    (h : Holds env (substFormula i t φ)) :
    Holds (setEnv env i v) φ := by
  obtain ⟨z, rfl⟩ := hvInt
  unfold Holds substFormula at h ⊢
  have heq := holdsBool_subst env i t (.int z) hv ⟨z, rfl⟩ hi φ.body hok
  rw [heq] at h ⊢
  exact h

/-- Iterated un-substitution along explicit pairs. -/
theorem holdsUnsubstFold : ∀ (pairs : List (Nat × Term)) (φ : Formula) (env : Env),
    intFormOk φ →
    (∀ p ∈ pairs, intTermOk p.2) →
    (∀ p ∈ pairs, ∃ z : Int, evalTerm env p.2 = .int z) →
    (∀ p ∈ pairs, p.1 < env.now.length) →
    (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2) →
    Holds env (wendePaareAn pairs φ) →
    Holds (setzePaare pairs env) φ := by
  intro pairs
  induction pairs with
  | nil =>
      intro φ env hok _ _ _ _ h
      simp only [wendePaareAn, setzePaare, List.foldr_nil, List.foldl_nil] at h ⊢
      exact h
  | cons hd tl ih =>
      intro φ env hok hterms hevals hslots hdisjoint h
      obtain ⟨i, t⟩ := hd
      simp only [wendePaareAn, List.foldr_cons, setzePaare, List.foldl_cons] at h ⊢
      have hhead : intTermOk t := hterms _ List.mem_cons_self
      have heval := hevals _ List.mem_cons_self
      obtain ⟨z, hz⟩ := heval
      have hslot := hslots _ List.mem_cons_self
      have hstep : Holds (setEnv env i (.int z)) (wendePaareAn tl φ) := by
        have hsub : intFormOk (wendePaareAn tl φ) :=
          intFormOk_wende tl φ hok (fun p mem => hterms p (List.mem_cons_of_mem _ mem))
        exact holdsUnsubstStep env i t (.int z) (wendePaareAn tl φ) hz ⟨z, rfl⟩ hslot hsub h
      have htail_terms : ∀ p ∈ tl, intTermOk p.2 :=
        fun p mem => hterms p (List.mem_cons_of_mem _ mem)
      have htail_evals : ∀ p ∈ tl, ∃ w : Int, evalTerm (setEnv env i (.int z)) p.2 = .int w := by
        intro p mem
        obtain ⟨w, hw⟩ := hevals p (List.mem_cons_of_mem _ mem)
        have hne : i ∉ fVT p.2 :=
          hdisjoint _ List.mem_cons_self _ (List.mem_cons_of_mem _ mem)
        exact ⟨w, by rw [evalTerm_stable env i p.2 (.int z) hslot hne, hw]⟩
      have htail_slots : ∀ p ∈ tl, p.1 < (setEnv env i (.int z)).now.length := by
        intro p mem
        simp only [setEnv]
        exact Nat.lt_of_lt_of_le (hslots p (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
      have htail_disjoint : ∀ p ∈ tl, ∀ q ∈ tl, p.1 ∉ fVT q.2 := by
        intro p mem q memq
        exact hdisjoint p (List.mem_cons_of_mem _ mem) q (List.mem_cons_of_mem _ memq)
      exact ih _ _ hok htail_terms htail_evals htail_slots htail_disjoint hstep

/-- Untouched slots keep their values through a fold of replacements. -/
theorem setzePaare_unberuehrt : ∀ (pairs : List (Nat × Term)) (env : Env) (j : Nat),
    (∀ p ∈ pairs, p.1 < env.now.length) →
    (∀ p ∈ pairs, p.1 ≠ j) →
    getAt j (setzePaare pairs env).now = getAt j env.now := by
  intro pairs
  induction pairs with
  | nil =>
      intro env j _ _
      simp only [setzePaare, List.foldl_nil]
  | cons hd tl ih =>
      intro env j hlen hne
      obtain ⟨i, t⟩ := hd
      simp only [setzePaare, List.foldl_cons]
      have hhead : i ≠ j := hne _ List.mem_cons_self
      have hlenHead : i < env.now.length := hlen _ List.mem_cons_self
      have hkeep : getAt j (setEnv env i (evalTerm env t)).now = getAt j env.now := by
        show getAt j (setAt i (evalTerm env t) env.now) = getAt j env.now
        exact getAt_setAt_eq i j env.now _ hlenHead hhead
      have htail_len : ∀ p ∈ tl, p.1 < (setEnv env i (evalTerm env t)).now.length := by
        intro p mem
        show p.1 < (setAt i (evalTerm env t) env.now).length
        exact Nat.lt_of_lt_of_le (hlen p (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
      have htail_ne : ∀ p ∈ tl, p.1 ≠ j := by
        intro p mem
        exact hne p (List.mem_cons_of_mem _ mem)
      rw [ih _ _ htail_len htail_ne, hkeep]

/-- Low slots below every replaced slot keep their values. -/
theorem setzePaare_agree_low (pairs : List (Nat × Term)) (env : Env) (m : Nat)
    (hlen : ∀ p ∈ pairs, p.1 < env.now.length)
    (hge : ∀ p ∈ pairs, m ≤ p.1) :
    ∀ j, j < m → getAt j (setzePaare pairs env).now = getAt j env.now := by
  intro j hj
  induction pairs generalizing env with
  | nil => simp only [setzePaare, List.foldl_nil]
  | cons hd tl ih =>
      obtain ⟨i, t⟩ := hd
      simp only [setzePaare, List.foldl_cons]
      have hne : i ≠ j := by
        have hgeHead := hge _ List.mem_cons_self
        omega
      have hlenHead : i < env.now.length := hlen _ List.mem_cons_self
      have hkeep : getAt j (setEnv env i (evalTerm env t)).now = getAt j env.now :=
        getAt_setAt_eq i j env.now _ hlenHead hne |>.trans (by
          show getAt j (setAt i (evalTerm env t) env.now) = getAt j env.now
          exact getAt_setAt_eq i j env.now _ hlenHead hne)
      have htail_len : ∀ p ∈ tl, p.1 < (setEnv env i (evalTerm env t)).now.length := by
        intro p mem
        show p.1 < (setAt i (evalTerm env t) env.now).length
        exact Nat.lt_of_lt_of_le (hlen p (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
      have htail_ge : ∀ p ∈ tl, m ≤ p.1 := by
        intro p mem
        exact hge p (List.mem_cons_of_mem _ mem)
      rw [ih _ htail_len htail_ge j hj, hkeep]

/-- A slot holding its value keeps it through further replacements. -/
theorem setzePaare_slot_stable : ∀ (pairs : List (Nat × Term)) (env : Env)
    (vals : Nat → Val) (slot : Nat),
    (∀ p ∈ pairs, p.1 < env.now.length) →
    (∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2) →
    (∀ p ∈ pairs, p.1 = slot → evalTerm env p.2 = vals slot) →
    getAt slot env.now = some (vals slot) →
    getAt slot (setzePaare pairs env).now = some (vals slot) := by
  intro pairs
  induction pairs with
  | nil =>
      intro env vals slot _ _ _ hstart
      simp only [setzePaare, List.foldl_nil]
      exact hstart
  | cons hd tl ih =>
      intro env vals slot hlen hdis hvals hstart
      obtain ⟨i, t⟩ := hd
      simp only [setzePaare, List.foldl_cons]
      by_cases hsame : i = slot
      · subst hsame
        have hv : evalTerm env t = vals slot := hvals _ List.mem_cons_self rfl
        have hlenHead : i < env.now.length := hlen _ List.mem_cons_self
        obtain ⟨w, hw⟩ := getAt_of_lt i env.now hlenHead
        have hset : getAt i (setEnv env i (evalTerm env t)).now = some (vals slot) := by
          rw [hv]
          show getAt i (setAt i (vals i) env.now) = some (vals i)
          exact getAt_setAt_same i env.now _ w hw
        have htail_len : ∀ p ∈ tl, p.1 < (setEnv env i (evalTerm env t)).now.length := by
          intro p mem
          show p.1 < (setAt i (evalTerm env t) env.now).length
          exact Nat.lt_of_lt_of_le (hlen p (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
        have htail_dis : ∀ p ∈ tl, ∀ q ∈ tl, p.1 ∉ fVT q.2 := by
          intro p mem q memq
          exact hdis p (List.mem_cons_of_mem _ mem) q (List.mem_cons_of_mem _ memq)
        have htail_vals : ∀ p ∈ tl, p.1 = slot → evalTerm (setEnv env i (evalTerm env t)) p.2 = vals slot := by
          intro p mem hpslot
          have hfree : i ∉ fVT p.2 :=
            hdis _ List.mem_cons_self _ (List.mem_cons_of_mem _ mem)
          rw [evalTerm_stable env i p.2 _ hlenHead hfree]
          exact hvals p (List.mem_cons_of_mem _ mem) hpslot
        exact ih _ _ _ htail_len htail_dis htail_vals hset
      · have hkeep : getAt slot (setEnv env i (evalTerm env t)).now = getAt slot env.now := by
          show getAt slot (setAt i (evalTerm env t) env.now) = getAt slot env.now
          exact getAt_setAt_eq i slot env.now _ (hlen _ List.mem_cons_self) hsame
        have htail_len : ∀ p ∈ tl, p.1 < (setEnv env i (evalTerm env t)).now.length := by
          intro p mem
          show p.1 < (setAt i (evalTerm env t) env.now).length
          exact Nat.lt_of_lt_of_le (hlen p (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
        have htail_dis : ∀ p ∈ tl, ∀ q ∈ tl, p.1 ∉ fVT q.2 := by
          intro p mem q memq
          exact hdis p (List.mem_cons_of_mem _ mem) q (List.mem_cons_of_mem _ memq)
        have htail_vals : ∀ p ∈ tl, p.1 = slot → evalTerm (setEnv env i (evalTerm env t)) p.2 = vals slot := by
          intro p mem hpslot
          have hfree : i ∉ fVT p.2 :=
            hdis _ List.mem_cons_self _ (List.mem_cons_of_mem _ mem)
          rw [evalTerm_stable env i p.2 _ (hlen _ List.mem_cons_self) hfree]
          exact hvals p (List.mem_cons_of_mem _ mem) hpslot
        have hstart' : getAt slot (setEnv env i (evalTerm env t)).now = some (vals slot) := by
          rw [hkeep]
          exact hstart
        exact ih _ _ _ htail_len htail_dis htail_vals hstart'

/-- A slot holding its value keeps it through further replacements. -/
theorem setzePaare_getAt_cover (pairs : List (Nat × Term)) (env : Env) (vals : Nat → Val)
    (slot : Nat)
    (hlen : ∀ p ∈ pairs, p.1 < env.now.length)
    (hvals : ∀ p ∈ pairs, evalTerm env p.2 = vals p.1)
    (hdis : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 ∉ fVT q.2)
    (hcov : ∃ p ∈ pairs, p.1 = slot) :
    getAt slot (setzePaare pairs env).now = some (vals slot) := by
  induction pairs generalizing env with
  | nil =>
      obtain ⟨p, hmem, _⟩ := hcov
      exact (List.not_mem_nil hmem).elim
  | cons hd tl ih =>
      obtain ⟨i, t⟩ := hd
      simp only [setzePaare, List.foldl_cons]
      obtain ⟨p, hmem, hslot⟩ := hcov
      have hlenHead : i < env.now.length := hlen _ List.mem_cons_self
      have htail_len : ∀ q ∈ tl, q.1 < (setEnv env i (evalTerm env t)).now.length := by
        intro q mem
        show q.1 < (setAt i (evalTerm env t) env.now).length
        exact Nat.lt_of_lt_of_le (hlen q (List.mem_cons_of_mem _ mem)) (length_setAt_ge _ _ _)
      have htail_dis : ∀ q ∈ tl, ∀ r ∈ tl, q.1 ∉ fVT r.2 := by
        intro q mem r memr
        exact hdis q (List.mem_cons_of_mem _ mem) r (List.mem_cons_of_mem _ memr)
      have htail_vals : ∀ q ∈ tl, evalTerm (setEnv env i (evalTerm env t)) q.2 = vals q.1 := by
        intro q mem
        have hfree : i ∉ fVT q.2 :=
          hdis _ List.mem_cons_self _ (List.mem_cons_of_mem _ mem)
        rw [evalTerm_stable env i q.2 _ hlenHead hfree]
        exact hvals q (List.mem_cons_of_mem _ mem)
      by_cases hsame : i = slot
      · subst hsame
        have hstart : getAt slot (setEnv env slot (evalTerm env t)).now = some (vals slot) := by
          have hval : evalTerm env t = vals slot := hvals _ List.mem_cons_self
          rw [hval]
          show getAt slot (setAt slot (vals slot) env.now) = some (vals slot)
          obtain ⟨w, hw⟩ := getAt_of_lt slot env.now hlenHead
          exact getAt_setAt_same slot env.now _ w hw
        have htail_vals_eq : ∀ q ∈ tl, q.1 = slot →
            evalTerm (setEnv env slot (evalTerm env t)) q.2 = vals slot := by
          intro q mem hqslot
          have hq := htail_vals q mem
          rw [hqslot] at hq
          exact hq
        exact setzePaare_slot_stable tl _ _ _ htail_len htail_dis htail_vals_eq hstart
      · have hcovTail : ∃ q ∈ tl, q.1 = slot := by
          rcases List.mem_cons.mp hmem with rfl | hmemTl
          · exact (hsame hslot).elim
          · exact ⟨p, hmemTl, hslot⟩
        exact ih _ htail_len htail_vals htail_dis hcovTail


end Gabbro.Core.Annahme.Klausel.Vertrag
