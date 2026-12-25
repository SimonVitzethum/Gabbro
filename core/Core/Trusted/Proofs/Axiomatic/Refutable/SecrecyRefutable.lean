module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents

/-
  Noninterference is not degenerate: a set of executions in which a secret answer is not zero and that
  offers no other execution is not noninterferent, and a set whose secret answers are zero is.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- In one list, equal-length prefixes before the marked elements force the marked elements equal. -/
theorem alloc_decomp_eq {α : Type} {l l' r r' : List α} {a b : α} (hlen : l.length = l'.length)
    (heq : l ++ a :: r = l' ++ b :: r') : a = b := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact heq.1
    | cons _ _ => simp only [List.length_cons, List.length_nil] at hlen; omega
  | cons hd tl ih =>
    cases l' with
    | nil => simp only [List.length_cons, List.length_nil] at hlen; omega
    | cons hd' tl' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      simp only [List.length_cons] at hlen
      exact ih (by omega) heq.2

/-- A history of requests answers as itself. -/
theorem answersByHistory_of_eq {α β : Type} {h₁ h₂ : List (α × β)} (h : h₁ = h₂) : AnswersByHistory h₁ h₂ := by
  intro l l' r r' a b h1 h2 h3
  have hlen : l.length = l'.length := by
    have hl := congrArg List.length h3
    simp only [List.map_append, List.length_append, List.length_map, List.length_cons,
      List.length_nil] at hl
    omega
  have hab : a = b := alloc_decomp_eq hlen (h1.symm.trans (h.trans h2))
  rw [hab]

/-- Equal request lists make the same allocator choices. -/
theorem sameAlloc_of_eq {x x' : Execution} (h : x.allocRequests = x'.allocRequests)
    (hs : x.spawnRequests = x'.spawnRequests) (hw : x.weakExchanges = x'.weakExchanges) : x.SameAllocatorChoices x' :=
  ⟨answersByHistory_of_eq h, answersByHistory_of_eq hs, answersByHistory_of_eq hw⟩

/-- Compared executions agree on whether the hardware lets the first weak exchange of a context fail. -/
theorem weakExchange_tied {x x' : Execution} (h : x.SameAllocatorChoices x') {c : Ctx} {b b' : Bool}
    {r r' : List (Ctx × Bool)} (h1 : x.weakExchanges = (c, b) :: r) (h2 : x'.weakExchanges = (c, b') :: r') : b = b' :=
  h.2.2 [] [] r r' (c, b) (c, b') h1 h2 rfl

/-- An execution stands for itself allocator-wise. -/
theorem sameAlloc_refl (x : Execution) : x.SameAllocatorChoices x :=
  sameAlloc_of_eq rfl rfl rfl

/-- Two allocations of context `0`, each of size `1`. -/
def allocRunA : Execution := Execution.ofList [
  .alloc 0 4096 1 0 0 0 .data 0 5 (fun _ => none) 0,
  .alloc 0 8192 1 0 0 0 .data 0 5 (fun _ => none) 0] (fun _ => 0)

/-- The same two requests; the second differs only in duration, label and shape field (no identity
    fields), and is answered the same. -/
def allocRunB : Execution := Execution.ofList [
  .alloc 0 4096 1 0 0 0 .data 0 7 (fun _ => none) 3,
  .alloc 0 8192 1 0 0 3 .data 0 7 (fun _ => none) 9] (fun _ => 0)

/-- The second request is refused instead (same identity, different outcome). -/
def allocRunC : Execution := Execution.ofList [
  .alloc 0 4096 1 0 0 0 .data 0 5 (fun _ => none) 0,
  .allocFail 0 1 0 .data 0 7 (fun _ => none) false 0 9] (fun _ => 0)

/-- History-deterministic satisfiability with real coupling: two runs with two requests each, the
    same identity sequence, and the same answers. -/
theorem sameAllocatorChoices_witness :
    allocRunA.allocRequests.length = 2 ∧ allocRunA.SameAllocatorChoices allocRunB ∧
      allocRunA.allocRequests = allocRunB.allocRequests := by
  have h1 : allocRunA.allocRequests = allocRunB.allocRequests := rfl
  exact ⟨rfl, sameAlloc_of_eq h1 rfl rfl, h1⟩

/-- The clause bites: with the same identity sequence up to the second request, a refusal there
    against a grant violates `SameAllocatorChoices`. -/
theorem sameAllocatorChoices_refuted : ¬ allocRunA.SameAllocatorChoices allocRunC := by
  intro h
  have h2 := h.1 [((0, 1, 0, 0, false, 0, [none]), (true, 4096, 0))]
    [((0, 1, 0, 0, false, 0, [none]), (true, 4096, 0))] [] []
    ((0, 1, 0, 0, false, 0, [none]), (true, 8192, 0))
    ((0, 1, 0, 0, false, 0, [none]), (false, 0, 0)) rfl rfl rfl
  cases h2


/-- The clause bites for starts too: the same start may not succeed in one run and fail in the other. -/
theorem sameStarts_refuted : ¬ (Execution.ofList [.spawn 0 1 0] fun _ => 0).SameAllocatorChoices
    (Execution.ofList [.spawnFail 0 1 0] fun _ => 0) := by
  intro h
  have h2 := h.2.1 [] [] [] [] ((0, 1, 0), true) ((0, 1, 0), false) rfl rfl rfl
  cases h2

/-- The execution with one answer of label `1` and payload `v` to context `0`. -/
def secretAnswer (v : Nat) : Execution := Execution.ofList [.recv 0 ⟨0, 1, v⟩] (fun _ => 0)

/-- Noninterference at level `0` can fail: the only execution has a secret answer `5`. -/
theorem noninterferent_refutable (hw : Hw) :
    ¬ NoninterferentAt (fun x => x = secretAnswer 5) (fun x => x = secretAnswer 5) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  intro h
  obtain ⟨x', hx', hz, _⟩ := h (secretAnswer 5) rfl
  subst hx'
  have h5 := hz.1 0 0 ⟨0, 1, 5⟩ rfl (by decide)
  exact absurd h5 (by decide)

/-- Noninterference at level `0` can hold of a set with an execution: its secret answer is zero. -/
theorem noninterferent_satisfiable (hw : Hw) :
    (∃ x, x = secretAnswer 0) ∧
      NoninterferentAt (fun x => x = secretAnswer 0) (fun x => x = secretAnswer 0) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun ch => ch) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  have hrefl : (secretAnswer 0).Extends (secretAnswer 0) := by
    refine ⟨Nat.le_refl _, rfl, ?_, ?_⟩
    · intro i _
      rfl
    · intro i j _ _
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hzero : (secretAnswer 0).SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
      cases i with
      | zero =>
        change [Ev.recv 0 ⟨0, 1, 0⟩][0]? = some _ at hi
        rw [List.getElem?_cons_zero] at hi
        have hm : (Ev.recv 0 ⟨0, 1, 0⟩) = Ev.recv c m := Option.some.inj hi
        cases hm
        rfl
      | succ i =>
        change [Ev.recv 0 ⟨0, 1, 0⟩][i + 1]? = some _ at hi
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c b s g o l k pu du ly shp cv _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  refine ⟨⟨_, rfl⟩, fun x hx => ?_⟩
  subst hx
  exact ⟨secretAnswer 0, rfl, hzero, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hz _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, hzero, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩,
    fun z hz _ _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩⟩


/-- An execution whose only event is a transient run of length `3` with the empty script. -/
def specExec : Execution := Execution.ofList [.spec 0 0 3 0 0 [] 0] (fun _ => 0)

/-- Noninterference of the singleton set `{specExec}`: the transient length stands in its noise record,
    so a secret-dependent transient length would have to be matched by its secret-free counterpart. -/
theorem specDuration_erfuellbar :
    NoninterferentAt (fun x => x = specExec) (fun x => x = specExec) hwZero (fun _ => false) (fun _ => true) (fun _ => 0)
        (fun _ _ => false) (fun ch => ch) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 ∧
      specExec.noiseList = [.spec 0 0 3 0 0 [] 0] := by
  have hz : specExec.SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
      change [Ev.spec 0 0 3 0 0 [] 0][i]? = some _ at hi
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at hi
        cases hi
      | succ i =>
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c b s g o l k pu du ly shp cv _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  have hrefl : specExec.Extends specExec :=
    ⟨Nat.le_refl _, rfl, fun i _ => rfl, fun i j _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  refine ⟨fun x hx => ?_, rfl⟩
  subst hx
  exact ⟨specExec, rfl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hzE _ => by subst hzE; exact ⟨specExec, rfl, hrefl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩,
    fun z hzE _ _ => by subst hzE; exact ⟨specExec, rfl, hrefl, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Axiomatic
