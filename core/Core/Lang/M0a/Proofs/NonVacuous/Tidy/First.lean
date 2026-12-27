module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Told

/-
  Legs of the list of a run on S that fail by the marks of the first thread alone: a clause that is zero, a budget and a
  memory limit of nothing, a lock released that nobody holds, a region shared that no step made, a lock held longer than
  its limit, one place allocated twice, a lock taken twice behind a forged count.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section tidied

variable {ds : List DeclLine} {k : KCode} {p : String}

/-- A text of few instructions that selects no row runs on the hardware. -/
theorem Speaks.tidied (T : Speaks ds k p) (hr : rowsOfText p = [29, 30])
    (hl : (KCode.whole.image k).length ≤ 2 ^ 32) (hf : (Decl.ofText p).faults = none) : Tidied p :=
  ⟨T.well, bare_ok stage hr (by rw [show stage.srules.code p = _ from T.code]; exact hl) _ _ _ _ _ _, hf⟩

end tidied

local macro "rows" T:term : tactic => `(tactic| (unfold rowsOfText; rw [Speaks.lines $T]; rfl))
local macro "said" T:term : tactic => `(tactic| (unfold Decl.ofText; dsimp only; rw [Speaks.lines $T]; rfl))
local macro "tidied" T:term : tactic => `(tactic|
  exact Speaks.tidied $T (by rows $T) (Nat.le_of_ble_eq_true rfl) (by said $T))
local macro "housed" T:term : tactic => `(tactic| (
  unfold domainsOfText
  rw [Speaks.lines $T, headOfText, List.map_eq_nil_iff.mp (Speaks.alone $T)]
  rfl))

/-- Declarations that ask for nothing. -/
def idleDecls : List DeclLine := [.budget 1 1]

/-- A clause that is zero, in a domain with no time. -/
def clauseDecls : List DeclLine := [.budget 0 0]
def clauseTree : KCode := .atom (.assert 0) .done

theorem clause_named : namedOk clauseDecls clauseTree = true := rfl

theorem clause_walk : Sees clauseTree 19 (fun _ ms => marksAt 0 ms) [(18, .clause false)] := rfl

theorem clause_runs {p : String} (T : Speaks clauseDecls clauseTree p) : TidyRefuted 10 ∧ TidyRefuted 16 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (clause_walk)
  replace h2 : marksAt 0 ms = _ := h2
  have e : tr.op (stage.simage p) 18 = some (.clause false) := M.has (by rw [h2]; exact .head _)
  have hdom : (stage.simage p).decl.domain0 0 = 0 := by
    show domainsOfText _ 0 = 0
    housed T
  have hb : (stage.simage p).decl.budget 0 = some 0 := by
    show (Decl.ofText p).budget 0 = _
    said T
  refine ⟨.of_inner (by tidied T) H M fun h => ?_, .of_inner (by tidied T) H M fun h => ?_⟩
  · cases (show S.ClausesKept _ _ from h) _ _ e
  · exact Nat.not_succ_le_zero 0 ((show S.BudgetsMet _ _ from h) 0 0 hb [18] (List.nodup_singleton _)
      (fun i j _ _ => M.calm i j) fun i hi => by
        obtain rfl := List.mem_singleton.mp hi
        exact ⟨0, M.thread e, M.domain T.starts hdom (fun i d hi => by
          rw [h2] at hi
          cases List.mem_singleton.mp hi) (M.within e)⟩)

/-- A release of a lock nobody holds. -/
def unlockTree : KCode := .atom (.more (.unlock 1) rfl) .done

theorem unlock_named : namedOk idleDecls unlockTree = true := rfl

theorem unlock_walk : Sees unlockTree 20 (fun _ ms => marksAt 0 ms) [(19, .release 1)] := rfl

theorem unlock_run {p : String} (T : Speaks idleDecls unlockTree p) : TidyRefuted 3 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (unlock_walk)
  replace h2 : marksAt 0 ms = _ := h2
  have e : tr.op (stage.simage p) 19 = some (.release 1) := M.has (by rw [h2]; exact .head _)
  refine .of_inner (by tidied T) H M fun h => ?_
  obtain ⟨_, _, -, -, h3, -⟩ := (show S.LockDiscipline _ _ from h).2.1 _ 0 _ (M.thread e) e
  have h4 := M.only h3
  rw [h2] at h4
  cases List.mem_singleton.mp h4

/-- A region shared that no step made. -/
def shareTree : KCode := .atom (.more (.share 0 0) rfl) .done

theorem share_named : namedOk idleDecls shareTree = true := rfl

theorem share_walk : Sees shareTree 20 (fun _ ms => marksAt 0 ms) 
    [(19, .give 0 4294967312 true true)] := rfl

theorem share_run {p : String} (T : Speaks idleDecls shareTree p) : TidyRefuted 5 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (share_walk)
  replace h2 : marksAt 0 ms = _ := h2
  have e : tr.op (stage.simage p) 19 = some (.give 0 4294967312 true true) := M.has (by rw [h2]; exact .head _)
  refine .of_inner (by tidied T) H M fun h => ?_
  obtain ⟨-, ⟨c, _, _, ⟨_, _, _, h3⟩, _⟩, _⟩ := (show S.Confined _ _ _ from h).2.1 _ 0 _ _ _ _ (M.thread e) e
  have h4 := M.only h3
  rw [h2] at h4
  cases List.mem_singleton.mp h4

/-- A lock with no time to hold it. -/
def holdDecls : List DeclLine := [.holdLimit 1 0]
def holdTree : KCode := .atom (.more (.lock 1 1) rfl) <| .atom (.more (.unlock 1) rfl) .done

theorem hold_named : namedOk holdDecls holdTree = true := rfl

theorem hold_walk : Sees holdTree 28 (fun _ ms => marksAt 0 ms) 
    [(24, .acquire 1 1), (27, .release 1)] := rfl

theorem hold_run {p : String} (T : Speaks holdDecls holdTree p) : TidyRefuted 17 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (hold_walk)
  replace h2 : marksAt 0 ms = _ := h2
  have e : tr.op (stage.simage p) 24 = some (.acquire 1 1) := M.has (by rw [h2]; exact .head _)
  have hdom : (stage.simage p).decl.domain0 0 = 0 := by
    show domainsOfText _ 0 = 0
    housed T
  have hb : (stage.simage p).decl.holdLimit 1 = some 0 := by
    show (Decl.ofText p).holdLimit 1 = _
    said T
  have e' : tr.op (stage.simage p) 27 = some (.release 1) := M.has (by rw [h2]; exact .tail _ (.head _))
  have hs : ∀ i d, (i, S.SOpV.switchDomain d) ∉ marksAt 0 ms := fun i d hi => by
    rw [h2] at hi
    rcases List.mem_cons.mp hi with hi | hi
    · cases hi
    · cases List.mem_singleton.mp hi
  refine .of_inner (by tidied T) H M fun h => ?_
  refine Nat.not_succ_le_zero 0 ((show S.HoldWithin _ _ from h).1 24 0 1 1 0 (M.thread e) e hb [27]
    (List.nodup_singleton _) fun i hi => ?_)
  obtain rfl := List.mem_singleton.mp hi
  refine ⟨by omega, M.calm _ _, ⟨0, 0, M.domain T.starts hdom hs (M.within e), M.thread e',
    M.domain T.starts hdom hs (M.within e')⟩, fun j _ hj _ h3 => ?_⟩
  have h4 := M.only h3
  rw [h2] at h4
  rcases List.mem_cons.mp h4 with h4 | h4
  · cases h4
  · cases List.mem_singleton.mp h4
    exact absurd hj (Nat.lt_irrefl _)

/-- The place of one lock, made twice. -/
def twiceDecls : List DeclLine := [.memLimit 0 0]
def twiceTree : KCode := .atom (.more (.allocL 1 0 0 0 0 1) rfl) <| .atom (.more (.allocL 1 0 0 0 0 1) rfl) <|
  .atom (.more (.lock 1 1) rfl) .done

theorem twice_named : namedOk twiceDecls twiceTree = true := rfl

/-- The byte the place of the lock begins at. -/
def roomAt : Nat := 4294967336

theorem twice_walk : Sees twiceTree 42 (fun _ ms => marksAt 0 ms)
    [(27, .alloc roomAt 8 0 0 1 (S.layoutBytes 8)), (28, .shared), (42, .alloc roomAt 8 0 0 1 (S.layoutBytes 8))] := rfl

theorem twice_runs {p : String} (T : Speaks twiceDecls twiceTree p) : TidyRefuted 1 ∧ TidyRefuted 8 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (twice_walk)
  replace h2 : marksAt 0 ms = _ := h2
  generalize roomAt = b at h2
  generalize S.layoutBytes 8 = ly at h2
  have e1 : tr.op (stage.simage p) 27 = some (.alloc b 8 0 0 1 ly) := M.has (by rw [h2]; exact .head _)
  have e2 : tr.op (stage.simage p) 28 = some .shared := M.has (by rw [h2]; exact .tail _ (.head _))
  have e3 : tr.op (stage.simage p) 42 = some (.alloc b 8 0 0 1 ly) :=
    M.has (by rw [h2]; exact .tail _ (.tail _ (.head _)))
  have hall : ∀ {i x}, tr.op (stage.simage p) i = some x → x = .alloc b 8 0 0 1 ly ∨ x = .shared := fun hi => by
    have h4 := M.only hi
    rw [h2] at h4
    rcases List.mem_cons.mp h4 with h4 | h4
    · cases h4
      exact .inl rfl
    · rcases List.mem_cons.mp h4 with h4 | h4
      · cases h4
        exact .inr rfl
      · cases List.mem_singleton.mp h4
        exact .inl rfl
  have hends : ∀ f a, ¬ S.EndsRegion tr (stage.simage p) f a := fun f a => by
    rintro (⟨r, h3⟩ | h3 | h3) <;> rcases hall h3 with h4 | h4 <;> cases h4
  refine ⟨.of_inner (by tidied T) H M fun h => ?_, .of_inner (by tidied T) H M fun h => ?_⟩
  · rcases (show S.Disjoint _ _ from h).2.2.2 27 42 b 8 0 b 8 0 (by omega) ⟨_, _, _, e1⟩ ⟨_, _, _, e3⟩ (by omega)
      (by omega) with h3 | ⟨f, ⟨-, h3, -⟩, -⟩
    · exact M.calm _ _ h3
    · exact hends f b (h3.elim (fun h3 => .inl ⟨_, h3⟩) fun h3 => .inr (.inr h3))
  · have hdom : (stage.simage p).decl.domain0 0 = 0 := by
      show domainsOfText _ 0 = 0
      housed T
    have hb : (stage.simage p).decl.memLimit 0 = some 0 := by
      show (Decl.ofText p).memLimit 0 = _
      said T
    have h3 := (show S.MemoryWithin _ _ from h).2 28 0 0 hb [27] (List.nodup_singleton _) fun c hc => by
      obtain rfl := List.mem_singleton.mp hc
      exact ⟨b, 8, 0, 0, ⟨_, _, _, e1⟩, M.thread e1, M.domain T.starts hdom (fun i d hi => by
        rcases hall (M.has hi) with h4 | h4 <;> cases h4) (M.within e1), b, 8, 0, ⟨_, _, _, e1⟩,
        .po (Nat.lt_succ_self _) (M.thread e1) (M.thread e2) (M.calm _ _), M.calm _ _,
        fun f _ hf => absurd hf (hends f b)⟩
    simp only [List.map_cons, List.map_nil, e1] at h3
    exact Nat.not_succ_le_zero _ h3

/-- A lock taken twice: between, the word of the number served is overwritten through an address the text made. -/
def forgeTree : KCode := .set 0 (.lit (2 ^ 32 + 32)) <| .set 1 (.lit 1) <| .atom (.more (.lock 1 1) rfl) <|
  .atom (.store 0 2 1) <| .atom (.more (.lock 1 1) rfl) .done

theorem forge_named : namedOk idleDecls forgeTree = true := rfl

theorem forge_walk : Sees forgeTree 44 (fun _ ms => marksAt 0 ms) 
    [(28, .acquire 1 1), (44, .acquire 1 1)] := rfl

theorem forge_run {p : String} (T : Speaks idleDecls forgeTree p) : TidyRefuted 4 := by
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := T.sees (forge_walk)
  replace h2 : marksAt 0 ms = _ := h2
  have e1 : tr.op (stage.simage p) 28 = some (.acquire 1 1) := M.has (by rw [h2]; exact .head _)
  have e2 : tr.op (stage.simage p) 44 = some (.acquire 1 1) := M.has (by rw [h2]; exact .tail _ (.head _))
  refine .of_inner (by tidied T) H M fun h => ?_
  rcases (show S.LockExclusive _ _ from h) 28 44 0 0 1 1 1 (by omega) (M.thread e1) e1 (M.thread e2) e2 with
    ⟨t, -, h3, -⟩ | h3
  · have h4 := M.only h3
    rw [h2] at h4
    rcases List.mem_cons.mp h4 with h4 | h4
    · cases h4
    · cases List.mem_singleton.mp h4
  · exact M.calm _ _ h3

end Gabbro.Core.Lang.M0a
