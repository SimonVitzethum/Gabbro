module

public import Core.Lang.M0a.Proofs.Image.Run.Story
public import Core.Lang.M0a.Proofs.Image.Several.Sight

/-
  What the other run of a comparison must show: every store reaches memory in the step after it, the environment takes
  the same steps, and every context does the same. Each part is a list along the trace, so runs are compared step by
  step.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Two runs in a row. -/
theorem SRun.append {img : SImage} {os : Os} {hw : SHw} {s s' s'' : SState} {tr tr' : STrace}
    (h : SRun img os hw s tr s') (h' : SRun img os hw s' tr' s'') : SRun img os hw s (tr ++ tr') s'' := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

theorem envSeq_append (a b : STrace) : envSeq (a ++ b) = envSeq a ++ envSeq b := List.filterMap_append

end Gabbro.Core.S

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

/-- What a step shows of the behaviour of context `c`. -/
def actBy (img : S.SImage) (c : Nat) (q : S.SState × S.SEv) :
    Option (Option S.SOpV × Nat × List Nat × Nat × List Nat) :=
  match S.STrace.thread [q] 0 with
  | some k => if S.STrace.ctx [q] img 0 k = some c then S.stepRecord img [q] 0 else none
  | none => none

theorem behaviour_eq (img : S.SImage) (tr : S.STrace) (c : Nat) :
    S.behaviour img tr c = tr.filterMap (actBy img c) := by
  refine Eq.trans ?_ ((range_filterMap (fun o => o.bind (actBy img c)) tr).trans rfl)
  refine List.filterMap_congr fun i _ => ?_
  have h1 : tr.thread i = (tr[i]?).bind fun q => S.STrace.thread [q] 0 := rfl
  have h2 : ∀ k, tr.ctx img i k = (tr[i]?).bind fun q => S.STrace.ctx [q] img 0 k := by
    intro k
    rw [S.STrace.ctx, S.STrace.threadAt]
    cases tr[i]? <;> rfl
  have h3 : S.stepRecord img tr i = (tr[i]?).bind fun q => S.stepRecord img [q] 0 := by
    rw [S.stepRecord, S.STrace.op]
    cases h : tr[i]? with
    | none => rfl
    | some q => rfl
  rw [h1, h3]
  simp only [h2]
  cases tr[i]? <;> rfl

/-- Every store is followed by its way to memory, as the only store its thread buffers. -/
inductive Paired (img : S.SImage) : S.STrace → Prop
  | nil : Paired img []
  | one {q : S.SState × S.SEv} {rest : S.STrace} :
      (∀ k rip o g, q.2 = .exec k rip → img.code rip ≠ some (.store o g)) → Paired img rest → Paired img (q :: rest)
  | two {s s' : S.SState} {k rip : Nat} {p : S.Pending} {t : S.Thread} {rest : S.STrace} :
      s'.threads k = some t → t.buf = [p] → Paired img rest → Paired img ((s, .exec k rip) :: (s', .drain k p) :: rest)

variable {img : S.SImage} {a b tr : S.STrace}

theorem Paired.append (h : Paired img a) (h' : Paired img b) : Paired img (a ++ b) := by
  induction h with
  | nil => exact h'
  | one h _ ih => exact .one h ih
  | two h1 h2 _ ih => exact .two h1 h2 ih

theorem Paired.serial (h : Paired img tr) (hc : ∀ q ∈ tr, ∀ k n args r ps, q.2 = .call k n args r ps → ps = []) :
    S.SCRun img tr := by
  refine ⟨?_, fun i s k n args r ps m h1 h2 => ?_⟩
  · clear hc
    induction h with
    | nil => intro i s k rip o r h1; cases h1
    | @one q rest h _ ih =>
      intro i s k rip o r h1 h2 h3
      cases i with
      | zero =>
        cases h1
        exact absurd h2 (h k rip o r rfl)
      | succ i => exact ih i s k rip o r h1 h2 (Nat.lt_of_succ_lt_succ h3)
    | @two s₁ s₂ k₁ rip₁ p t rest h1 h2 _ ih =>
      intro i s k rip o r h3 h4 h5
      match i with
      | 0 => cases h3; exact ⟨s₂, p, t, rfl, h1, h2⟩
      | 1 => cases h3
      | i + 2 => exact ih i s k rip o r h3 h4 (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h5))
  · cases hc _ (List.mem_of_getElem? h1) k n args r ps rfl
    cases h2

/-- A step of the program, an answer to it, or a crash. -/
def Mild (e : S.SEv) : Prop := e = .crash ∨ S.Ledger.Tame e

/-- The trace `tr'` of the machine `hw'` does what the step `q` does. -/
structure Follows (img : S.SImage) (os : S.Os) (hw' : S.SHw) (s : S.SState) (tr' : S.STrace) (s' : S.SState)
    (tr : S.STrace) : Prop where
  run : S.SRun img os hw' s tr' s'
  paired : Paired img tr'
  own : ∀ q ∈ tr', Mild q.2
  stores : ∀ q ∈ tr', ∀ k n args r ps, q.2 = .call k n args r ps → ps = []
  env : S.envSeq tr' = S.envSeq tr
  act : ∀ c, tr'.filterMap (actBy img c) = tr.filterMap (actBy img c)

variable {os : S.Os} {hw' : S.SHw} {s s' s'' : S.SState} {tr' tr₁ tr₁' : S.STrace}

theorem Follows.append (h : Follows img os hw' s tr' s' tr) (h' : Follows img os hw' s' tr₁' s'' tr₁) :
    Follows img os hw' s (tr' ++ tr₁') s'' (tr ++ tr₁) :=
  ⟨h.run.append h'.run, h.paired.append h'.paired,
    fun q hq => (List.mem_append.mp hq).elim (h.own q) (h'.own q),
    fun q hq => (List.mem_append.mp hq).elim (h.stores q) (h'.stores q),
    by rw [S.envSeq_append, S.envSeq_append, h.env, h'.env],
    fun c => by rw [List.filterMap_append, List.filterMap_append, h.act, h'.act]⟩

theorem Follows.none : Follows img os hw' s [] s [] :=
  ⟨.nil _, .nil, nofun, nofun, rfl, fun _ => rfl⟩

/-- A step the other run leaves out: it shows nothing. -/
theorem Follows.skip {q : S.SState × S.SEv} (h1 : S.envSeq [q] = []) (h2 : ∀ c, actBy img c q = .none) :
    Follows img os hw' s [] s [q] :=
  ⟨.nil _, .nil, nofun, nofun, h1.symm, fun c => (List.filterMap_cons_none (h2 c)).symm⟩

/-- A step the other run takes as well. -/
theorem Follows.same {e : S.SEv} {s₀ : S.SState} (hs : S.SStep img.code os hw' s e s')
    (hp : ∀ k rip o g, e = .exec k rip → img.code rip ≠ some (.store o g)) (ho : Mild e)
    (hc : ∀ k n args r ps, e = .call k n args r ps → ps = []) (ha : ∀ c, actBy img c (s, e) = actBy img c (s₀, e)) :
    Follows img os hw' s [(s, e)] s' [(s₀, e)] :=
  ⟨.cons hs (.nil _), .one hp .nil, fun _ hq => List.mem_singleton.mp hq ▸ ho,
    fun _ hq => List.mem_singleton.mp hq ▸ hc, rfl, fun c => by
      rw [List.filterMap_cons, List.filterMap_cons, ha]⟩

end Gabbro.Core.Lang.M0a.OnS
