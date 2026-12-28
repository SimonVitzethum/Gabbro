module

public import Core.Lang.M0a.Proofs.Image.Legs.Program

/-
  Noninterference and whole units on S. Every question and every party of a text has label zero and the image reveals no
  comparison, so a run is its own secret-free run. One thread alone steps the program, so no unit is cut.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {tr : S.STrace} {ℓ : Nat}

/-- Hardware on which no comparison is revealed is the hardware that takes the revealed ones as told. -/
theorem told_same (h : hw.freeTold = fun _ _ => false) (hr : ∀ rip e, img.reveals rip e = false) :
    { hw with freeTold := img.reveals } = hw := by
  rw [show img.reveals = hw.freeTold from (funext fun a => funext (hr a)).trans h.symm]

/-- No answer is above the observer. -/
theorem inputs_high (hl : ∀ q, img.decl.qlabel q = 0) : S.inputs img false ℓ tr = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
  cases h : tr[i]? with
  | none => rfl
  | some q =>
    obtain ⟨s, e⟩ := q
    cases e with
    | call k n args r ps =>
      dsimp only
      cases img.io.input n args with
      | none => rfl
      | some q =>
        show (if decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) = false then _ else _) = none
        rw [hl, Nat.zero_and]
        rfl
    | intr k =>
      dsimp only
      cases s.threads k with
      | none => rfl
      | some t =>
        dsimp only
        cases img.io.input (t.reg .rax) t.args <;> rfl
    | _ => rfl

/-- No party writes above the observer. -/
theorem env_high (ho : ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v) : S.envIn img false ℓ tr = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
  cases h : tr[i]? with
  | none => rfl
  | some q =>
    obtain ⟨s, e⟩ := q
    cases e with
    | outside => exact (ho _ (List.mem_of_getElem? h) _ _ _ rfl).elim
    | _ => rfl

/-- Where no answer is secret a host goes on as it is. -/
theorem holding_public (hl : ∀ q, img.decl.qlabel q = 0) (os : S.Os) (ℓ : Nat) (first : S.HostHist) :
    S.holding img os ℓ first = os := by
  have h : S.held img ℓ first = id := funext fun hist => by
    refine List.ext_getElem? fun i => ?_
    rw [S.held, List.getElem?_mapIdx, id]
    cases hist[i]? with
    | none => rfl
    | some e =>
      refine congrArg some ?_
      dsimp only
      split
      · exact if_neg fun h => h.1 (by rw [hl, Nat.zero_and])
      · rfl
  show { os with answer := fun l => os.answer (S.held img ℓ first l)
                 spawn := fun l => os.spawn (S.held img ℓ first l) } = os
  rw [h]
  rfl

/-- A host that told nothing goes on as it is. -/
theorem holding_nil (os : S.Os) (ℓ : Nat) : S.holding img os ℓ [] = os := by
  have h : S.held img ℓ [] = id := funext fun hist => by
    refine List.ext_getElem? fun i => ?_
    rw [S.held, List.getElem?_mapIdx, id]
    cases hist[i]? with
    | none => rfl
    | some e =>
      refine congrArg some ?_
      dsimp only
      split
      · rename_i h
        cases h
      · rfl
  show { os with answer := fun l => os.answer (S.held img ℓ [] l)
                 spawn := fun l => os.spawn (S.held img ℓ [] l) } = os
  rw [h]
  rfl

/-- A run is its own secret-free run. -/
theorem secure_self {timed : Bool} (he : { hw with freeTold := img.reveals } = hw)
    (hl : ∀ q, img.decl.qlabel q = 0) (ho : ∀ tr, S.Runs img os hw tr → ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v) :
    S.Secure img os hw ℓ timed := by
  intro tr hr
  refine ⟨tr, by rw [he, holding_public hl]; exact hr, fun i a b ha hb _ => ?_, rfl, fun p hp => ?_, rfl, fun p hp => ?_, ?_,
    fun _ => rfl, ?_⟩
  · cases ha.symm.trans hb; rfl
  · rw [inputs_high hl] at hp; cases hp
  · rw [env_high (ho tr hr)] at hp; cases hp
  · split <;> rfl
  · split <;> rfl

/-- The steps of a run are those of its one thread, or touch no word. -/
theorem own_whole (hp : ∀ x, os.persistent x = false) (ho : ∀ q ∈ tr, Own q.2) :
    IdealRun.WholeUnits (S.implS img os hw) (tr.map fun p => (p.1, some (p.2, S.touchedWords img os p.1 p.2))) := by
  have at_ : ∀ {i : Nat} {x}, (tr.map fun p => (p.1, some (p.2, S.touchedWords img os p.1 p.2)))[i]? = some x →
      ∃ q ∈ tr, x = (q.1, some (q.2, S.touchedWords img os q.1 q.2)) := fun h => by
    rw [List.getElem?_map] at h
    obtain ⟨q, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨q, List.mem_of_getElem? h1, rfl⟩
  intro c i j a x y hx hy h1 _ h2 h3 _ h4
  obtain ⟨⟨s, e⟩, hq, rfl⟩ := at_ hx
  obtain ⟨⟨s', e'⟩, hq', rfl⟩ := at_ hy
  have h5 : c = 0 := by
    have h6 : Own e := ho _ hq
    cases e <;> first | exact h6.elim | (cases h1; exact h6) | cases h1
  subst h5
  have h6 : Own e' := ho _ hq'
  cases e' with
  | exec k | call k | wait k | intr k | miss k => exact absurd (congrArg some (show k = 0 from h6)) h2
  | drain k => exact absurd (congrArg some (show k = 0 from h6)) h3
  | flushDone k addr | flushTorn k addr =>
    have h7 := (decide_eq_true_iff.mp h4).2.2
    rw [hp] at h7
    cases h7
  | crash | evict | spec | sampled | offer | evictTorn | giveWin | clockJump => cases h4
  | _ => exact h6.elim

/-- A step that makes or ends a region is one of the thread. -/
theorem own_op (ho : ∀ q ∈ tr, Own q.2) {j : Nat} {o : S.SOpV} (h : tr.op img j = some o) : tr.thread j = some 0 := by
  rw [S.STrace.op] at h
  rw [S.STrace.thread]
  cases hq : tr[j]? with
  | none => rw [hq] at h; cases h
  | some q =>
    obtain ⟨s, e⟩ := q
    rw [hq] at h
    have h1 : Own e := ho _ (List.mem_of_getElem? hq)
    cases e with
    | exec k | call k | miss k | intr k => exact congrArg some (show k = 0 from h1)
    | _ => cases h

theorem own_regions (ho : ∀ q ∈ tr, Own q.2) : S.RegionsWhole img os hw tr := by
  intro i j c k rip a base size label s acc h1 _ _ _ _ h2 h3 _ _ h4
  have hk : k = 0 := ho _ (List.mem_of_getElem? h1)
  subst hk
  refine absurd ?_ h4
  rcases h2 with rfl | ⟨_, _, _, _, _, h5⟩
  · obtain ⟨_, _, _, h5⟩ := h3
    exact own_op ho h5
  · rcases h5 with ⟨_, h5⟩ | h5 | h5 <;> exact own_op ho h5

theorem own_refines (hp : ∀ x, os.persistent x = false) (ho : ∀ tr, S.Runs img os hw tr → ∀ q ∈ tr, Own q.2) :
    S.RefinesIdealS img os hw := fun tr h => ⟨own_whole hp (ho tr h.1), own_regions (ho tr h.1)⟩

end Gabbro.Core.Lang.M0a.OnS
