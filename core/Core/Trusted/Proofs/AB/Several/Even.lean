module

public import Core.Trusted.Proofs.AB.Several.Words
public import Core.Trusted.Machine

/-
  The state of A beside an execution of B with several contexts (`Even`): what an instruction of the scope reads of it,
  as the events of B before an index left it. A step that does what the next event does keeps it (`Even.does`), an event
  that is only time and the pace of an instruction change nothing (`Even.idle`, `Even.pace`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The state `s` of A stands where the events of `x` before `n` left it. -/
structure Even (x : Execution) (n : Nat) (s : State) : Prop where
  cells : ∀ b, s.cells b = none
  fresh : s.freshFree = []
  shape : s.shapeLab = x.shapeAt n
  main : s.started 0 = true
  started : ∀ i c c' d, i < n → x.event i = some (.spawn c c' d) → s.started c' = true
  ended : ∀ i c shp, i < n → x.event i = some (.endCtx c shp) → s.ended c = true
  words : Words x n s.word
  locks : Locks x n s.locks s.ticket s.serving s.nextTicket

variable {x : Execution} {n : Nat} {s : State}

theorem Even.start (x : Execution) (dom : Ctx → Domain) : Even x 0 (State.empty dom none) where
  cells _ := rfl
  fresh := rfl
  shape := rfl
  main := rfl
  started _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  ended _ _ _ h := absurd h (Nat.not_lt_zero _)
  words := .start x
  locks := .start x

theorem Execution.shape_succ {e : Ev} (he : x.event n = some e) (h : ∀ c shp, e ≠ .endCtx c shp) (hp : e.Shared) :
    x.shapeAt (n + 1) = x.shapeAt n := by
  rw [Execution.shapeAt, he]
  cases e <;> first | rfl | exact hp.elim | exact absurd rfl (h _ _)

/-- The parts an event leaves as they are. -/
theorem Even.keep (L : Even x n s) {e : Ev} (he : x.event n = some e) (hp : e.Shared) (h1 : ∀ c shp, e ≠ .endCtx c shp)
    (h2 : ∀ c c' d, e ≠ .spawn c c' d) {s' : State} (e1 : s'.cells = s.cells) (e2 : s'.freshFree = s.freshFree)
    (e3 : s'.shapeLab = s.shapeLab) (e4 : s'.started = s.started) (e5 : s'.ended = s.ended)
    (hw : Words x (n + 1) s'.word) (hl : Locks x (n + 1) s'.locks s'.ticket s'.serving s'.nextTicket) :
    Even x (n + 1) s' where
  cells := by rw [e1]; exact L.cells
  fresh := e2.trans L.fresh
  shape := e3.trans (L.shape.trans (x.shape_succ he h1 hp).symm)
  main := by rw [e4]; exact L.main
  started i c c' d h h' := by
    rw [e4]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
    · exact L.started i c c' d h3 h'
    · exact absurd (Option.some.inj (he.symm.trans h')) (h2 _ _ _)
  ended i c shp h h' := by
    rw [e5]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
    · exact L.ended i c shp h3 h'
    · exact absurd (Option.some.inj (he.symm.trans h')) (h1 _ _)
  words := hw
  locks := hl

/-- An event that is only time. -/
theorem Even.idle (L : Even x n s) {e : Ev} (he : x.event n = some e) (hi : e.idle = true) : Even x (n + 1) s := by
  refine L.keep he ?_ ?_ ?_ rfl rfl rfl rfl rfl (L.words.keep he fun l v h => ?_) (L.locks.keep he ?_ ?_ ?_)
  · cases e <;> first | exact True.intro | cases hi
  all_goals (first | (intro c l r h) | (intro c l h) | skip)
  all_goals first | (subst h; cases hi) | (cases e <;> first | exact h.elim | cases hi)

/-- The tick and the touch of an instruction change nothing of it. -/
theorem Even.pace (L : Even x n s) {st : Step} (h : st.Paces) : Even x n (st.apply s) := by
  cases st with
  | tick c d rd => exact ⟨L.cells, L.fresh, L.shape, L.main, L.started, L.ended, L.words, L.locks⟩
  | touch c cell w => exact L
  | _ => exact h.elim

/-- What A asks of a step of a lock, and that a write stores the value of its event. -/
def StepFits (s : State) : Step → Ev → Prop
  | .access _ _ ev _ _, .access _ ev' _ _ => ev.kind.writes = true → ev.value = ev'.value
  | .lockWait c l, _ => s.ticket c l = none
  | .lockAcquire c l _, _ => s.ticket c l = some (s.serving l)
  | _, _ => True

/-- A step that does what the next event does. -/
theorem Even.does (L : Even x n s) {st : Step} {e : Ev} (he : x.event n = some e) (hp : e.Shared) (h : Does st e)
    (hf : StepFits s st e) : Even x (n + 1) (st.apply s) := by
  cases h with
  | @access c via ev ev' au d d' g a h1 h2 h3 h4 h5 =>
    refine L.keep he hp nofun nofun rfl ?_ rfl rfl rfl ?_ (L.locks.keep he nofun nofun nofun)
    · show (if ev.kind.writes = true then s.freshFree.filter _ else s.freshFree) = _
      rw [L.fresh]
      split <;> rfl
    · show Words x (n + 1) (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word)
      split
      · rename_i hk
        rw [← h4, hf hk]
        exact L.words.put he (by rw [h3]; exact hk)
      · rename_i hk
        exact L.words.keep he fun l v h => hk (by rw [← h3]; exact h.1)
  | lockWait c l =>
    exact L.keep he hp nofun nofun rfl rfl rfl rfl rfl (L.words.keep he fun _ _ h => h.elim) (L.locks.wait he hf)
  | lockAcquire c l r =>
    exact L.keep he hp nofun nofun rfl rfl rfl rfl rfl (L.words.keep he fun _ _ h => h.elim) (L.locks.acquire he hf)
  | lockRelease c l =>
    exact L.keep he hp nofun nofun rfl rfl rfl rfl rfl (L.words.keep he fun _ _ h => h.elim) (L.locks.release he)
  | spawnFail c c' d =>
    exact L.keep he hp nofun nofun rfl rfl rfl rfl rfl (L.words.keep he fun _ _ h => h.elim)
      (L.locks.keep he nofun nofun nofun)
  | join c c' =>
    exact L.keep he hp nofun nofun rfl rfl rfl rfl rfl (L.words.keep he fun _ _ h => h.elim)
      (L.locks.keep he nofun nofun nofun)
  | spawn c c' d =>
    refine ⟨L.cells, L.fresh, L.shape.trans (x.shape_succ he nofun hp).symm, ?_, fun i c₁ c₂ d' h h' => ?_,
      fun i c₁ shp h h' => ?_, L.words.keep he fun _ _ h => h.elim, L.locks.keep he nofun nofun nofun⟩
    · show (if 0 = c' then true else s.started 0) = true
      split
      · rfl
      · exact L.main
    · show (if c₂ = c' then true else s.started c₂) = true
      split
      · rfl
      · rename_i h1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
        · exact L.started i c₁ c₂ d' h3 h'
        · cases he.symm.trans h'
          exact absurd rfl h1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
      · exact L.ended i c₁ shp h3 h'
      · cases he.symm.trans h'
  | endCtx c shp =>
    refine ⟨L.cells, L.fresh, ?_, L.main, fun i c₁ c₂ d' h h' => ?_, fun i c₁ shp' h h' => ?_,
      L.words.keep he fun _ _ h => h.elim, L.locks.keep he nofun nofun nofun⟩
    · show s.shapeLab ||| shp = x.shapeAt (n + 1)
      rw [Execution.shapeAt, he, L.shape]
      rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
      · exact L.started i c₁ c₂ d' h3 h'
      · cases he.symm.trans h'
    · show (if c₁ = c then true else s.ended c₁) = true
      split
      · rfl
      · rename_i h1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
        · exact L.ended i c₁ shp' h3 h'
        · cases he.symm.trans h'
          exact absurd rfl h1

end Gabbro.Core.Axiomatic
