module

public import Core.Trusted.Proofs.AB.Several.Memory.Words
public import Core.Trusted.Machine

/-
  The state of A beside an execution of B with several contexts (`Even`): what an instruction of the scope reads of it,
  as the events of B before an index left it. A step that does what the next event does keeps it (`Even.does`), an event
  that is only time and the pace of an instruction change nothing (`Even.idle`, `Even.pace`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- The state `s` of A stands where the events of `x` before `n` left it, the last start being at event `k`. -/
structure Even (x : Execution) (k n : Nat) (s : State) : Prop where
  cells : ∀ b, (s.cells b).map (fun c => (c.size, c.gen, c.state)) = x.cellsAt n b
  label : ∀ b cell, s.cells b = some cell → cell.label = x.youngestAllocLabel b n
  dom : ∀ c, s.dom c = x.domain0 c ∧ s.startDom c = x.domain0 c
  dur : s.durRegion = none
  fresh : s.freshFree = []
  shape : s.shapeLab = x.shapeAt n
  main : s.started 0 = true
  started : ∀ i c c' d, k ≤ i → i < n → x.event i = some (.spawn c c' d) → s.started c' = true
  ended : ∀ i c shp, k ≤ i → i < n → x.event i = some (.endCtx c shp) → s.ended c = true
  words : Words x n s.word
  locks : Locks x k n s.locks s.ticket s.serving s.nextTicket

variable {x : Execution} {k₀ n : Nat} {s : State}

theorem Even.start (x : Execution) : Even x 0 0 (State.empty x.domain0 none) where
  cells _ := rfl
  label _ _ h := by cases h
  dom _ := ⟨rfl, rfl⟩
  dur := rfl
  fresh := rfl
  shape := rfl
  main := rfl
  started _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  ended _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  words := .start x
  locks := .start x 0 _

/-- The parts of the state after an event that starts and ends no context. -/
theorem Even.step (L : Even x k₀ n s) {e : Ev} (he : x.event n = some e) (h1 : ∀ c shp, e ≠ .endCtx c shp)
    (h2 : ∀ c c' d, e ≠ .spawn c c' d) {s' : State}
    (hc : ∀ b, (s'.cells b).map (fun c => (c.size, c.gen, c.state)) = x.cellsAt (n + 1) b)
    (hb : ∀ b cell, s'.cells b = some cell → cell.label = x.youngestAllocLabel b (n + 1))
    (e0 : s'.dom = s.dom ∧ s'.startDom = s.startDom) (e1 : s'.durRegion = s.durRegion) (e2 : s'.freshFree = [])
    (e3 : s'.shapeLab = x.shapeAt (n + 1)) (e4 : s'.started = s.started) (e5 : s'.ended = s.ended)
    (hw : Words x (n + 1) s'.word) (hl : Locks x k₀ (n + 1) s'.locks s'.ticket s'.serving s'.nextTicket) :
    Even x k₀ (n + 1) s' where
  cells := hc
  label := hb
  dom c := by rw [e0.1, e0.2]; exact L.dom c
  dur := e1.trans L.dur
  fresh := e2
  shape := e3
  main := by rw [e4]; exact L.main
  started i c c' d h0 h h' := by
    rw [e4]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
    · exact L.started i c c' d h0 h3 h'
    · exact absurd (Option.some.inj (he.symm.trans h')) (h2 _ _ _)
  ended i c shp h0 h h' := by
    rw [e5]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
    · exact L.ended i c shp h0 h3 h'
    · exact absurd (Option.some.inj (he.symm.trans h')) (h1 _ _)
  words := hw
  locks := hl

/-- The event makes and frees no cell, and starts and ends no context. -/
def Ev.Rests : Ev → Prop
  | .alloc .. | .free .. | .spawn .. | .endCtx .. | .crash => False
  | _ => True

/-- An event that makes and frees no cell leaves the record of the cells. -/
theorem record_keep {e : Ev} (he : x.event n = some e) (hp : e.Shared)
    (h : ∀ b m g lb, ¬ e.Lays b m g lb) (h' : ∀ b, ¬ e.Fells b) (b : Nat) :
    x.cellsAt (n + 1) b = x.cellsAt n b ∧ x.youngestAllocLabel b (n + 1) = x.youngestAllocLabel b n := by
  rcases record_step he hp b with ⟨m, g, lb, h1, -⟩ | ⟨-, h1, ⟨h2, -⟩ | ⟨-, h2⟩⟩
  · exact absurd h1 (h b m g lb)
  · exact absurd h2 (h' b)
  · exact ⟨h2, h1⟩

theorem Ev.Rests.no {e : Ev} (h : e.Rests) : (∀ b m g lb, ¬ e.Lays b m g lb) ∧ (∀ b, ¬ e.Fells b) ∧
    (∀ c shp, e ≠ .endCtx c shp) ∧ ∀ c c' d, e ≠ .spawn c c' d := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro b m g lb ⟨_, _, _, _, _, _, _, rfl⟩
    exact h
  · rintro b (rfl | ⟨_, -, _, _, _, rfl⟩) <;> exact h
  · rintro c shp rfl
    exact h
  · rintro c c' d rfl
    exact h

/-- The parts an event leaves as they are. -/
theorem Even.keep (L : Even x k₀ n s) {e : Ev} (he : x.event n = some e) (hp : e.Shared) (hq : e.Rests) {s' : State}
    (e0 : s'.cells = s.cells) (e1 : s'.dom = s.dom ∧ s'.startDom = s.startDom)
    (e2 : s'.durRegion = s.durRegion) (e3 : s'.freshFree = []) (e4 : s'.shapeLab = x.shapeAt (n + 1))
        (e5 : s'.started = s.started) (e6 : s'.ended = s.ended)
    (hw : Words x (n + 1) s'.word) (hl : Locks x k₀ (n + 1) s'.locks s'.ticket s'.serving s'.nextTicket) :
    Even x k₀ (n + 1) s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hq.no
  refine L.step he h3 h4 (fun b => ?_) (fun b cell h => ?_) e1 e2 e3 e4 e5 e6 hw hl
  · rw [e0, (record_keep he hp h1 h2 b).1]
    exact L.cells b
  · rw [(record_keep he hp h1 h2 b).2]
    exact L.label b cell (by rw [← e0]; exact h)

/-- An event that is only time. -/
theorem Even.idle (L : Even x k₀ n s) {e : Ev} (he : x.event n = some e) (hi : e.idle = true) :
    Even x k₀ (n + 1) s := by
  refine L.keep he ?_ ?_ rfl ⟨rfl, rfl⟩ rfl L.fresh ?_ rfl rfl (L.words.keep he fun l v h => ?_)
      (L.locks.keep he ?_ ?_ ?_)
  · cases e <;> first | exact True.intro | cases hi
  · cases e <;> first | exact True.intro | cases hi
  · rw [L.shape, Execution.shapeAt, he]
    cases e <;> first | rfl | cases hi
  all_goals (first | (intro c l r h) | (intro c l h) | skip)
  all_goals first | (subst h; cases hi) | (cases e <;> first | exact h.elim | cases hi)

/-- The tick and the touch of an instruction change nothing of it. -/
theorem Even.pace (L : Even x k₀ n s) {st : Step} (h : st.Paces) : Even x k₀ n (st.apply s) := by
  cases st with
  | tick c d rd =>
    exact ⟨L.cells, L.label, L.dom, L.dur, L.fresh, L.shape, L.main, L.started, L.ended, L.words, L.locks⟩
  | touch c cell w => exact L
  | _ => exact h.elim

/-- A crash: a new start. -/
theorem Even.crash (L : Even x k₀ n s) (he : x.event n = some .crash) :
    Even x (n + 1) (n + 1) (Step.apply s .crash) where
  cells b := by
    show ((s.cells b).map _).map _ = Execution.cellsStep (x.event n) (x.cellsAt n) b
    rw [he]
    show _ = (x.cellsAt n b).map _
    rw [← L.cells b]
    cases s.cells b <;> rfl
  label b cell h := by
    obtain ⟨cell₀, h1, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
    rw [Execution.youngestAllocLabel, he]
    exact L.label b cell₀ h1
  dom c := ⟨(L.dom c).2, (L.dom c).2⟩
  dur := L.dur
  fresh := rfl
  shape := by rw [Execution.shapeAt, he]; exact L.shape
  main := rfl
  started _ _ _ _ h h' := absurd h' (Nat.not_lt.mpr h)
  ended _ _ _ h h' := absurd h' (Nat.not_lt.mpr h)
  words := L.words.renew he fun _ => .inl trivial
  locks := .start x _ _

/-- What A asks of a step of a lock, that a write stores the value of its event, and that a cell is counted alike. -/
def StepFits (s : State) : Step → Ev → Prop
  | .access _ _ ev _ _, .access _ ev' _ _ => ev.kind.writes = true → ev.order = .na → ev.value = ev'.value
  | .lockWait c l, _ => s.ticket c l = none
  | .lockAcquire c l _, _ => s.locks l = none ∧ s.ticket c l = some (s.serving l)
  | .alloc _ b _ _ k _ _ _ ex _, .alloc _ _ _ g _ _ k' .. =>
      g = ((s.cells b).elim 0 fun c => c.gen + 1) ∧ k' = toCellKind k ex
  | _, _ => True

/-- A new cell. -/
theorem Even.alloc (L : Even x k₀ n s) {c b m lb pu d d' g o shp : Nat} {k : Kind} {k' : CellKind}
    {ly : Nat → Option (Nat × Nat)} {ex : Bool} (he : x.event n = some (.alloc c b m g o lb k' pu d' ly shp))
    (hg : g = (s.cells b).elim 0 fun c => c.gen + 1) :
    Even x k₀ (n + 1) ((Step.alloc c b m lb k pu d ly ex shp).apply s) := by
  have hk : s.keeps c b m lb k ex = false := by unfold State.keeps; rw [L.dur]
  have hc : ∀ b', x.cellsAt (n + 1) b' = if b' = b then some (m, g, CellState.live) else x.cellsAt n b' := fun b' => by
    show Execution.cellsStep (x.event n) (x.cellsAt n) b' = _
    rw [he]
    rfl
  have hy : ∀ b', x.youngestAllocLabel b' (n + 1) = if b = b' then lb else x.youngestAllocLabel b' n := fun b' => by
    rw [Execution.youngestAllocLabel, he]
  refine L.step he nofun nofun (fun b' => ?_) (fun b' cell h => ?_) ⟨rfl, rfl⟩ rfl ?_ ?_ rfl rfl
    (L.words.renew he fun l => ?_) (L.locks.keep he nofun nofun nofun)
  · rw [hc]
    show (if b' = b then some _ else s.cells b').map _ = _
    split
    · rw [hg]; rfl
    · exact L.cells b'
  · rw [hy]
    replace h : (if b' = b then some _ else s.cells b') = some cell := h
    by_cases hb : b' = b
    · rw [if_pos hb] at h
      cases h
      rw [if_pos hb.symm]
    · rw [if_neg hb] at h
      rw [if_neg fun h => hb h.symm]
      exact L.label b' cell h
  · show s.freshFree.filter _ = []
    rw [L.fresh]; rfl
  · show s.shapeLab ||| shp = _
    rw [Execution.shapeAt, he, L.shape]; rfl
  · refine .inr ?_
    show Ev.Sets l (if s.keeps c b m lb k ex = false ∧ b ≤ l ∧ l < b + m then 0 else s.word l) _ ∨ _
    by_cases hl : b ≤ l ∧ l < b + m
    · refine .inl ⟨hl, ?_⟩
      rw [if_pos ⟨hk, hl⟩]
    · refine .inr ⟨?_, fun v h => hl h.1⟩
      show (if s.keeps c b m lb k ex = false ∧ b ≤ l ∧ l < b + m then 0 else s.word l) = _
      rw [if_neg fun h => hl h.2]

/-- A freed cell. -/
theorem Even.free (L : Even x k₀ n s) {c d d' shp : Nat} {via : Cap} (he : x.event n = some
    (.free c (toHandle via) d' shp)) :
    Even x k₀ (n + 1) ((Step.free c via d shp).apply s) := by
  have hc : ∀ b, x.cellsAt (n + 1) b =
      if b = via.loc then (x.cellsAt n b).map (fun c => (c.1, c.2.1, CellState.freed)) else x.cellsAt n b := fun b => by
    show Execution.cellsStep (x.event n) (x.cellsAt n) b = _
    rw [he]
    rfl
  have hy : ∀ b, x.youngestAllocLabel b (n + 1) = x.youngestAllocLabel b n := fun b => by
    rw [Execution.youngestAllocLabel, he]
  refine L.step he nofun nofun (fun b => ?_) (fun b cell h => ?_) ⟨rfl, rfl⟩ rfl L.fresh ?_ rfl rfl
    (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  · rw [hc, ← L.cells b]
    show (if b = via.loc then (s.cells via.loc).map _ else s.cells b).map _ = _
    split
    · rename_i hb
      rw [← hb]
      cases s.cells b <;> rfl
    · rfl
  · rw [hy]
    replace h : (if b = via.loc then (s.cells via.loc).map _ else s.cells b) = some cell := h
    split at h
    · rename_i hb
      obtain ⟨cell₀, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      exact L.label b cell₀ (hb ▸ h1)
    · exact L.label b cell h
  · show s.shapeLab ||| shp = _
    rw [Execution.shapeAt, he, L.shape]; rfl

/-- A step that does what the next event does. -/
theorem Even.does (L : Even x k₀ n s) (hk : k₀ ≤ n) {st : Step} {e : Ev} (he : x.event n = some e) (hp : e.Shared)
    (h : Does st e)
    (hf : StepFits s st e) (hd : ∀ c c' d, st = .spawn c c' d → d = s.startDom c') :
    Even x k₀ (n + 1) (st.apply s) := by
  have same : (∀ sh, x.shapeAt (n + 1) = joinLabel (x.shapeAt n) sh → s.shapeLab ||| sh = x.shapeAt (n + 1)) :=
    fun sh h => by rw [h, L.shape]; rfl
  cases h with
  | @access c via ev ev' au d d' a h1 h2 h3 h4 h5 =>
    refine L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl ?_ ?_ rfl rfl ?_ (L.locks.keep he nofun nofun nofun)
    · show (if ev.kind.writes = true then s.freshFree.filter _ else s.freshFree) = _
      rw [L.fresh]
      split <;> rfl
    · rw [Execution.shapeAt, he]; exact L.shape
    · show Words x (n + 1) (if ev.kind.writes = true then upd s.word ev.loc ev.value else s.word)
      split
      · rename_i hk
        rw [← h4]
        exact L.words.put he (by rw [h3]; exact hk) fun ho => hf hk (h5.symm.trans ho)
      · rename_i hk
        exact L.words.keep he fun l v h => hk (by rw [← h3]; exact h.1)
  | lockWait c l =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.wait hk he hf)
  | lockAcquire c l r =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.acquire hk he hf.1 hf.2)
  | lockRelease c l =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.release he)
  | spawnFail c c' d =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  | join c c' =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  | allocFail | send | ask | recv | clause | mark | require =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (by rw [Execution.shapeAt, he]; exact L.shape) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  | grant =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (same _ (by rw [Execution.shapeAt, he])) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  | share | lend =>
    exact L.keep he hp trivial rfl ⟨rfl, rfl⟩ rfl L.fresh (same _ (by rw [Execution.shapeAt, he])) rfl rfl
      (L.words.keep he fun _ _ h => h.elim) (L.locks.keep he nofun nofun nofun)
  | alloc => exact L.alloc he hf.1
  | free => exact L.free he
  | spawn c c' d =>
    have hk := record_keep he hp (by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, h⟩; cases h)
      (by rintro _ (h | ⟨_, -, _, _, _, h⟩) <;> cases h)
    refine ⟨fun b => by rw [(hk b).1]; exact L.cells b, fun b cell h => by rw [(hk b).2]; exact L.label b cell h,
      fun c₁ => ⟨?_, ?_⟩, L.dur, L.fresh, by rw [Execution.shapeAt, he]; exact L.shape, ?_,
      fun i c₁ c₂ d' h0 h h' => ?_, fun i c₁ shp h0 h h' => ?_, L.words.keep he fun _ _ h => h.elim,
          L.locks.keep he nofun nofun nofun⟩
    · show (if c₁ = c' then d else s.dom c₁) = _
      split
      · rename_i h
        rw [hd _ _ _ rfl, h]
        exact (L.dom c').2
      · exact (L.dom c₁).1
    · show (if c₁ = c' then d else s.startDom c₁) = _
      split
      · rename_i h
        rw [hd _ _ _ rfl, h]
        exact (L.dom c').2
      · exact (L.dom c₁).2
    · show (if 0 = c' then true else s.started 0) = true
      split
      · rfl
      · exact L.main
    · show (if c₂ = c' then true else s.started c₂) = true
      split
      · rfl
      · rename_i h1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
        · exact L.started i c₁ c₂ d' h0 h3 h'
        · cases he.symm.trans h'
          exact absurd rfl h1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
      · exact L.ended i c₁ shp h0 h3 h'
      · cases he.symm.trans h'
  | endCtx c shp =>
    have hk := record_keep he hp (by rintro _ _ _ _ ⟨_, _, _, _, _, _, _, h⟩; cases h)
      (by rintro _ (h | ⟨_, -, _, _, _, h⟩) <;> cases h)
    refine ⟨fun b => by rw [(hk b).1]; exact L.cells b, fun b cell h => by rw [(hk b).2]; exact L.label b cell h,
      L.dom, L.dur, L.fresh, same _ (by rw [Execution.shapeAt, he]),
      L.main, fun i c₁ c₂ d' h0 h h' => ?_, fun i c₁ shp' h0 h h' => ?_, L.words.keep he fun _ _ h => h.elim,
      L.locks.keep he nofun nofun nofun⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
      · exact L.started i c₁ c₂ d' h0 h3 h'
      · cases he.symm.trans h'
    · show (if c₁ = c then true else s.ended c₁) = true
      split
      · rfl
      · rename_i h1
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h3 | rfl
        · exact L.ended i c₁ shp' h0 h3 h'
        · cases he.symm.trans h'
          exact absurd rfl h1

end Gabbro.Core.Axiomatic
