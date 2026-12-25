module

public import Core.Trusted.Proofs.AB.Several.Kept.Use
public import Core.Trusted.Axiomatic.FlowB

/-
  A context that looks for an answer in B has not found one before (`Watch.unasked`), if a run of A knows of the answers
  each context found there: up to the look the run stands beside the execution, and it came by the look that found.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

section visits

variable {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {o : Option TCtl} {t t₁ u : TCtl} {s s' : ThreadStage}
  {tk tk' : Nat → Option Nat} {evs pre rest l : List (Nat × Ev)} {q j n : Nat}

/-- What follows the end of a context before it restarts. -/
theorem Walks.over {cell d : Nat} {tc : Touch}
    (h : ∀ p ∈ evs, (∃ m, p.2 = .recv c m) ∨ p.2 = .tick c d false ∨
      p.2 = .touch c cell (hw.touch (x.uarchAt p.1 cell) .stop tc))
    (hr : Walks x code hw c o (.over cell d tc) rest) : Walks x code hw c o (.over cell d tc) (evs ++ rest) := by
  induction evs with
  | nil => exact hr
  | cons p evs ih =>
    refine .go _ _ p.1 p.2 _ (.inl ?_) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
    rcases h p List.mem_cons_self with ⟨m, h1⟩ | h1 | h1 <;> rw [h1]
    · exact .answer _ m
    · exact .overTick _ _ _
    · exact .overTouch _ _ _

/-- An instruction without an event runs before an event of its context, for it owes its tick. -/
theorem Walks.owes (h : Walks x code hw c (some u) (.run t₁) l) (h1 : t₁.owed ≠ none) (hu : u.owed = none) :
    ∃ p l', l = p :: l' := by
  cases h with
  | done _ h => cases h u rfl; exact (h1 hu).elim
  | ran _ _ _ h => exact (h1 h.1).elim
  | go _ _ i e l' => exact ⟨_, _, rfl⟩

/-- On the way to the control `u` over the events `pre` the context found the answer `j` to the question `q`, at the
    tick `n` of its look, and no crash came after it. -/
def Found (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (u : TCtl) (q j : Nat) (s : ThreadStage)
    (pre : List (Nat × Ev)) : Prop :=
  ∃ t₁ m z pre₁ n e mid v p s', pre = pre₁ ++ (n, e) :: mid ∧ Walks x code hw c (some t₁) s pre₁ ∧ t₁.owed = none ∧
    code.instr t₁.pc = some (.take m z) ∧ t₁.reg z = q ∧
    Silent x hw.hash c n (t₁.atJoin code.joinAt) (.take m z) v ∧ (v.msg m).map Prod.fst = some j ∧
    p.ticked = false ∧ p.ins = .take m z ∧
    ThreadRan x code hw c n t₁ { v with owed := some p } ∧
    ThreadGo x code hw c n (.run { v with owed := some p }) e s' ∧
    ¬ e.isAnswer ∧ e.ofHw = false ∧ Walks x code hw c (some u) s' mid ∧ ∀ q ∈ mid, q.2 ≠ .crash

/-- What a visit to the control `u` passes, and which answers it knows: those from its start, or it found them. -/
def Passed (x : Execution) (code : Code) (hw : Hw) (c : Ctx) (t : TCtl) (tk : Nat → Option Nat)
    (evs : List (Nat × Ev)) (u : TCtl) (tk' : Nat → Option Nat) (rest : List (Nat × Ev)) : Prop :=
  ∃ pre, evs = pre ++ rest ∧ Walks x code hw c (some u) (.run t) pre ∧ ∀ q j, tk' q = some j →
    (tk q = some j ∧ ∀ p ∈ pre, p.2 ≠ .crash) ∨ Found x code hw c u q j (.run t) pre

/-- Some events first. -/
theorem Passed.after {l₀ : List (Nat × Ev)} {tk₁ : Nat → Option Nat}
    (h1 : ∀ o l, Walks x code hw c o (.run t₁) l → (∀ v, o = some v → v.owed = none) →
      Walks x code hw c o (.run t) (l₀ ++ l))
    (hu : u.owed = none) (h2 : ∀ q j, tk₁ q = some j → tk q = some j ∧ ∀ p ∈ l₀, p.2 ≠ .crash)
    (h : Passed x code hw c t₁ tk₁ evs u tk' rest) : Passed x code hw c t tk (l₀ ++ evs) u tk' rest := by
  obtain ⟨pre, rfl, h3, h4⟩ := h
  refine ⟨l₀ ++ pre, (List.append_assoc _ _ _).symm, h1 _ _ h3 fun v hv => by cases hv; exact hu, fun q j hq => ?_⟩
  rcases h4 q j hq with ⟨h5, h6⟩ | ⟨t₂, m, z, pre₁, n, e, mid, v, p, s', rfl, h5, h6, h7⟩
  · refine .inl ⟨(h2 q j h5).1, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact (h2 q j h5).2 p hp
    · exact h6 p hp
  · exact .inr ⟨t₂, m, z, l₀ ++ pre₁, n, e, mid, v, p, s', (List.append_assoc _ _ _).symm,
      h1 _ _ h5 fun v hv => by cases hv; exact h6, h6, h7⟩

/-- One event first, which is no crash. -/
theorem Passed.one {i : Nat} {e : Ev} (h1 : ThreadGo x code hw c i (.run t) e (.run t₁)) (hn : e ≠ .crash)
    (hu : u.owed = none) (h : Passed x code hw c t₁ tk evs u tk' rest) :
    Passed x code hw c t tk ((i, e) :: evs) u tk' rest :=
  .after (l₀ := [(i, e)]) (fun _ _ h _ => .go _ _ _ _ _ (.inl h1) h) hu
    (fun q j h => ⟨h, fun p hp => by rw [List.mem_singleton.mp hp]; exact hn⟩) h

/-- Every visit to a control that owes nothing and is no stop. -/
theorem TakenVisitsB.passed (h : TakenVisitsB x code hw c t tk evs u tk' rest)
    (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (hu : u.owed = none)
    (hs : code.instr u.pc ≠ some .stop) :
    (∀ p ∈ evs, x.event p.1 = some p.2 ∧ p.2.Shared) → Passed x code hw c t tk evs u tk' rest := by
  induction h with
  | here => exact fun _ => ⟨[], rfl, .done _ fun v h => by cases h; rfl, fun q j h => .inl ⟨h, nofun⟩⟩
  | @silent t t' u tk tk₁ tk' ins evs rest dm w ho hi h1 h2 h3 h4 _ ih =>
    intro hev
    subst h3
    obtain ⟨pre, rfl, h5, h6⟩ := ih hu hs hev
    -- the instruction runs before the first of the events
    have back : ∀ {v : TCtl} {l l' : List (Nat × Ev)}, l ++ l' = pre ++ rest → v.owed = none →
        Walks x code hw c (some v) (.run { t' with owed := some ⟨ins, t.view x (nextIndex x (pre ++ rest)) ins,
          t.touchOf x (nextIndex x (pre ++ rest)) t' ins, hw.timingCell dm,
          x.uarchAt (nextIndex x (pre ++ rest)) (hw.timingCell dm), false⟩ }) l →
            Walks x code hw c (some v) (.run t) l := by
      intro v l l' hl hv h
      obtain ⟨p, l₁, rfl⟩ := h.owes nofun hv
      refine .ran _ _ _ ?_ h
      rw [show nextIndex x (p :: l₁) = nextIndex x (pre ++ rest) by rw [← hl]; rfl]
      exact ⟨ho, ins, t', dm, hi, h1, h2, rfl⟩
    refine ⟨pre, rfl, back rfl hu h5, fun q j hq => ?_⟩
    rcases h6 q j hq with ⟨h7, h8⟩ | ⟨t₂, m, z, pre₁, n, e, mid, v, p, s', rfl, h7, h8, h9⟩
    swap
    · exact .inr ⟨t₂, m, z, pre₁, n, e, mid, v, p, s', rfl, back (List.append_assoc _ _ _).symm h8 h7, h8, h9⟩
    by_cases ht : ∃ m z, ins = .take m z ∧ t.reg z = q
    · obtain ⟨m, z, rfl, rfl⟩ := ht
      obtain ⟨⟨n, e⟩, mid, rfl⟩ := h5.owes nofun hu
      obtain ⟨g1, g2⟩ := hev _ (List.mem_append_left _ List.mem_cons_self)
      have g3 : e ≠ .crash := h8 _ List.mem_cons_self
      have g4 : ¬ e.isAnswer ∧ e.ofHw = false ∧ ∃ s', ThreadGo x code hw c n (.run { t' with
          owed := some ⟨.take m z, t.view x n (.take m z), t.touchOf x n t' (.take m z), hw.timingCell dm,
            x.uarchAt n (hw.timingCell dm), false⟩ }) e s' ∧ Walks x code hw c (some u) s' mid := by
        cases h5 with
        | ran _ _ _ h => cases h.1
        | go _ s' _ _ _ h h' =>
          have h : ThreadGo x code hw c n (.run { t' with
              owed := some ⟨.take m z, t.view x n (.take m z), t.touchOf x n t' (.take m z), hw.timingCell dm,
                x.uarchAt n (hw.timingCell dm), false⟩ }) e s' := h.go g3
          have g5 : ∀ m', e ≠ .recv c m' := fun m' hm => by
            subst hm
            cases h1 with
            | take _ _ _ _ _ _ _ _ _ _ h0 => exact h0 m' g1
            | takeNone _ _ _ h0 => exact h0 m' g1
          refine ⟨fun ⟨c', m', hm⟩ => ?_, ?_, s', h, h'⟩
          · subst hm
            cases h with
            | answer => exact g5 _ rfl
            | emit _ _ _ _ _ h0 => cases h0
          · cases h with
            | tick => rfl
            | answer => exact (g5 _ rfl).elim
            | crash => exact (g3 rfl).elim
            | crashWarm | resetDev => exact g2.elim
            | touch => rfl
            | emit _ _ _ _ _ h0 | spec _ _ _ _ _ _ _ h0 | stop _ _ h0 | glitch _ _ _ _ h0 | glitchPc _ _ _ _ _ h0
              | undSet _ _ _ _ _ h0 => cases h0
      obtain ⟨g4, g5, s', g6, g7⟩ := g4
      refine .inr ⟨t, m, z, [], n, e, mid, t', _, s', rfl, .done _ fun v h => by cases h; rfl, ho, hi, rfl, h1, ?_,
        rfl, rfl, ⟨ho, _, t', dm, hi, h1, h2, rfl⟩, g6, g4, g5, g7, fun p hp => h8 p (List.mem_cons_of_mem _ hp)⟩
      rw [h4] at h7
      exact (ite_eq_left rfl).symm.trans h7
    · refine .inl ⟨?_, h8⟩
      rw [h4] at h7
      have h9 := hc _ _ hi
      cases ins <;> first | exact h7 | exact h9.elim | skip
      exact (ite_eq_right fun h => ht ⟨_, _, rfl, h.symm⟩).symm.trans h7
  | @emit t t' u tk tk₁ tk' ins i e evs rest dm w ho hi h1 h2 h3 h4 _ ih =>
    intro hev
    subst h3
    have h5 : tk₁ = tk := by
      rw [h4]
      have h9 := hc _ _ hi
      cases h1 <;> first | rfl | exact h9.elim
    rw [h5] at ih
    refine .one (.emit _ _ _ _ dm ho hi h1 h2) (fun h => ?_) hu (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
    subst h
    cases h1
  | tick h1 h2 _ ih =>
    exact fun hev => .one (.tick _ _ h1 h2) nofun hu (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | touch h1 h2 _ ih =>
    exact fun hev => .one (.touch _ _ h1 h2) nofun hu (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | spec dm h1 h2 h3 h4 _ ih =>
    exact fun hev => .one (.spec _ _ _ _ _ _ dm h1 h2 h3 (.inl h4)) nofun hu
      (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | answer _ ih =>
    exact fun hev => .one (.answer _ _) nofun hu (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | glitch _ h1 _ ih | glitchPc _ h1 _ _ ih => exact fun hev => (hev _ List.mem_cons_self).2.elim
  | crash h1 h2 _ ih =>
    intro hev
    rcases h1 with rfl | rfl
    swap
    · exact (hev _ List.mem_cons_self).2.elim
    exact .after (l₀ := [_]) (fun _ _ h _ => .go _ _ _ _ _ (.inr ⟨rfl, _, h2, rfl⟩) h) hu (fun _ _ h => by cases h)
      (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ hp))
  | @stopCrash t t0 u tk tk' i k e evs rest rest' dm h1 h2 h3 h4 h5 h6 _ ih =>
    intro hev
    rcases h5 with rfl | rfl
    swap
    · exact (hev _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))).2.elim
    have := Passed.after (l₀ := (i, .endCtx c (t.atJoin code.joinAt).ctlLab) :: (evs ++ [(k, .crash)]))
      (t := t) (tk := tk) (fun _ l h _ => by
        rw [List.cons_append, List.append_assoc]
        exact .go _ _ _ _ _ (.inl (.stop _ dm h1 h2 h3)) (.over h4.1 (.go _ _ _ _ _ (.inr ⟨rfl, _, h6, rfl⟩) h))) hu
      (fun _ _ h => by cases h)
      (ih hu hs fun p hp => hev p (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp))))
    rwa [List.cons_append, List.append_assoc] at this
  | ended dm _ h2 => exact (hs h2).elim

end visits

/-- Only the context `c` has a goal. -/
def aimAt (c : Ctx) (p : TCtl × Nat) (d : Ctx) : Option (TCtl × Nat) := if d = c then some p else none

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat} {c : Ctx}

/-- A state of A in a run from one of its starts. -/
def OnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (u : CSys) : Prop :=
  ∃ R run L, Rooted code decl hw dom R ∧ Reached code decl hw dom R u run L

/-- What A keeps of the answers the context `c` found: `Told q u` says that by the state `u` it found one to the
    question `q` since the last start. It stays so until the next one, and the context looks for it no more. -/
structure Recalls (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (c : Ctx) (Told : Nat → CSys → Prop) :
    Prop where
  keep : ∀ q u u', OnA code decl hw dom u → Told q u → Comes code decl hw u u' → Told q u'
  tell : ∀ m z u u', OnA code decl hw dom u → code.instr (u.ctl c).pc = some (.take m z) →
    shownAnswer u.ref c ((u.ctl c).reg z) ≠ none → Worked code decl hw c u u' → Told ((u.ctl c).reg z) u'
  quiet : ∀ m z u, OnA code decl hw dom u → u.ref.ended c = false → code.instr (u.ctl c).pc = some (.take m z) →
    ¬ Told ((u.ctl c).reg z) u

/-- The run beside goes on to an event before which there is no crash, and what stays along A stays. -/
theorem Several.carry (S : Several code decl hw dom x) {g : Ctx → Option (TCtl × Nat)} {R : Root} {k n : Nat}
    {P : CSys → Prop} (hP : ∀ u u', OnA code decl hw dom u → P u → Comes code decl hw u u' → P u') :
    ∀ m, n + m ≤ x.size → (∀ c, n + m ≤ x.goal (g c)) → (∀ i, n ≤ i → i < n + m → x.event i ≠ some .crash) →
      (∃ u run ix L, Standing code decl hw dom x g k n R u run ix L ∧ P u) →
        ∃ u run ix L, Standing code decl hw dom x g k (n + m) R u run ix L ∧ P u
  | 0, _, _, _, h => h
  | m + 1, h1, h2, h3, h => by
    obtain ⟨u, run, ix, L, H, h4⟩ := S.carry hP m (Nat.le_of_succ_le h1) (fun c => Nat.le_of_succ_le (h2 c))
      (fun i h5 h6 => h3 i h5 (Nat.lt_succ_of_lt h6)) h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((S.wf.domain _).mpr h1)
    rcases S.doing _ _ he with ⟨h5, h6⟩ | rfl | hh
    · have h7 : ∀ c, ¬ e.Of c := by
        rintro c (⟨-, h⟩ | rfl | rfl)
        · rw [h6] at h; cases h
        all_goals cases h5
      exact ⟨u, run, ix, L, H.idle S he h5 (fun c _ => threadOf_other (h7 c)) (fun c h => absurd h (h7 c)), h4⟩
    · exact (h3 _ (Nat.le_add_right _ _) (Nat.lt_succ_self _) he).elim
    · obtain ⟨u', run', ix', L', H', h5, -⟩ := H.next S h2 he hh
      exact ⟨u', run', ix', L', H', hP u u' ⟨R, run, L, H.root, H.reached⟩ h4 h5⟩

/-- **A context that looks for an answer in B has not found one before**, on any way through its code. -/
theorem Watch.unasked (W : Watch code decl hw dom t0 img ua x) (hc : decl.outside c = false) {Told : Nat → CSys → Prop}
    (T : Recalls code decl hw dom c Told) {t u : TCtl} {tk : Nat → Option Nat} {evs rest : List (Nat × Ev)} {m z : Reg}
    (hev : x.EventsOf c evs) (h0 : RestartTCtlOk code c t)
    (h : TakenVisitsB x code hw c t (fun _ => none) evs u tk rest) (hu : u.owed = none)
    (hi : code.instr u.pc = some (.take m z)) : tk (u.reg z) = none := by
  have S := W.several
  cases hq : tk (u.reg z) with
  | none => rfl
  | some j =>
  exfalso
  obtain ⟨pre, rfl, -, h1⟩ := h.passed S.threaded hu (by rw [hi]; nofun) fun p hp =>
    ⟨(hev.2.1 p hp).1, S.plain _ _ (hev.2.1 p hp).1⟩
  rcases h1 _ j hq with ⟨h1, -⟩ | ⟨t₁, m₁, z₁, pre₁, n, e, mid, v, p, s', rfl, h1, h2, h3, h4, h5, h6, h7, h8, hr, h9,
    h10, h11, h12, h13⟩
  · cases h1
  have hsort := hev.sorted S.wf
  rw [List.append_assoc, List.cons_append] at hsort hev
  obtain ⟨-, i1, i2⟩ := List.pairwise_append.mp hsort
  obtain ⟨i3, i4⟩ := List.pairwise_cons.mp i1
  obtain ⟨i5, -, i6⟩ := List.pairwise_append.mp i4
  have he : x.event n = some e := (hev.2.1 (n, e) (List.mem_append_right _ List.mem_cons_self)).1
  -- where the visit stands
  have hN : n < nextIndex x rest ∧ nextIndex x rest ≤ x.size ∧ (∀ p ∈ mid, p.1 < nextIndex x rest) ∧
      ∀ p ∈ rest, nextIndex x rest ≤ p.1 := by
    cases rest with
    | nil => exact ⟨S.wf.lt_size he, Nat.le_refl _, fun p hp => S.wf.lt_size (hev.2.1 p (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))).1, nofun⟩
    | cons p rest =>
      refine ⟨i3 p (List.mem_append_right _ List.mem_cons_self), Nat.le_of_lt (S.wf.lt_size (hev.2.1 p
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)))).1),
        fun q hq => i6 q hq p List.mem_cons_self, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp (List.pairwise_append.mp i4).2.1).1 q hq)
  obtain ⟨hN1, hN2, hN3, hN4⟩ := hN
  have hmid : Until x c (n + 1) (nextIndex x rest) mid := by
    refine ⟨fun p hp => ⟨i3 p (List.mem_append_left _ hp), hN3 p hp, hev.2.1 p (List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_append_left _ hp)))⟩, i5, fun i e' g1 g2 g3 g4 => ?_⟩
    rcases List.mem_append.mp (hev.1 i e' g3 g4) with g5 | g5
    · exact absurd (Nat.lt_trans (i2 _ g5 _ List.mem_cons_self) g1) (Nat.lt_irrefl _)
    · rcases List.mem_cons.mp g5 with g5 | g5
      · cases g5; exact absurd g1 (Nat.not_succ_le_self _)
      · exact (List.mem_append.mp g5).resolve_right fun g5 => absurd g2 (Nat.not_lt.mpr (hN4 _ g5))
  have hpre : Until x c 0 n pre₁ := by
    refine ⟨fun p hp => ⟨Nat.zero_le _, i2 p hp _ List.mem_cons_self, hev.2.1 p (List.mem_append_left _ hp)⟩,
      (List.pairwise_append.mp hsort).1, fun i e' _ g2 g3 g4 => ?_⟩
    refine (List.mem_append.mp (hev.1 i e' g3 g4)).resolve_right fun g5 => ?_
    rcases List.mem_cons.mp g5 with g5 | g5
    · cases g5; exact Nat.lt_irrefl _ g2
    · exact Nat.lt_asymm g2 (i3 _ g5)
  -- a run of A up to the look that found the answer
  have start : ∀ d, RestartTCtlOk code d (if d = c then t else t0 d) := fun d => by
    split
    · rename_i h; rw [h]; exact h0
    · exact W.start d
  obtain ⟨c₀, hc₀⟩ := Classical.skolem.mp fun d => ctl_of_restart (start d) x.log 0
  obtain ⟨k, R, u₁, run, ix, L, H, -⟩ := S.besideTo (g := aimAt c (t₁, n)) (fun d hd => by
    by_cases hdc : d = c
    · subst hdc
      rw [aimAt, ite_eq_left rfl, ite_eq_left rfl]
      exact ⟨pre₁, hpre, h1⟩
    · rw [aimAt, ite_eq_right hdc, ite_eq_right hdc]
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := W.exec
      obtain ⟨evs, g1, g2, -⟩ := ht d
      exact ⟨evs, (g1.left S.wf).until S.wf, (g2 hd).1.steps.walks⟩) hc₀ (Nat.le_of_lt (S.wf.lt_size he)) fun d => by
    rw [aimAt]
    split
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (S.wf.lt_size he)
  obtain ⟨s, as, evs', g1, g2, g3, g4, g5⟩ := H.along c hc (by rw [aimAt, ite_eq_left rfl]; exact Nat.le_refl _)
  rw [aimAt, ite_eq_left rfl] at g1 g3
  have g6 : evs' = [] := by
    cases evs' with
    | nil => rfl
    | cons p _ => exact absurd (g1.is p List.mem_cons_self).2.1 (Nat.not_lt.mpr (g1.is p List.mem_cons_self).1)
  subst g6
  rw [List.append_nil] at g3
  obtain ⟨t', rfl, g6⟩ := g3.rest fun p hp => ⟨c, (g2 p hp).2⟩
  have g7 : t' = t₁ := g6.resolve_right fun ⟨_, _, h⟩ => by rw [h2] at h; cases h
  subst g7
  have hO : e.ctx = c := by
    rcases (hev.2.1 (n, e) (List.mem_append_right _ List.mem_cons_self)).2 with h | rfl | rfl
    · exact h.1
    · cases h11
    · cases h11
  have goal₂ : x.goal (aimAt c (u, nextIndex x rest) c) = nextIndex x rest := by rw [aimAt, ite_eq_left rfl]; rfl
  -- the look on A
  have H₂ : Standing code decl hw dom x (aimAt c (u, nextIndex x rest)) k n R u₁ run ix L :=
    ⟨H.toFooting, H.same, fun d hd => by
      by_cases hdc : d = c
      · subst hdc
        refine fun _ => ⟨.run t', [], (n, e) :: mid, ?_, none_mem, ?_, g4, g5⟩
        · rw [goal₂]
          refine ⟨fun p hp => ?_, List.pairwise_cons.mpr ⟨fun p hp => (hmid.is p hp).1, i5⟩, fun i e' q1 q2 q3 q4 => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp
            · exact ⟨Nat.le_refl _, hN1, he, .inl ⟨hO, h11⟩⟩
            · exact ⟨Nat.le_of_succ_le (hmid.is p hp).1, (hmid.is p hp).2⟩
          · rcases Nat.lt_or_eq_of_le q1 with q5 | rfl
            · exact List.mem_cons_of_mem _ (hmid.all i e' q5 q2 q3 q4)
            · cases he.symm.trans q3
              exact List.mem_cons_self
        · rw [aimAt, ite_eq_left rfl]
          exact .ran _ _ _ hr (.go _ _ _ _ _ (.inl h9) h12)
      · have h := H.along d hd
        rw [Along, aimAt, ite_eq_right hdc] at h ⊢
        exact h⟩
  obtain ⟨u₂, run₂, ix₂, L₂, H₃, h14, -⟩ := H₂.ran S he h11 h10 hO hc g4 g5 h3 h5 rfl h7 h8 h9
    (by rw [aimAt, ite_eq_left rfl]; exact h12) (by rw [goal₂]; exact hmid)
  have C := g4.2.1
  have h15 := T.tell m₁ z₁ u₁ u₂ ⟨R, run, L, H.root, H.reached⟩ (by rw [C.pc]; exact h3) (by
    rw [C.reg, h4]
    cases h5 with
    | take _ _ i msg q1 q2 q3 q4 q5 q6 =>
      rw [show (t'.atJoin code.joinAt).reg z₁ = _ from h4] at q2 q5 q6
      rw [shown_closed fun h => q6 (((H.answered c hc).openAsk S.wf _).mp h)]
      obtain ⟨b, q7, -⟩ := Option.map_eq_some_iff.mp ((H.answered c hc).took S.wf he hO h11 q1 q2 q3 q4 q5)
      rw [q7]
      nofun
    | takeNone =>
      have h6 : (if m₁ = m₁ then none else t'.msg m₁).map Prod.fst = some j := h6
      rw [ite_eq_left rfl] at h6
      cases h6) h14
  rw [C.reg, h4] at h15
  -- on to the control that looks for it again
  obtain ⟨m', hm'⟩ := Nat.le.dest (Nat.succ_le_of_lt hN1)
  obtain ⟨u₃, run₃, ix₃, L₃, H₄, h16⟩ := S.carry (T.keep _) m' (by rw [hm']; exact hN2) (fun d => by
      rw [hm', aimAt]
      split
      · exact Nat.le_refl _
      · exact hN2) (fun i q1 q2 q3 => h13 _ (hmid.all i _ q1 (by rw [← hm']; exact q2) q3 (.inr (.inl rfl))) rfl)
    ⟨u₂, run₂, ix₂, L₂, H₃, h15⟩
  rw [hm'] at H₄
  obtain ⟨s₃, as₃, evs₃, q1, q2, q3, q4, -⟩ := H₄.along c hc (by rw [goal₂])
  rw [goal₂] at q1
  rw [aimAt, ite_eq_left rfl] at q3
  have q5 : evs₃ = [] := by
    cases evs₃ with
    | nil => rfl
    | cons p _ => exact absurd (q1.is p List.mem_cons_self).2.1 (Nat.not_lt.mpr (q1.is p List.mem_cons_self).1)
  subst q5
  rw [List.append_nil] at q3
  obtain ⟨t₃, rfl, q6⟩ := q3.rest fun p hp => ⟨c, (q2 p hp).2⟩
  have q7 : t₃ = u := q6.resolve_right fun ⟨_, _, h⟩ => by rw [hu] at h; cases h
  subst q7
  refine T.quiet m z u₃ ⟨R, run₃, L₃, H₄.root, H₄.reached⟩ q4.1 (by rw [q4.2.1.pc]; exact hi) ?_
  rw [q4.2.1.reg]
  exact h16

end Gabbro.Core.Axiomatic
