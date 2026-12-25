module

public import Core.Lang.M0a.Proofs.Front.Fed
public import Core.Lang.M0a.Proofs.B.Serial.Abreast

/-
  An instruction with an event runs on A as on B: it makes the same event, and the state of A goes on following the
  execution of B (`exec_emit`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {p : Prog} {n z : Nat} {s s' : State} {l : Ctl} {t u : TCtl} {D K : Reg → Prop}
  {t0 : Ctx → TCtl}

/-- An event that changes no cell and brings the program no answer changes nothing `Meet` says. -/
theorem idle_calm (S : Solo x hw) {e : Ev} (he : x.event n = some e) (hc : Ev.Calm e) (hr : ∀ m, e ≠ .recv 0 m)
    (hq : ∀ q, e ≠ .ask 0 q) : x.Idle n := by
  have K := still_calm he hc
  refine ⟨K.up, K.mine, K.puts, fun b g h => ?_, fun m h => hr m (Option.some.inj (he.symm.trans h)),
    fun q h => hq q (Option.some.inj (he.symm.trans h)), fun cs b => ?_⟩
  · obtain ⟨_, _, _, h, -⟩ := S.frees h
    exact K.free _ _ _ h
  · rw [he]
    rcases S.ev _ _ he with h | h | h <;> cases h <;> first | rfl | exact hc.elim

/-- The generation of the next cell at a base. -/
theorem _root_.Gabbro.Core.Axiomatic.Meet.gen (M : Meet x n s) (b : Nat) :
    ((s.cells b).elim 0 fun c => c.gen + 1) = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1 := by
  rw [← M.cells b]
  cases s.cells b <;> rfl

/-- What an allocation at a place of B needs in A. -/
theorem _root_.Gabbro.Core.Axiomatic.Meet.place (hp : p.Accepted) (hs : Selected p.text hw) (R : Ran p hw t0 x)
    (M : Meet x n s) {b m g o lb pu : Nat} {k : CellKind} (hc : x.Created n b m g o lb k pu) :
    (∀ b' c, s.cells b' = some c → c.state ≠ .freed → b' + c.size ≤ b ∨ b + m ≤ b') ∧
      ∀ c, s.cells b = some c → c.state = .freed := by
  have ht := (R.dutiful hp hs).tidy
  refine ⟨fun b' c h1 h2 => M.vacant (R.solo hp hs) ht hc h1 h2, fun c h1 => Classical.byContradiction fun h2 => ?_⟩
  obtain ⟨_, _, _, _, _, -, h3, -⟩ := M.live b c h1 h2
  have h4 := ((R.solo hp hs).rt.disjoint.1 _ _ _ _ _ _ _ _ h3).1
  have h5 := ((R.solo hp hs).rt.disjoint.1 _ _ _ _ _ _ _ _ hc).1
  rcases M.vacant (R.solo hp hs) ht hc h1 h2 with h | h
  · exact absurd (Nat.lt_add_of_pos_right h4) (Nat.not_lt.mpr h)
  · exact absurd (Nat.lt_add_of_pos_right h5) (Nat.not_lt.mpr h)

/-- An allocation of A at a place of B, of the program or of an outside party. -/
theorem _root_.Gabbro.Core.Axiomatic.Meet.grown (hp : p.Accepted) (hs : Selected p.text hw) (R : Ran p hw t0 x)
    (M : Meet x n s) {c b m g o pu d sh d' : Nat} {k : CellKind} {K : Kind} {ly : Nat → Option (Nat × Nat)}
    (he : x.event n = some (.alloc c b m g o 0 k pu d ly sh)) (hg : g = (x.cellsAt n b).elim 0 fun c => c.2.1 + 1) :
    Meet x (n + 1) ((Step.alloc c b m 0 K pu d' ly false 0).apply s) := by
  have hk : s.keeps c b m 0 K false = false := by unfold State.keeps; rw [M.dur]
  refine M.alloc (R.solo hp hs) (R.dutiful hp hs).tidy he (cell := ⟨m, s.dom c, (s.cells b).elim 0 fun cell =>
    cell.gen + 1, 0, K, pu, .live, ly, false⟩) rfl ((M.gen b).trans hg.symm) rfl rfl rfl rfl rfl
    rfl ?_ ?_ rfl ?_ rfl rfl
  · show s.shapeLab ||| 0 = 0
    rw [M.shape]; rfl
  · show s.freshFree.filter _ = []
    rw [M.fresh]; rfl
  · show (fun l => if s.keeps c b m 0 K false = false ∧ b ≤ l ∧ l < b + m then 0 else s.word l) = _
    rw [hk]
    simp only [true_and]

/-- The cell of a handle the program may use is public in A. -/
theorem _root_.Gabbro.Core.Axiomatic.Meet.open_ (S : Solo x hw) (ht : x.Tidy n) (M : Meet x n s) {h : Handle}
    {cap : Cap}
    (hc : toHandle cap = h) {a m : Nat} (hm : x.Mine a h.base m h.gen) (ha : x.Alive a h.base h.gen n) :
    cellLabel s cap = 0 := by
  subst hc
  have h1 := (M.cells cap.loc).trans (S.recorded hm ht ha)
  obtain ⟨c, h2, h3⟩ := Option.map_eq_some_iff.mp h1
  unfold cellLabel
  rw [h2]
  injection h3 with _ h3
  injection h3 with h3 h4
  show (if c.gen = cap.gen ∧ c.state ≠ .freed then c.label else _) = 0
  rw [if_pos ⟨h3, by rw [h4]; exact nofun⟩]
  exact M.label _ c h2

/-- An instruction with an event runs on A as on B. -/
theorem exec_emit (hp : p.Accepted) (hs : Selected p.text hw) (R : Ran p hw t0 x) (M : Meet x n s)
    (O : Open (elaborateText p.text) t D K) (A : Abreast l t D K) {ins : Instr} {e : Ev} {dur : Instr → Nat}
    (he : x.event n = some e) (h1 : (elaborateText p.text).instr t.pc = some ins)
    (h2 : Axiomatic.Emits x hw dur 0 n (t.atJoin (elaborateText p.text).joinAt) ins e u) (hd : Deed p x z n e)
    (hz : Shown e) (d : Nat) (tl : List (Ctx × Nat)) :
    ∃ r l', Exec hw s 0 (l.atJoin (elaborateText p.text)) d tl ins (some r) l' ∧
      Abreast l' u (fun r => D r ∧ r ∉ ins.flow.1) (fun k => K k ∧ k ∉ ins.flow.2.2.1) ∧
      Meet x (n + 1) (r.apply s) ∧ (r.apply s).ended = s.ended ∧ ∀ evs, (readStep s evs r).untimed = e.untimed := by
  have S := R.solo hp hs
  have ht := (R.dutiful hp hs).tidy
  have hi := hp.instrForm h1
  obtain ⟨hr, hk⟩ := hp.writesFirst _ _ _ _ O.way h1
  have A := A.join (code := elaborateText p.text)
  have hO := O.join
  generalize l.atJoin (elaborateText p.text) = l₀ at A ⊢
  generalize t.atJoin (elaborateText p.text).joinAt = t₀ at A h2 hO
  -- an event that changes no cell
  have quiet : Ev.Calm e → (∀ m, e ≠ .recv 0 m) → (∀ q, e ≠ .ask 0 q) → ∀ {s' : State}, s'.started 0 = s.started 0 →
      s'.durRegion = s.durRegion → s'.dom = s.dom → s'.startDom = s.startDom → s'.shapeLab = s.shapeLab →
      s'.freshFree = s.freshFree → s'.cells = s.cells → s'.word = s.word → s'.received = s.received →
      s'.askedBy = s.askedBy → Meet x (n + 1) s' := fun h3 h4 h5 => (M.idle (idle_calm S he h3 h4 h5)).congr
  cases h2 with
  | load r k off o ty w rf v lb h3 h4 h5 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    have ho := A.reg off (hr off List.mem_cons_self)
    have hc := A.cap k (hk k List.mem_cons_self)
    have ha := A.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    obtain ⟨a, m, -, h6, h7, -, h8, h9⟩ := hd
    have hv : v = s.word (l₀.addr k off) := by rw [ha]; exact M.reads S (ht n) h6 h7 h8 h9 he rfl rfl rfl h3 h4
    refine ⟨_, _, .load r k off .na 0 1, A.put ?_ hv.symm, quiet
      (by intro h; cases h) nofun nofun rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl, rfl, fun evs => ?_⟩
    · have hw' : s.wordLabel (l₀.cap k) (l₀.addr k off) = 0 := by
        rw [State.wordLabel, M.fresh, if_neg List.not_mem_nil]
        exact M.open_ S (ht n) hc.1 h6 h7
      rw [hw', show (1 : Width).label l₀.lab off = l₀.lab off from rfl, ho.2, hc.2, A.zero]; rfl
    · show Ev.access (toHandle (l₀.cap k)) ⟨0, .read, l₀.addr k off, .na, s.word (l₀.addr k off), none, 1, 0, 0, {},
        none, none⟩ none
        0 = .access (t₀.cap k) ⟨0, .read, t₀.addr k off, .na, v, none, 1, 0, 0, {}, none, none⟩ none 0
      rw [hc.1, ← hv, ha]
  | store k off v o ty w au ai b old h3 h4 =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hi
    cases h3
    cases (if_pos (rfl : (1 : Width).bytes _ = {})).mp h4
    have ho := A.reg off (hr off List.mem_cons_self)
    have hv := A.reg v (hr v (List.mem_cons_of_mem _ List.mem_cons_self))
    have hc := A.cap k (hk k List.mem_cons_self)
    have ha := A.addr (hk k List.mem_cons_self) (hr off List.mem_cons_self)
    have hl : joinLabel (joinLabel (l₀.lab v) (l₀.lab off)) (joinLabel (l₀.capLab k) l₀.ctlLab) = 0 := by
      rw [ho.2, hv.2, hc.2, A.zero]; rfl
    refine ⟨_, _, .store k off v .na 0 1 none, A.pass, M.store he rfl rfl rfl rfl rfl ?_ rfl ?_ rfl rfl, rfl,
      fun evs => ?_⟩
    · show s.freshFree.filter _ = []
      rw [M.fresh]; rfl
    · show upd s.word (l₀.addr k off) (l₀.reg v) = _
      rw [ha, hv.1]; rfl
    · show Ev.access (toHandle (l₀.cap k)) ⟨0, .write, l₀.addr k off, .na, l₀.reg v, none, 1, 0, _, {}, none, none⟩
          none 0 =
        .access (t₀.cap k) ⟨0, .write, t₀.addr k off, .na, t₀.reg v, none, 1, 0, _, {}, none, none⟩ none 0
      rw [hc.1, ha, hv.1, show joinLabel (joinLabel (l₀.lab v) ((1 : Width).label l₀.lab off))
        (joinLabel (l₀.capLab k) l₀.ctlLab) = 0 from hl]
      exact congrArg (fun lb => Ev.access (t₀.cap k) ⟨0, .write, t₀.addr k off, .na, t₀.reg v, none, 1, 0, lb, {},
          none, none⟩ none 0)
        (Eq.symm hz)
  | free k lb h3 =>
    have hc := A.cap k (hk k List.mem_cons_self)
    have hl : joinLabel (joinLabel (cellLabel s (l₀.cap k)) (l₀.capLab k)) l₀.ctlLab = 0 := by
      have : cellLabel s (l₀.cap k) = 0 := by
        obtain ⟨a, m, -, h6, h7, -⟩ := hd
        exact M.open_ S (ht n) hc.1 h6 h7
      rw [this, hc.2, A.zero]; rfl
    refine ⟨_, _, .free k, A.pass, M.free he rfl rfl rfl rfl ?_ rfl ?_ rfl rfl rfl, rfl, fun evs => ?_⟩
    · show s.shapeLab ||| joinLabel (joinLabel (cellLabel s (l₀.cap k)) (l₀.capLab k)) l₀.ctlLab = 0
      rw [hl, M.shape]; rfl
    · rw [← hc.1]; rfl
    · show Ev.free 0 (toHandle (l₀.cap k)) 0 _ = .free 0 (t₀.cap k) 0 _
      rw [hc.1, hl]
      exact congrArg _ (Eq.symm hz)
  | allocS k st sz lb kd pu ly ex b g o h3 h4 h5 h6 h7 h8 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hi
    have hn := A.reg sz (hr sz List.mem_cons_self)
    obtain ⟨h9, h10⟩ := M.place hp hs R (.inl ⟨_, _, _, _, he⟩)
    have hl : joinLabel (l₀.lab sz) l₀.ctlLab = 0 := by rw [hn.2, A.zero]; rfl
    have hl' : joinLabel (joinLabel (l₀.lab sz) l₀.ctlLab) s.shapeLab = 0 := by rw [hl, M.shape]; rfl
    refine ⟨_, _, .allocS k st sz 0 0 0 _ false b (by rw [hn.1]; exact h4) (by rw [hn.1]; exact h5)
      (by rw [hn.1]; exact h9) h10 (by rw [hn.1]; exact h6) (fun _ _ h => by rw [M.dur] at h; cases h),
      ⟨congrArg (· + 1) A.pc, fun q h => ?_, fun q h => ?_, A.msg, A.take, A.ctl⟩, ?_, rfl, fun evs => ?_⟩
    · show (if q = st then 1 % 2 ^ 64 else l₀.reg q) = (if q = st then 1 % 2 ^ 64 else t₀.reg q) ∧
        (if q = st then _ else l₀.lab q) = 0
      by_cases hq : q = st
      · rw [if_pos hq, if_pos hq, if_pos hq]; exact ⟨rfl, hl'⟩
      · rw [if_neg hq, if_neg hq, if_neg hq]
        exact A.reg q fun hd => h ⟨hd, fun h => hq (List.mem_singleton.mp h)⟩
    · show toHandle (if q = k then _ else l₀.cap q) = (if q = k then _ else t₀.cap q) ∧
        (if q = k then _ else l₀.capLab q) = 0
      by_cases hq : q = k
      · rw [if_pos hq, if_pos hq, if_pos hq]
        refine ⟨?_, hl'⟩
        rw [h8, ← M.gen b]; rfl
      · rw [if_neg hq, if_neg hq, if_neg hq]
        exact A.cap q fun hd => h ⟨hd, fun h => hq (List.mem_singleton.mp h)⟩
    · rw [hn.1, hl]
      exact M.grown hp hs R he h8
    · show Ev.alloc 0 b (l₀.reg sz) ((s.cells b).elim 0 fun c => c.gen + 1) (s.dom 0) 0 .data 0 0 _ _ =
        .alloc 0 b (t₀.reg sz) g o 0 .data 0 0 _ _
      rw [hn.1, M.gen b, ← h8, M.dom, ← S.domain h3, hl]
      exact congrArg _ (Eq.symm hz)
  | allocSFail k st sz lb kd pu ly ex o h3 =>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hi
    have hn := A.reg sz (hr sz List.mem_cons_self)
    have hl : joinLabel (l₀.lab sz) l₀.ctlLab = 0 := by rw [hn.2, A.zero]; rfl
    have hl' : joinLabel (joinLabel (l₀.lab sz) l₀.ctlLab) s.shapeLab = 0 := by rw [hl, M.shape]; rfl
    refine ⟨_, _, .allocSFail k st sz 0 0 0 _ false, ⟨congrArg (· + 1) A.pc, fun q h => ?_, fun q h => ?_, A.msg,
      A.take, A.ctl⟩, quiet trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, fun evs => ?_⟩
    · show (if q = st then 0 % 2 ^ 64 else l₀.reg q) = (if q = st then 0 % 2 ^ 64 else t₀.reg q) ∧
        (if q = st then _ else l₀.lab q) = 0
      by_cases hq : q = st
      · rw [if_pos hq, if_pos hq, if_pos hq]; exact ⟨rfl, hl'⟩
      · rw [if_neg hq, if_neg hq, if_neg hq]
        exact A.reg q fun hd => h ⟨hd, fun h => hq (List.mem_singleton.mp h)⟩
    · show toHandle (if q = k then noCap else l₀.cap q) = (if q = k then noHandle else t₀.cap q) ∧
        (if q = k then _ else l₀.capLab q) = 0
      by_cases hq : q = k
      · rw [if_pos hq, if_pos hq, if_pos hq]; exact ⟨rfl, hl'⟩
      · rw [if_neg hq, if_neg hq, if_neg hq]
        exact A.cap q fun hd => h ⟨hd, fun h => hq (List.mem_singleton.mp h)⟩
    · show Ev.allocFail 0 (l₀.reg sz) 0 .data 0 0 _ false (s.dom 0) _ = .allocFail 0 (t₀.reg sz) 0 .data 0 0 _ false o _
      have hl2 : joinLabel (t₀.lab sz) t₀.ctlLab = 0 := by
        rw [hO.lab sz (hr sz List.mem_cons_self), hO.zero]; rfl
      rw [hn.1, M.dom, ← S.domain h3, hl, hl2]
  | send q pp lb ch rel au ai h3 =>
    obtain ⟨rfl, rfl, rfl⟩ := hi
    cases h3
    have hq := A.reg q (hr q List.mem_cons_self)
    have hv := A.reg pp (hr pp (List.mem_cons_of_mem _ List.mem_cons_self))
    refine ⟨_, _, .send q pp 0 ch false none, A.pass,
      quiet trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl,
      fun evs => ?_⟩
    have hl : joinLabel (joinLabel (joinLabel 0 (l₀.lab q)) (if (false && l₀.rel pp) = true then 0 else l₀.lab pp))
        l₀.ctlLab = 0 := by
      rw [Bool.false_and, if_neg Bool.false_ne_true, hq.2, hv.2, A.zero]; rfl
    show Ev.send 0 ⟨l₀.reg q, joinLabel (joinLabel (joinLabel 0 (l₀.lab q)) (if (false && l₀.rel pp) = true then 0 else
      l₀.lab pp)) l₀.ctlLab, l₀.reg pp⟩ ch false none = .send 0 ⟨t₀.reg q, _, t₀.reg pp⟩ ch false none
    rw [hl, hq.1, hv.1]
    exact congrArg (fun lb => Ev.send 0 ⟨t₀.reg q, lb, t₀.reg pp⟩ ch false none) (Eq.symm hz)
  | ask q =>
    have hq := A.reg q (hr q List.mem_cons_self)
    refine ⟨_, _, .ask q, A.pass, M.ask S he rfl rfl rfl rfl rfl M.fresh rfl rfl rfl
      (by rw [← hq.1]; rfl), rfl, fun evs => ?_⟩
    show Ev.ask 0 (l₀.reg q) = .ask 0 (t₀.reg q)
    rw [hq.1]
  | assert r =>
    have hq := A.reg r (hr r List.mem_cons_self)
    refine ⟨_, _, .assert r, A.pass, quiet trivial nofun nofun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl,
      fun evs => ?_⟩
    show Ev.clause 0 (decide (l₀.reg r ≠ 0)) = .clause 0 (decide (t₀.reg r ≠ 0))
    rw [hq.1]
  | allocSFresh => rcases S.ev _ _ he with h | h | h <;> cases h
  | _ => exact hi.elim

end Gabbro.Core.Lang.M0a
