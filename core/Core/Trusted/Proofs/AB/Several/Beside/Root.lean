module

public import Core.Trusted.Proofs.AB.Several.Memory.Open
public import Core.Trusted.Proofs.AB.Sim.Upto
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd
public import Core.Trusted.Proofs.Code.FairProgress
public import Core.Trusted.Proofs.Solo.Threads

/-
  Runs of A of a program with several contexts by its instructions and what outside parties do. A run starts where the
  machine does (`Rooted`): at the beginning, or right after a crash, with the controls a restart may leave. What such a
  run keeps is asked from every start (`SafeOnA`, `NoRaceOnA`), so a crash needs no case in a run beside an execution:
  the run starts anew there (`Reached.crash`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

/-- Where a run of A starts: the controls of the first start, the system there and the run that led to it. -/
structure Root where
  ctl : Ctx → Ctl
  sys : CSys
  run : Run

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {R : Root} {u u' : CSys} {run : Run} {L : List Ev}

/-- A context of the program runs an instruction or is answered, or an outside party accesses, makes or shares a
    cell. -/
def _root_.Gabbro.Core.Ref.CEv.Acts : Option CEv → Prop
  | some (.act ..) => True
  | some (.env st) => st.Lends
  | _ => False

/-- The system before the first step. -/
def Root.first (dom : Ctx → Domain) (c₀ : Ctx → Ctl) : CSys := ⟨State.empty dom none, c₀, fun _ => 0, []⟩

/-- A run by instructions, what outside parties do and crashes leads to the root, and nothing is in use there. -/
structure Rooted (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (R : Root) : Prop where
  start : RestartCtlOk code R.ctl
  by_ : ∃ es, ReachesBy (CStep code decl hw) (Root.first dom R.ctl) es R.sys ∧
    (∀ o ∈ es, CEv.Acts o ∨ o = some (.env .crash)) ∧ R.run = emitted CEv.emit es
  plain : ∀ st ∈ R.run, st.tracked = true ∨ st = .crash
  fits : Fits R.run
  ref : R.sys.ref = R.run.foldl Step.apply (State.empty dom none)
  ctl : RestartCtlOk code R.sys.ctl
  fallow : Fallow R.sys.ref
  last : R.run = [] ∨ ∃ r, R.run = r ++ [.crash]

theorem reachesBy_trans {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {a b c : Sys} {es es' : List (Option Ev)}
    (h : ReachesBy step a es b) (h' : ReachesBy step b es' c) : ReachesBy step a (es ++ es') c := by
  induction h with
  | refl => exact h'
  | cons e h1 _ ih => exact .cons e h1 (ih h')

/-- The first start. -/
theorem Rooted.first {c₀ : Ctx → Ctl} (h : RestartCtlOk code c₀) :
    Rooted code decl hw dom ⟨c₀, Root.first dom c₀, []⟩ :=
  ⟨h, ⟨[], .refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩, fun _ h => absurd h List.not_mem_nil,
    fun _ _ _ _ _ h => absurd h List.not_mem_nil, rfl, h, .empty dom, .inl rfl⟩

/-- No run of the code on A by its instructions and what outside parties do has a data race, from any start. -/
def NoRaceOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ R, Rooted code decl hw dom R → ∀ es u, ReachesBy (CStep code decl hw) R.sys es u → (∀ o ∈ es, CEv.Acts o) →
    ∀ i j, ¬ StepRace R.sys.ref (emitted CEv.emit es) i j

/-- Every run of the code on A by its instructions and what outside parties do is memory safe and confined
    and starts each context in its domain, from any start. -/
def SafeOnA (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) : Prop :=
  ∀ R, Rooted code decl hw dom R → ∀ es u, ReachesBy (CStep code decl hw) R.sys es u → (∀ o ∈ es, CEv.Acts o) →
    MemorySafe R.sys.ref (emitted CEv.emit es) ∧ Confinement R.sys.ref (emitted CEv.emit es) ∧
      SwitchesDeclared decl R.sys.ref (emitted CEv.emit es)

/-- The run `run` of A, of instructions and what outside parties do, reaches `u` from the root, and with the run to the
    root it reads as `L`. -/
structure Reached (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (R : Root) (u : CSys) (run : Run)
    (L : List Ev) : Prop where
  by_ : ∃ es, ReachesBy (CStep code decl hw) R.sys es u ∧ (∀ o ∈ es, CEv.Acts o) ∧
    run = emitted CEv.emit es
  reads : L = readRun (State.empty dom none) [] (R.run ++ run)
  ref : u.ref = run.foldl Step.apply R.sys.ref

theorem Reached.start (R : Root) : Reached code decl hw dom R R.sys [] (readRun (State.empty dom none) [] R.run) :=
  ⟨⟨[], .refl _, fun _ h => absurd h List.not_mem_nil, rfl⟩, by rw [List.append_nil], rfl⟩

theorem Reached.step (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    {o : Option CEv} (hs : CStep code decl hw u o u')
    (ha : CEv.Acts o) (hr : u'.ref = (CEv.emit o).foldl Step.apply u.ref) :
    Reached code decl hw dom R u' (run ++ CEv.emit o) (readRun u.ref L (CEv.emit o)) := by
  obtain ⟨⟨es, h1, h2, rfl⟩, rfl, h3⟩ := h
  refine ⟨⟨es ++ [o], fairProgress_reachesBy_snoc h1 hs, fun o h => ?_, ?_⟩, ?_, ?_⟩
  · rcases List.mem_append.mp h with h | h
    · exact h2 o h
    · rw [List.mem_singleton.mp h]; exact ha
  · unfold emitted
    rw [List.flatMap_append, List.flatMap_singleton]
  · have h4 : u.ref = (R.run ++ emitted CEv.emit es).foldl Step.apply (State.empty dom none) := by
      rw [List.foldl_append, ← hR.ref]
      exact h3
    rw [← List.append_assoc, h4]
    exact (readRun_append _ _ _ _).symm
  · rw [List.foldl_append, ← h3, hr]

/-- The tick of an instruction that does not read what arrived is in no thread. -/
theorem threadOf_quiet {ins : Instr} (h : ins.readsArrival = false) (c c' : Ctx) (L : List Ev) :
    L ++ threadOf c' [.tick c 0 ins.readsArrival] = L := by
  rw [threadOf_nil (.inr (by rw [h]; rfl)), List.append_nil]

/-- The time an instruction of context `c` takes in `u`. -/
abbrev _root_.Gabbro.Core.Ref.CSys.cost (hw : Hw) (u : CSys) (c : Ctx) (ins : Instr) : Nat :=
  hw.dur ins (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) ins)

/-- The state of A is the same, or one step of a context or an outside party further. -/
def Comes (code : Code) (decl : Decl) (hw : Hw) (u u' : CSys) : Prop :=
  u' = u ∨ ∃ o, CEv.Acts o ∧ CStep code decl hw u o u'

/-- The state of A is one instruction of the context `c` further. -/
def Worked (code : Code) (decl : Decl) (hw : Hw) (c : Ctx) (u u' : CSys) : Prop :=
  ∃ r b d cell w rd, CStep code decl hw u (some (.act c r b d cell w rd)) u'

theorem Worked.comes {c : Ctx} {u u' : CSys} (h : Worked code decl hw c u u') : Comes code decl hw u u' :=
  have ⟨_, _, _, _, _, _, h⟩ := h
  .inr ⟨some (.act _ _ _ _ _ _ _), trivial, h⟩

/-- A context of A runs an instruction. -/
theorem Reached.act (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    (hc : decl.outside c = false)
    (hs : u.ref.started c = true) (h0 : u.ref.ended c = false) {ins : Instr} {r : Option Step} {l' : Ctl}
    (hi : code.instr (u.ctl c).pc = some ins)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c) ins r l') :
    ∃ u' L' p q, p.Paces ∧ q.Paces ∧ p.ctx = c ∧ q.ctx = c ∧ p.ofHw = false ∧ q.ofHw = false ∧
      Reached code decl hw dom R u' (run ++ (r.toList ++ [p, q])) L' ∧ u'.ctl = upd u.ctl c l' ∧
      u'.ref = q.apply (p.apply (applyOpt u.ref r)) ∧
      (∀ c', threadOf c' L' = threadOf c' L ++ (threadOf c' (r.toList.map (readStep u.ref L)) ++
        threadOf c' [.tick c 0 ins.readsArrival])) ∧ Worked code decl hw c u u' := by
  have hf : ¬ CodeFinal decl u := fun h => by
    have := h c hs hc
    rw [h0] at this
    cases this
  refine ⟨_, _, .tick c _ _, .touch c _ _, trivial, trivial, rfl, rfl, rfl, rfl,
    h.step hR (.act hf hc hs h0 hi hx) trivial (by cases r <;> rfl), rfl, rfl, fun c' => ?_,
    _, _, _, _, _, _, .act hf hc hs h0 hi hx⟩
  have h1 : ∀ d, threadOf c' [Ev.tick c d ins.readsArrival] = threadOf c' [.tick c 0 ins.readsArrival] :=
    fun d => threadOf_untimed rfl
  have h2 : ∀ a b, threadOf c' [Ev.touch c a b] = [] := fun a b => threadOf_nil (.inl rfl)
  cases r with
  | none =>
    show threadOf c' ((L ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, h1, h2, List.append_nil]
    rfl
  | some r =>
    show threadOf c' (((L ++ [readStep u.ref L r]) ++ [Ev.tick c _ ins.readsArrival]) ++ [.touch c _ _]) = _
    rw [threadOf_append, threadOf_append, threadOf_append, h1, h2, List.append_nil, List.append_assoc]
    rfl

/-- An outside party of A takes a step. -/
theorem Reached.env (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    {st : Step} (hl : st.Lends)
    (ho : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref st) :
    ∃ u', Reached code decl hw dom R u' (run ++ [st]) (L ++ [readStep u.ref L st]) ∧ u'.ctl = u.ctl ∧
      u'.ref = st.apply u.ref ∧ Comes code decl hw u u' := by
  have h1 : CStep code decl hw u (some (.env st)) ⟨st.apply u.ref, u.ctl, u.uarch, u.timeline⟩ :=
    .env ho ⟨fun h => ?_, fun _ => ?_⟩
  · exact ⟨_, h.step hR h1 hl rfl, rfl, rfl, .inr ⟨some (.env st), hl, h1⟩⟩
  · rcases h with rfl | rfl <;> exact hl.elim
  · cases st <;> first | rfl | exact hl.elim

/-- Words of A are words of the hardware. -/
theorem Reached.word (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    (hT : ∀ (i : Nat) (st : Step), run[i]? = some st →
    st.tracked = true) (hfit : Fits run) (l : Nat) : u.ref.word l < 2 ^ 64 := by
  obtain ⟨⟨es, h1, -, rfl⟩, -, h3⟩ := h
  obtain ⟨es₀, g1, -, g3⟩ := hR.by_
  have none : ∀ {st : Step}, st.tracked = false → st ∉ emitted CEv.emit es := fun h4 h5 => by
    obtain ⟨i, h6⟩ := List.mem_iff_getElem?.mp h5
    rw [hT i _ h6] at h4
    cases h4
  have hE : emitted CEv.emit (es₀ ++ es) = emitted CEv.emit es₀ ++ emitted CEv.emit es := List.flatMap_append
  have none₀ : ∀ {st : Step}, st.tracked = false → st ≠ .crash → st ∉ emitted CEv.emit (es₀ ++ es) := by
    intro st h4 h5 h6
    rw [hE, ← g3] at h6
    rcases List.mem_append.mp h6 with h6 | h6
    · rcases hR.plain st h6 with h7 | h7
      · rw [h4] at h7; cases h7
      · exact h5 h7
    · exact none h4 h6
  have hreg : ∀ c r, (R.ctl c).reg r < 2 ^ 64 := fun c r => by
    rcases hR.start c with h | h
    · exact (h.2.1 r).2.2.2.2.2.2.1
    · rw [h]; exact Nat.two_pow_pos 64
  have h4 := word_lt_take (reachesBy_trans g1 h1) hreg (fun _ => Nat.two_pow_pos 64) (fun _ => Nat.two_pow_pos 64)
    (fun _ h => by cases h) (fun _ => none₀ rfl nofun) (fun _ _ => none₀ rfl nofun) (fun c v ev a d h => by
      rw [hE, ← g3] at h
      exact (List.mem_append.mp h).elim (hR.fits _ _ _ _ _) (hfit _ _ _ _ _))
    (emitted CEv.emit (es₀ ++ es)).length l
  rw [List.take_length, hE, ← g3] at h4
  rw [h3, hR.ref, ← List.foldl_append]
  exact h4

/-- The accesses of a run of A stay in their words: it is memory safe. -/
theorem Reached.fits (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    (hs : SafeOnA code decl hw dom) : Fits run := by
  obtain ⟨⟨es, h1, h2, rfl⟩, -, -⟩ := h
  exact fits_of_memorySafe (hs R hR es u h1 h2).1

/-- A crash is a new start, with the controls the restart leaves. -/
theorem Reached.crash (hR : Rooted code decl hw dom R) (h : Reached code decl hw dom R u run L)
    (hs : SafeOnA code decl hw dom) (hT : ∀ (i : Nat) (st : Step), run[i]? = some st → st.tracked = true)
    (h1 : u.ref.revoked = []) (h2 : u.ref.durRegion = none)
    (hc : hw.crashes = true ∨ hw.stableHw = false) {ctl' : Ctx → Ctl} (h3 : RestartCtlOk code ctl') :
    ∃ v : CSys, v.ref = Step.apply u.ref .crash ∧ v.ctl = ctl' ∧
      Rooted code decl hw dom ⟨R.ctl, v, R.run ++ run ++ [.crash]⟩ ∧
      readRun (State.empty dom none) [] (R.run ++ run ++ [.crash]) = L ++ [.crash] := by
  have hf := h.fits hR hs
  obtain ⟨⟨es, g1, g2, rfl⟩, rfl, g3⟩ := h
  obtain ⟨es₀, g4, g5, g6⟩ := hR.by_
  refine ⟨⟨Step.apply u.ref .crash, ctl', u.uarch, u.timeline⟩, rfl, rfl, ⟨hR.start, ⟨es₀ ++ es ++ [some (.env .crash)],
    fairProgress_reachesBy_snoc (reachesBy_trans g4 g1) (.env (r := .crash) hc ⟨fun _ => h3, fun h => absurd rfl h.1⟩),
      fun o ho => ?_, ?_⟩, fun st hm => ?_, fun c v ev a d hm => ?_, ?_, h3, .crash h1 h2, .inr ⟨_, rfl⟩⟩, ?_⟩
  · rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · exact g5 o ho
      · exact .inl (g2 o ho)
    · exact .inr (List.mem_singleton.mp ho)
  · show R.run ++ _ ++ _ = _
    rw [g6]
    unfold emitted
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
    rfl
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hR.plain st hm
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
        exact .inl (hT i st hi)
    · exact .inr (List.mem_singleton.mp hm)
  · rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact hR.fits _ _ _ _ _ hm
      · exact hf _ _ _ _ _ hm
    · cases List.mem_singleton.mp hm
  · show Step.apply u.ref .crash = _
    rw [List.foldl_append, List.foldl_append, ← hR.ref, ← g3]
    rfl
  · rw [readRun_append]
    rfl

end Gabbro.Core.Axiomatic
