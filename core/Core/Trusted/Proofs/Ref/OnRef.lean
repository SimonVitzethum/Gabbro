module

public import Core.Trusted.Realization

/-
  A language on the reference state: a generic way to build a `Realization` from a language that says
  which reference step a context takes next. Nothing is guarded: a move happens as the language defines it,
  safe or not, and the outside acts freely — it answers every asked question with any payload, an outside
  party writes any word of any cell it can write, and a crash can come at any point before the run is
  final. Everything the trusted interface asks of the machine's shape (simulation, actor, private control,
  final states, outside freedom, no error steps) is proved here once. What remains for a language is what
  its checker must carry: every visible step of an accepted program from a reachable state keeps every
  guarantee — including the steps of the outside — and an accepted program can move until it is final.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A language over the reference state: its programs, hardware choices, control state, declarations,
    the moves of its contexts, its final states and its checker (a relation, defined by rules). -/
structure Lang where
  Program : Type
  Hw : Type
  rows : Program → Hw → Prop
  fair : Program → Hw → Prop
  Local : Type
  decl : Program → Decl
  initDom : Program → Ctx → Domain
  initCtl : Program → Ctx → Local
  /-- Context `c` with control `l` may move in reference state `s`, taking the reference step `r` (none:
      an internal move) and continuing with control `l'`. -/
  move : Program → Hw → State → Ctx → Local → Option Step → Local → Prop
  final : Sys Local → Prop
  accepts : Program → Prop

/-- The events of a language on `Ref`. -/
inductive LEv (Local : Type) where
  /-- A move of context `c` with its reference step and next control. -/
  | act (c : Ctx) (r : Option Step) (l : Local)
  /-- An outside step. -/
  | env (r : Step)

/-- `a` after a crash, `b` after any other step. -/
def crashOr {α : Type} (r : Step) (a b : α) : α :=
  match r with
  | .crash => a
  | _ => b

theorem crashOr_of_ne {α : Type} {r : Step} {a b : α} (h : r ≠ .crash) : crashOr r a b = b := by
  cases r <;> first | rfl | exact absurd rfl h

/-- Apply an optional reference step. -/
def applyOpt (s : State) : Option Step → State
  | none => s
  | some r => r.apply s

/-- The outside steps in state `s`: an answer to an asked question (any receiver, label and payload), a
    relaxed write of an outside party through a writable handle it holds, a crash. -/
def OutsideStep (decl : Decl) (s : State) : Step → Prop
  | .recv _ m => m.qid ∈ s.asked
  | .access c cap ev a dur => decl.outside c = true ∧ Usable s c cap ∧ cap.write = true ∧
      ev.ctx = c ∧ ev.kind = .write ∧ ev.order = .rlx ∧ ev.rf = none ∧ a = none ∧ dur = 0
  | .crash => True
  | _ => False

/-- One step of the language of program `p` under hardware choice `h`. A move of `c` emits only steps of
    `c` and never a crash; nothing else is required of it. -/
def lstep (L : Lang) (p : L.Program) (h : L.Hw) (s : Sys L.Local) : Option (LEv L.Local) → Sys L.Local → Prop
  | some (.act c r l), t => ¬ L.final s ∧ L.move p h s.ref c (s.ctl c) r l ∧
      (∀ r', r = some r' → r'.ctx = c ∧ r' ≠ .crash) ∧ t = ⟨applyOpt s.ref r, upd s.ctl c l⟩
  | some (.env r), t => ¬ L.final s ∧ OutsideStep (L.decl p) s.ref r ∧
      t = ⟨r.apply s.ref, crashOr r (L.initCtl p) s.ctl⟩
  | none, _ => False

/-- The reference step an event emits. -/
def lemit {Local : Type} : Option (LEv Local) → Option Step
  | some (.act _ r _) => r
  | some (.env r) => some r
  | none => none

/-- The context that acts in an event; a crash is nobody's step. -/
def lactor {Local : Type} : Option (LEv Local) → Option Ctx
  | some (.act c _ _) => some c
  | some (.env r) => crashOr r none (some r.ctx)
  | none => none

theorem lstep_simulates (L : Lang) (p : L.Program) (h : L.Hw) :
    Simulates (lstep L p h) lemit Sys.ref := by
  constructor
  intro s e t hst
  cases e with
  | none => exact hst.elim
  | some ev =>
    cases ev with
    | act c r l =>
      obtain ⟨_, _, _, ht⟩ := hst
      subst ht
      cases r with
      | none => exact Or.inr ⟨rfl, rfl⟩
      | some r => exact Or.inl ⟨r, rfl, rfl⟩
    | env r =>
      obtain ⟨_, _, ht⟩ := hst
      subst ht
      exact Or.inl ⟨r, rfl, rfl⟩

theorem lstep_actorEmits (L : Lang) (p : L.Program) (h : L.Hw) (s : Sys L.Local) (e : Option (LEv L.Local))
    (t : Sys L.Local) (r : Step) (hst : lstep L p h s e t) (he : lemit e = some r) (hr : r ≠ .crash) :
    lactor e = some r.ctx := by
  cases e with
  | none => exact hst.elim
  | some ev =>
    cases ev with
    | act c r' l =>
      obtain ⟨_, _, hc, _⟩ := hst
      have hc' := (hc r he).1
      simp only [lactor, hc']
    | env r' =>
      have hrr : r' = r := Option.some.inj he
      subst hrr
      simp only [lactor, crashOr_of_ne hr]

theorem lstep_privateCtl (L : Lang) (p : L.Program) (h : L.Hw) (s : Sys L.Local) (e : Option (LEv L.Local))
    (t : Sys L.Local) (c : Ctx) (hst : lstep L p h s e t) (ha : lactor e ≠ some c)
    (hcr : lemit e ≠ some .crash) : t.ctl c = s.ctl c := by
  cases e with
  | none => exact hst.elim
  | some ev =>
    cases ev with
    | act c' r l =>
      obtain ⟨_, _, _, ht⟩ := hst
      subst ht
      have hne : c ≠ c' := fun hcc => ha (by rw [hcc]; rfl)
      simp only [upd, hne, if_false]
    | env r =>
      obtain ⟨_, _, ht⟩ := hst
      subst ht
      have hnc : r ≠ .crash := fun hrc => hcr (by rw [hrc]; rfl)
      simp only [crashOr_of_ne hnc]

theorem lstep_finalStops (L : Lang) (p : L.Program) (h : L.Hw) (s : Sys L.Local) (e : Option (LEv L.Local))
    (t : Sys L.Local) (hf : L.final s) : ¬ lstep L p h s e t := by
  intro hst
  cases e with
  | none => exact hst
  | some ev =>
    cases ev with
    | act _ _ _ => exact hst.1 hf
    | env _ => exact hst.1 hf

/-- The outside is free: from every state that is not final it can answer every asked question with every
    payload, an outside party can write every word of every cell it can write, and a crash can come. -/
theorem lstep_outsideFree (L : Lang) (p : L.Program) (h : L.Hw) (s : Sys L.Local) (hnf : ¬ L.final s) :
    (∀ q, q ∈ s.ref.asked → ∀ payload, ∃ e t c m, lstep L p h s e t ∧ lemit e = some (.recv c m) ∧
        m.qid = q ∧ m.payload = payload) ∧
    (∃ e t, lstep L p h s e t ∧ lemit e = some .crash) ∧
    (∀ c cap cell off ty w v, (L.decl p).outside c = true → s.ref.ended c = false → Usable s.ref c cap →
        cap.write = true → s.ref.cells cap.loc = some cell → cell.layout off = some (ty, w) →
        ∃ e t ev a dur, lstep L p h s e t ∧ lemit e = some (.access c cap ev a dur) ∧ ev.kind = .write ∧
          ev.order = .rlx ∧ ev.loc = cap.loc + off ∧ ev.value = v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq payload
    exact ⟨some (.env (.recv 0 ⟨q, 0, payload⟩)), _, 0, ⟨q, 0, payload⟩, ⟨hnf, hq, rfl⟩, rfl, rfl, rfl⟩
  · exact ⟨some (.env .crash), _, ⟨hnf, trivial, rfl⟩, rfl⟩
  · intro c cap cell off ty w v hout _ hu hw _ _
    let ev : Event := ⟨c, .write, cap.loc + off, .rlx, v, none, w, ty⟩
    exact ⟨some (.env (.access c cap ev none 0)), _, ev, none, 0,
      ⟨hnf, ⟨hout, hu, hw, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- The start of a program. -/
def Lang.init (L : Lang) (p : L.Program) : Sys L.Local := ⟨State.empty (L.initDom p), L.initCtl p⟩

/-- What the checker of a language must carry: every visible step of an accepted program from a reachable
    state keeps every guarantee (the outside's steps included), and an accepted program can move until it
    is final under fair hardware and host. -/
structure Lang.Obligations (L : Lang) : Prop where
  guaranteed : ∀ p h, L.accepts p → L.rows p h → ∀ s, Reaches (lstep L p h) (L.init p) s →
    ∀ e t, lstep L p h s e t → ∀ r, lemit e = some r → stepGuarantees (L.decl p) s.ref r
  progress : ∀ p h, L.accepts p → L.rows p h → L.fair p h → ∀ s, Reaches (lstep L p h) (L.init p) s →
    ¬ L.final s → ∃ e t c, lstep L p h s e t ∧ lactor e = some c ∧ (L.decl p).outside c = false

/-- The realization of a language whose checker carries its obligations. It has no error steps: a step
    that breaks a guarantee is a failed obligation, not an error mark. -/
def Lang.realization (L : Lang) (ob : L.Obligations) : Realization where
  Program := L.Program
  Hw := L.Hw
  rows := L.rows
  fair := L.fair
  Local := L.Local
  Ev := LEv L.Local
  decl := L.decl
  initDom := L.initDom
  initCtl := L.initCtl
  step := lstep L
  emit := lemit
  actor := lactor
  isError := fun _ => False
  final := L.final
  accepts := L.accepts
  simulates := lstep_simulates L
  actorEmits := fun p h s e t r hst he hr => lstep_actorEmits L p h s e t r hst he hr
  privateCtl := fun p h s e t c hst ha hcr => lstep_privateCtl L p h s e t c hst ha hcr
  stepsGuaranteed := ob.guaranteed
  outsideFree := fun p h _ _ s _ hnf => lstep_outsideFree L p h s hnf
  finalStops := fun p h s e t hf => lstep_finalStops L p h s e t hf
  noError := fun _ _ _ _ _ _ _ _ _ _ _ hf => hf
  progress := ob.progress

end Gabbro.Core.Ref
