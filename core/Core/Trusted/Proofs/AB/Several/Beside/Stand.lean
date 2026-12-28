module

public import Core.Trusted.Proofs.AB.Several.Beside.Alike
public import Core.Trusted.Proofs.AB.Several.Beside.Beyond
public import Core.Trusted.Proofs.AB.Several.Beside.Root
public import Core.Trusted.Proofs.AB.Several.Next.Toil
public import Core.Trusted.Proofs.AB.Several.Next.Walks
public import Core.Trusted.Proofs.Solo.Answers

/-
  A run of A beside an execution of B with several contexts, up to an event (`Standing`): the run is tracked, its state
  stands where the execution does (`Footing`), and every context of the program has done the same in both. An event that
  is only time needs no step of A (`Standing.idle`); an instruction is one step of A (`Reached.act`), and so is what an
  outside party does (`Reached.env`). At a crash the run beside starts anew (`Standing.crash`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {g : Ctx → Option (TCtl × Nat)} {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution}
  {k₀ n c : Nat} {R : Root}
  {u u' : CSys} {run : Run} {ix : List Nat} {L : List Ev} {evs : List (Nat × Ev)} {e : Ev}

/-- Where a context of A stands against its stage in B. -/
def Abeam (x : Execution) (n : Nat) (u : CSys) (c : Ctx) : ThreadStage → Prop
  | .run t => u.ref.ended c = false ∧ CtlRel x.log c n (u.ctl c) t ∧ ∀ p, t.owed = some p → p.ticked = false →
      p.ins.readsArrival = false
  | .over .. => True

/-- Where a context is to come: to a control before an event, or to the end. -/
def Execution.goal (x : Execution) : Option (TCtl × Nat) → Nat
  | none => x.size
  | some p => p.2

/-- The events of a context from `n` on and before `m`. -/
structure Until (x : Execution) (c : Ctx) (n m : Nat) (evs : List (Nat × Ev)) : Prop where
  is : ∀ p ∈ evs, n ≤ p.1 ∧ p.1 < m ∧ x.event p.1 = some p.2 ∧ p.2.Of c
  sorted : evs.Pairwise fun p q => p.1 < q.1
  all : ∀ i e, n ≤ i → i < m → x.event i = some e → e.Of c → (i, e) ∈ evs

theorem Left.until (hw : x.WellFormed) (h : Left x c n evs) : Until x c n x.size evs :=
  ⟨fun p hp => have ⟨h1, h2, h3⟩ := h.is p hp; ⟨h1, hw.lt_size h2, h2, h3⟩, h.sorted, fun i e h1 _ => h.all i e h1⟩

/-- Another context goes on. -/
theorem Until.pass {m : Nat} (h : Until x c n m evs) (he : x.event n = some e) (hn : ¬ e.Of c) :
    Until x c (n + 1) m evs where
  is q hq := by
    obtain ⟨h1, h2, h3, h4⟩ := h.is q hq
    refine ⟨Nat.lt_of_le_of_ne h1 fun h5 => hn ?_, h2, h3, h4⟩
    rw [← h5, he] at h3
    rw [Option.some.inj h3]
    exact h4
  sorted := h.sorted
  all i e' hi := h.all i e' (Nat.le_of_succ_le hi)

/-- The event of a context comes first of what it has left. -/
theorem Until.head {m : Nat} (h : Until x c n m evs) (hm : n < m) (he : x.event n = some e) (ho : e.Of c) :
    ∃ rest, evs = (n, e) :: rest ∧ Until x c (n + 1) m rest := by
  have h1 := h.all n e (Nat.le_refl _) hm he ho
  cases evs with
  | nil => cases h1
  | cons p evs =>
    have h3 := List.pairwise_cons.mp h.sorted
    rcases List.mem_cons.mp h1 with rfl | h2
    · refine ⟨_, rfl, fun q hq => ⟨h3.1 q hq, (h.is q (List.mem_cons_of_mem _ hq)).2⟩, h3.2, fun i e' hi h4 h5 h6 => ?_⟩
      rcases List.mem_cons.mp (h.all i e' (Nat.le_of_succ_le hi) h4 h5 h6) with h7 | h7
      · cases h7
        exact absurd hi (Nat.not_succ_le_self _)
      · exact h7
    · exact absurd (h3.1 _ h2) (Nat.not_lt.mpr (h.is p List.mem_cons_self).1)

/-- A context of A stands where it stands in B before event `n`, with the rest of its events before it, and the answers
    `as` behind it that came where it may still run an instruction without an event before them. What it worked in B
    since the last start, at event `k`, is no more than its instructions in the run beside account for. Nothing is said
    of a context past its goal. -/
def Along (x : Execution) (code : Code) (hw : Hw) (g : Ctx → Option (TCtl × Nat)) (k n : Nat) (u : CSys) (run : Run)
    (c : Ctx) : Prop :=
  n ≤ x.goal (g c) → ∃ s as evs, Until x c n (x.goal (g c)) evs ∧
    (∀ p ∈ as, x.event p.1 = some p.2 ∧ ∃ m, p.2 = .recv c m) ∧
    Walks x code hw c ((g c).map Prod.fst) s (as ++ evs) ∧ Abeam x n u c s ∧ Paced x c k n run s

/-- A live cell was made since the machine last started, by a context in the domain that owns the cell. -/
def Made (x : Execution) (s : State) : Prop :=
  ∀ b cell, s.cells b = some cell → cell.state = .live → b ∈ s.sinceStart ∧ ∃ a c o lb k pu du ly shp,
    x.event a = some (.alloc c b cell.size cell.gen o lb k pu du ly shp) ∧ cell.owner = x.domain0 c

theorem Made.crash (s : State) : Made x (Step.apply s .crash) := fun b cell h h1 => by
  obtain ⟨cell₀, -, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
  cases h1

theorem Made.pace {s : State} {st : Step} (M : Made x s) (h : st.Paces) : Made x (st.apply s) := by
  cases st <;> first | exact h.elim | exact M

/-- A step that does what an event does keeps account of the cells. -/
theorem Made.does {s : State} {st : Step} {e : Ev} (M : Made x s) (he : x.event n = some e) (h : Does st e)
    (hf : StepFits s st e)
    (hd : ∀ c, s.dom c = x.domain0 c) : Made x (st.apply s) := by
  intro b cell h1 h2
  cases h with
  | @alloc c b' m lb pu d d' g o k k' ly ex shp =>
    replace h1 : (if b = b' then some _ else s.cells b) = some cell := h1
    split at h1
    · rename_i hb
      subst hb
      cases h1
      exact ⟨List.mem_cons_self, n, c, o, lb, k', pu, d', ly, shp, by rw [he, show g = _ from hf.1], hd c⟩
    · exact ⟨List.mem_cons_of_mem _ (M b cell h1 h2).1, (M b cell h1 h2).2⟩
  | @free c d d' shp via =>
    replace h1 : (if b = via.loc then (s.cells via.loc).map _ else s.cells b) = some cell := h1
    split at h1
    · obtain ⟨c₁, -, rfl⟩ := Option.map_eq_some_iff.mp h1
      cases h2
    · exact M b cell h1 h2
  | _ => exact M b cell h1 h2

/-- A run of A since the last start, at event `k`, and its state beside the events of `x` before `n`. -/
structure Footing (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) (k n : Nat) (R : Root)
    (u : CSys) (run : Run) (ix : List Nat) (L : List Ev) : Prop where
  base : x.Base k
  le : k ≤ n
  up : x.Up k n
  root : Rooted code decl hw dom R
  reached : Reached code decl hw dom R u run L
  track : Track x k n run ix
  ordered : x.Ordered n
  even : Even x k n u.ref
  hands : Hands decl.outside x n u.ref
  neat : Neat x n
  beyond : Beyond decl hw x k n u.ref
  answered : ∀ c, decl.outside c = false → Answered x c n u.ref
  made : Made x u.ref
  fits : ∀ (j : Nat) (st : Step) (a : Nat) (e : Ev), run[j]? = some st → ix[j]? = some a → x.event a = some e →
    Does st e → StepFits (Before R.sys.ref run j) st e ∧ (Lending st e → decl.outside e.ctx = true)
  lone : ∀ (j : Nat) (st : Step) (a : Nat), run[j]? = some st → ¬ st.Paces → ix[j]? = some a → ∀ i, i < j →
    ix[i]? ≠ some a

/-- A run of A stands beside the events of `x` before `n`: each context of the program did the same in both, on its way
    to the control `g` names for it. -/
structure Standing (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution)
    (g : Ctx → Option (TCtl × Nat))
    (k n : Nat) (R : Root) (u : CSys) (run : Run) (ix : List Nat) (L : List Ev) : Prop
    extends Footing code decl hw dom x k n R u run ix L where
  same : ∀ c, decl.outside c = false → threadOf c L = threadOf c (x.eventsTo n)
  along : ∀ c, decl.outside c = false → Along x code hw g k n u run c

/-- The answers that reach a context of the program are words with the label of their question, and none is drawn at
    random. -/
def Execution.Heeds (x : Execution) (decl : Decl) : Prop :=
  ∀ i c m, x.event i = some (.recv c m) → decl.outside c = false → m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64 ∧
    decl.random m.qid = []

/-- What the execution is to be: contexts of the program share its memory by plain accesses and locks, and outside
    parties act as B lets them, in a machine whose fresh memory is zero (row 31) and that may crash; the code is
    memory safe, confined and race free on A. Where there is an outside party, a revoke flushes its translations
    (row 21) and pages are not empty. -/
structure Several (code : Code) (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (x : Execution) : Prop where
  wf : x.WellFormed
  rt : Runtime x
  handoff : x.handoff = canonicalHandoff x.event
  dur : x.durRegion = none
  dom0 : x.domain0 = dom
  zero : hw.zeroesFresh = true
  pool : hw.pool = none
  pages : ∀ c, decl.outside c = true → hw.iommuFlushOnRevoke = true ∧ hw.pageWords ≠ 0
  plain : ∀ i e, x.event i = some e → e.Shared
  doing : ∀ i e, x.event i = some e → (e.idle = true ∧ e.ofHw = true) ∨ e = .crash ∨ e.ofHw = false
  crash : ∀ i, x.event i = some .crash → hw.crashes = true ∨ hw.stableHw = false
  own : ∀ i h ev a d, x.event i = some (.access h ev a d) → decl.outside ev.ctx = false → ev.order = .na
  foreign : ∀ i e, x.event i = some e → e.ofHw = false → decl.outside e.ctx = true →
    e.idle = false → Foreign x decl hw i e
  begun : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → decl.outside e.ctx = false →
    ∃ s c₀ d, s < i ∧ x.event s = some (.spawn c₀ e.ctx d) ∧ ¬ x.CrashBetween s i
  heeds : x.Heeds decl
  threaded : ∀ pc ins, code.instr pc = some ins → ins.Threaded
  safe : SafeOnA code decl hw dom
  free : NoRaceOnA code decl hw dom

theorem Ev.Shared.of (h : e.Shared) (hn : e ≠ .crash) : e.Of c ↔ e.ctx = c ∧ e.ofHw = false := by
  refine ⟨fun h1 => ?_, .inl⟩
  rcases h1 with h1 | h1 | h1
  · exact h1
  · exact absurd h1 hn
  · rw [h1] at h; exact h.elim

/-- What the run has at every index: nothing is revoked. -/
theorem Footing.revoked (H : Footing code decl hw dom x k₀ n R u run ix L) : u.ref.revoked = [] := by
  have h := revoked_none (fun _ _ => H.track.tracked) H.root.fallow.revoked run.length (Nat.le_refl _)
  rw [Before, List.take_length] at h
  rw [H.reached.ref]
  exact h

/-- An event that is more than time has its step in the run that goes on. -/
def Goes (n : Nat) (run run' : Run) (ix' : List Nat) (s : State) (e : Ev) : Prop :=
  e.idle = false → ∃ st ps, run' = run ++ st :: ps ∧ ix'[run.length]? = some n ∧ Does st e ∧ StepFits s st e

/-- An event that is no crash and leaves the context alone. -/
theorem Abeam.pass (hw : x.WellFormed) {s : ThreadStage} (A : Abeam x n u c s) (hn : x.event n ≠ some .crash)
    (h1 : u'.ctl c = u.ctl c) (h2 : u'.ref.ended c = u.ref.ended c) : Abeam x (n + 1) u' c s := by
  cases s with
  | run t =>
    refine ⟨h2.trans A.1, ?_, A.2.2⟩
    rw [h1]
    refine A.2.1.mono (Nat.le_succ n) fun k h3 h4 => ?_
    rw [x.log_get hw, Nat.le_antisymm (Nat.le_of_lt_succ h4) h3]
    exact hn
  | over => trivial

/-- A context goes on through an event of another. -/
theorem Along.pass (hw' : x.WellFormed) (A : Along x code hw g k₀ n u run c) (he : x.event n = some e) (hn : ¬ e.Of c)
    (h1 : u'.ctl c = u.ctl c) (h2 : u'.ref.ended c = u.ref.ended c) (l : Run) :
    Along x code hw g k₀ (n + 1) u' (run ++ l) c := by
  intro hm
  obtain ⟨s, as, evs, h3, h4, h5, h6, h7⟩ := A (Nat.le_of_succ_le hm)
  refine ⟨s, as, evs, h3.pass he hn, h4, h5, h6.pass hw' (fun h => hn (by rw [h] at he; cases he; exact .inr (.inl
    rfl))) h1 h2, h7.pass (fun h => ?_) l⟩
  obtain ⟨e', h8, h9⟩ := h.of
  cases he.symm.trans h8
  exact hn h9

/-- An event that is only time needs no step of A. -/
theorem Standing.idle (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hi : e.idle = true) (ht : ∀ c, decl.outside c = false → threadOf c [e] = [])
    (ha : ∀ c, e.Of c → decl.outside c = false → Along x code hw g k₀ (n + 1) u run c) :
    Standing code decl hw dom x g k₀ (n + 1) R u run ix L where
  base := H.base
  le := Nat.le_succ_of_le H.le
  up i h1 h2 h3 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h4 | rfl
    · exact H.up i h1 h4 h3
    · rcases h3 with h3 | h3 <;> (cases he.symm.trans h3; cases hi)
  root := H.root
  reached := H.reached
  track := H.track.skip he hi
  ordered a b e₁ e₂ l h0 hab hb h1 h2 h3 h4 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h5 | rfl
    · exact H.ordered a b e₁ e₂ l h0 hab h5 h1 h2 h3 h4
    · cases he.symm.trans h2
      cases e <;> first | exact h4.elim | cases hi
  even := H.even.idle he hi
  neat := H.neat.idle he hi
  hands := H.hands.idle he hi
  beyond := H.beyond.idle he hi
  answered c hc := (H.answered c hc).idle he hi fun m h => by
    have h1 := ht c hc
    rw [h, threadOf, List.filter_cons_of_pos (by exact Ev.inThread_iff.mpr ⟨rfl, .inr (.inr ⟨rfl, rfl⟩)⟩)] at h1
    cases h1
  made := H.made
  fits := H.fits
  lone := H.lone
  same c hc := by rw [H.same c hc, x.eventsTo_succ he, threadOf_append, ht c hc, List.append_nil]
  along c hc := by
    by_cases h : e.Of c
    · exact ha c h hc
    · exact List.append_nil run ▸ (H.along c hc).pass S.wf he h rfl rfl []

theorem none_mem {α : Type} {P : α → Prop} : ∀ a ∈ ([] : List α), P a := fun _ h => absurd h List.not_mem_nil

/-- Every control B may restart with is one A may restart with. -/
theorem ctl_of_restart {t : TCtl} (h : RestartTCtlOk code c t) (evs : List Ev) (τ : Nat) :
    ∃ l, (AdmissibleCtlOne code c l ∨ l = Ctl.init code c) ∧ CtlRel evs c τ l t ∧ t.owed = none := by
  rcases h with ⟨h1, h2, h3, h4⟩ | rfl
  · exact ⟨⟨code.entry c, t.reg, fun k => ⟨(t.cap k).base, (t.cap k).gen, (t.cap k).write⟩, fun _ => none,
      fun _ => 1 <<< 64, fun _ => 1 <<< 64, fun _ => 0, [], fun _ => false, fun _ => 0⟩, .inl ⟨rfl, fun r =>
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, (h2 r).2.2.2.2.2.1, (h2 r).2.2.2.2.2.2⟩, rfl⟩,
      ⟨h1.symm, rfl, funext fun r => (h2 r).1.symm, funext fun r => (h2 r).2.1.symm,
        funext fun r => (h2 r).2.2.1.symm, h3.symm, fun _ => rfl, fun m => .inl ⟨rfl, (h2 m).2.2.2.2.1⟩,
        funext fun r => (h2 r).2.2.2.1.symm⟩, h4⟩
  · exact ⟨_, .inr rfl, ctlRel_init _ code c τ, rfl⟩

/-- At a crash the run beside starts anew: every context of the program restarts in A as it does in B, and the first
    start stays as it was. -/
theorem Standing.crash (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (hm : ∀ c, n < x.goal (g c)) (he : x.event n = some .crash) :
    ∃ R', Standing code decl hw dom x g (n + 1) (n + 1) R' R'.sys [] [] (L ++ [.crash]) ∧ R'.ctl = R.ctl := by
  have h0 : ∀ c, ∃ l, (AdmissibleCtlOne code c l ∨ l = Ctl.init code c) ∧ (decl.outside c = false → ∀ v : CSys,
      v.ctl c = l → v.ref.ended c = false → Along x code hw g (n + 1) (n + 1) v [] c) := by
    intro c
    cases hc : decl.outside c with
    | true => exact ⟨_, .inr rfl, fun h => by cases h⟩
    | false =>
      obtain ⟨s, as, evs, h1, h2, h3, -⟩ := H.along c hc (Nat.le_of_lt (hm c))
      obtain ⟨rest, rfl, hl⟩ := h1.head (hm c) he (.inr (.inl rfl))
      obtain ⟨t', h4, h5⟩ : ∃ t', RestartTCtlOk code c t' ∧ Walks x code hw c ((g c).map Prod.fst) (.run t') rest := by
        rcases h3.strip (fun ⟨_, _, h⟩ => by cases h) (fun p hp => ⟨c, (h2 p hp).2⟩) with
          ⟨s', h4, h5⟩ | ⟨t, t₁, a₁, a₂, s', rfl, -, -, h4, h5⟩ <;>
        · rcases h4 with h4 | ⟨-, t', h4, rfl⟩
          · cases h4 with
            | crash _ t' h6 => exact ⟨t', h6.1, h5⟩
            | emit _ _ _ _ _ _ _ h6 => cases h6
          · exact ⟨t', h4, h5⟩
      obtain ⟨l, h6, h7, h8⟩ := ctl_of_restart h4 x.log (n + 1)
      exact ⟨l, h6, fun _ v h9 h10 _ => ⟨_, [], rest, hl, none_mem, h5, ⟨h10, by rw [h9]; exact h7,
        fun p h _ => by rw [h8] at h; cases h⟩, by
          show x.toil c (n + 1) (n + 1) + dueEvents t'.owed ≤ 0
          rw [toil_before (Nat.le_refl _), h8]
          exact Nat.le_refl 0⟩⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp h0
  obtain ⟨v, h1, h2, h3, h4⟩ := H.reached.crash H.root S.safe (fun _ _ => H.track.tracked) H.revoked H.even.dur
    (S.crash n he) fun c => (hf c).1
  refine ⟨_, ⟨⟨.inr ⟨n, rfl, he⟩, Nat.le_refl _, fun i h h' => absurd h' (Nat.not_lt.mpr h), h3, h4 ▸ .start _,
    .nil x _, fun a b e₁ e₂ l g0 hab hb g1 g2 g3 g4 => ?_, ?_, ?_, ?_, ?_, fun c hc => ?_, ?_, fun _ _ _ _ h =>
        (by cases h), fun _ _ _ h => (by cases h)⟩, fun c hc => ?_,
    fun c hc => (hf c).2 hc v (by rw [h2]) (by rw [h1]; rfl)⟩, rfl⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h5 | rfl
    · exact H.ordered a b e₁ e₂ l g0 hab h5 g1 g2 g3 g4
    · cases he.symm.trans g2
      exact g4.elim
  · show Even x (n + 1) (n + 1) v.ref
    rw [h1]
    exact H.even.crash he
  · show Hands decl.outside x (n + 1) v.ref
    rw [h1]
    exact .crash _ he
  · refine H.neat.succ he ?_ ?_ nofun
    · rintro _ _ _ _ ⟨_, _, _, _, _, _, _, h⟩
      cases h
    · rintro _ ⟨_, _, _, h⟩
      cases h
  · show Beyond decl hw x (n + 1) (n + 1) v.ref
    rw [h1]
    exact H.beyond.crash
  · show Answered x c (n + 1) v.ref
    rw [h1]
    exact .crash (.inl he) rfl rfl
  · show Made x v.ref
    rw [h1]
    exact .crash _
  · rw [threadOf_append, H.same c hc, x.eventsTo_succ he, threadOf_append]

end Gabbro.Core.Axiomatic
