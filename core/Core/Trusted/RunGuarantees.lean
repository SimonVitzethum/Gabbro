module

public import Core.Trusted.Reach
public import Core.Trusted.Properties2

/-
  The named guarantees of a whole run of the reference machine (`RunGuarantees`), which the goal states of
  every run of machine A of every accepted program. Race freedom in A orders the steps of a run by every
  synchronisation B knows (`StepHb`); the durable contents a crash may fall back to are read with it as well
  (`DurableImageStep`), so every order of the run's unordered steps is covered.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step writes the word `l`. -/
def Step.writesWord (l : Loc) : Step → Prop
  | .access _ _ ev _ _ => ev.kind.writes = true ∧ ev.loc = l
  | _ => False

/-- In the state `s` before it, the step sets the word `l` in memory and durable contents at once: an
    allocation of a cell covering it that does not keep its contents (`State.keeps`), an erasure of a cell
    covering it, or a fault of it. -/
def Step.setsWord (s : State) (l : Loc) : Step → Prop
  | .alloc c base size label kind _ _ _ exec => s.keeps c base size label kind exec = false ∧ base ≤ l ∧ l < base + size
  | .erase _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .fault l' _ => l' = l
  | _ => False

/-- In the state `s` before it, the step makes the word `l` durable: a persist of a cell covering it, or a
    write-back of the word by the cache. -/
def Step.persistsWord (s : State) (l : Loc) : Step → Prop
  | .persist _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .writeBack l' => l' = l
  | _ => False

/-- The value the step gives the word it updates. -/
def Step.updateValue : Step → Nat → Prop
  | .access _ _ ev _ _, v => ev.value = v
  | .alloc .., v => v = 0
  | .erase .., v => v = 0
  | .fault _ v', v => v' = v
  | _, _ => False

section
variable (init : State) (run : Run)

/-- Step `u` updates the word `l`. -/
def UpdatesStep (u : Nat) (l : Loc) : Prop :=
  ∃ r, run[u]? = some r ∧ (r.writesWord l ∨ r.setsWord (init.after (run.take u)) l)

/-- No crash lies strictly between the steps `a` and `b`. -/
def NoCrashStep (a b : Nat) : Prop := ∀ k, run[k]? = some .crash → a < k → k < b → False

/-- Step `p` makes the word `l` durable. -/
def PersistsStep (p : Nat) (l : Loc) : Prop :=
  ∃ r, run[p]? = some r ∧ r.persistsWord (init.after (run.take p)) l

/-- The update `u` of `l` may be durable at the crash `k`: it set the word with its durable contents, or a
    persist of the word that does not happen before it, with no crash between them, comes before `k`, or it is a
    write with no crash between it and `k`, which the cache may still write back as `k` strikes. A write lost at
    an earlier crash stays lost: a write-back before that crash is a step of its own (`Step.writeBack`). -/
def MayPersistStep (u : Nat) (l : Loc) (k : Nat) : Prop :=
  (∃ r, run[u]? = some r ∧ r.setsWord (init.after (run.take u)) l) ∨
  (∃ p, PersistsStep init run p l ∧ ¬ StepHb run p u ∧ p < k ∧ NoCrashStep run u p) ∨
  (∃ r, run[u]? = some r ∧ r.writesWord l ∧ NoCrashStep run u k)

/-- The update `u` of `l` is certainly durable at the crash `k`: it set the word with its durable contents,
    or a persist of the word after it in happens-before, with no crash between them, comes before `k`. -/
def MustPersistStep (u : Nat) (l : Loc) (k : Nat) : Prop :=
  (∃ r, run[u]? = some r ∧ r.setsWord (init.after (run.take u)) l) ∨
  ∃ p, PersistsStep init run p l ∧ StepHb run u p ∧ p < k ∧ NoCrashStep run u p

/-- `img` may be the durable contents at the crash `k`: the value of an update that may persist and that no
    certainly durable update replaced, the initial durable word where no update certainly persists, or the
    initial word itself where a persist or write-back before any update made it durable. -/
def DurableImageStep (k : Nat) (img : Loc → Nat) : Prop :=
  ∀ l, (∃ u r, run[u]? = some r ∧ UpdatesStep init run u l ∧ r.updateValue (img l) ∧ u < k ∧
          MayPersistStep init run u l k ∧
          ∀ u', UpdatesStep init run u' l → StepHb run u u' → u' < k → MustPersistStep init run u' l k → False) ∨
       (img l = init.durable l ∧ ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False) ∨
       (∃ p, PersistsStep init run p l ∧ p < k ∧
          (∀ c, c < p → run[c]? ≠ some .crash) ∧
          img l = init.word l ∧
          (∀ u, u < p → UpdatesStep init run u l → False) ∧
          ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False)

end

/-- Crash images: wherever a crash comes, every durable contents it may fall back to in any order of the
    run's unordered steps satisfies the declared recovery invariant. -/
def CrashImages (decl : Decl) (init : State) (run : Run) : Prop :=
  ∀ k, run[k]? = some .crash → ∀ img, DurableImageStep init run k img → decl.recover img = true


/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (decl : Decl) (init : State) (run : Run) (hw : Hw) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  leakFree : LeakFree init run
  noDownFlow : NoDownFlow init run
  cryptoHygienic : CryptoHygienic init run
  erasure : Erasure decl.outside init run
  confinement : Confinement init run
  lockDiscipline : LockDiscipline init run
  askProvenance : AskProvenance init run
  constTime : ConstTime decl.constDuration init run
  raceFree : RaceFree init run
  budgetsMet : BudgetsMet decl.budget init run
  required : Required init run
  crashConsistent : CrashConsistent decl init run
  crashImages : CrashImages decl init run
  clausesHold : ClausesHold init run
  boundsMet : BoundsMet decl init run
  faithful : Faithful init run
  outsideCleared : OutsideCleared decl hw init run

/-- The empty run keeps every guarantee whose budget is none: every conjunct quantifies over steps of the
    run, and there are none. Witness that the bundle `RunOk` and `CodeModel.AGuarantees` state is jointly
    satisfiable. -/
theorem emptyRun_guarantees {decl : Decl} {hw : Hw} {init : State}
    (hb : ∀ d, decl.budget d = none) : RunGuarantees decl init [] hw := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · unfold CryptoHygienic
    refine ⟨?_, ?_, ?_⟩
    · intro k st hk; cases hk
    · intro i j _ _ _ _ _ _ _ _ hi; cases hi
    · intro i j _ _ _ _ _ _ _ hi; cases hi
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j h
      rcases h with ⟨_,_,_,_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,hi,_⟩ | ⟨_,_,_,_,hi,_⟩ |
        ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,hi,_⟩ | ⟨_,_,_,_,_,hi,_⟩ |
        ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,_,hi,_⟩ <;> cases hi
    · intro i f c cap e hi; cases hi
    · intro i c d' z cz e hi; cases hi
    · intro w z c v ev a d cz e hi; cases hi
  · intro d b hb'; rw [hb d] at hb'; cases hb'
  · unfold Required
    refine ⟨?_, ?_⟩
    · intro k st hk; cases hk
    · intro i c p hi; cases hi
  · intro k st hk; cases hk
  · intro k hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk

/-- Every word of a cell not freed lies in no other such cell, in every state of the run. -/
def DisjointRun (init : State) (run : Run) : Prop :=
  ∀ n, n ≤ run.length → ∀ b b' cell cell', (init.after (run.take n)).cells b = some cell →
    (init.after (run.take n)).cells b' = some cell' → b ≠ b' → cell.state ≠ .freed → cell'.state ≠ .freed →
    b + cell.size ≤ b' ∨ b' + cell'.size ≤ b

/-- Of two acquisitions of one lock, the holder of the first releases it in between, or a crash lies between. -/
def LockExclusiveRun (run : Run) : Prop :=
  ∀ (i j : Nat) c c' l r r', i < j → run[i]? = some (Step.lockAcquire c l r) → run[j]? = some (Step.lockAcquire c' l r') →
    (∃ t : Nat, i < t ∧ t < j ∧ run[t]? = some (Step.lockRelease c l)) ∨ ∃ k : Nat, i < k ∧ k < j ∧ run[k]? = some Step.crash

/-- Every access goes, at or above the base of its cell, to a slot of its cell's layout with its type and width,
    and no write goes to executable memory; a free and an erasure go through a handle with the right to write. -/
def TypedRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
      cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ (ev.kind.writes = true → cell.exec = false)
  | .free _ via _ => via.write = true
  | .erase _ via => via.write = true
  | _ => True

/-- Every question is asked when it is not yet asked in this start. -/
def AskOnceRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .ask _ q => q ∉ s.asked
  | _ => True

/-- Every context is spawned when it is not yet started in this start. -/
def SpawnOnceRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .spawn _ c' _ => s.started c' = false
  | _ => True

/-- Every write stores data within the label of its cell. -/
def StoresWithinLabelRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ via ev _ _ => ev.kind.writes = true → Flows ev.label ((s.cells via.loc).elim 0 Cell.label)
  | _ => True

/-- Every share passes a usable handle of its context. -/
def SharesConfinedRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .share c _ cap => Usable s c cap
  | _ => True

/-- Every access that names a write it reads from names an earlier write to its address, with its value. -/
def ReadsFromRealRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ _ ev _ _ => ∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧
      w.loc = ev.loc ∧ (ev.kind = .read → ev.value = w.value)
  | _ => True

/-- The explicit forms in A of B's guarantees that A keeps as parts of others. -/
structure RunGuaranteesExtra (init : State) (run : Run) : Prop where
  disjoint : DisjointRun init run
  lockExclusive : LockExclusiveRun run
  typed : TypedRun init run
  askOnce : AskOnceRun init run
  spawnOnce : SpawnOnceRun init run
  storesWithinLabel : StoresWithinLabelRun init run
  sharesConfined : SharesConfinedRun init run
  readsFromReal : ReadsFromRealRun init run
end Gabbro.Core.Ref
