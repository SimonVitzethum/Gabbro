module

public import Core.Trusted.Ref.Reach
public import Core.Trusted.Properties2

/- The named guarantees of a whole run of the reference machine (`RunGuarantees`), which the goal states of every run of
machine A of every accepted program. Race
   freedom in A orders the steps of a run by every synchronisation B knows (`StepHb`); the durable contents a crash may
   fall back to are read with it as well
   (`DurableImageStep`), so every order of the run's unordered steps is covered. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step writes the word `l`. -/
def Step.writesWord (l : Loc) : Step → Prop
  | .access _ _ ev _ _ => ev.kind.writes = true ∧ ev.loc = l
  | .drainDev l' => l' = l
  | .drainDevTo _ _ ev _ => ev.loc = l
  | .undWrite l' _ => l' = l
  | _ => False

/-- In the state `s` before it, the step sets the word `l` in memory and durable contents at once: an allocation of a
cell covering it that does not keep its
    contents (`State.keeps`), an erasure of a cell covering it, a fault of it, an unzeroed creation of a
    cell covering it that does not keep its contents, or a partial reset of the device whose cell covers it. -/
def Step.setsWord (s : State) (l : Loc) : Step → Prop
  | .alloc c base size label kind _ _ _ exec _ => s.keeps c base size label kind exec = false ∧
    base ≤ l ∧ l < base + size
  | .allocFresh c base size label kind _ _ _ exec _ _ => s.keeps c base size label kind exec = false ∧
    base ≤ l ∧ l < base + size
  | .erase _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .fault l' _ => l' = l
  | .resetDev d => ∃ b cell, s.cells b = some cell ∧ s.creator b cell.gen = d ∧ b ≤ l ∧ l < b + cell.size
  | .undWrite l' _ => l' = l
  | _ => False

/-- In the state `s` before it, the step makes the word `l` durable: a persist of a cell covering it, or a write-back of
the word by the cache. -/
def Step.persistsWord (s : State) (l : Loc) : Step → Prop
  | .persist _ via => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ l ∧ l < via.loc + cell.size
  | .writeBack l' => l' = l
  | _ => False

/-- The value the step, taken in state `s`, gives the word `l` it updates: a fresh creation the raw content of `l`, a
    drain gives the pending device write it makes visible, or the word it leaves unchanged when none waits. -/
def Step.updateValue (s : State) (l : Loc) : Step → Nat → Prop
  | .access _ _ ev _ _, v => ev.value = v
  | .alloc .., v => v = 0
  | .allocFresh _ base size _ _ _ _ _ _ _ content, v =>
    base ≤ l ∧ l < base + size ∧ content l = v
  | .erase .., v => v = 0
  | .resetDev _, v => v = 0
  | .fault _ v', v => v' = v
  | .drainDev m, v => ((s.devPending.find? (fun p => p.2.2.loc = m)).elim (s.word m)
      (fun p => p.2.2.value)) = v
  | .drainDevTo _ _ _ v', v => v' = v
  | .undWrite _ v', v => v' = v
  | _, _ => False

section
variable (init : State) (run : Run)

/-- Step `u` updates the word `l`. -/
def UpdatesStep (u : Nat) (l : Loc) : Prop :=
  ∃ r, run[u]? = some r ∧ (r.writesWord l ∨ r.setsWord (init.after (run.take u)) l)

/-- No crash lies strictly between the steps `a` and `b`. -/
def NoCrashStep (a b : Nat) : Prop := ∀ k, (run[k]? = some .crash ∨ run[k]? = some .crashWarm) → a < k → k < b → False

/-- Step `p` makes the word `l` durable. -/
def PersistsStep (p : Nat) (l : Loc) : Prop :=
  ∃ r, run[p]? = some r ∧ r.persistsWord (init.after (run.take p)) l

/-- The update `u` of `l` may be durable at the crash `k`: it set the word with its durable contents, or a persist of
    the word after it (`u < p`) that does not happen before it, with no crash between them, comes before `k`, or it is a
    write with no crash between it and `k`, which the cache may still write back as `k` strikes, or a persist after it
    in happens-before, with no crash between them, comes before `k`, so durable contents it made survive every later
    crash. A write lost at an earlier crash stays lost: a write-back before that crash is a step of its own. -/
def MayPersistStep (u : Nat) (l : Loc) (k : Nat) : Prop :=
  (∃ r, run[u]? = some r ∧ r.setsWord (init.after (run.take u)) l) ∨
  (∃ p, PersistsStep init run p l ∧ ¬ StepHb run p u ∧ p < k ∧ NoCrashStep run u p ∧ u < p) ∨
  (∃ r, run[u]? = some r ∧ r.writesWord l ∧ NoCrashStep run u k) ∨
  (∃ p, PersistsStep init run p l ∧ StepHb run u p ∧ p < k ∧ NoCrashStep run u p)

/-- The update `u` of `l` is certainly durable at the crash `k`: a persist of the word after it in happens-before, with
no crash between them, comes before `k`. A word-setting step (an allocation's zeroing, an erasure, a fault) is not
certainly durable: a crash inside the multiword step may leave this word at its earlier durable value while a neighbour
already holds the new one. -/
def MustPersistStep (u : Nat) (l : Loc) (k : Nat) : Prop :=
  ∃ p, PersistsStep init run p l ∧ StepHb run u p ∧ p < k ∧ NoCrashStep run u p

/-- `img` may be the durable contents at the crash `k`: the value of an update that may persist and that no certainly
durable update replaced, the initial durable word where no update certainly persists, or the initial word itself where a
persist or write-back before any update made it durable (no crash or warm restart before it). Without word atomicity
(`atomic = false`, no row 11) a word may be torn byte-wise between initial contents and values of updates that may
persist, except across a certainly durable update *of the word* (replaced only by updates that do not happen-before it;
on A and on B only `setsWord` MustPersist updates block torn sources, so A and B admit the same torn images). Torn
sources are updates before the crash (`u' < k`, as Hb on B). -/
def DurableImageStep (k : Nat) (img : Loc → Nat) (atomic : Bool) : Prop :=
  match atomic with
  | true => ∀ l, (∃ u r, run[u]? = some r ∧ UpdatesStep init run u l ∧
            r.updateValue (init.after (run.take u)) l (img l) ∧ u < k ∧
            MayPersistStep init run u l k ∧
            ∀ u', UpdatesStep init run u' l → StepHb run u u' → u' < k → MustPersistStep init run u' l k → False) ∨
         (img l = init.durable l ∧ ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False) ∨
         (∃ p, PersistsStep init run p l ∧ p < k ∧
            (∀ c, c < p → run[c]? ≠ some .crash ∧ run[c]? ≠ some .crashWarm) ∧
            img l = init.word l ∧
            (∀ u, UpdatesStep init run u l → StepHb run u p → False) ∧
            ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False)
  | false => ∀ l, (∃ u r, run[u]? = some r ∧ UpdatesStep init run u l ∧ u < k ∧
            MayPersistStep init run u l k ∧
            TornOf (fun a => (a = init.durable l ∨ a = init.word l ∨
              ∃ u' r', run[u']? = some r' ∧ UpdatesStep init run u' l ∧ u' < k ∧
                MayPersistStep init run u' l k ∧
                r'.updateValue (init.after (run.take u')) l a) ∧
              ∀ us rs vs, run[us]? = some rs → rs.setsWord (init.after (run.take us)) l →
                MustPersistStep init run us l k →
                rs.updateValue (init.after (run.take us)) l vs → a = vs ∨
                ∃ u' r', run[u']? = some r' ∧ UpdatesStep init run u' l ∧ u' < k ∧
                  MayPersistStep init run u' l k ∧
                  r'.updateValue (init.after (run.take u')) l a ∧ ¬ StepHb run u' us) (img l)) ∨
         (TornOf (fun a => a = init.durable l) (img l) ∧
            ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False) ∨
         (∃ p, PersistsStep init run p l ∧ p < k ∧
            (∀ c, c < p → run[c]? ≠ some .crash ∧ run[c]? ≠ some .crashWarm) ∧
            TornOf (fun a => a = init.durable l ∨ a = init.word l) (img l) ∧
            (∀ u, UpdatesStep init run u l → StepHb run u p → False) ∧
            ∀ u, UpdatesStep init run u l → u < k → MustPersistStep init run u l k → False)

end

/-- Crash images: wherever a crash comes, every durable contents it may fall back to in any order of the run's unordered
steps satisfies the declared recovery invariant. -/
def CrashImages (decl : Decl) (init : State) (run : Run) (atomic : Bool) : Prop :=
  ∀ k, (run[k]? = some .crash ∨ run[k]? = some .crashWarm) → ∀ img,
    DurableImageStep init run k img atomic → decl.recover img = true

/-- The guarantees of a run, as the named properties of `Properties` and `Properties2`. -/
structure RunGuarantees (decl : Decl) (init : State) (run : Run) (hw : Hw) : Prop where
  memorySafe : MemorySafe init run
  toctouFree : ToctouFree init run
  leakFree : LeakFree init run
  noDownFlow : NoDownFlow decl.channelLevel init run
  cryptoHygienic : CryptoHygienic init run
  erasure : Erasure decl.outside init run
  confinement : Confinement init run
  lockDiscipline : LockDiscipline init run
  askProvenance : AskProvenance init run
  constTime : ConstTime decl.constDuration init run
  raceFree : RaceFree init run
  budgetsMet : BudgetsMet decl.budget init run
  required : Required init run
  crashConsistent : CrashConsistent decl init run hw.persistAtomic8
  crashImages : CrashImages decl init run hw.persistAtomic8
  clausesHold : ClausesHold init run
  boundsMet : BoundsMet decl init run
  faithful : hw.dmaCoherent = true → Faithful init run
  outsideCleared : OutsideCleared decl hw init run

/-- Every recorded cell has positive size within the address word, and every word of a cell not freed lies
    in no other such cell, in every state of the run. -/
def DisjointRun (init : State) (run : Run) : Prop :=
  (∀ n, n ≤ run.length → ∀ b cell, (init.after (run.take n)).cells b = some cell →
    0 < cell.size ∧ b + cell.size ≤ 2 ^ 64) ∧
  ∀ n, n ≤ run.length → ∀ b b' cell cell', (init.after (run.take n)).cells b = some cell →
    (init.after (run.take n)).cells b' = some cell' → b ≠ b' → cell.state ≠ .freed → cell'.state ≠ .freed →
    b + cell.size ≤ b' ∨ b' + cell'.size ≤ b

/-- Of two acquisitions of one lock, the holder of the first releases it in between, or a crash lies between. -/
def LockExclusiveRun (run : Run) : Prop :=
  ∀ (i j : Nat) c c' l r r', i < j → run[i]? = some (Step.lockAcquire c l r) → run[j]? = some (Step.lockAcquire c' l r')
    →
    (∃ t : Nat, i < t ∧ t < j ∧ run[t]? = some (Step.lockRelease c l)) ∨ ∃ k : Nat, i < k ∧ k < j ∧
      (run[k]? = some Step.crash ∨ run[k]? = some Step.crashWarm)

/-- Every access goes, at or above the base of its cell, to a slot of its cell's layout with its type and width, and no
write goes to executable memory; a free one goes through a handle with the write right or by the cell's creator, an
    erase one with the write right. An access covers bytes of the slot hardware accesses at once. -/
def TypedRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ via ev _ _ => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
      cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
      (ev.kind.writes = true ∨ ev.exch.isSome = true → cell.exec = false) ∧
      0 < ev.width ∧ ev.loc - via.loc + ev.width ≤ cell.size ∧
      (∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)) ∧ ev.part.Ok
  | .devWrite _ via ev => ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧
      cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ (ev.kind.writes = true → cell.exec = false) ∧
      0 < ev.width ∧ ev.loc - via.loc + ev.width ≤ cell.size ∧
      ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)
  | .free c via _ _ => via.write = true ∨ s.creator via.loc via.gen = c
  | .erase _ via => via.write = true
  /- Rows 24-26: an undeclared register read goes through no handle of a live cell: never typed. -/
  | .undRegRead .. => False
  | .aliasPage .. => False
  | .physObsCF .. => False
  | .hwFlip .. => False
  | _ => True

/-- Every question is asked only when no question of the same context to the same question is still
    unanswered in this start. -/
def AskOnceRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .ask c q => s.askedBy.count (c, q) ≤ s.received.countP (fun p => p.1 == c && p.2.qid == q)
  | _ => True

/-- Every context is spawned when it is not yet started in this start. -/
def SpawnOnceRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .spawn _ c' _ => s.started c' = false
  | _ => True

/-- Every write stores data within the label of its cell. -/
def StoresWithinLabelRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ via ev _ _ => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | .devWrite _ via ev => ev.kind.writes = true → Flows ev.label (cellLabel s via)
  | _ => True

/-- Every share passes a usable handle of its context. -/
def SharesConfinedRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .share c _ cap _ => Usable s c cap
  | _ => True

/-- Every access that names a write it reads from names an earlier write to a byte of it, with its value. -/
def ReadsFromRealRun (init : State) (run : Run) : Prop := AllSteps init run fun s r => match r with
  | .access _ _ ev _ _ => ∀ i, ev.rf = some i → ∃ w, s.events[i]? = some w ∧ w.kind.writes = true ∧
      w.loc = ev.loc ∧ w.part.meets ev.part = true ∧ (ev.kind = .read → ev.value = ev.part.keep w.value)
  | _ => True

/-- The words over which a declared device talks to the program are device memory: every cell it accesses with a
    device fence. And no context of the program does a read-modify-write on device memory, which means nothing there in
    general; a device takes a word of its own registers at once. An outside party does what it likes. -/
def RegistersKept (device outside : Ctx → Bool) (init : State) (run : Run) : Prop := AllSteps init run fun s r => match
    r with
  | .access c via ev _ _ =>
      (device c = true → ev.order = .beforeDevice ∨ ev.order = .afterDevice →
        ∃ cell, s.cells via.loc = some cell ∧ cell.kind = .device) ∧
      (device c = false → outside c = false → ev.kind = .rmw ∨ ev.exch.isSome = true →
        ∀ cell, s.cells via.loc = some cell → cell.kind ≠ .device)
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
