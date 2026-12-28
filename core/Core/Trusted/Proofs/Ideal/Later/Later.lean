module

public import Core.Trusted.Axiomatic.Thread

/-
  An execution of B that goes on after another: `Later x y` says that `y` has the events of `x`, the same order among
  them, and after them only ticks and touches. What a step of `x` reads (the record of the cells, the handles held, the
  domains, the locks, the words) is then the same in `y` (this file: what is read from the events alone).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What a context may add at the end without a trace for the others: a tick or a touch, as an executed instruction
    owes them, or a flush of a device's translations. -/
def Ev.owing : Ev → Bool
  | .tick .. => true
  | .touch .. => true
  | .flushDev .. => true
  | .alloc .. | .free .. | .access .. | .send .. | .recv .. | .grant .. | .quarantine .. | .endCtx .. | .spawn ..
  | .join .. | .switchDomain .. | .clockRead .. | .crypto .. | .wrap .. | .lockAcquire .. | .lockRelease ..
  | .ask .. | .protect .. | .ctEq .. | .fence .. | .revoke .. | .erase .. | .mark .. | .require .. | .persist ..
  | .crash | .crashWarm | .clause .. | .share .. | .fault .. | .lockWait .. | .spec .. | .noise .. | .writeBack ..
  | .glitch .. | .preempt .. | .allocFail .. | .devWrite .. | .drainDev .. | .clockJump ..
  | .resetDev .. | .allocFresh .. | .undRead .. | .undWrite .. | .undSet .. | .copyOut .. | .physObs .. | .restore
  | .undRegRead .. | .aliasPage .. | .physObsCF .. | .hwFlip .. | .fork | .glitchPc .. | .drainDevTo ..
  | .spawnFail .. => false

/-- An event no step of the program reads as its own: a tick, a touch, or a change of a timing cell from outside. -/
def Ev.aside : Ev → Bool
  | .noise .. => true
  | e => e.owing

theorem Ev.aside_of_owing {e : Ev} (h : e.owing = true) : e.aside = true := by
  cases e <;> first | exact h | cases h

/-- An event that is no tick, no touch, no flush and no noise. -/
class Kept (e : Ev) : Prop where
  out : e.aside = false

instance {a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {k} : Kept (.alloc a b c d e f g h i j k) := ⟨rfl⟩
instance {a} {b} {c} {d} {e} {f} {g} {h} {i} {j} {k} {l} : Kept (.allocFresh a b c d e f g h i j k l) := ⟨rfl⟩
instance {a} {b} {c} {d} : Kept (.free a b c d) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.quarantine a b c) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.revoke a b c) := ⟨rfl⟩
instance {a} {b} {c} {d} {e} : Kept (.grant a b c d e) := ⟨rfl⟩
instance {a} {b} {c} {d} : Kept (.share a b c d) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.protect a b c) := ⟨rfl⟩
instance {a} {b} : Kept (.endCtx a b) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.switchDomain a b c) := ⟨rfl⟩
instance : Kept (.crash) := ⟨rfl⟩
instance : Kept (.crashWarm) := ⟨rfl⟩
instance {a} : Kept (.resetDev a) := ⟨rfl⟩
instance {a} {b} {c} {d} : Kept (.preempt a b c d) := ⟨rfl⟩
instance {a} {b} : Kept (.devWrite a b) := ⟨rfl⟩
instance {a} : Kept (.drainDev a) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.drainDevTo a b c) := ⟨rfl⟩
instance {a} {b} {c} {d} : Kept (.access a b c d) := ⟨rfl⟩
instance {a} {b} : Kept (.undWrite a b) := ⟨rfl⟩
instance {a} {b} : Kept (.erase a b) := ⟨rfl⟩
instance {a} {b} : Kept (.fault a b) := ⟨rfl⟩
instance {a} {b} : Kept (.persist a b) := ⟨rfl⟩
instance {a} : Kept (.writeBack a) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.spawn a b c) := ⟨rfl⟩
instance {a} {b} : Kept (.recv a b) := ⟨rfl⟩
instance {a} {b} : Kept (.ask a b) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.lockAcquire a b c) := ⟨rfl⟩
instance {a} {b} : Kept (.lockRelease a b) := ⟨rfl⟩
instance {a} {b} : Kept (.lockWait a b) := ⟨rfl⟩
instance {a} {b} : Kept (.join a b) := ⟨rfl⟩
instance {a} {b} : Kept (.undRead a b) := ⟨rfl⟩
instance {a} {b} {c} {d} {e} {f} : Kept (.undSet a b c d e f) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.undRegRead a b c) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.aliasPage a b c) := ⟨rfl⟩
instance {a} {b} : Kept (.copyOut a b) := ⟨rfl⟩
instance {a} {b} : Kept (.physObs a b) := ⟨rfl⟩
instance {a} {b} {c} : Kept (.physObsCF a b c) := ⟨rfl⟩
instance : Kept (.restore) := ⟨rfl⟩
instance : Kept (.fork) := ⟨rfl⟩
instance {a} {b} : Kept (.hwFlip a b) := ⟨rfl⟩
instance {a} {b} : Kept (.clockJump a b) := ⟨rfl⟩

/-- The index `j'` of `y` stands where `j` stands in `x`: the same index below the end of `x`, and past the end an
    index with the same events of `x` before it. -/
structure At (x y : Execution) (j j' : Nat) : Prop where
  same : j < x.size → j' = j
  past : x.size ≤ j → x.size ≤ j'
  hb : ∀ i, i < x.size → (Hb y i j' ↔ Hb x i j)
  po : ∀ i, i < x.size → (y.po i j' ↔ x.po i j)

/-- `y` has the events of `x`, and after them only ticks, touches and noise. -/
structure After (x y : Execution) : Prop where
  img0 : y.img0 = x.img0
  ua0 : y.ua0 = x.ua0
  domain0 : y.domain0 = x.domain0
  durRegion : y.durRegion = x.durRegion
  event : ∀ k, k < x.size → y.event k = x.event k
  none : ∀ k, x.size ≤ k → x.event k = none
  free : ∀ k, y.free k = Option.none
  new : ∀ k e, x.size ≤ k → y.event k = some e → e.aside = true

/-- `y` goes on after `x` with ticks, touches and noise only, with the same order among the events of `x`. -/
structure Later (x y : Execution) : Prop extends After x y where
  late : ∀ j, ∃ j', At x y j j'
  at_ : ∀ j, j < x.size → At x y j j
  forward : ∀ i j, Hb y i j → i < j

theorem filterMap_agree {α β : Type} {f g : α → Option β} {l : List α} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
        ih fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem foldl_agree {α β : Type} {f g : α → β → α} {l : List β} (h : ∀ a, ∀ b ∈ l, f a b = g a b) (a : α) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
      rw [List.foldl_cons, List.foldl_cons, h a b List.mem_cons_self,
        ih fun a b hb => h a b (List.mem_cons_of_mem _ hb)]

namespace After

variable {x y : Execution} (L : After x y)
include L

theorem lt {k : Nat} {e : Ev} (h : x.event k = some e) : k < x.size := by
  by_contra h1
  rw [L.none k (Nat.le_of_not_lt h1)] at h
  cases h

theorem cases (k : Nat) :
    y.event k = x.event k ∨ (x.event k = .none ∧ ∃ e, y.event k = some e ∧ e.aside = true) := by
  by_cases h : k < x.size
  · exact Or.inl (L.event k h)
  · have h1 := L.none k (Nat.le_of_not_lt h)
    cases h2 : y.event k with
    | none => exact Or.inl h1.symm
    | some e => exact Or.inr ⟨h1, e, rfl, L.new k e (Nat.le_of_not_lt h) h2⟩

/-- An event that is no tick and no touch stands in both at the same index. -/
theorem ev {k : Nat} {e : Ev} [he : Kept e] : y.event k = some e ↔ x.event k = some e := by
  rcases L.cases k with h | ⟨h, e', h', he'⟩
  · rw [h]
  · rw [h, h']
    constructor
    · intro h1
      cases h1
      rw [he.out] at he'
      cases he'
    · intro h1; cases h1

/-- Before the new events stand the same flushes. -/
theorem unflushed {r i c l g : Nat} (hi : i ≤ x.size) : (∀ f, r < f → f < i → ¬ y.event f = some (.flushDev c l g)) ↔
    ∀ f, r < f → f < i → ¬ x.event f = some (.flushDev c l g) := by
  refine ⟨fun h f h1 h2 => ?_, fun h f h1 h2 => ?_⟩
  · rw [← L.event f (Nat.lt_of_lt_of_le h2 hi)]; exact h f h1 h2
  · rw [L.event f (Nat.lt_of_lt_of_le h2 hi)]; exact h f h1 h2

theorem old {k : Nat} {e : Ev} (h : x.event k = some e) : y.event k = some e := by rw [L.event k (L.lt h)]; exact h

/-- A record kept event by event, on which ticks and touches leave no mark, is the same in both. -/
theorem record {α : Type} (f : Nat → Option Ev → α → α)
    (hf : ∀ k a e, e.aside = true → f k (some e) a = f k .none a) (k : Nat) (a : α) :
    f k (y.event k) a = f k (x.event k) a := by
  rcases L.cases k with h | ⟨h, e, h', he⟩
  · rw [h]
  · rw [h, h', hf k a e he]

theorem cellsAt : y.cellsAt = x.cellsAt := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
      funext b
      change Execution.cellsStep (y.event i) (y.cellsAt i) b = Execution.cellsStep (x.event i) (x.cellsAt i) b
      rw [ih]
      exact L.record (fun _ e a => Execution.cellsStep e a) (fun k a e he => by cases e <;> first | rfl | cases he) i _
        ▸ rfl

theorem shapeAt : y.shapeAt = x.shapeAt := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
      rcases L.cases i with h | ⟨h, e, h', he⟩
      · simp only [Execution.shapeAt, h, ih]
      · cases e <;> first | (cases he; done) | (rw [Execution.shapeAt, Execution.shapeAt, h, h', ih])

theorem youngest (b : Nat) : y.youngestAllocLabel b = x.youngestAllocLabel b := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
      rcases L.cases i with h | ⟨h, e, h', he⟩
      · simp only [Execution.youngestAllocLabel, h, ih]
      · cases e <;> first | (cases he; done) | (rw [Execution.youngestAllocLabel, Execution.youngestAllocLabel, h, h',
            ih])

/-- A fold over the first events, on which ticks and touches leave no mark, is the same in both. -/
theorem fold {α : Type} (f : α → Ev → α) (hf : ∀ a e, e.aside = true → f a e = a) (a : α) (n : Nat) :
    ((List.range n).filterMap y.event).foldl f a = ((List.range n).filterMap x.event).foldl f a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.filterMap_append, List.filterMap_append, List.foldl_append, List.foldl_append, ih]
      rcases L.cases n with h | ⟨h, e, h', he⟩
      · simp only [List.filterMap_cons, List.filterMap_nil, h]
      · simp only [List.filterMap_cons, List.filterMap_nil, h, h', List.foldl_cons, List.foldl_nil, hf _ e he]

theorem heldList : y.heldList = x.heldList := by
  funext c n
  exact congrArg Prod.snd (L.fold (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e))
    (fun a e he => by cases e <;> first | rfl | cases he) ([0], []) n)

theorem cellBases (t : TCtl) : t.cellBases y = t.cellBases x := by
  funext i ins
  cases ins <;> simp only [TCtl.cellBases, L.cellsAt, L.heldList]

/-- What an instruction shows the hardware is the same in both. -/
theorem view (t : TCtl) : t.view y = t.view x := by
  funext i ins
  simp only [TCtl.view, L.cellBases]

theorem touchOf (t : TCtl) : t.touchOf y = t.touchOf x := by
  funext i t' ins
  simp only [TCtl.touchOf, L.cellBases]

theorem locksAt : y.locksAt = x.locksAt := by
  funext n
  exact L.fold lockStep (fun a e he => by cases e <;> first | rfl | cases he) _ n

theorem ticketsAt : y.ticketsAt = x.ticketsAt := by
  funext n
  exact L.fold ticketStep (fun a e he => by cases e <;> first | rfl | cases he) _ n

theorem identAlive : Axiomatic.identAlive y.event = Axiomatic.identAlive x.event := by
  have h1 : identStep y.event = identStep x.event := by
    funext l h e w s k
    rcases L.cases k with h1 | ⟨h1, e', h', he⟩
    · simp only [identStep, h1]
    · cases e' <;> first | (cases he; done) | (rw [identStep, identStep, h1, h'])
  funext l h e w u
  rw [Axiomatic.identAlive, Axiomatic.identAlive, identState, identState, h1]

theorem newest : newestDevWriteAt y.event = newestDevWriteAt x.event := by
  funext l w u h e
  simp only [newestDevWriteAt, L.ev, L.identAlive, ne_eq]

theorem pending : pendingDevWriteAt y.event = pendingDevWriteAt x.event := by
  funext l w u h e
  simp only [pendingDevWriteAt, L.ev, L.identAlive, ne_eq]

theorem created : y.Created = x.Created := by
  funext a b s g o l k p
  simp only [Execution.Created, L.ev]

theorem frees : y.Frees = x.Frees := by
  funext f b g
  simp only [Execution.Frees, L.ev]

theorem ends_ : y.Ends = x.Ends := by
  funext f b g
  simp only [Execution.Ends, Execution.RevokedBefore, L.ev]

theorem endedBefore : y.EndedBefore = x.EndedBefore := by
  funext b g i
  simp only [Execution.EndedBefore, L.ends_]

theorem losesSelf : y.LosesSelf = x.LosesSelf := by
  funext c h l
  simp only [Execution.LosesSelf, L.ev]

theorem loses : y.Loses = x.Loses := by
  funext c h l
  simp only [Execution.Loses, L.ev]

theorem gives : y.Gives = x.Gives := by
  funext c h l
  simp only [Execution.Gives, L.ev]

theorem covers : y.Covers = x.Covers := by
  funext h l
  simp only [Execution.Covers, L.created]

theorem keepsAt : y.KeepsAt = x.KeepsAt := by
  funext u
  simp only [Execution.KeepsAt, L.ev, L.durRegion, ne_eq]

theorem writesAt : y.WritesAt = x.WritesAt := by
  funext i l
  simp only [Execution.WritesAt, L.ev, L.newest, L.pending]

theorem zeroes : y.Zeroes = x.Zeroes := by
  funext u l
  simp only [Execution.Zeroes, L.ev, L.keepsAt, L.covers]

theorem freshAt : y.FreshAt = x.FreshAt := by
  funext u l
  simp only [Execution.FreshAt, L.ev, L.keepsAt]

theorem resetsAt : y.ResetsAt = x.ResetsAt := by
  funext u l
  simp only [Execution.ResetsAt, L.ev, ne_eq]

theorem faults : y.Faults = x.Faults := by
  funext u l v
  simp only [Execution.Faults, L.ev]

theorem updates : y.Updates = x.Updates := by
  funext u l
  simp only [Execution.Updates, L.writesAt, L.zeroes, L.freshAt, L.resetsAt, L.faults]

theorem updateValue : y.UpdateValue = x.UpdateValue := by
  funext u l v
  simp only [Execution.UpdateValue, L.ev, L.resetsAt, L.faults, L.newest, L.pending]

theorem persists : y.Persists = x.Persists := by
  funext u l
  simp only [Execution.Persists, L.ev, L.covers]

theorem startedAt : y.StartedAt = x.StartedAt := by
  funext c i
  simp only [Execution.StartedAt, L.ev, ne_eq]

theorem wholeAt : y.WholeAt = x.WholeAt := by
  funext u
  simp only [Execution.WholeAt, L.ev]

theorem meets : y.Meets = x.Meets := by
  funext u p
  simp only [Execution.Meets, L.ev]

theorem deviceAt : DeviceAt y.event = DeviceAt x.event := by
  funext i h
  simp only [DeviceAt, L.ev]

theorem freshIn : y.FreshIn = x.FreshIn := by
  funext i l
  simp only [Execution.FreshIn, L.ev, L.freshAt, L.updates, L.identAlive, L.wholeAt, ne_eq]

theorem seedVal : y.seedVal = x.seedVal := by
  funext l
  simp only [Execution.seedVal, L.durRegion, L.img0]

theorem wordLabel : y.wordLabel = x.wordLabel := by
  funext i l lb
  rw [Execution.wordLabel, Execution.wordLabel]
  by_cases h : x.FreshIn i l
  · rw [if_pos h, if_pos (by rw [L.freshIn]; exact h)]
  · rw [if_neg h, if_neg (by rw [L.freshIn]; exact h)]

theorem cellLabel : y.CellLabel = x.CellLabel := by
  funext i h lb
  simp only [Execution.CellLabel, L.created, L.cellsAt]

theorem createdLabelAt : y.createdLabelAt = x.createdLabelAt := by
  funext h n
  simp only [Execution.createdLabelAt, L.cellsAt, L.youngest]

theorem readValue : ReadValue y = ReadValue x := by
  funext l rf v
  cases rf <;> simp only [ReadValue, L.seedVal, L.updateValue]

end After

end Gabbro.Core.Axiomatic
