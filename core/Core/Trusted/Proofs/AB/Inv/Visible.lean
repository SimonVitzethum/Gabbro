module

public import Core.Trusted.Proofs.AB.Inv.Snoc
public import Core.Trusted.Proofs.AB.Inv.Queue.Snoc2
public import Core.Trusted.Proofs.AB.Inv.Queue.QueueOf
public import Core.Trusted.Reading
public import Core.Trusted.Proofs.Memory.Bytes

/-
  How the update a read sees moves when an event is appended to the events read so far: an event that neither
  updates, persists nor crashes leaves it; an update of a word becomes the update it sees; a persist of a word
  makes the update it sees durable; a crash makes the durable update the one it sees. The value of a word in A
  and of its durable contents follow these updates (`VisInv`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dur : Option (Nat × Nat)} {p : Bytes}

/-- The value the update at the index gives its word `l`: the value of a write or a fault, the free
    contents of a fresh allocation at `l`; zero for none, an allocation, an erasure or a partial reset. -/
def valueIn (l : Nat) (evs : List Ev) : Option Nat → Nat
  | some u => match evs[u]? with
    | some (.access _ e _ _) => e.value
    | some (.devWrite _ e) => e.value
    | some (.fault _ v) => v
    | some (.allocFresh _ _ _ _ _ _ _ _ _ _ _ content) => content l
    | some (.drainDev l') => ((lastWhere u (fun k => match evs[k]? with
        | some (.devWrite h e) => e.kind.writes && decide (e.loc = l') &&
            ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt evs h e k k'))
        | _ => false)).bind fun k => match evs[k]? with
        | some (.devWrite _ e) => some e.value
        | _ => none).getD 0
    | some (.drainDevTo _ _ v) => v
    | _ => 0
  | none => 0

/-- The label, owner and kind A records for a cell, as B reads them. -/
def cellKey (cell : Cell) : Nat × Nat × CellKind := (cell.label, cell.owner, toCellKind cell.kind cell.exec)

/-- The bytes `p` of the word `l` hold what the update a read of them sees left there, and so do their durable
    contents. -/
def Shown (s : State) (dur : Option (Nat × Nat)) (evs : List Ev) (l : Loc) (p : Bytes) : Prop :=
  p.keep (s.word l) = p.keep (valueIn l evs (visibleUpdate dur evs l p)) ∧
    p.keep (s.durable l) = p.keep (valueIn l evs (durableUpdate dur evs l p))

/-- Every word of A holds the value of the update it sees, and its durable contents the value of its durable
    update, under the durable region of A, and so do some bytes of it with the update a read of them sees; and the
    cell A records at each base has the label of the last cell the events created there. -/
structure VisInv (s : State) (evs : List Ev) : Prop where
  word : ∀ l, s.word l = valueIn l evs (visibleUpdate s.durRegion evs l)
  durable : ∀ l, s.durable l = valueIn l evs (durableUpdate s.durRegion evs l)
  labels : ∀ b, (s.cells b).map cellKey = lastKeyAt evs b evs.length
  creator : ∀ b, (s.cells b).map (fun cell => (s.creator b cell.gen, cell.size)) =
    lastCreationAt evs b evs.length
  queue : s.devPending.map (fun p => (p.2.1, p.2.2)) = queueOf evs
  parts : ∀ l (p : Bytes), Shown s s.durRegion evs l p

/-- What a whole word shows. -/
theorem Shown.whole {s : State} {dur : Option (Nat × Nat)} {evs : List Ev} {l : Loc} (h : Shown s dur evs l {}) :
    s.word l = valueIn l evs (visibleUpdate dur evs l) ∧ s.durable l = valueIn l evs (durableUpdate dur evs l) := by
  unfold Shown at h
  rwa [Bytes.keep_whole, Bytes.keep_whole, Bytes.keep_whole, Bytes.keep_whole] at h

theorem visibleUpdate_lt {evs : List Ev} {l : Loc} {u : Nat}
    (h : visibleUpdate dur evs l p = some u) : u < evs.length :=
  (lastWhere_some h).1

theorem durableUpdate_lt {evs : List Ev} {l : Loc} {u : Nat}
    (h : durableUpdate dur evs l p = some u) : u < evs.length :=
  (lastWhere_some h).1

/-- A new event that creates no cell creates no durable cell again. -/
theorem keepsIn_last_of {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} (h : allocExtent (some e) = none) :
    keepsIn dur (evs ++ [e]) evs.length = false := by
  rcases dur with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b (evs ++ [e])[evs.length]? && decide (allocExtent (evs ++ [e])[evs.length]? = some n) &&
        keyFlowsInto (lastKeyAt (evs ++ [e]) b evs.length) (allocKey (evs ++ [e])[evs.length]?)) = false
    rw [get_snoc_eq, h, decide_eq_false (fun (h : (none : Option Nat) = some n) => Option.some_ne_none n h.symm),
      Bool.and_false, Bool.false_and]

/-- The label of the last cell created at `b` after a new event. -/
theorem lastKeyAt_last (evs : List Ev) (e : Ev) (b : Nat) :
    lastKeyAt (evs ++ [e]) b (evs.length + 1) =
      if allocAt b (some e) = true then allocKey (some e) else lastKeyAt evs b evs.length := by
  show (lastWhere (evs.length + 1) (fun a => allocAt b (evs ++ [e])[a]?)).bind (fun a => allocKey (evs ++ [e])[a]?) = _
  rw [lastWhere_succ, get_snoc_eq]
  split
  · show allocKey (evs ++ [e])[evs.length]? = _
    rw [get_snoc_eq]
  · exact lastKeyAt_snoc (Nat.le_refl _)

theorem valueIn_snoc {l : Nat} {evs : List Ev} {e : Ev} {o : Option Nat} (h : ∀ u, o = some u → u < evs.length) :
    valueIn l (evs ++ [e]) o = valueIn l evs o := by
  cases o with
  | none => rfl
  | some u =>
    have hlt : u < evs.length := h u rfl
    simp only [valueIn, get_snoc_lt hlt]
    cases he : evs[u]? with
    | none => rfl
    | some x =>
      cases x with
      | drainDev l' =>
        show ((lastWhere u (fun k => match (evs ++ [e])[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt (evs ++ [e]) h ee k k'))
            | _ => false)).bind
          (fun k => match (evs ++ [e])[k]? with | some (.devWrite _ ee) => some ee.value | _ => none)).getD 0 =
          ((lastWhere u (fun k => match evs[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt evs h ee k k'))
            | _ => false)).bind
          (fun k => match evs[k]? with | some (.devWrite _ ee) => some ee.value | _ => none)).getD 0
        have hce : ∀ (h' : Handle) (e' : Event) (w k : Nat), w < evs.length → k < evs.length →
            consumesEntryAt (evs ++ [e]) h' e' w k = consumesEntryAt evs h' e' w k := by
          intro h' e' w k hw hk
          unfold consumesEntryAt identAlive
          rw [identState_congr (fun j hj => get_snoc_lt (Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hj) hk))]
        have hcong : lastWhere u (fun k => match (evs ++ [e])[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt (evs ++ [e]) h ee k k'))
            | _ => false) =
          lastWhere u (fun k => match evs[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt evs h ee k k'))
            | _ => false) := by
          apply lastWhere_congr
          intro v hv
          rw [get_snoc_lt (hv.trans hlt)]
          cases hev : evs[v]? with
          | none => rfl
          | some y =>
            cases y with
            | devWrite h ee =>
              have hall : ((List.range u).all fun k' =>
                  !(decide (v < k') && consumesEntryAt (evs ++ [e]) h ee v k')) =
                  ((List.range u).all fun k' => !(decide (v < k') && consumesEntryAt evs h ee v k')) := by
                apply Bool.eq_iff_iff.mpr
                constructor
                · intro htrue
                  apply List.all_eq_true.mpr
                  intro k hk
                  rw [List.mem_range] at hk
                  have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
                  rwa [hce h ee v k (hv.trans hlt) (hk.trans hlt)] at hk2
                · intro htrue
                  apply List.all_eq_true.mpr
                  intro k hk
                  rw [List.mem_range] at hk
                  have hk2 := List.all_eq_true.mp htrue k (List.mem_range.mpr hk)
                  rwa [← hce h ee v k (hv.trans hlt) (hk.trans hlt)] at hk2
              dsimp only
              rw [hall]
            | _ => rfl
        rw [hcong]
        cases hw : lastWhere u (fun k => match evs[k]? with
            | some (.devWrite h ee) => ee.kind.writes && decide (ee.loc = l') &&
                ((List.range u).all fun k' => !(decide (k < k') && consumesEntryAt evs h ee k k'))
            | _ => false) with
        | none => rfl
        | some w =>
          have hwlt : w < u := (lastWhere_some hw).1
          show (match (evs ++ [e])[w]? with | some (.devWrite _ ee) => some ee.value | _ => none).getD 0 =
            (match evs[w]? with | some (.devWrite _ ee) => some ee.value | _ => none).getD 0
          rw [get_snoc_lt (hwlt.trans hlt)]
      | _ => rfl

theorem survivesIn_last (evs : List Ev) (e : Ev) (l : Loc) : survivesIn (evs ++ [e]) l evs.length = true := by
  apply survivesIn_iff.mpr
  right
  intro k hk huk _
  rw [length_snoc] at hk
  omega

/-- An event that the reading counts as no update of the word: no update, or the durable cell created again. -/
theorem effIn_last_false {evs : List Ev} {e : Ev} {l : Loc}
    (h : updatesIn (evs ++ [e]) l evs.length = false ∨ keepsIn dur (evs ++ [e]) evs.length = true)
    (hd : drainedAt (evs ++ [e]) l evs.length = false) :
    effIn dur (evs ++ [e]) l evs.length = false := by
  rw [effIn_last]
  rcases h with h | h
  · rw [h, hd]
    rfl
  · rw [h, Bool.not_true, Bool.and_false]

/-- An event that neither updates the word nor crashes leaves the update the word shows. -/
theorem snoc_visible_keep {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l evs.length = false ∨ keepsIn dur (evs ++ [e]) evs.length = true)
    (hd : drainedAt (evs ++ [e]) l evs.length = false)
    (hc : isCrash (some e) = false) :
    visibleUpdate dur (evs ++ [e]) l p = visibleUpdate dur evs l p := by
  rw [visibleUpdate_eq, visibleUpdate_eq, length_snoc, lastWhere_succ, effIn_last_false hu hd, Bool.false_and,
      Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, survivesIn_snoc hcov hc hv, get_snoc_lt hv]

/-- A write of other bytes of the word leaves the update the bytes show, and their durable one. -/
theorem snoc_other_part {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc} (hm : meetsIn p (some e) = false)
    (hp : persistsIn (evs ++ [e]) l (some e) = false) (hc : isCrash (some e) = false) :
    visibleUpdate dur (evs ++ [e]) l p = visibleUpdate dur evs l p ∧
      durableUpdate dur (evs ++ [e]) l p = durableUpdate dur evs l p := by
  constructor
  · rw [visibleUpdate_eq, visibleUpdate_eq, length_snoc, lastWhere_succ, get_snoc_eq, hm, Bool.and_false]
    exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, survivesIn_snoc hcov hc hv, get_snoc_lt hv]
  · unfold durableUpdate
    rw [length_snoc, lastWhere_succ, get_snoc_eq, hm, Bool.and_false]
    exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, persistedIn_snoc hcov hp hv, get_snoc_lt hv]

/-- An event that neither updates nor persists the word nor crashes leaves the updates of the word. -/
theorem snoc_neutral {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l evs.length = false ∨ keepsIn dur (evs ++ [e]) evs.length = true)
    (hd : drainedAt (evs ++ [e]) l evs.length = false)
    (hp : persistsIn (evs ++ [e]) l (some e) = false) (hc : isCrash (some e) = false) :
    visibleUpdate dur (evs ++ [e]) l p = visibleUpdate dur evs l p ∧
      durableUpdate dur (evs ++ [e]) l p = durableUpdate dur evs l p := by
  refine ⟨snoc_visible_keep hcov hu hd hc, ?_⟩
  unfold durableUpdate
  rw [length_snoc, lastWhere_succ, effIn_last_false hu hd, Bool.false_and, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, persistedIn_snoc hcov hp hv, get_snoc_lt hv]

/-- An update of the word that is no crash and no durable cell created again becomes the update the word
    shows. -/
theorem snoc_update_visible {evs : List Ev} {e : Ev} {l : Loc}
    (hu : (updatesIn (evs ++ [e]) l evs.length || drainedAt (evs ++ [e]) l evs.length) = true)
    (hk : keepsIn dur (evs ++ [e]) evs.length = false) (hm : meetsIn p (some e) = true) :
    visibleUpdate dur (evs ++ [e]) l p = some evs.length := by
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, effIn_last, hu, hk, Bool.not_false, Bool.true_and,
    Bool.true_and, survivesIn_last, get_snoc_eq, hm]
  rfl

/-- An update that sets the word to zero is at once durable. -/
theorem snoc_zero_durable {evs : List Ev} {e : Ev} {l : Loc} (hu : updatesIn (evs ++ [e]) l evs.length = true)
    (hk : keepsIn dur (evs ++ [e]) evs.length = false)
    (hz : setsIn (evs ++ [e]) l evs.length = true) (hm : meetsIn p (some e) = true) :
    durableUpdate dur (evs ++ [e]) l p = some evs.length := by
  unfold durableUpdate
  have hp : persistedIn (evs ++ [e]) l evs.length = true := by
    apply persistedIn_iff.mpr
    left
    exact hz
  rw [length_snoc, lastWhere_succ, effIn_last, hu, hk, Bool.not_false, Bool.true_or, Bool.true_and, Bool.true_and, hp,
    get_snoc_eq, hm]
  rfl

/-- A write of the word, which persists nothing, leaves its durable update. -/
theorem snoc_write_durable {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hz : setsIn (evs ++ [e]) l evs.length = false) (hp : persistsIn (evs ++ [e]) l (some e) = false) :
    durableUpdate dur (evs ++ [e]) l p = durableUpdate dur evs l p := by
  unfold durableUpdate
  have hnp : persistedIn (evs ++ [e]) l evs.length = false := by
    cases h : persistedIn (evs ++ [e]) l evs.length
    · rfl
    · rcases persistedIn_iff.mp h with hz' | ⟨p, hp1, hup, _, _⟩
      · rw [hz] at hz'
        cases hz'
      · rw [length_snoc] at hp1
        omega
  rw [length_snoc, lastWhere_succ, hnp, Bool.and_false, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, persistedIn_snoc hcov hp hv, get_snoc_lt hv]

/-- A persist of the word makes the update it shows its durable update. -/
theorem snoc_persist {evs : List Ev} {e : Ev} (hcov : CovInv evs) {l : Loc}
    (hu : updatesIn (evs ++ [e]) l evs.length = false) (hp : persistsIn (evs ++ [e]) l (some e) = true)
    (hc : isCrash (some e) = false) :
    durableUpdate dur (evs ++ [e]) l p = visibleUpdate dur evs l p := by
  have hd : drainedAt (evs ++ [e]) l evs.length = false := by
    unfold drainedAt
    rw [get_snoc_eq]
    cases e with
    | persist c h => rfl
    | writeBack l' => rfl
    | _ => exact False.elim (Bool.false_ne_true hp)
  unfold durableUpdate
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, effIn_last_false (Or.inl hu) hd, Bool.false_and, Bool.false_and]
  refine lastWhere_congr fun v hv => ?_
  rw [effIn_snoc hcov hv, get_snoc_lt hv]
  congr 2
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rw [← survivesIn_snoc (e := e) hcov hc hv]
    exact survives_of_persisted h
  · intro h
    rw [← survivesIn_snoc (e := e) hcov hc hv] at h
    refine persisted_of_survives h (p := evs.length) (by rw [length_snoc]; omega) hv ?_
    rw [get_snoc_eq]
    exact hp

/-- After a crash every word shows its durable update. -/
theorem snoc_crash_visible {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    visibleUpdate dur (evs ++ [.crash]) l p = durableUpdate dur evs l p := by
  have hp : persistsIn (evs ++ [.crash]) l (some .crash) = false := rfl
  unfold durableUpdate
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, effIn_last_false (evs := evs) (e := .crash) (l := l) (Or.inl
      (by simp only [updatesIn, zeroesIn, faultsIn, undWritesIn, setsIn, get_snoc_eq, Bool.false_or]))
      (by unfold drainedAt; rw [get_snoc_eq]), Bool.false_and, Bool.false_and]
  refine lastWhere_congr fun v hv => ?_
  rw [effIn_snoc hcov hv, get_snoc_lt hv]
  congr 2
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases survivesIn_iff.mp h with hz | hs
    · rw [setsIn_snoc hcov hv] at hz
      exact persistedIn_iff.mpr (Or.inl hz)
    · have hsurv : survivesIn evs l v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk huk hck
        rw [← isCrash_snoc (e := .crash) hk] at hck
        obtain ⟨p, hpk, hup, hps⟩ := hs k (by rw [length_snoc]; omega) huk hck
        exact ⟨p, hpk, hup, by rw [← persistsIn_snoc (e := .crash) hcov (by omega)]; exact hps⟩
      have hlast : isCrash (evs ++ [Ev.crash])[evs.length]? = true := by rw [get_snoc_eq]; rfl
      obtain ⟨p, hpk, hup, hps⟩ := hs evs.length (by rw [length_snoc]; omega) hv hlast
      rw [persistsIn_snoc hcov hpk] at hps
      exact persisted_of_survives hsurv hpk hup hps
  · intro h
    rw [← persistedIn_snoc (e := .crash) hcov hp hv] at h
    exact survives_of_persisted h

/-- A crash persists nothing: the durable updates stay. -/
theorem snoc_crash_durable {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    durableUpdate dur (evs ++ [.crash]) l p = durableUpdate dur evs l p := by
  unfold durableUpdate
  rw [length_snoc, lastWhere_succ, effIn_last_false (evs := evs) (e := .crash) (l := l) (Or.inl
      (by simp only [updatesIn, zeroesIn, faultsIn, undWritesIn, setsIn, get_snoc_eq, Bool.false_or]))
      (by unfold drainedAt; rw [get_snoc_eq]), Bool.false_and, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, persistedIn_snoc hcov rfl hv, get_snoc_lt hv]

/-- A warm restart persists nothing either: the durable updates stay, as at a crash. -/
theorem snoc_crashWarm_visible {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    visibleUpdate dur (evs ++ [.crashWarm]) l p = durableUpdate dur evs l p := by
  have hp : persistsIn (evs ++ [.crashWarm]) l (some .crashWarm) = false := rfl
  unfold durableUpdate
  rw [visibleUpdate_eq, length_snoc, lastWhere_succ, effIn_last_false (evs := evs) (e := .crashWarm) (l := l) (Or.inl
      (by simp only [updatesIn, zeroesIn, faultsIn, undWritesIn, setsIn, get_snoc_eq, Bool.false_or]))
      (by unfold drainedAt; rw [get_snoc_eq]), Bool.false_and, Bool.false_and]
  refine lastWhere_congr fun v hv => ?_
  rw [effIn_snoc hcov hv, get_snoc_lt hv]
  congr 2
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    rcases survivesIn_iff.mp h with hz | hs
    · rw [setsIn_snoc hcov hv] at hz
      exact persistedIn_iff.mpr (Or.inl hz)
    · have hsurv : survivesIn evs l v = true := by
        apply survivesIn_iff.mpr
        right
        intro k hk huk hck
        rw [← isCrash_snoc (e := .crashWarm) hk] at hck
        obtain ⟨p, hpk, hup, hps⟩ := hs k (by rw [length_snoc]; omega) huk hck
        exact ⟨p, hpk, hup, by rw [← persistsIn_snoc (e := .crashWarm) hcov (by omega)]; exact hps⟩
      have hlast : isCrash (evs ++ [Ev.crashWarm])[evs.length]? = true := by rw [get_snoc_eq]; rfl
      obtain ⟨p, hpk, hup, hps⟩ := hs evs.length (by rw [length_snoc]; omega) hv hlast
      rw [persistsIn_snoc hcov hpk] at hps
      exact persisted_of_survives hsurv hpk hup hps
  · intro h
    rw [← persistedIn_snoc (e := .crashWarm) hcov hp hv] at h
    exact survives_of_persisted h

/-- A warm restart persists nothing: the durable updates stay, as at a crash. -/
theorem snoc_crashWarm_durable {evs : List Ev} (hcov : CovInv evs) (l : Loc) :
    durableUpdate dur (evs ++ [.crashWarm]) l p = durableUpdate dur evs l p := by
  unfold durableUpdate
  rw [length_snoc, lastWhere_succ, effIn_last_false (evs := evs) (e := .crashWarm) (l := l) (Or.inl
      (by simp only [updatesIn, zeroesIn, faultsIn, undWritesIn, setsIn, get_snoc_eq, Bool.false_or]))
      (by unfold drainedAt; rw [get_snoc_eq]), Bool.false_and, Bool.false_and]
  exact lastWhere_congr fun v hv => by rw [effIn_snoc hcov hv, persistedIn_snoc hcov rfl hv, get_snoc_lt hv]

/-- `Event.same` is equality of events, field by field. -/
theorem Event.same_eq {a b : Event} (h : a.same b = true) : a = b := by
  cases a; cases b
  simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  subst_vars
  rfl

theorem Event.same_self (e : Event) : e.same e = true := by
  cases e <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]

theorem Event.same_comm {a b : Event} : a.same b = b.same a := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have := Event.same_eq h
    subst this
    exact Event.same_self _
  · intro h
    have := Event.same_eq h
    subst this
    exact Event.same_self _

end Gabbro.Core.AB
