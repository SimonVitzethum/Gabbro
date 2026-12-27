module
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Proofs.Axiomatic.LegsRefutableB
public import Core.Trusted.Proofs.Code.ProbRefutable
import Mathlib.Tactic.IntervalCases

/-
  Noninterference in probability over B is not degenerate: an outside that lets a secret answer arrive, `5`
  or `0`, adds events that look the same to the observer at level `0`; an observation that shows the first
  answer tells the two apart with probability one.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The secret answer with payload `v`. -/
def secretB (v : Nat) : Message := ⟨0, 1, v⟩

/-- A record of what the environment decided where it decides nothing. -/
def idleFree : Free := ⟨fun _ => ⟨0, fun _ => 0, fun _ => noHandle, fun _ => none, fun _ => 0, fun _ => 0, fun _ => 0,
  [], fun _ => false, none⟩, 0⟩

/-- The execution of `n` secret answers `v` arriving at context `0`. -/
def recvExec (n v : Nat) : Execution where
  size := n
  event i := if i < n then some (.recv 0 (secretB v)) else none
  po i j := i < j ∧ j < n
  handoff _ _ := False
  domain0 _ := 0
  free i := if i < n then some idleFree else none

/-- The outside lets one more secret answer `v` arrive. -/
def advB (v : Nat) : AdversaryB := fun h => recvExec (h.length + 1) v

/-- The execution `x` of `n` events is `n` secret answers `v` as far as a chain extending it can tell. -/
def RecvShape (v : Nat) (x : Execution) (n : Nat) : Prop :=
  x.size = n ∧ x.domain0 = (fun _ => 0) ∧ (∀ i, i < n → x.event i = some (.recv 0 (secretB v))) ∧
    ∀ i j, i < n → j < n → (x.po i j ↔ i < j) ∧ (x.handoff i j ↔ False)

theorem recvExec_shape (n v : Nat) : RecvShape v (recvExec n v) n :=
  ⟨rfl, rfl, fun _ hi => if_pos hi, fun _ _ _ hj => ⟨⟨fun h => h.1, fun h => ⟨h, hj⟩⟩, Iff.rfl⟩⟩

theorem empty_shape (v : Nat) : RecvShape v (Execution.ofList [] fun _ => 0) 0 :=
  ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩

theorem rndB_none (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) :
    rndB (probDecl []) dom0 h x = none := by
  unfold rndB
  split <;> rfl

theorem lastExec_snoc (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) : lastExec dom0 (h ++ [x]) = x := by
  simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]

theorem advB_reached (v : Nat) {h : List Execution} (hr : ReachedBF true (probDecl []) (fun _ => 0) (advB v) h) :
    RecvShape v (lastExec (fun _ => 0) h) h.length := by
  induction hr with
  | nil => exact empty_shape v
  | @step h d _ _ _ =>
    simp only [rndBF, rndB_none, lastExec_snoc, List.length_append, List.length_singleton]
    exact recvExec_shape (h.length + 1) v

theorem advB_free (v : Nat) {h : List Execution} (hr : ReachedBF true (probDecl []) (fun _ => 0) (advB v) h) :
    ∀ i, i < (lastExec (fun _ => 0) h).size → (lastExec (fun _ => 0) h).free i = some idleFree := by
  cases hr with
  | nil => exact fun i hi => absurd hi (Nat.not_lt_zero _)
  | step d _ _ =>
    simp only [rndBF, rndB_none, lastExec_snoc]
    exact fun _ hi => if_pos hi

theorem advB_new (v : Nat) {h : List Execution} (hr : ReachedBF true (probDecl []) (fun _ => 0) (advB v) h) :
    newEvent (fun _ => 0) h (advB v h) = some (.recv 0 (secretB v)) := by
  unfold newEvent
  rw [(advB_reached v hr).1, if_pos (show h.length < (advB v h).size from Nat.lt_succ_self _)]
  show (if h.length + 1 - 1 < h.length + 1 then some (Ev.recv 0 (secretB v)) else none) = _
  exact if_pos (by omega)

theorem advB_valid (v : Nat) : (advB v).ValidF true (fun _ => True) (probDecl []) (fun _ => 0) := by
  intro h d hr _
  have hp := advB_reached v hr
  simp only [pickBF, rndBF, rndB_none]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, trivial, ?_, ?_, fun i hi => if_neg (Nat.not_lt.mpr hi)⟩
  · rw [hp.1]
    exact Nat.le_succ _
  · rw [hp.2.1]
    rfl
  · intro i hi
    rw [hp.1] at hi
    rw [hp.2.2.1 i hi]
    show (if i < h.length + 1 then some (Ev.recv 0 (secretB v)) else none) = _
    rw [if_pos (by omega)]
  · intro i j hi hj
    rw [hp.1] at hi hj
    rw [(hp.2.2.2 i j hi hj).1, (hp.2.2.2 i j hi hj).2]
    exact ⟨⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩, Iff.rfl⟩
  · rw [hp.1]
    rfl
  · show (if h.length + 1 - 1 < h.length + 1 then some idleFree else none).isSome = true
    rw [if_pos (by omega)]
    rfl
  · intro i hi
    rw [advB_free v hr i hi]
    rw [hp.1] at hi
    exact if_pos (Nat.lt_succ_of_lt hi)

theorem advB_pick (v : Nat) {h : List Execution} (hr : ReachedBF true (probDecl []) (fun _ => 0) (advB v) h) :
    (newEvent (fun _ => 0) h (advB v h)).map (pickB (probDecl []) 0 (advB v h)) = some (.recv 0 (secretB 0)) := by
  rw [advB_new v hr]
  show some (if Flows 1 0 then _ else _) = _
  rw [if_neg (by decide)]
  rfl

/-- An event that reads nothing for the program shows no staleness. -/
theorem no_stale {i : Nat} {p : (Nat × Bytes) × Nat} {P : Prop} (h : ([] : List ((Nat × Bytes) × Nat))[i]? = some p) :
    P := by
  rw [List.getElem?_nil] at h
  cases h

/-- The one entry of a single read. -/
theorem stale_single {α : Type} {i : Nat} {p q : α} (h : [q][i]? = some p) : p = q :=
  List.mem_singleton.mp (List.mem_of_getElem? h)

/-- What each event records: nothing that a chain could tell. -/
theorem advB_freeLast (v : Nat) (h : List Execution) : (advB v h).free ((advB v h).size - 1) = some idleFree :=
  if_pos (show h.length + 1 - 1 < h.length + 1 by omega)

theorem advB_match (v w : Nat) {h h' : List Execution} (hr : ReachedBF true (probDecl []) (fun _ => 0) (advB v) h)
    (hr' : ReachedBF true (probDecl []) (fun _ => 0) (advB w) h') :
    PickMatchB (probDecl []) 0 (advB v h) (advB w h') (newEvent (fun _ => 0) h (advB v h))
      (newEvent (fun _ => 0) h' (advB w h')) := by
  refine ⟨?_, fun p q hp => ?_, fun p q hp => ?_, ?_, fun _ _ => by rw [advB_pick v hr, advB_pick w hr'],
    fun p q hp => ?_, fun i p q hp => ?_,
    (advB_freeLast v h).trans (advB_freeLast w h').symm, fun p q hp => ?_⟩
  · rw [advB_new v hr, advB_new w hr']; rfl
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr, advB_new w hr']; rfl
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr] at hp; exact no_stale hp
  · rw [advB_new v hr] at hp; cases hp

open Classical in
/-- A program read from the write just before it is not stale: no update lies after the one it reads from. -/
theorem staleB_newest {decl : Decl} {x : Execution} {h : Handle} {e : Event} {a : Option Nat} {d w : Nat}
    (hk : e.kind = .read ∧ decl.outside e.ctx = false) (hrf : e.rf = some w) (hw : x.size - 1 ≤ w + 1) :
    staleB decl x (.access h e a d) = [((e.loc, e.part), 0)] := by
  unfold staleB
  dsimp only
  rw [if_neg (Bool.eq_false_iff.mp hk.2), if_neg (by rw [hk.1]; exact nofun), if_pos (.inl hk.1), List.append_nil]
  refine congrArg (fun n => [((e.loc, e.part), n)]) (List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun u hu
      hd => ?_))
  have hlt := (decide_eq_true_iff.mp hd).2 w hrf
  have hr := List.mem_range.mp hu
  omega

open Classical in
/-- A program read of a word with an update after the write it reads from that may still hold is stale. -/
theorem staleB_older {decl : Decl} {x : Execution} {h : Handle} {e : Event} {a : Option Nat} {d w u : Nat}
    (hk : e.kind = .read ∧ decl.outside e.ctx = false) (hrf : e.rf = some w) (hu : x.Updates u e.loc)
    (hme : x.Meets u e.part) (hv : x.Survives u e.loc (x.size - 1)) (hw : w < u) (hs : u < x.size - 1) :
    ∃ n, staleB decl x (.access h e a d) = [((e.loc, e.part), n + 1)] := by
  unfold staleB
  dsimp only
  rw [if_neg (Bool.eq_false_iff.mp hk.2), if_neg (by rw [hk.1]; exact nofun), if_pos (.inl hk.1), List.append_nil]
  have hd : decide ((x.Updates u e.loc ∧ (e.part = {} ∨ x.Meets u e.part) ∧ x.Survives u e.loc (x.size - 1)) ∧
      ∀ w, e.rf = some w → w < u) = true :=
    decide_eq_true ⟨⟨hu, .inr hme, hv⟩, fun i hi => by rw [← Option.some.inj (hrf.symm.trans hi)]; exact hw⟩
  have hm := (List.mem_filter (p := fun u => decide ((x.Updates u e.loc ∧ (e.part = {} ∨ x.Meets u e.part) ∧
    x.Survives u e.loc (x.size - 1)) ∧ ∀ w, e.rf = some w → w < u))).mpr
    ⟨List.mem_range.mpr hs, hd⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (List.length_pos_of_mem hm))
  exact ⟨n, congrArg (fun n => [((e.loc, e.part), n)]) hn⟩

/-- An update that certainly holds may hold. -/
theorem survives_of_surely {x : Execution} {u l j : Nat} (h : x.SurelySurvives u l j) : x.Survives u l j := by
  intro k hk huk hkj
  obtain ⟨p, c, g, hp, hc, hup, hpk, hn⟩ := h k hk huk hkj
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, Or.inl ⟨c, g, hp, hc⟩, hup, hpk, hn⟩))))))

/-- Staleness zero is always open to a read of `l` at the last event `j`: with no update that may still hold, the
    start word is coherent there; otherwise the latest of them is, so an adversary may always read the newest. -/
theorem stale_zero_coherent {x : Execution} (hlt : ∀ a b, Hb x a b → a < b) (l j : Nat) (rf : Option Nat)
    (hrf : ∀ w, rf = some w → x.Updates w l ∧ w < j ∧ x.Survives w l j)
    (hz : ∀ u, u < j → x.Updates u l → x.Survives u l j → ∃ w, rf = some w ∧ u ≤ w) (v : Nat)
    (hv : match rf with | some w => x.UpdateValue w l v | none => v = x.seedVal l) : ReadsAt x j l rf v := by
  cases rf with
  | none =>
    refine ⟨hv, fun u hu huj hs => ?_⟩
    obtain ⟨w, hw, -⟩ := hz u (hlt u j huj) hu (survives_of_surely hs)
    cases hw
  | some w =>
    obtain ⟨h1, h2, h3⟩ := hrf w rfl
    refine ⟨h1, hv, h2, fun hjw => Nat.lt_asymm h2 (hlt j w hjw), h3, fun u hu hwu huj hs => ?_⟩
    obtain ⟨w', hw', hle⟩ := hz u (hlt u j huj) hu (survives_of_surely hs)
    cases hw'
    exact absurd (hlt w u hwu) (Nat.not_lt.mpr hle)

/-- A write of `7` to location `0` by context `0`. -/
def shiftWrite : Ev := .access ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 7, none, 0, 0, 0, {}, none, none⟩ none 0

/-- A read of `7` at location `0` reading from a write at index `0`. -/
def shiftRead0 : Ev := .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some 0, 0, 0, 0, {}, none, none⟩ none 0

/-- The same read, reading from the write at index `1` after one invisible tick. -/
def shiftRead1 : Ev := .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some 1, 0, 0, 0, {}, none, none⟩ none 0

/-- Two reads from the same write are the same choice at level `0` although an invisible tick shifts
    every event index between them: `PickMatchB` compares how stale the reads are (both read the newest write),
    never the indices `rf` (which differ here). -/
theorem pickMatchB_shiftedRf_erfuellbar :
    PickMatchB (probDecl []) 0
        (Execution.ofList [shiftWrite, shiftRead0] (fun _ => 0))
        (Execution.ofList [.tick 0 5 false, shiftWrite, shiftRead1] (fun _ => 0))
        (some shiftRead0) (some shiftRead1) ∧
      ((some shiftRead0).bind (fun e => match e with | .access _ ev _ _ => ev.rf | _ => none)) ≠
        ((some shiftRead1).bind (fun e => match e with | .access _ ev _ _ => ev.rf | _ => none)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, ?_,
      fun p q hp => (by cases hp), fun i p q hp hq _ => ?_, rfl, fun p q hp => (by cases hp)⟩
    · intro hn _
      have hact : (some shiftRead0).bind (progCtx (probDecl [])) = some 0 := rfl
      rw [hact] at hn
      cases hn
    · have h0 := staleB_newest (decl := probDecl []) (x := Execution.ofList [shiftWrite, shiftRead0] fun _ => 0)
        (h := ⟨0, 0, false⟩) (e := ⟨0, .read, 0, .rlx, 7, some 0, 0, 0, 0, {}, none, none⟩)
        (a := none) (d := 0) (w := 0) ⟨rfl, rfl⟩ rfl (Nat.le_refl 1)
      have h1 := staleB_newest (decl := probDecl [])
        (x := Execution.ofList [.tick 0 5 false, shiftWrite, shiftRead1] fun _ => 0)
        (h := ⟨0, 0, false⟩) (e := ⟨0, .read, 0, .rlx, 7, some 1, 0, 0, 0, {}, none, none⟩)
        (a := none) (d := 0) (w := 1) ⟨rfl, rfl⟩ rfl (Nat.le_refl 2)
      rw [show (some shiftRead0).elim [] (staleB _ _) = [((0, {}), 0)] from h0] at hp
      rw [show (some shiftRead1).elim [] (staleB _ _) = [((0, {}), 0)] from h1] at hq
      rw [stale_single hp, stale_single hq]
  · intro h
    change (some (0 : Nat) : Option Nat) = some 1 at h
    cases h

/-- Satisfiable: a key cell allocated at base `100` in generation `3`, and a `mac` over that key
    cell, are the same choice at level `0` in both runs (the generation agrees, so the key `keyOf`
    reads agrees); allocated in generation `99` the allocation is a different choice. -/
theorem pickMatchB_mac_erfuellbar :
    PickMatchB (probDecl []) 0
        (Execution.ofList [.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (Execution.ofList [.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (some (.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0))
        (some (.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0)) ∧
      PickMatchB (probDecl []) 0
        (Execution.ofList [.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (Execution.ofList [.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (some (.crypto 0 ⟨100, 3, true⟩ none 0 none 0 none))
        (some (.crypto 0 ⟨100, 3, true⟩ none 0 none 0 none)) ∧
      (⟨100, 3, true⟩ : Handle).gen = 3 ∧
      ¬ PickMatchB (probDecl []) 0
        (Execution.ofList [.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (Execution.ofList [.alloc 0 100 1 99 0 0 .key 0 0 (fun _ => none) 0] (fun _ => 0))
        (some (.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0))
        (some (.alloc 0 100 1 99 0 0 .key 0 0 (fun _ => none) 0)) := by
  refine ⟨⟨rfl, fun p q hp hq => by cases hp; cases hq; rfl, fun p q hp hq => by cases hp; cases hq; rfl,
      rfl, ?_, fun p q hp hq => by cases hp; cases hq; rfl, fun i p q hp => no_stale hp, rfl,
      fun p q hp hq => by cases hp; cases hq; rfl⟩,
    ⟨rfl, fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, ?_,
      fun p q hp => (by cases hp), fun i p q hp => no_stale hp, rfl, fun p q hp => (by cases hp)⟩, rfl, ?_⟩
  · intro hn _
    have hact : (some (.alloc 0 100 1 3 0 0 .key 0 0 (fun _ => none) 0)).bind
        (progCtx (probDecl [])) = some 0 := rfl
    rw [hact] at hn
  · intro hn _
    have hact : (some (.crypto 0 ⟨100, 3, true⟩ none 0 none 0 none)).bind
        (progCtx (probDecl [])) = some 0 := rfl
    rw [hact] at hn
  · intro hm
    have hg : (3 : Nat) = 99 := hm.2.2.1 3 99 rfl rfl
    omega

/-- Satisfiable and sharp: a noise or a write-back with the same cell and value, or the same line, is the
    same choice at level `0`, but noise values `1` and `0` and write-back lines `1` and `0` are different
    choices, so an adversary that lets a secret choose the noise value or the written-back line is not
    blind at level `0`. -/
theorem pickMatchB_noise_erfuellbar :
    PickMatchB (probDecl []) 0 (Execution.ofList [] (fun _ => 0)) (Execution.ofList [] (fun _ => 0))
        (some (.noise 0 1)) (some (.noise 0 1)) ∧
      ¬ PickMatchB (probDecl []) 0 (Execution.ofList [] (fun _ => 0)) (Execution.ofList [] (fun _ => 0))
        (some (.noise 0 1)) (some (.noise 0 0)) ∧
      PickMatchB (probDecl []) 0 (Execution.ofList [] (fun _ => 0)) (Execution.ofList [] (fun _ => 0))
        (some (.writeBack 1)) (some (.writeBack 1)) ∧
      ¬ PickMatchB (probDecl []) 0 (Execution.ofList [] (fun _ => 0)) (Execution.ofList [] (fun _ => 0))
        (some (.writeBack 1)) (some (.writeBack 0)) := by
  refine ⟨⟨rfl, fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, fun _ _ => rfl,
      fun p q hp => (by cases hp), fun i p q hp => no_stale hp, rfl, fun p q hp => (by cases hp)⟩, ?_,
    ⟨rfl, fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, fun _ _ => rfl,
      fun p q hp => (by cases hp), fun i p q hp => no_stale hp, rfl, fun p q hp => (by cases hp)⟩, ?_⟩
  · intro hm
    have hp := hm.2.2.2.2.1 rfl rfl
    change (some (.noise 0 1) : Option Ev) = some (.noise 0 0) at hp
    cases hp
  · intro hm
    have hp := hm.2.2.2.2.1 rfl rfl
    change (some (.writeBack 1) : Option Ev) = some (.writeBack 0) at hp
    cases hp

open Classical in
theorem advB_prob (v : Nat) (P : List Execution → Prop) :
    probB (probDecl []) (fun _ => 0) (advB v) P 1 = if P ([] ++ [advB v []]) then 1 else 0 := by
  unfold probB expB
  simp only [expOfG, rndB_none]

/-- Noninterference in probability over B can fail: an observation that shows the first answer sees the
    secret. -/
theorem probNoninterferentB_refutable :
    ¬ ProbNoninterferentB (fun _ => True) (probDecl []) (fun _ => 0) 0
      (fun h => answerAt 0 0 (lastExec (fun _ => 0) h).answered) true := by
  intro h
  have hb : ∀ v, (advB v).BlindAtF true (probDecl []) (fun _ => 0) 0
      (fun h => answerAt 0 0 (lastExec (fun _ => 0) h).answered) :=
    fun v _ _ hr hr' _ _ => advB_match v v hr hr'
  have hs : (advB 5).SameLowF true (probDecl []) (fun _ => 0) 0
      (fun h => answerAt 0 0 (lastExec (fun _ => 0) h).answered) (advB 0) :=
    fun _ _ hr hr' _ _ => ⟨advB_match 5 0 hr hr', fun _ _ hx => by
        rw [advB_new 5 hr] at hx
        cases hx⟩
  have honce : ∀ v, true = true → (advB v).OncePerAskF true (probDecl []) (fun _ => 0) :=
    fun v _ _ c m _ _ hrand => (hrand rfl).elim
  have he := h.2 _ _ (advB_valid 5) (advB_valid 0) (honce 5) (honce 0) (hb 5) (hb 0) hs 1
    (fun o => o = some 5)
  rw [Gabbro.Core.Goal.ProbFresh.probBF_true, Gabbro.Core.Goal.ProbFresh.probBF_true,
    advB_prob, advB_prob] at he
  have h5 : answerAt 0 0 (lastExec (fun _ => 0) ([] ++ [advB 5 []])).answered = some 5 := rfl
  have h0 : ¬ answerAt 0 0 (lastExec (fun _ => 0) ([] ++ [advB 0 []])).answered = some 5 := by
    intro hc
    have hc' : (some 0 : Option Nat) = some 5 := hc
    cases hc'
  rw [if_pos h5, if_neg h0] at he
  exact one_ne_zero he

/-- A main context `0` spawns worker `1`; the worker ends, the main joins it and ends. -/
def joinExecB : Execution := Execution.ofList [.spawn 0 1 0, .endCtx 1 0, .join 0 1, .endCtx 0 0] (fun _ => 0)

/-- The start of the join run, where the main stands at its join of the unended worker. -/
def joinStartB : Execution := Execution.ofList [.spawn 0 1 0] (fun _ => 0)

theorem joinExecB_clean : ∀ i, 1 ≤ i → (joinExecB.event i ≠ some .crash ∧
    joinExecB.event i ≠ some .crashWarm ∧
    (∀ l v, joinExecB.event i ≠ some (.fault l v)) ∧
      (∀ c' pc r v h, joinExecB.event i ≠ some (.glitch c' pc r v h)) ∧
      (∀ c' pc r v h npc, joinExecB.event i ≠ some (.glitchPc c' pc r v h npc))) := by
  intro i _
  have hmem : ∀ e, joinExecB.event i = some e →
      e ∈ ([.spawn 0 1 0, .endCtx 1 0, .join 0 1, .endCtx 0 0] : List Ev) :=
    fun e he => List.mem_of_getElem? he
  refine ⟨fun hc => ?_, fun hw => ?_, fun l v hf => ?_, fun c' pc r v h hg => ?_, fun c' pc r v h npc hg => ?_⟩ <;>
    · have hm := hmem _ (by assumption)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm | hm | hm <;> cases hm

/-- Satisfiable: a main waiting at a join of a worker that can end is not deadlocked: the execution in
    which the worker ends and the main joins and ends is in its set, so the main can progress, and with
    fewer than `n` acts and no forced exit it is not counted by `StepsWithoutEndB`. -/
theorem stepsWithoutEndB_joinNotBlocked_erfuellbar :
    ∃ (E : Execution → Prop) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat) (h : List Execution),
      ¬ StepsWithoutEndB E (fun _ => false) dom0 c n h ∧
        ProgressEnabledB E (fun _ => false) (lastExec dom0 h) c ∧
        (lastExec dom0 h).event 0 = some (.spawn 0 1 0) ∧ (lastExec dom0 h).actsOf c < n := by
  have hprog : ProgressEnabledB (fun y => y = joinExecB ∨ y = joinStartB) (fun _ => false) joinStartB 0 := by
    refine ⟨joinExecB, Or.inl rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, fun i hi => by
        have hi1 : i < 1 := hi
        interval_cases i
        rfl, fun i j hi hj => by
        have hi1 : i < 1 := hi
        have hj1 : j < 1 := hj
        interval_cases i <;> interval_cases j
        exact ⟨⟨fun h => absurd h.1 (Nat.lt_irrefl 0), fun h => absurd h.1 (Nat.lt_irrefl 0)⟩,
          ⟨fun h => absurd h.1 (Nat.lt_irrefl 0), fun h => absurd h.1 (Nat.lt_irrefl 0)⟩⟩⟩, fun i hi => joinExecB_clean i hi,
      Or.inl ⟨3, Nat.le_of_ble_eq_true rfl, .endCtx 0 0, rfl, rfl, rfl, fun d h hh => by
        rcases hh with ⟨a, shp, ha⟩ | ⟨shp, ha⟩ <;> cases ha⟩⟩
  have hle : joinStartB.actsOf 0 ≤ 1 := by
    unfold Execution.actsOf
    calc ((List.range joinStartB.size).filter fun i =>
          @Decidable.decide (∃ d _rd, joinStartB.event i = some (Ev.tick 0 d _rd))
            (Classical.propDecidable _)).length
        ≤ (List.range joinStartB.size).length := List.length_filter_le _ _
      _ = 1 := rfl
  have hpre : ¬ ∃ i c₀ hs shp, joinStartB.event i = some (.preempt c₀ 0 hs shp) := by
    rintro ⟨i, c₀, hs, _shp, hi⟩
    have hm := List.mem_of_getElem? hi
    simp only [joinStartB, Execution.ofList, List.mem_cons, List.not_mem_nil, or_false] at hm
    cases hm
  refine ⟨fun y => y = joinExecB ∨ y = joinStartB, fun _ => 0, 0, 3, [joinStartB], ?_, hprog, rfl,
    by show joinStartB.actsOf 0 < 3; omega⟩
  rintro ⟨-, hdisj, -⟩
  have hl : lastExec (fun _ => (0 : Nat)) [joinStartB] = joinStartB := rfl
  rw [hl] at hdisj
  rcases hdisj with h | h | h
  · omega
  · exact hpre h
  · exact h hprog

/-- A context whose synchronising effect stands and whose touch is owed next. -/
def touchExecB : Execution := Execution.ofList [.ask 0 7, .touch 0 0 0] (fun _ => 0)

/-- The start of the touch run, just after the synchronising effect. -/
def touchStartB : Execution := Execution.ofList [.ask 0 7] (fun _ => 0)

/-- Satisfiable: after the synchronising effect of its instruction, with the touch still owed, a context
    counts as able to progress (the touch completes the synchronising step), as `EnabledB` counts it. -/
theorem touchProgressB_erfuellbar :
    ∃ (E : Execution → Prop) (x : Execution),
      ProgressEnabledB E (fun _ => false) x 0 ∧ x.event 0 = some (.ask 0 7) ∧ x.size = 1 := by
  have hclean : ∀ i, 1 ≤ i → (touchExecB.event i ≠ some .crash ∧
      touchExecB.event i ≠ some .crashWarm ∧
      (∀ l v, touchExecB.event i ≠ some (.fault l v)) ∧
        (∀ c' pc r v h, touchExecB.event i ≠ some (.glitch c' pc r v h)) ∧
        (∀ c' pc r v h npc, touchExecB.event i ≠ some (.glitchPc c' pc r v h npc))) := by
    intro i _
    have hmem : ∀ e, touchExecB.event i = some e →
        e ∈ ([.ask 0 7, .touch 0 0 0] : List Ev) :=
      fun e he => List.mem_of_getElem? he
    refine ⟨fun hc => ?_, fun hw => ?_, fun l v hf => ?_, fun c' pc r v h hg => ?_, fun c' pc r v h npc hg => ?_⟩ <;>
      · have hm := hmem _ (by assumption)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm <;> cases hm
  exact ⟨fun y => y = touchExecB ∨ y = touchStartB, touchStartB,
    ⟨touchExecB, Or.inl rfl, ⟨Nat.le_of_ble_eq_true rfl, rfl, fun i hi => by
        have hi1 : i < 1 := hi
        interval_cases i
        rfl, fun i j hi hj => by
        have hi1 : i < 1 := hi
        have hj1 : j < 1 := hj
        interval_cases i <;> interval_cases j
        exact ⟨⟨fun h => absurd h.1 (Nat.lt_irrefl 0), fun h => absurd h.1 (Nat.lt_irrefl 0)⟩,
          ⟨fun h => absurd h.1 (Nat.lt_irrefl 0), fun h => absurd h.1 (Nat.lt_irrefl 0)⟩⟩⟩, fun i hi => hclean i hi,
      Or.inr ⟨1, 0, 0, 0, Nat.le_of_ble_eq_true rfl, rfl, Nat.zero_lt_one,
        ⟨Ev.ask 0 7, rfl, rfl, rfl, fun d h hh => by rcases hh with ⟨a, shp, ha⟩ | ⟨shp, ha⟩ <;> cases ha⟩⟩⟩,
        rfl, rfl⟩

/-- Program `0` sends one message on the link; program `1` receives it and then ends. -/
def endingExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩, .endCtx 0 0] fun _ => 0

/-- Satisfiable: a receiver that ends after the delivery is a system execution of B: the arrival
    needed it alive at the arrival (it had not ended before, which is vacuous at the first event),
    though the whole execution has ended, so no whole-execution `NotEnded` holds of it. -/
theorem endingReceiver_sysExecB_erfuellbar :
    ∃ (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat) (w : Wiring)
      (xs : Nat → Execution) (dlv : DlvB) (shp : Nat),
      SysExecB E qlabel auth n w xs dlv ∧ (xs 1).event 1 = some (.endCtx 0 shp) ∧
        ¬ (xs 1).NotEnded 0 ∧ dlv 0 0 0 = true := by
  have hnot : ¬ (endingExecs 1).NotEnded 0 := by
    intro h
    obtain ⟨k, hk1, hk2⟩ := h 1 0 (Or.inl rfl)
    have hklt : k < 2 := by
      rcases hk2 with hk2 | hk2
      · change ([Ev.recv 0 ⟨4, 0, 0⟩, Ev.endCtx 0 0] : List Ev)[k]? = some Ev.crash at hk2
        exact (List.getElem?_eq_some_iff.mp hk2).1
      · change ([Ev.recv 0 ⟨4, 0, 0⟩, Ev.endCtx 0 0] : List Ev)[k]? = some Ev.crashWarm at hk2
        exact (List.getElem?_eq_some_iff.mp hk2).1
    omega
  have hsys : SysExecB (fun k x => x = endingExecs k) (fun _ _ => 0) (fun _ => true) 2 [oneLink] endingExecs linkedDlv := by
    refine ⟨fun k _ => rfl, fun k i j h => ?_, fun k i i' j' h' _ hi _ => ?_,
      fun k k' i i' j j' h h' _ _ => ?_, fun j idx c m hj he _ _ => ?_, fun k i => k + i,
      fun k i j _ hij _ => by show k + i < k + j; omega, fun k i j x h hx => ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
      exact ⟨Nat.zero_lt_two, 0, ⟨1, 0, 0⟩, 7, false, none, ⟨7, 1, 0, 4⟩, rfl, rfl,
        fun i' _ hi' _ => absurd hi' (Nat.not_lt_zero i'), ⟨4, 0, 0⟩, rfl, rfl, rfl, fun _ => rfl⟩
    · obtain ⟨_, rfl, _⟩ := linkedDlv_eq h'
      exact absurd hi (Nat.not_lt_zero i)
    · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
      obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h'
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    · match j, idx, hj, he with
      | 0, i, _, he =>
        exfalso
        cases i with
        | zero => cases he
        | succ i =>
          change [Ev.send 0 ⟨1, 0, 0⟩ 7 false none][i + 1]? = _ at he
          rw [List.getElem?_cons_succ, List.getElem?_nil] at he
          cases he
      | 1, 0, _, _ => exact ⟨0, 0, rfl, rfl⟩
      | 1, 1, _, he =>
        exfalso
        change (some (Ev.endCtx 0 0) : Option Ev) = some (.recv c m) at he
        cases he
      | 1, i + 2, _, he =>
        exfalso
        change ([Ev.recv 0 ⟨4, 0, 0⟩, Ev.endCtx 0 0] : List Ev)[i + 2]? = _ at he
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at he
        cases he
      | j + 2, _, hj, _ => omega
    · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
      have hw : sendWire [oneLink] endingExecs 0 0 = some ⟨7, 1, 0, 4⟩ := rfl
      rw [hw] at hx
      cases hx
      show (0 : Nat) + 0 < 1 + 0
      omega
  exact ⟨fun k x => x = endingExecs k, fun _ _ => 0, fun _ => true, 2, [oneLink], endingExecs, linkedDlv, 0, hsys,
    rfl, hnot, rfl⟩

end Gabbro.Core.Axiomatic
