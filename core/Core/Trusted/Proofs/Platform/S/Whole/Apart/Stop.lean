module

public import Core.Trusted.Proofs.Platform.S.Whole.Apart.Duo
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  A context that another one stops: how far it gets before the stop is the scheduler's. A leg that lets nothing follow
  behind the end of the whole run, instead of behind a context's own exit, is false of it.
-/

@[expose] public section

namespace Gabbro.Core.S.Apart

/-- The second thread loads a word and is stopped. -/
abbrev stopImg : SImage := duoImg (.movRI .rbx 0) (.load .rax ⟨.rbx, 0⟩)

def x1 : Thread := (u1.set .rbx 0).next
def x2 : Thread := (x1.set .rax 8).next
def x3 : Thread := (x2.set .rdi 1).next

section
variable (s : SState)
def q1 : SState := ranTo s 0 x1 s.mem
def q2 : SState := ranTo (q1 s) 0 x2 s.mem
def q3 : SState := ranTo (q2 s) 0 x3 s.mem
def q4 : SState := callState duoOs quietHw (q3 s) 0 x3 0 []
def q5 (v : Thread) : SState := ⟨fun x => if x = 1 then some (Thread.stopped v) else (q4 s).threads x, (q4 s).mem,
  (q4 s).durable, (q4 s).stale, (q4 s).starts, (q4 s).quot, (q4 s).flushing, (q4 s).mapped, (q4 s).offer,
  (q4 s).hist, (q4 s).stopping.filter (fun p => p.1 ≠ 1), (q4 s).aliases⟩
def x5 (v : Thread) : Thread := ((q5 s v).threads 0).getD u0
def x6 (v : Thread) : Thread := ((x5 s v).set .rax 4).next
def q6 (v : Thread) : SState := ranTo (q5 s v) 0 (x6 s v) (q5 s v).mem
def q7 (v : Thread) : SState := callState duoOs quietHw (q6 s v) 0 (x6 s v) 0 []

/-- The rest of both runs: the first thread stops the second, which is `v`, ends, and the cache writes a word back. -/
def rest_ (v : Thread) : STrace :=
  [(s, .exec 0 1), (q1 s, .exec 0 2), (q2 s, .exec 0 3), (q3 s, .call 0 8 x3.args 0 []), (q4 s, .stopNow 1 0),
   (q5 s v, .exec 0 5), (q6 s v, .call 0 4 (x6 s v).args 0 []), (q7 s v, .evict 0)]
end

/-- The second thread behind its load. -/
def v3 : Thread := (v1.set .rax (read64 (v1.view r1.mem) (v1.addr ⟨.rbx, 0⟩))).next
def r1' : SState := ranTo r1 1 v3 r1.mem

theorem rest_runs : ∀ s v, (s = r1 ∧ v = v1) ∨ (s = r1' ∧ v = v3) →
    ∃ s', SRun stopImg duoOs quietHw s (rest_ s v) s' := by
  rintro s v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
  exact ⟨_, .cons (does (img := stopImg) (t := u1) rfl rfl rfl rfl rfl rfl rfl (.movRI .rbx 0) (Nat.zero_le _) rfl) <|
    .cons (does (img := stopImg) (t := x1) rfl rfl rfl rfl rfl rfl rfl (.movRI .rax 8) (Nat.zero_le _) rfl) <|
    .cons (does (img := stopImg) (t := x2) rfl rfl rfl rfl rfl rfl rfl (.movRI .rdi 1) (Nat.zero_le _) rfl) <|
    .cons (.call (t := x3) rfl rfl rfl nofun nofun (fun _ _ => Nat.zero_le _) nofun (Nat.two_pow_pos 64) nofun
      ⟨rfl, rfl⟩ nofun nofun) <|
    .cons (.stopNow rfl rfl (.head _) nofun rfl) <|
    .cons (does (img := stopImg) (t := x5 _ _) rfl rfl rfl rfl rfl rfl rfl (.movRI .rax 4) (Nat.zero_le _) rfl) <|
    .cons (.call (t := x6 _ _) rfl rfl rfl nofun nofun (fun _ _ => Nat.zero_le _) nofun (Nat.two_pow_pos 64) nofun
      ⟨rfl, rfl⟩ nofun nofun) <|
    .cons .evict (.nil _)⟩

def early : STrace := (r0, .call 0 3 u0.args 1 []) :: rest_ r1 v1
def late : STrace := (r0, .call 0 3 u0.args 1 []) :: (r1, .exec 1 8) :: rest_ r1' v3

theorem runs_early : RunsWithin stopImg duoOs quietHw early := by
  obtain ⟨s', h⟩ := rest_runs _ _ (.inl ⟨rfl, rfl⟩)
  exact ⟨⟨⟨s', .cons spawns_ h⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

theorem runs_late : RunsWithin stopImg duoOs quietHw late := by
  obtain ⟨s', h⟩ := rest_runs _ _ (.inr ⟨rfl, rfl⟩)
  exact ⟨⟨⟨s', .cons spawns_ (.cons (does (img := stopImg) (t := v1) rfl rfl rfl rfl rfl rfl rfl
    (.load .rax ⟨.rbx, 0⟩) (Nat.zero_le _) rfl) h)⟩, never_out _ _ rfl⟩, fun _ _ h => nomatch h⟩

theorem map8 {args : List Nat} : ¬ stopImg.io.mapsKind 8 args := fun h => h.elim nofun nofun
theorem map4 {args : List Nat} : ¬ stopImg.io.mapsKind 4 args := fun h => h.elim nofun nofun

section
variable (tr' : STrace)

theorem told_early : toldIn stopImg early tr' 0 0 =
    [some (0, [], 1, []), some (0, [], 0, []), some (0, [], 0, [])] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8] = _
  exact tells rfl <| skips rfl rfl <| skips rfl rfl <| skips rfl rfl <|
    tells ((if_pos rfl).trans ((if_pos rfl).trans (congrArg (fun v => some (0, [], v, []))
      ((if_neg nofun).trans (if_neg fun h => map8 h.2))))) <| skips rfl rfl <| skips rfl rfl <|
    tells ((if_pos rfl).trans ((if_pos rfl).trans (congrArg (fun v => some (0, [], v, []))
      ((if_neg nofun).trans (if_neg fun h => map4 h.2))))) <| skips rfl rfl rfl

theorem told_late : toldIn stopImg late tr' 0 0 =
    [some (0, [], 1, []), some (0, [], 0, []), some (0, [], 0, [])] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = _
  exact tells rfl <| skips (load_silent rfl rfl rfl rfl rfl) ((if_pos rfl).trans (if_neg nofun)) <|
    skips rfl rfl <| skips rfl rfl <| skips rfl rfl <|
    tells ((if_pos rfl).trans ((if_pos rfl).trans (congrArg (fun v => some (0, [], v, []))
      ((if_neg nofun).trans (if_neg fun h => map8 h.2))))) <| skips rfl rfl <| skips rfl rfl <|
    tells ((if_pos rfl).trans ((if_pos rfl).trans (congrArg (fun v => some (0, [], v, []))
      ((if_neg nofun).trans (if_neg fun h => map4 h.2))))) <| skips rfl rfl rfl

theorem told_others {c : Nat} (h : c ≠ 0) : toldIn stopImg early tr' c 0 = [] := by
  show toldAt _ _ _ _ [0, 1, 2, 3, 4, 5, 6, 7, 8] = _
  have no {p : Prop} [Decidable p] {α : Type} {o : Option α} (hp : ¬ p) : (if 0 = 0 then if p then o else none
      else none) = none := (if_pos rfl).trans (if_neg hp)
  exact skips (no (hn h)) (no (hn h)) <| skips rfl (no (hn h)) <| skips rfl (no (hn h)) <| skips rfl (no (hn h)) <|
    skips (no (hn h)) (no (hn h)) <| skips rfl rfl <| skips rfl (no (hn h)) <| skips (no (hn h)) (no (hn h)) <|
    skips rfl rfl rfl

theorem course_early : behaviourIn stopImg early tr' 1 0 = [] := by
  unfold behaviourIn
  show List.filterMap _ [0, 1, 2, 3, 4, 5, 6, 7, 8] = _
  have no {p : Prop} [Decidable p] {α : Type} {o : Option α} (hp : ¬ p) : (if 0 = 0 then if p then o else none
      else none) = none := (if_pos rfl).trans (if_neg hp)
  exact keep_none (no nofun) <| keep_none (no nofun) <| keep_none (no nofun) <| keep_none (no nofun) <|
    keep_none (no nofun) <| keep_none rfl <| keep_none (no nofun) <| keep_none (no nofun) <| keep_none rfl rfl

theorem course_late : ∃ a l, behaviourIn stopImg late tr' 1 0 = a :: l := by
  unfold behaviourIn
  show ∃ a l, List.filterMap _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] = _
  exact ⟨_, _, keep_none ((if_pos rfl).trans (if_neg nofun)) (keep_some
    ((if_pos rfl).trans ((if_pos rfl).trans (if_neg (no_own (fun _ => rfl) rfl)))) rfl)⟩

end

/-- The run is over: every thread it has is done. -/
def Over (tr : STrace) : Prop := ∃ s e, tr.getLast? = some (s, e) ∧ ∀ k t, s.threads k = some t → t.done = true

theorem early_over : Over early := by
  refine ⟨q7 r1 v1, .evict 0, rfl, fun k t ht => ?_⟩
  match k with
  | 0 => cases ht; rfl
  | 1 => cases ht; rfl
  | k + 2 =>
    have e : r1.threads (k + 2) = none := if_neg fun h => by cases h.2 1 (by omega)
    cases (show r1.threads (k + 2) = some t from ht).symm.trans e

/-- **A leg that asks for nothing behind the end of the run is false of a context that another one stops**: it did
    nothing in one run that is over, and loaded a word in the other. -/
theorem stop_breaks : ¬ DeterministicAs (fun tr tr' c => toldIn stopImg tr tr' c 0)
    (fun tr tr' c => behaviourIn stopImg tr tr' c 0) (fun tr _ => Over tr) stopImg duoOs quietHw := by
  intro h
  have h1 := (h _ _ runs_early runs_late (fun c => by
    by_cases hc : c = 0
    · subst hc
      show toldIn _ _ _ _ _ <+: toldIn _ _ _ _ _ ∨ _
      rw [told_early, told_late]
      exact .inl ⟨[], rfl⟩
    · show toldIn _ _ _ _ _ <+: _ ∨ _
      rw [told_others _ hc]
      exact .inl ⟨_, rfl⟩) 1).2 early_over
  dsimp only at h1
  obtain ⟨a, l, e⟩ := course_late late
  rw [course_early, e] at h1
  obtain ⟨r, hr⟩ := h1
  cases hr

end Gabbro.Core.S.Apart
