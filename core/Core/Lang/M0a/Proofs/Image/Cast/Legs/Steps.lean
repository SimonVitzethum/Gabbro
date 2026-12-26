module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Calls
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Rings
public import Core.Lang.M0a.Proofs.Crew.Starts

/-
  The steps of the history of a run of a program of several contexts, one by one (`Cast.went`): a crash, a step of no
  thread, or a step of a thread along its lines. And with the lines their exchanges (`Cast.Tells`): what a thread
  exchanged since it began goes on with each step of it, and its marks are those the trace shows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (CrashBetween SHb)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals Tales Sees howOf)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {i j k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace}

/-- **A step of a history**: a crash, a step of no thread, or a step of a thread along its lines. -/
theorem Cast.went {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState}
    (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) n γ K V) (hi : i < n) (hq : tr[i]? = some (s, e)) :
    s = V i ∧ S.SStep img.code os hw (V i) e (V (i + 1)) ∧ ((e = .crash ∧ γ (i + 1) = fun _ => Z.start 0) ∨
      S.Ledger.Tame e ∧ ((howOf os e = none ∧ γ (i + 1) = γ i) ∨ ∃ k o μ ν t t',
        Z.Turn img os hw Q (V i) e (V (i + 1)) (γ i) (γ (i + 1)) k o μ ν t t')) := by
  obtain ⟨h1, h2⟩ := h.passed i hi _ _ hq
  refine ⟨h1, h2.step, ?_⟩
  rcases h2.goes with ⟨h3, h4, _⟩ | ⟨h3, _, _, h4⟩
  · exact .inl ⟨h3, h4⟩
  · refine .inr ⟨h3, ?_⟩
    rcases Cast.turn h4 h2.step h3 with ⟨h5, _, h6⟩ | ⟨k, o, μ, ν, t, t', h5, _⟩
    · exact .inl ⟨h5, h6⟩
    · exact .inr ⟨k, o, μ, ν, t, t', h5⟩

/-- Behind a crash thread 0 begins, alone. -/
theorem crash_only {u : S.Thread} (hs : S.SStep img.code os hw s .crash s') (h : s'.threads k = some u) : k = 0 := by
  cases hs with
  | crash =>
    change (if k = 0 then some _ else none) = _ at h
    split at h
    · assumption
    · cases h

/-- The exchanges `x` lead the lines of the context from its first one to where its thread is. -/
def Cast.Tells (Z : Cast) (T : Tale) (x : List Exchange) : Prop :=
  T.line.over = false → Obeys (Spot (Z.regs T.ctx) (Z.tree T.ctx)) T.line.rest x T.line.regs T.line.now

variable {T T' : Tale} {x : List Exchange} {u v : Mid} {γ γ' : Nat → Tale}

theorem Cast.tells_start (Z : Cast) (c : Nat) : Z.Tells (Z.start c) [] := fun _ => ⟨fun h => h, fun _ => trivial⟩

theorem quiet_marks {d : Option Deed} (h : u.Step d v) : marksOf (exOf d) = [] := by cases h <;> rfl

/-- Steps nobody sees mark nothing. -/
theorem Cast.Tells.hush (h : Z.Tells T x) (hu : Relation.ReflTransGen Hush T.line v) :
    ∃ y, marksOf y = [] ∧ Z.Tells { T with line := v } (x ++ y) := by
  induction hu with
  | refl => exact ⟨[], rfl, by rw [List.append_nil]; exact h⟩
  | tail _ hs ih =>
    obtain ⟨y, h1, h2⟩ := ih
    cases hs with
    | quiet hs _ =>
      refine ⟨y ++ exOf _, by rw [marksOf_append, h1, quiet_marks hs]; rfl, fun hv => ?_⟩
      rw [← List.append_assoc]
      exact hs.told (h2 (hs.source)) hv
    | pick hd =>
      obtain ⟨rfl, _⟩ := pick_same hd
      refine ⟨y ++ [], by rw [List.append_nil]; exact h1, fun _ => ?_⟩
      rw [← List.append_assoc]
      exact (h2 rfl).act (.more hd)

/-- An instruction that shows something is a step of the lines with its exchanges. -/
theorem Cast.Acts.tells (ha : Z.Acts img Q μ ν o T T') (h : Z.Tells T x) :
    ∃ y, Z.Tells T' (x ++ y) ∧ ∀ p, .mark p ∈ y → img.ann μ.t.rip = some (.mark p) := by
  have none : Z.Tells T x → ∃ y, Z.Tells T (x ++ y) ∧ ∀ p, .mark p ∈ y → img.ann μ.t.rip = some (.mark p) :=
    fun h => ⟨[], by rw [List.append_nil]; exact h, nofun⟩
  have step : ∀ {c J u v d d'} {e : Option Deed}, u.Step e v → Z.Tells ⟨c, J, u, d⟩ x →
      ∃ y, Z.Tells ⟨c, J, v, d'⟩ (x ++ y) ∧ ∀ p, .mark p ∈ y → img.ann μ.t.rip = some (.mark p) :=
    fun hs h => ⟨exOf _, fun hv => hs.told (h (hs.source)) hv, fun p hp => by
      have h1 := quiet_marks hs
      rw [marksOf, List.filterMap_eq_nil_iff] at h1
      cases h1 _ hp⟩
  cases ha with
  | held _ _ h1 | drop _ _ _ h1 | noted _ _ h1 | map _ _ h1 | noRoom _ _ h1 | send _ _ _ _ _ h1 | look _ _ h1
    | miss _ _ h1 | wait _ h1 | intr _ h1 => first
    | exact step h1 h
    | cases h1 with
      | more hd hx =>
        refine ⟨_, fun _ => (h rfl).act (.more hd), fun p hp => ?_⟩
        cases hx <;> cases List.mem_singleton.mp hp
        exact Bears.ann ‹_›
      | free _ hr _ =>
        exact ⟨[], fun _ => (h rfl).act (.free hr), nofun⟩
  | exit _ _ _ _ h1 => exact step h1 h
  | denied _ _ hu =>
    cases hu with
    | place _ hd => exact ⟨_, fun _ => (h rfl).act (.more hd), fun p hp => by cases List.mem_singleton.mp hp⟩
  | given | enter | leave | unmap | lent | asked => exact ⟨[], by rw [List.append_nil]; exact h, nofun⟩
  | lock _ _ hd | unlock _ _ hd =>
    exact ⟨_, fun _ => (h rfl).act (.more hd), fun p hp => by cases List.mem_singleton.mp hp⟩
  | started => exact ⟨_, fun _ => (h rfl).act (.more .started), fun p hp => by cases List.mem_singleton.mp hp⟩
  | refused => exact ⟨_, fun _ => (h rfl).act (.more .notStarted), fun p hp => by cases List.mem_singleton.mp hp⟩
  | joined => exact ⟨_, fun _ => (h rfl).act (.more .join), fun p hp => by cases List.mem_singleton.mp hp⟩

/-- A step of a thread goes on with its exchanges, and marks what the trace shows. -/
theorem Cast.Turn.tells (h : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[i]? = some (s, e))
    (ht : Z.Tells (γ k) x) : ∃ y, Z.Tells (γ' k) (x ++ y) ∧ ∀ p, .mark p ∈ y → tr.op img i = some (.mark p) := by
  rcases h.tale with ⟨v, hv, ha⟩ | ⟨_, _, h1⟩
  · obtain ⟨y, h1, h2⟩ := ht.hush hv
    obtain ⟨z, h3, h4⟩ := ha.tells h2
    refine ⟨y ++ z, by rw [← List.append_assoc]; exact h3, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · have h5 : p ∈ marksOf y := List.mem_filterMap.mpr ⟨_, hp, rfl⟩
      rw [h1] at h5
      cases h5
    · have h5 := h4 p hp
      rw [show μ.t.rip = t.rip by rw [h.sees]; rfl] at h5
      rw [S.Ledger.op_read hq h.stepped.step h.stepped.before h.stepped.how, h5]
      rfl
  · rw [h1]
    exact ⟨[], by rw [List.append_nil]; exact ht, nofun⟩

end Gabbro.Core.Lang.M0a.OnS
