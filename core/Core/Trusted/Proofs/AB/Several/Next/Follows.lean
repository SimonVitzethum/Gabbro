module

public import Core.Trusted.Proofs.AB.Several.Next.Goes
public import Core.Trusted.Proofs.AB.Several.Next.Runs
public import Core.Trusted.Proofs.AB.Several.Next.Since
public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Trusted.Axiomatic.Liveness

/-
  An execution of B of a program with several contexts goes on as long as A does (`Watch.follows`): where a context that
  was started has not ended, the run of A beside it can go on in some context, and this context can add an event in B.
  How often a context worked in B is bounded by its instructions in that run (`Watch.toiled`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {c : Ctx} {e : Ev}

/-- The context `c` of A was started, has not ended and can run the instruction it stands at: a join waits for one that
    has ended, and a lock is asked for once or taken by the one whose turn it is. -/
structure _root_.Gabbro.Core.Ref.CSys.Free (code : Code) (u : CSys) (c : Ctx) : Prop where
  started : u.ref.started c = true
  running : u.ref.ended c = false
  goes : ∃ ins, code.instr (u.ctl c).pc = some ins ∧ (∀ r, ins = .join r → u.ref.ended ((u.ctl c).reg r) = true) ∧
    ∀ l r, ins = .lock l r → u.ref.ticket c l = none ∨
      u.ref.locks l = none ∧ u.ref.ticket c l = some (u.ref.serving l)

section ends

variable (S : Several code decl hw dom x) (H : Footing code decl hw dom x k₀ x.size R u run ix L)
include S H

/-- What no crash follows comes since the last start. -/
theorem Footing.sinceStart {a : Nat} (h : ∀ k, a < k → ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm))
    (h1 : x.event a ≠ some .crash) : k₀ ≤ a := by
  rcases H.base with h2 | ⟨j, rfl, h2⟩
  · rw [h2]; exact Nat.zero_le _
  · refine Nat.lt_of_not_le fun h3 => ?_
    rcases Nat.lt_or_eq_of_le h3 with h3 | rfl
    · exact h j h3 (.inl h2)
    · exact h1 h2

/-- A context that A has not ended has not ended in B. -/
theorem Footing.notEnded (h : u.ref.ended c = false) : x.NotEnded c := by
  intro i shp h1
  have h2 : x.event i = some (.endCtx c shp) := h1.resolve_right fun ⟨_, _, _, h2⟩ => S.plain _ _ h2
  refine Classical.byContradiction fun h3 => ?_
  have h4 := H.sinceStart S (a := i) (fun k h4 h5 => h3 ⟨k, h4, h5⟩) (by rw [h2]; nofun)
  rw [H.even.ended i c shp h4 (S.wf.lt_size h2) h2] at h
  cases h

/-- A context started and not ended in B is so on A. -/
theorem Footing.begun (h : x.StartedThisStart c) (hn : x.NotEnded c) :
    u.ref.started c = true ∧ u.ref.ended c = false := by
  constructor
  · rcases h with rfl | ⟨i, c0, d, h1, h2⟩
    · exact H.even.main
    · exact H.even.started i c0 c d (H.sinceStart S (fun k h3 => not_or.mpr (h2 k h3)) (by rw [h1]; nofun))
        (S.wf.lt_size h1) h1
  · refine Bool.eq_false_iff.mpr fun h1 => ?_
    obtain ⟨a, shp, h2, h3, h4⟩ := H.endedEvent h1
    obtain ⟨k, h5, h6⟩ := hn a shp (.inl h4)
    exact H.up k (Nat.le_trans h2 (Nat.le_of_lt h5)) (h6.elim S.wf.lt_size S.wf.lt_size) h6

end ends

/-- Where a context of the program that has not ended stands on A at the end of the execution, and what it owes in B. -/
theorem Standing.stage {g : Ctx → Option (TCtl × Nat)} (H : Standing code decl hw dom x g k₀ x.size R u run ix L)
    (hw' : x.WellFormed) (hc : decl.outside c = false) {v : TCtl} (hg : g c = some (v, x.size)) :
    (v.owed ≠ none ∨ CtlRel x.log c x.size (u.ctl c) v) ∧ x.toil c k₀ x.size ≤ 2 * run.countP (·.paceOf c) := by
  obtain ⟨s, as, evs, h1, h2, h3, h4, h5⟩ := H.along c hc (by rw [hg]; exact Nat.le_refl _)
  have h6 : evs = [] := by
    cases evs with
    | nil => rfl
    | cons p evs =>
      obtain ⟨h7, -, h8, -⟩ := h1.is p List.mem_cons_self
      exact absurd (hw'.lt_size h8) (Nat.not_lt.mpr h7)
  subst h6
  rw [List.append_nil, hg] at h3
  obtain ⟨t, rfl, h7⟩ := h3.rest fun p hp => ⟨c, (h2 p hp).2⟩
  refine ⟨?_, Nat.le_trans (Nat.le_add_right _ _) h5⟩
  rcases h7 with rfl | ⟨p, -, h7⟩
  · exact .inr h4.2.1
  · exact .inl (by rw [h7]; nofun)

section follows

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- A run of A beside the whole execution, on the way to the control from which each context goes on. -/
theorem Watch.beside : ∃ (g : Ctx → Option (TCtl × Nat)) (k : Nat) (R : Root) (u : CSys) (run : Run) (ix : List Nat)
    (L : List Ev), Standing code decl hw dom x g k x.size R u run ix L ∧ ∀ c, decl.outside c = false → x.NotEnded c →
      ∃ evs v, x.EventsOf c evs ∧ g c = some (v, x.size) ∧ ∀ {y : Execution}, Carries x y x.size → ∀ rest,
        Thread y code hw c v rest → Thread y code hw c (t0 c) (evs ++ rest) := by
  obtain ⟨g, h1⟩ := W.exec.arrives
  obtain ⟨c₀, hc₀⟩ := Classical.skolem.mp fun c => ctl_of_restart (W.start c) x.log 0
  obtain ⟨k, R, u, run, ix, L, H, -⟩ := W.several.besideTo (g := fun c => (g c).map (·, x.size)) (fun c hc => by
    obtain ⟨evs, h2, h3, -⟩ := h1 c hc
    refine ⟨evs, ?_, ?_⟩
    · cases g c <;> exact (h2.left W.several.wf).until W.several.wf
    · rw [Option.map_map]
      cases hg : g c <;> (rw [hg] at h3; exact h3)) hc₀ (Nat.le_refl _) fun c => by
        cases g c <;> exact Nat.le_refl _
  refine ⟨_, k, R, u, run, ix, L, H, fun c hc hn => ?_⟩
  obtain ⟨evs, h2, -, h3⟩ := h1 c hc
  obtain ⟨v, h4, h5⟩ := h3 hn
  exact ⟨evs, v, h2, congrArg (Option.map _) h4, h5⟩

/-- **The execution goes on as long as A does.** -/
theorem Watch.follows {crew : Ctx → Prop} (hc : decl.outside c = false) (hs : x.StartedThisStart c)
    (hn : x.NotEnded c) (live : ∀ R u run L, Rooted code decl hw dom R → Reached code decl hw dom R u run L →
      u.ref.started c = true → u.ref.ended c = false → ∃ d, crew d ∧ decl.outside d = false ∧ u.Free code d) :
    ∃ d, crew d ∧ decl.outside d = false ∧ x.NotEnded d ∧ ∃ e : Ev, e.AddsOf d ∧ x.Takes e ∧
      ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom t0 img ua (x.snoc d e) := by
  have S := W.several
  obtain ⟨g, k, R, u, run, ix, L, H, h1⟩ := W.beside
  obtain ⟨h2, h3⟩ := H.begun S hs hn
  obtain ⟨d, h4, h5, F⟩ := live R u run L H.root H.reached h2 h3
  have h6 := H.notEnded S F.running
  obtain ⟨evs, v, h7, h8, h9⟩ := h1 d h5 h6
  -- the next event of `d`
  obtain ⟨e, E⟩ : ∃ e, x.AddsFor code hw decl.outside u.ref d v e := by
    cases h10 : v.owed with
    | some p => exact adds_owed S.wf S.handoff h10
    | none =>
      have C := (H.stage S.wf h5 h8).1.resolve_left fun h => h h10
      obtain ⟨ins, h11, h12, h13⟩ := F.goes
      refine H.adds S h5 F.started F.running C h10 (by rw [← C.pc]; exact h11) (fun r h => ?_) h13
      have := h12 r h
      rwa [C.reg] at this
  refine ⟨d, h4, h5, h6, e, E.adds, E.takes, ?_⟩
  have hd := H.homes S
  refine W.exec.addsOf S.plain hd h5 E.adds E.takes ?_ (fun h => ?_) (H.unheld S E.adds E.granted) h7
    (h9 (carries_snoc S.wf S.handoff E.adds S.plain E.takes hd) _ E.runs)
  · refine runtime_snoc S.wf S.handoff S.rt S.plain H.base H.le H.up H.even.locks
      (fun i c l h h' => W.taken H.base h h') E.adds E.takes (fun l h => ?_) (fun l r h => ?_) fun c' h => ?_
    · have := E.granted; rw [h] at this; exact this
    · have := E.granted; rw [h] at this; exact this
    · have := E.granted
      rw [h] at this
      obtain ⟨a, shp, h10, -, h11⟩ := H.endedEvent this
      exact ⟨a, shp, h11, fun j h12 h13 => H.up j (Nat.le_trans h10 (Nat.le_of_lt h12)) h13⟩
  · obtain ⟨a, c₀, d', h10, -, h11⟩ := H.startedEvent F.started h
    exact ⟨a, c₀, d', h11, fun j h12 h13 => H.up j (Nat.le_trans h10 (Nat.le_of_lt h12)) h13⟩

/-- **A context works no longer in B than on A.** -/
theorem Watch.toiled {B : Nat} (hc : decl.outside c = false) (hn : x.NotEnded c) {s : Nat}
    (hs : ∀ i, s ≤ i → x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm)
    (short : ∀ R u run L, Rooted code decl hw dom R → Reached code decl hw dom R u run L →
      2 * run.countP (·.paceOf c) ≤ B) : x.toil c s x.size ≤ B := by
  obtain ⟨g, k, R, u, run, ix, L, H, h1⟩ := W.beside
  obtain ⟨evs, v, -, h2, -⟩ := h1 c hc hn
  have h3 : k ≤ s := by
    rcases H.base with h3 | ⟨j, rfl, h3⟩
    · rw [h3]; exact Nat.zero_le _
    · exact Nat.lt_of_not_le fun h => (hs j h).1 h3
  exact Nat.le_trans (toil_mono h3) (Nat.le_trans (H.stage W.several.wf hc h2).2 (short R u run L H.root H.reached))

omit W in
/-- A context that is over does not end again: only answers come before its next event. -/
theorem _root_.Gabbro.Core.Axiomatic.Walks.not_over {o : Option TCtl} {i : Nat} {shp : Nat} {rest : List (Nat × Ev)} :
    ∀ {as : List (Nat × Ev)}, (∀ p ∈ as, ∃ m, p.2 = .recv c m) → ∀ {cell d : Nat} {tk : Touch},
      ¬ Walks x code hw c o (.over cell d tk) (as ++ (i, .endCtx c shp) :: rest)
  | [], _, _, _, _, h => by
    cases h with
    | go _ _ _ _ _ h1 _ => cases h1.go nofun
  | p :: as, ha, _, _, _, h => by
    obtain ⟨m, hm⟩ := ha p List.mem_cons_self
    cases h with
    | go _ _ _ _ _ h1 h2 =>
      obtain rfl := h1.answer ⟨c, m, hm⟩
      exact Walks.not_over (fun p hp => ha p (List.mem_cons_of_mem _ hp)) h2

/-- **A context worked no longer in B than on A up to its end.** -/
theorem Watch.toiledTo {B i shp : Nat} (hc : decl.outside c = false) (he : x.event i = some (.endCtx c shp)) {s : Nat}
    (hs : ∀ i, s ≤ i → x.event i ≠ some .crash ∧ x.event i ≠ some .crashWarm)
    (short : ∀ R u run L, Rooted code decl hw dom R → Reached code decl hw dom R u run L →
      2 * run.countP (·.paceOf c) ≤ B) : x.toil c s i ≤ B := by
  have hi := W.several.wf.lt_size he
  obtain ⟨g, h1⟩ := W.exec.arrives
  obtain ⟨c₀, hc₀⟩ := Classical.skolem.mp fun c => ctl_of_restart (W.start c) x.log 0
  have hm : ∀ c, x.goal ((g c).map (·, x.size)) = x.size := fun c => by cases g c <;> rfl
  obtain ⟨k, R, u, run, ix, L, H, -⟩ := W.several.besideTo (g := fun c => (g c).map (·, x.size)) (fun c hc => by
    obtain ⟨evs, h2, h3, -⟩ := h1 c hc
    refine ⟨evs, ?_, ?_⟩
    · rw [hm]
      exact (h2.left W.several.wf).until W.several.wf
    · rw [Option.map_map]
      cases hg : g c <;> (rw [hg] at h3; exact h3)) hc₀ (Nat.le_of_lt hi) fun c => by
        rw [hm]
        exact Nat.le_of_lt hi
  have h3 : k ≤ s := by
    rcases H.base with h3 | ⟨j, rfl, h3⟩
    · rw [h3]; exact Nat.zero_le _
    · exact Nat.lt_of_not_le fun h => (hs j h).1 h3
  obtain ⟨st, as, evs, h4, h5, h6, -, h8⟩ := H.along c hc (Nat.le_of_lt (by rw [hm]; exact hi))
  obtain ⟨rest, rfl, -⟩ := h4.head (by rw [hm]; exact hi) he (.inl ⟨rfl, rfl⟩)
  cases st with
  | over => exact absurd h6 (Walks.not_over fun p hp => (h5 p hp).2)
  | run t =>
    exact Nat.le_trans (toil_mono h3) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h8)
      (short R u run L H.root H.reached))

end follows

end Gabbro.Core.Axiomatic
