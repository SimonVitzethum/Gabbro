module

public import Core.Trusted.Proofs.Platform.S.Whole.Told
import all Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  Where a host maps memory is no behaviour of the program: one host maps one page at two places.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Maps a page and starts a region on it. -/
def pageImg : SImage := lineImg [(.movRI .rdi 4096, none), (.movRI .rax 2, none), (.syscall, none),
  (.movRI .rdx 0, some (.alloc .rax .rdi 0 0 0))]

/-- Maps a page and starts a region on it. -/
def pageRun (hw : SHw) (b : Nat) (tr : STrace) : Prop := ∃ s0 s1 s2 s3 t0 t1 t2 t3 s4,
  tr = [(s0, .exec 0 0), (s1, .exec 0 1), (s2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s3, .exec 0 3)] ∧
  SRun pageImg genericOs hw (SState.start genericOs) tr s4 ∧ s0.threads 0 = some t0 ∧ s1.threads 0 = some t1 ∧
  s2.threads 0 = some t2 ∧ s3.threads 0 = some t3 ∧ t0.entry = (0, 0) ∧ t1.entry = (0, 0) ∧ t2.entry = (0, 0) ∧
  t3.entry = (0, 0) ∧ t2.rip = 2 ∧ t3.rip = 3 ∧ t3.reg .rax = word b ∧ t3.reg .rdi = 4096

theorem page_runs (hw : SHw) (hb : hw.bufLimit = none) (b : Nat) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0)
    (h3 : b + 4096 ≤ 2 ^ 47) : ∃ tr, pageRun hw b tr := by
  obtain ⟨s1, S1, E1, -, m1, -, -⟩ := easy_start.set (img := pageImg) (hw := hw) hb (d := .rdi) (v := 4096) rfl rfl
  obtain ⟨s2, S2, E2, -, m2, -, -⟩ := E1.set (img := pageImg) hb (d := .rax) (v := 2) rfl rfl
  obtain ⟨s3, t3, S3, E3, -, m3, r3, e3, a3, q3⟩ := E2.map (img := pageImg) hb rfl rfl (n := 4096) (b := b) rfl h1 h2 h3
    (fun _ _ h => by rw [m2, m1] at h; cases h)
  obtain ⟨s4, S4, E4, -⟩ := E3.set (img := pageImg) hb (d := .rdx) (v := 0) (by rw [r3]; rfl) rfl
  rw [r3] at S4
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, .cons S1 (.cons S2 (.cons S3 (.cons S4 (.nil _)))), easy_start.first,
      E1.first,
    E2.first, E3.first, rfl, rfl, rfl, e3, rfl, r3, a3, (q3 .rdi nofun nofun nofun).trans rfl⟩

theorem filterMap_four {α : Type} (f : Nat → Option α) {a b : α} (h0 : f 0 = none) (h1 : f 1 = none)
    (h2 : f 2 = some a) (h3 : f 3 = some b) : (List.range 4).filterMap f = [a, b] := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl, List.filterMap_cons_none h0, List.filterMap_cons_none h1,
    List.filterMap_cons_some h2, List.filterMap_cons_some h3]
  rfl

variable {hw : SHw} {b : Nat} {tr tr' : STrace}

theorem page_op (h : pageRun hw b tr) :
    tr.op pageImg 3 = some (.alloc (word b) 4096 0 0 0 (layoutBytes 4096)) := by
  obtain ⟨s0, s1, s2, s3, t0, t1, t2, t3, s4, rfl, -, h0, h1, h2, h3, e0, e1, e2, e3, r2, r3, a3, d3⟩ := h
  unfold STrace.op
  show (s3.threads 0).map (fun t => SOp.read t _) = _
  rw [h3]
  show some (SOpV.alloc (t3.reg .rax) (t3.reg .rdi) 0 0 0 (layoutBytes (t3.reg .rdi))) = _
  rw [a3, d3]

theorem page_told (h : pageRun hw b tr) (h1 : 2 ^ 32 ≤ b) (h2 : b % 4096 = 0) (h3 : b + 4096 ≤ 2 ^ 47) (c : Nat) :
    toldIn pageImg tr tr' c 0 = if c = 0 then [some (0, [], 1, []), none] else [] := by
  obtain ⟨s0, s1, s2, s3, t0, t1, t2, t3, s4, rfl, -, h0, h1', h2', h3', e0, e1, e2, e3, r2, r3, a3, d3⟩ := h
  have m : (genericContract.io.maps 2 [4096, 0, 0, 0, 0, 0] b).isSome := by
    show (if _ then some (b, 4096) else none).isSome = true
    rw [if_pos ⟨.inl rfl, h1, h2, h3⟩]
    rfl
  unfold toldIn
  by_cases hc : c = 0
  · subst hc
    rw [if_pos rfl]
    refine filterMap_four _ (told_none ?_ ?_) (told_none ?_ ?_) ?_ ?_
    · exact input_set rfl h0 rfl
    · exact record_set rfl rfl h0 rfl rfl
    · exact input_set rfl h1' rfl
    · exact record_set rfl rfl h1' rfl rfl
    · exact told_some (input_map rfl rfl h2' rfl rfl m)
    · obtain ⟨w, hw'⟩ := record_mark (img := pageImg) (tr' := tr') (c := 0) (n := 0) (i := 3) (tr := [(s0, .exec 0 0),
        (s1, .exec 0 1), (s2, .call 0 2 [4096, 0, 0, 0, 0, 0] b []), (s3, .exec 0 3)]) rfl rfl h3' rfl rfl rfl
      exact told_blank (input_set rfl h3' rfl) hw'
  · have z : ∀ t : Thread, pageImg.decl.ctxOf t.entry ≠ some c := fun t h => hc (Option.some.inj h).symm
    rw [if_neg hc]
    refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
    have hi : i < 4 := List.mem_range.mp hi
    match i, hi with
    | 0, _ => exact told_none (input_set rfl h0 rfl) (record_other rfl rfl h0 (z _))
    | 1, _ => exact told_none (input_set rfl h1' rfl) (record_other rfl rfl h1' (z _))
    | 2, _ => exact told_none (input_other rfl h2' (z _)) (record_other rfl rfl h2' (z _))
    | 3, _ => exact told_none (input_set rfl h3' rfl) (record_other rfl rfl h3' (z _))

/-- **One host that maps one page at two places**: told the same, the mark of the program names two numbers. So what a
    mark names is compared by the mapping it lies in (`opIn`), not as a number. -/
theorem base_apart (hw : SHw) (hb : hw.bufLimit = none) : ∃ tr tr', RunsWithin pageImg genericOs hw tr ∧
    RunsWithin pageImg genericOs hw tr' ∧ (∀ c, toldIn pageImg tr tr' c 0 = toldIn pageImg tr' tr' c 0) ∧
    tr.op pageImg 3 ≠ tr'.op pageImg 3 := by
  obtain ⟨tr, h⟩ := page_runs hw hb (2 ^ 32) (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨tr', h'⟩ := page_runs hw hb (2 ^ 33) (by omega) (by omega) (by omega)
  have r : ∀ {b tr}, pageRun hw b tr → RunsWithin pageImg genericOs hw tr := fun h => by
    obtain ⟨s0, s1, s2, s3, t0, t1, t2, t3, s4, rfl, R, -⟩ := h
    refine ⟨⟨⟨_, R⟩, fun i s p a v he => ?_, fun i s p a he => ?_⟩, nofun⟩
    all_goals
      have := List.mem_of_getElem? he
      simp only [List.mem_cons, Prod.mk.injEq, reduceCtorEq, and_false, List.not_mem_nil, _root_.or_false] at this
  refine ⟨tr, tr', r h, r h', fun c => ?_, fun e => ?_⟩
  · rw [page_told h (Nat.le_refl _) (by omega) (by omega), page_told h' (by omega) (by omega) (by omega)]
  · rw [page_op h, page_op h'] at e
    have e : word (2 ^ 32) = word (2 ^ 33) := (SOpV.alloc.inj (Option.some.inj e)).1
    exact two_places e

end Gabbro.Core.S
