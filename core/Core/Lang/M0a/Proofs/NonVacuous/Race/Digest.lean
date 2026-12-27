module

public import Core.Lang.M0a.Proofs.NonVacuous.Race.Breaks

/-
  Two machines that hash differently: a program that sends a digest does so on both, and the digests differ.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a
open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Hashes two words and sends the digest. -/
def digestCode : Code :=
  { instr := fun pc => match pc with
      | 0 => some (.hash 1 0 0)
      | 1 => some (.send 0 1 0 0 false none)
      | _ => none
    entry := fun _ => 0 }

/-- Hardware on which every row holds and whose hash gives `n`. -/
noncomputable def digestHw (n : Nat) : Hw :=
  goodHw { keyedHw with hash := fun _ _ => n } false (fun _ => 0) (fun _ => 0)

theorem digest_rows (n : Nat) {i : Nat} (k : _root_.Gabbro.Core.Kept i) : (catalogue i).holds (digestHw n) :=
  goodHw_row (h := { keyedHw with hash := fun _ _ => n }) keyedHw_ok _ _ _ k

/-- The executions of a code on A. -/
def codeRuns (code : Code) (d : Decl) (h : Hw) (x : Execution) : Prop :=
  ∃ es u, ReachesBy (CStep code d h) (codeInit code (fun _ => 0) none) es u ∧
    x = Execution.ofList (AB.readRun (State.empty (fun _ => 0) none) [] (emitted CEv.emit es)) (fun _ => 0) none
      (fun _ => 0)

def payloadIn : Axiomatic.Ev → Nat
  | .send _ m _ _ _ => m.payload
  | _ => 0

theorem payload_renamed (θ : Nat → Nat) (e : Axiomatic.Ev) : payloadIn (e.renamed θ) = payloadIn e := by cases e <;> rfl

theorem digest_run (d : Decl) (h0 : d.outside 0 = false) (n : Nat) : ∃ L, codeRuns digestCode d (digestHw n)
    (Execution.ofList L (fun _ => 0) none (fun _ => 0)) ∧ L.all (fun e => homely e && e.ctx == 0) = true ∧
      toldOf 0 L = [none, none, none] ∧ ((Port.thread 0 L)[1]?).map payloadIn = some (n % 2 ^ 64) := by
  have f : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal d u := fun h1 h2 hf => by
    rw [hf 0 h1 h0] at h2; cases h2
  refine ⟨_, ⟨_, _, .cons _ (.act (c := 0) (i := .hash 1 0 0) (f rfl rfl) h0 rfl rfl rfl (.hash 1 0 0))
    (.cons _ (.act (c := 0) (i := .send 0 1 0 0 false none) (f rfl rfl) h0 rfl rfl rfl (.send 0 1 0 0 false none))
      (.refl _)), rfl⟩, ?_, ?_, ?_⟩
  · exact rfl
  · exact rfl
  · exact rfl

/-- Two event lists of context `0` whose inputs agree under some renaming and whose courses carry different words. -/
theorem apart_of {o : Ctx → Bool} (h0 : o 0 = false) {L L' : List Axiomatic.Ev}
    (a : L.all (fun e => homely e && e.ctx == 0) = true) (a' : L'.all (fun e => homely e && e.ctx == 0) = true)
    {θ : Nat → Nat} (hθ : Function.Injective θ) (t : (toldOf 0 L).map (Option.map (Ev.renamed θ)) = toldOf 0 L')
    {n v v' : Nat} (w : ((Port.thread 0 L)[n]?).map payloadIn = some v)
    (w' : ((Port.thread 0 L')[n]?).map payloadIn = some v') (hv : v ≠ v') :
    (∃ θ, InputsAgree o (Execution.ofList L (fun _ => 0) none (fun _ => 0))
        (Execution.ofList L' (fun _ => 0) none (fun _ => 0)) 0 θ) ∧
      ∀ θ, ∃ fs fs', (Execution.ofList L (fun _ => 0) none (fun _ => 0)).CourseIn o 0 0 fs ∧
        (Execution.ofList L' (fun _ => 0) none (fun _ => 0)).CourseIn o 0 0 fs' ∧
        ¬ ((fs.map (Ev.renamed θ)) <+: fs' ∨ fs' <+: (fs.map (Ev.renamed θ))) := by
  have c : ∀ {L : List Axiomatic.Ev}, L.all (fun e => homely e && e.ctx == 0) = true →
      ∀ e ∈ L, homely e = true ∧ e.ctx = 0 :=
    fun a e he => ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).1,
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).2⟩
  have H : Homely o (Execution.ofList L (fun _ => 0) none (fun _ => 0)) L :=
    ⟨fun _ => rfl, fun e he => ⟨(c a e he).1, (c a e he).2 ▸ h0⟩⟩
  have H' : Homely o (Execution.ofList L' (fun _ => 0) none (fun _ => 0)) L' :=
    ⟨fun _ => rfl, fun e he => ⟨(c a' e he).1, (c a' e he).2 ▸ h0⟩⟩
  refine ⟨⟨θ, hθ, fun k vs vs' g g' => ?_⟩, fun θ => ⟨_, _, H.course.mpr rfl, H'.course.mpr rfl, fun h => ?_⟩⟩
  · rw [H.view g, H'.view g']
    by_cases h2 : k = 0
    · subst h2; rw [t]; exact .inl (List.prefix_refl _)
    · have : toldOf k L = [] := by
        unfold toldOf Port.thread
        rw [List.filter_eq_nil_iff.mpr fun e he h => h2 ((Port.seenBy_iff.mp h).1.symm.trans (c a e he).2)]
        rfl
      rw [this]; exact .inl List.nil_prefix
  · obtain ⟨p, hp, hp'⟩ := Option.map_eq_some_iff.mp w
    obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp w'
    have h2 := congrArg payloadIn (prefix_at h (by rw [List.getElem?_map, hp]; rfl) hq)
    rw [payload_renamed, hp', hq'] at h2
    exact hv h2

/-- **Two machines that keep every row and differ in the hash alone**: the same inputs, two courses. -/
theorem two_hardware (d : Decl) (h0 : d.outside 0 = false) : ∃ h h' : Hw,
    (∀ i, _root_.Gabbro.Core.Kept i → (catalogue i).holds h) ∧
    (∀ i, _root_.Gabbro.Core.Kept i → (catalogue i).holds h') ∧ h.faults = false ∧ h'.faults = false ∧
    ∃ x y, codeRuns digestCode d h x ∧ codeRuns digestCode d h' y ∧ (∃ θ, InputsAgree d.outside x y 0 θ) ∧
      ∀ θ, ∃ fs fs', x.CourseIn d.outside 0 0 fs ∧ y.CourseIn d.outside 0 0 fs' ∧
        ¬ ((fs.map (Ev.renamed θ)) <+: fs' ∨ fs' <+: (fs.map (Ev.renamed θ))) := by
  obtain ⟨L, r, a, t, w⟩ := digest_run d h0 1
  obtain ⟨L', r', a', t', w'⟩ := digest_run d h0 2
  exact ⟨digestHw 1, digestHw 2, fun _ => digest_rows 1, fun _ => digest_rows 2, rfl, rfl, _, _, r, r',
    apart_of h0 a a' (θ := id) (fun _ _ h => h) (by rw [t, t']; rfl) w w' nofun⟩

end Gabbro.Core.Lang.M0a
