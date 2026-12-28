module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Digest

/-
  The key a context makes is input: made at another place it is another key, and the tag under it is another one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a
open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Makes a key, tags a word under it and sends the tag. -/
def tagCode (n : Nat) : Code :=
  { instr := fun pc => match pc with
      | 0 => some (.const 1 1)
      | 1 => some (.alloc 0 1 0 1 0 (fun _ => none) false)
      | 2 => some (.mac 2 0 3 n)
      | 3 => some (.send 4 2 0 0 false none)
      | _ => none
    entry := fun _ => 0 }

/-- A keyed hash of its own for every key, as `CryptoOk` asks. -/
def lineHw : Hw := { hwZero with
  hash := Nat.pair, keyOf := Nat.pair, mac := fun k d => ((Nat.unpair k).1 + (Nat.unpair k).2 * d) % 2 ^ 64 }

theorem lineHw_ok : lineHw.CryptoOk := by
  have hmod : ∀ a b d : Nat, (a % 2 ^ 64 + b % 2 ^ 64 * d) % 2 ^ 64 = (a + b * d) % 2 ^ 64 := by
    intro a b d
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d₂ b g _ _ _ _
    refine ⟨(b + g * d₂) % 2 ^ 64, 0, Nat.mod_lt _ (Nat.two_pow_pos 64), Nat.two_pow_pos 64, ?_⟩
    simp only [lineHw, Nat.unpair_pair, Nat.zero_mul, Nat.add_zero, Nat.mod_mod]
  · intro b g b' g' _ _ _ _ h
    exact Nat.pair_eq_pair.mp h
  · intro b g d d' _ _ hne hd hd'
    refine ⟨(b + (2 ^ 64 - d)) % 2 ^ 64, (g + 1) % 2 ^ 64, Nat.mod_lt _ (Nat.two_pow_pos 64),
      Nat.mod_lt _ (Nat.two_pow_pos 64), ?_, ?_⟩
    · simp only [lineHw, Nat.unpair_pair, Nat.mod_mod, hmod, Nat.add_mul, Nat.one_mul]
      exact shift_mod_eq hd
    · simp only [lineHw, Nat.unpair_pair, Nat.mod_mod, hmod, Nat.add_mul, Nat.one_mul]
      exact shift_mod_ne hne hd hd'

def tagHw : Hw := goodHw lineHw false (fun _ => 0) (fun _ => 0)

/-- What context `0` is told when its key lies at `b`. -/
def tagTold (b : Nat) : List (Option Axiomatic.Ev) :=
  [none, some (.alloc 0 b 1 0 0 0 .key 0 0 (fun _ => none) 0), none, none, none, none, none]

theorem tag_run {n : Nat} (hn : n = 0) (d : Decl) (h0 : d.outside 0 = false) (b : Nat) (hb : b ≤ 8) :
    ∃ L, codeRuns (tagCode n) d tagHw (Execution.ofList L (fun _ => 0) none (fun _ => 0)) ∧
      L.all (fun e => homely e && e.ctx == 0) = true ∧
      toldOf 0 L = tagTold b ∧ ((Port.thread 0 L)[5]?).map payloadIn = some (b % 2 ^ 64) ∧
      L[2]? = some (.alloc 0 b 1 0 0 0 .key 0 1 (fun _ => none) 0) := by
  have f : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal d u := fun h1 h2 hf => by
    rw [hf 0 h1 h0] at h2; cases h2
  refine ⟨_, ⟨_, _, .cons _ (.act (c := 0) (i := .const 1 1) (f rfl rfl) h0 rfl rfl rfl (.const 1 1))
    (.cons _ (.act (c := 0) (i := .alloc 0 1 0 1 0 (fun _ => none) false) (f rfl rfl) h0 rfl rfl rfl
      (.alloc 0 1 0 1 0 (fun _ => none) false b Nat.one_pos (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (Nat.le_trans (Nat.add_le_add_right hb 1) (Nat.le_of_ble_eq_true rfl))
        (fun _ _ h => by cases h) (Hw.inPool_none rfl)))
    (.cons _ (.act (c := 0) (i := .mac 2 0 3 n) (f rfl rfl) h0 rfl rfl rfl (.mac 2 0 3 n))
    (.cons _ (.act (c := 0) (i := .send 4 2 0 0 false none) (f rfl rfl) h0 rfl rfl rfl (.send 4 2 0 0 false none))
      (.refl _)))), rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · subst hn
    exact Eq.refl (tagTold b)
  · subst hn
    refine (rfl : _ = some (((Nat.unpair (Nat.pair b 0)).1 + (Nat.unpair (Nat.pair b 0)).2 * 0) % 2 ^ 64 %
      2 ^ 64)).trans ?_
    rw [Nat.unpair_pair, Nat.mod_mod]
    rfl
  · subst hn
    exact Eq.refl (some (Axiomatic.Ev.alloc 0 b 1 0 0 0 .key 0 1 (fun _ => none) 0))

/-- **One machine, the key at two places**: the tag of a word under a key the program made. -/
theorem tag_apart (d : Decl) (h0 : d.outside 0 = false) : (∀ i, _root_.Gabbro.Core.Kept i → (catalogue i).holds tagHw) ∧
    ∃ x y, codeRuns (tagCode 0) d tagHw x ∧ codeRuns (tagCode 0) d tagHw y ∧ (∃ θ, InputsAgree d.outside x y 0 θ) ∧
      ∀ θ, ∃ fs fs', x.CourseIn d.outside 0 0 fs ∧ y.CourseIn d.outside 0 0 fs' ∧
        ¬ ((fs.map (Ev.renamed θ)) <+: fs' ∨ fs' <+: (fs.map (Ev.renamed θ))) := by
  obtain ⟨L, r, a, t, w, -⟩ := tag_run rfl d h0 0 (Nat.zero_le _)
  obtain ⟨L', r', a', t', w', -⟩ := tag_run rfl d h0 8 (Nat.le_refl _)
  refine ⟨fun i k => goodHw_row lineHw_ok _ _ _ k, _, _, r, r',
    apart_of h0 a a' (θ := Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)) (Equiv.injective _) ?_ w w' nofun⟩
  rw [t, t']
  have e : instBase (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)) 0 0 = 8 ∧
      instGen (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)) 0 0 = 0 := by
    unfold instBase instGen
    rw [Equiv.swap_apply_left, Nat.unpair_pair]
    exact ⟨rfl, rfl⟩
  have e' : Ev.renamed (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0))
      (.alloc 0 0 1 0 0 0 .key 0 0 (fun _ => none) 0) = .alloc 0 8 1 0 0 0 .key 0 0 (fun _ => none) 0 := by
    show Axiomatic.Ev.alloc 0 (instBase _ 0 0) 1 (instGen _ 0 0) 0 0 .key 0 0 (fun _ => none) 0 = _
    rw [e.1, e.2]
  unfold tagTold
  simp only [List.map_cons, List.map_nil, Option.map_some, Option.map_none, e']

theorem Homely.viewed {o : Ctx → Bool} {x : Execution} {L : List Axiomatic.Ev} (H : Homely o x L) (c : Nat) :
    x.InputViewIn o c 0 (toldOf c L) := by
  have h : x.InputViewIn o c 0 _ := ⟨Port.seenAt c L, Port.seenAt_sorted c L, fun i =>
    ⟨fun h => have h := H.cand.mpr (Port.mem_seenAt.mp h); ⟨h, .inl (H.inCourse.mpr h)⟩,
      fun h => Port.mem_seenAt.mpr (H.cand.mp h.1)⟩, rfl⟩
  exact H.view h ▸ h

/-- The two places of the key are no longer the same input. -/
theorem tag_kept {o : Ctx → Bool} (h0 : o 0 = false) {L L' : List Axiomatic.Ev}
    (a : L.all (fun e => homely e && e.ctx == 0) = true) (a' : L'.all (fun e => homely e && e.ctx == 0) = true)
    (t : toldOf 0 L = tagTold 0) (t' : toldOf 0 L' = tagTold 8)
    (m : L[2]? = some (.alloc 0 0 1 0 0 0 .key 0 1 (fun _ => none) 0)) :
    ¬ ∃ θ, InputsAgree o (Execution.ofList L (fun _ => 0) none (fun _ => 0))
        (Execution.ofList L' (fun _ => 0) none (fun _ => 0)) 0 θ ∧
      KeysAgree (Execution.ofList L (fun _ => 0) none (fun _ => 0)) tagHw.keyOf tagHw.keyOf θ := by
  have c : ∀ {L : List Axiomatic.Ev}, L.all (fun e => homely e && e.ctx == 0) = true →
      ∀ e ∈ L, homely e = true ∧ o e.ctx = false :=
    fun a e he => ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).1,
      (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).2 : e.ctx = 0) ▸ h0⟩
  have H : Homely o (Execution.ofList L (fun _ => 0) none (fun _ => 0)) L := ⟨fun _ => rfl, c a⟩
  have H' : Homely o (Execution.ofList L' (fun _ => 0) none (fun _ => 0)) L' := ⟨fun _ => rfl, c a'⟩
  rintro ⟨θ, ⟨_, A⟩, K⟩
  have V := H.viewed 0
  have V' := H'.viewed 0
  rw [t] at V
  rw [t'] at V'
  have e : (tagTold 0).map (Option.map (Ev.renamed θ)) = tagTold 8 := by
    rcases A 0 _ _ V V' with h | h
    · exact h.eq_of_length rfl
    · exact (h.eq_of_length rfl).symm
  have e1 := congrArg (fun l => l[1]?) e
  have e2 : instBase θ 0 0 = 8 := by
    have := Option.some.inj (Option.some.inj e1)
    exact congrArg (fun e : Axiomatic.Ev => match e with | .alloc _ b .. => b | _ => 0) this
  have k := K 2 0 1 0 0 0 0 (.inl ⟨_, _, _, _, m⟩)
  rw [e2] at k
  have k' : Nat.pair 0 0 = Nat.pair 8 (instGen θ 0 0) := k
  exact absurd (Nat.pair_eq_pair.mp k').1 (by omega)

end Gabbro.Core.Lang.M0a
