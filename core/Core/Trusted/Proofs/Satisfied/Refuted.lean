module

public import Core.Trusted.Proofs.Satisfied.NoiseHolds
public import Core.Trusted.Platform.S.System
import Mathlib.Tactic.Linarith

/-!
  Two indices of the list of the legs that compare runs on S. The probabilistic one falls for the noisy release with a
  smaller declared loss. The one on effects falls only where the code makes a call the contract has no name for, so no
  image whose templates make the calls of the contract breaks it.
-/

@[expose] public section

namespace Gabbro.Core.Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.S (LoneAct Lone Play)

variable {hw : S.SHw} {D : S.SDecl}

/-- No memory fault stands in a script. -/
theorem play_envelope {P : Play} {img : S.SImage} {os : S.Os} (F : P.Fits img os hw) (d n : Nat) :
    S.InEnvelope img (S.traceOf os (P.hist os hw d n)) := by
  intro k pt _
  have h : ((S.traceOf os (P.hist os hw d n)).filterMap fun p => match p.2 with
      | .fault a _ => some (a / 8)
      | _ => none) = [] := by
    refine List.filterMap_eq_nil_iff.2 fun p hp => ?_
    obtain ⟨s, e⟩ := p
    obtain ⟨i, -, he, -⟩ := F.mem_trace.1 hp
    cases ha : P.act d i <;> rw [ha] at he <;> cases he <;> rfl
  exact Nat.le_trans (Nat.le_of_eq (congrArg (fun l : List Nat => l.eraseDups.length) h)) (Nat.zero_le k)

/-- The noisy release loses a factor three: with a smaller one declared, the probabilistic leg is false. -/
theorem noisy_refuted (H : NoisyDecl D) {p r : Nat} (hp : D.privacy 0 = some (p, r)) (hr : 0 < r) (hs : p < 3 * r) :
    ¬ S.ProbGuaranteesS (noisyImg D) noisyOs hw := by
  intro h
  have F0 := noisy_fits (hw := hw) H Nat.two_pos
  have F1 := noisy_fits (hw := hw) H Nat.one_lt_two
  have hE : ∀ {x} (F : (noisyPlay x).Fits (noisyImg D) noisyOs hw), ∀ h,
      S.ReachedSF (noisyImg D) noisyOs hw ((noisyPlay x).adv noisyOs hw) h →
        S.InEnvelope (noisyImg D) (S.traceOf noisyOs h) := fun F h hh => by
    obtain ⟨d, -, he⟩ := F.reached hh
    rw [he]
    exact play_envelope F d _
  have hP := (h.2 _ F0.validSF F0.once (hE F0)).2.2.2.1 0 p r _ 0 hp F1.validSF F1.once (hE F1)
    ⟨0, noisy_alike H Nat.two_pos Nat.one_lt_two (.inr rfl)⟩ (noisy_alike H Nat.two_pos Nat.two_pos (.inl rfl))
    (noisy_alike H Nat.one_lt_two Nat.one_lt_two (.inl rfl)) 22 fun o => ∃ a t, S.SObs.call 4 a t ∈ o.1
  have hP' : S.probSF (noisyImg D) noisyOs hw ((noisyPlay 0).adv noisyOs hw) (fun h => ∃ a t, S.SObs.call 4 a t ∈
      S.observe (noisyImg D) hw 0 (S.traceOf noisyOs h)) 22 ≤ (p : ℚ) / r *
      S.probSF (noisyImg D) noisyOs hw ((noisyPlay 1).adv noisyOs hw) (fun h => ∃ a t, S.SObs.call 4 a t ∈
      S.observe (noisyImg D) hw 0 (S.traceOf noisyOs h)) 22 := hP
  rw [noisy_prob H Nat.two_pos, noisy_prob H Nat.one_lt_two, if_pos rfl, if_neg Nat.one_ne_zero] at hP'
  have hr' : (0 : ℚ) < r := Nat.cast_pos.2 hr
  have hs' : (p : ℚ) < 3 * r := by exact_mod_cast hs
  have hq : (p : ℚ) / r < 3 := (div_lt_iff₀ hr').2 hs'
  linarith

/-- Every call the contract has a number for is one it classifies. -/
theorem call_classified (n : Nat) (args : List Nat) (hn : n ≤ 11) (h9 : n = 9 → args.getD 2 0 ≠ 0) :
    (S.genericContract.io.output n args).isSome ∨ (S.genericContract.io.input n args).isSome ∨
    S.genericContract.io.mapsKind n args ∨ (S.genericContract.io.grants n args).isSome ∨
    (S.genericContract.io.revokes n args).isSome ∨ S.genericContract.io.spawns n = true ∨ n = 4 ∨
    S.genericContract.io.stops n = true ∨ (S.genericContract.io.unmaps n args).isSome ∨
    (S.genericContract.io.awaits n args).isSome := by
  match n, hn with
  | 0, _ => exact .inr (.inl rfl)
  | 1, _ => exact .inl rfl
  | 2, _ => exact .inr (.inr (.inl (.inl rfl)))
  | 3, _ => exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
  | 4, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
  | 5, _ => exact .inr (.inr (.inl (.inr rfl)))
  | 6, _ => exact .inr (.inr (.inr (.inl rfl)))
  | 7, _ => exact .inr (.inr (.inr (.inr (.inl rfl))))
  | 8, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  | 9, _ =>
    refine .inr (.inl ?_)
    show (if 9 = 0 then some (args.getD 0 0) else if 9 = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none).isSome = true
    rw [if_neg (by decide), if_pos ⟨rfl, h9 rfl⟩]
    rfl
  | 10, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  | 11, _ => exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))

/-- An image that breaks the leg on effects makes a call without a number in the contract, or a look that asks
    nothing. -/
theorem effects_refuted {img : S.SImage} {os : S.Os}
    (hio : img.io = { S.genericContract.io with blind := img.io.blind })
    (he : os.exits 4 = true) (h : ¬ S.EffectsFaithful img os hw) :
    ∃ tr, S.RunsWithin img os hw tr ∧ ∃ (i : Nat) (s : S.SState) (k n : Nat) (args : List Nat) (r : Nat)
      (ps : List S.Pending), tr[i]? = some (s, .call k n args r ps) ∧ (11 < n ∨ n = 9 ∧ args.getD 2 0 = 0) := by
  by_contra hc
  refine h fun tr htr i s k n args r ps hi => ?_
  have hn : n ≤ 11 := by
    by_contra h'
    exact hc ⟨tr, htr, i, s, k, n, args, r, ps, hi, .inl (Nat.not_le.1 h')⟩
  have h9 : n = 9 → args.getD 2 0 ≠ 0 := fun e e' => hc ⟨tr, htr, i, s, k, n, args, r, ps, hi, .inr ⟨e, e'⟩⟩
  rw [hio]
  rcases call_classified n args hn h9 with h | h | h | h | h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (h ▸ he)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))

end Gabbro.Core.Satisfied
