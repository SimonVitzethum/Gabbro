module

public import Core.Lang.M0a.Proofs.Image.Legs.Few
public import Core.Trusted.Platform.S.IdealS

/-
  The guarantees on machine S that a header leaves without an object: no text declares durable memory, a budget, a
  protocol, a share, a random question, a bound or a fault. And those about keys and marks of shared words, which rest
  on the one thread.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The declarations of a header, as far as they leave a guarantee without an object. -/
structure Bare (d : S.SDecl) : Prop where
  durable : d.durable = none
  budget : ∀ c, d.budget c = none
  protocol : ∀ c, d.protocol c = none
  share : ∀ c, d.share c = none
  recover : ∀ w, d.recover w = true
  deterministic : d.deterministic = false
  faults : d.faults = none
  random : ∀ q, d.random q = []
  ends : d.ends = []
  privacy : ∀ q, d.privacy q = none
  guess : ∀ q, d.guess q = none

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {tr : S.STrace}

section run

variable (h : Seen img tr s)

include h

theorem Seen.cryptoHygiene : S.CryptoHygiene tr img := by
  refine ⟨fun _ _ _ _ => h.no_key, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h.no_key,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h.no_key, fun _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ rip _ _ _ _ hc => ?_, ?_, fun _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ _ _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ hq => h.own_at hq,
    fun _ _ hq => h.own_at hq⟩
  · cases h.code rip _ hc
  · intro _ _ _ _ _ label _ _ _ _ _ _ ho
    exact absurd ho (h.not_op (Bool.and_false (label == 0)))

theorem Seen.sharedMarked : S.SharedMarked tr img hw := by
  intro i acc s₁ k rip ha _ _ hor
  have h0 := h.access ha
  rcases hor with ⟨j, y, hy, hn, _⟩ | ⟨q, a, _, _, hw'⟩ |
    ⟨c, _, _, _, k', _, _, _, _, hn, hk⟩ | ⟨j, s', k', a, hq, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, ho, _⟩
  · rcases hn with hn | hn
    · exact absurd ((h.touches hy).2.symm.trans hn) Bool.false_ne_true
    · exact absurd ((h.touches hy).1.trans h0.symm) hn
  · exact absurd hw' h.no_window
  · refine absurd (Eq.trans ?_ h0.symm) hn
    rcases hk with hk | ⟨_, _, hk, _⟩ <;> exact h.thread hk
  · exact (h.own_at hq).elim
  · exact absurd ho (h.not_op rfl)

variable (b : Bare img.decl)

include b

theorem Seen.budgetsMet : S.BudgetsMet tr img := fun d _ hd => by
  rw [b.budget] at hd
  cases hd

theorem Seen.crashConsistent : S.CrashConsistent tr img := fun _ _ _ _ _ _ _ => b.recover _

theorem Seen.protocolsKept : S.ProtocolsKept tr img := fun ch _ hd => by
  rw [b.protocol] at hd
  cases hd

theorem Seen.no_reveal (rip : Nat) (entry : Nat × Nat) : img.reveals rip entry = false := by
  rw [S.SImage.reveals]
  split
  · rename_i ha _
    rcases h.ann rip with h | h | h | h | h | h <;> rw [h] at ha <;> cases ha
  · rfl

theorem Seen.releasesDeclared : S.ReleasesDeclared tr img := by
  refine ⟨fun c i j _ => ?_, fun _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)⟩
  have none_shown : ∀ k, tr.reveals img k = none := fun k => by
    rw [S.STrace.reveals]
    split
    · split
      · rw [h.no_reveal b]
        rfl
      · rfl
    · rfl
  rw [List.countP_eq_zero.mpr fun k _ => by rw [none_shown k]; exact fun h => by cases (Bool.and_eq_true_iff.mp h).2]
  exact Nat.zero_le _

end run

section image

variable (b : Bare img.decl)

include b

theorem Bare.persistent (x : Nat) : S.Taint.inDurable img x = false := by
  rw [S.Taint.inDurable, b.durable]

theorem Bare.sharesKept : S.SharesKept img os hw := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ hd => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd => ?_⟩ <;>
  · rw [b.share] at hd
    cases hd

theorem Bare.deterministic' (os' : S.Os) (hw' : S.SHw) : S.Deterministic img os os' hw hw' := fun hd => by
  rw [b.deterministic] at hd
  cases hd

theorem Bare.faultsMasked : S.FaultsMasked img os hw := by
  refine ⟨fun _ _ hd => ?_, fun _ _ hd => ?_⟩ <;>
  · rw [b.faults] at hd
    cases hd

/-- What an image that draws nothing keeps of the probabilistic guarantees rests on what it says of its end. -/
theorem Bare.probGuarantees (ht : ∀ c, img.decl.terminates c = true → ∀ A, S.ValidSF img os hw A →
      ∃ n, ∀ m, S.probSF img os hw A (fun h => S.WithoutEndS img os hw c n (S.beforeHwS h)) m = 0)
    (he : ∀ c b, img.decl.expected c = some b → ∀ A, S.ValidSF img os hw A →
      ∀ m, S.expSF img os hw A (fun h => (S.stepsOfS img os c (S.beforeHwS h) : ℚ)) m ≤ b) :
    S.ProbGuaranteesS img os hw := by
  refine ⟨fun q ws hd hn => absurd (hd.symm.trans (b.random q)) hn, fun A hA _ _ => ⟨fun c n p r hd => ?_,
    fun c hd ε hε => ?_, fun c n hd => he c n hd A hA, fun q p r A' ℓ hd => ?_, fun q p r n hd => ?_⟩⟩
  · rw [b.ends] at hd
    cases hd
  · obtain ⟨n, h⟩ := ht c hd A hA
    exact ⟨n, fun m => le_trans (le_of_eq (h m)) (le_of_lt hε)⟩
  · rw [b.privacy] at hd
    cases hd
  · rw [b.guess] at hd
    cases hd

end image

/-- The calls of an image are calls of the contract. -/
theorem Seen.effect (h : Seen img tr s) (hx : ∀ n, os.exits n = true ↔ n = 4) {i k n r : Nat} {s₁ : S.SState}
    {args : List Nat} {ps : List S.Pending} (hq : tr[i]? = some (s₁, .call k n args r ps)) :
    (img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨ img.io.mapsKind n args ∨
      (img.io.grants n args).isSome ∨ (img.io.revokes n args).isSome ∨ img.io.spawns n = true ∨ os.exits n = true ∨
      img.io.stops n = true ∨ (img.io.unmaps n args).isSome ∨ (img.io.awaits n args).isSome ∨
        (img.io.commits n args).isSome := by
  rw [h.io]
  rcases h.calls _ (List.mem_of_getElem? hq) k n args r ps rfl with rfl | rfl | rfl | ⟨rfl, h2⟩ | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (.inl (.inl rfl)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ((hx 4).mpr rfl)))))))
  · refine .inr (.inl ?_)
    show (if 9 = 0 then some (args.getD 0 0) else if 9 = 9 ∧ args.getD 2 0 ≠ 0 then some (args.getD 0 0)
      else none).isSome = true
    rw [if_neg (Nat.succ_ne_zero 8), if_pos ⟨rfl, h2⟩]
    rfl
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  · exact .inr (.inl rfl)

end Gabbro.Core.Lang.M0a.OnS
