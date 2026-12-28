module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Others
public import Core.Trusted.Proofs.Ideal.MoveS.Shadow

/-
  A transient run is taken beside: what the core still holds is the same but for hidden words, and it shows the same
  addresses, branches and divisions.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

theorem forall₂_at {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l') {i : Nat}
    {a : α} (ha : l[i]? = some a) : ∃ b, l'[i]? = some b ∧ R a b := by
  induction h generalizing i with
  | nil => cases ha
  | cons h1 _ ih =>
    cases i with
    | zero => cases ha; exact ⟨_, rfl, h1⟩
    | succ i => exact ih ha

theorem wordsOf_mult {a len o w : Nat} (h : (wordsOf a len)[o]? = some w) : w % 8 = 0 := by
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
  exact Nat.mul_mod_left _ _

/-- The last byte of a word at a multiple of eight lies in that word. -/
theorem eighth_up {a : Nat} (h : a % 8 = 0) : (a + 7) / 8 = a / 8 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [Nat.mul_add_div (Nat.succ_pos 7), Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
  rfl

/-- The core of a quiet processor holds for a transient run nothing but the words the thread itself still has to
    write, and those are the same for both but for hidden bytes. -/
theorem Quiet.source (hq : Quiet hw) {s s' : SState} (h : Twins hid Γ s.threads s'.threads)
    (hm : SameMem hid s.mem s'.mem) (k : Nat) : SameSource hid (s.sampleOf hw k) (s'.sampleOf hw k) := by
  have n1 : ¬ hw.sampling = true := fun a => Bool.false_ne_true (hq.unsampled.symm.trans a)
  have n2 : ¬ hw.storeBypass = true := fun a => Bool.false_ne_true (hq.bypass.symm.trans a)
  have n3 : ¬ hw.specFollowsCode = false := fun a => Bool.false_ne_true (a.symm.trans hq.follows)
  have n4 : ¬ hw.divStaleSafe = false := fun a => Bool.false_ne_true (a.symm.trans hq.division)
  have none' : ∀ {a : Option Nat} {src : Src}, (∀ j p o, src ≠ .buf j p o) → src ≠ .zero →
      ∀ s : SState, s.sampleOf hw k a src = none := by
    intro a src g1 g2 s
    cases src with
    | buf => exact (g1 _ _ _ rfl).elim
    | zero => exact (g2 rfl).elim
    | stale i =>
      unfold SState.sampleOf
      dsimp only
      cases s.stale[i]? with
      | none => rfl
      | some e => exact if_neg fun a => a.elim n1 fun a => n2 a.2.1
    | reg | mem | flags => exact if_neg fun a => a.elim n1 n3
    | key | env => exact if_neg n1
    | quot | rem => exact if_neg fun a => a.2.elim n1 fun a => a.elim n3 n4
  constructor
  · intro a src v h1 _
    by_cases g1 : ∃ j p o, src = .buf j p o
    · obtain ⟨j, p, o, rfl⟩ := g1
      unfold SState.sampleOf at h1 ⊢
      dsimp only at h1 ⊢
      split at h1
      · rename_i h2
        rw [if_pos h2]
        obtain ⟨q, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
        obtain ⟨t, h5, h6⟩ := Option.bind_eq_some_iff.mp h3
        obtain ⟨w, h7, h8⟩ := Option.bind_eq_some_iff.mp h4
        obtain ⟨t', h9, h10⟩ := h.at_ h5
        obtain ⟨q', h11, h12⟩ := forall₂_at (List.rel_reverse h10.buf) h6
        rw [h9, Option.bind_some, h11, Option.bind_some, ← h12.addr, ← h12.length, h7, Option.bind_some]
        split at h8
        · rename_i h13
          rw [if_pos h13]
          cases h8
          refine ⟨_, rfl, read64_lt _ _, fun h14 h15 => ?_⟩
          have h16 : w = a := by
            have h17 := wordsOf_mult h7
            have h18 := (h13.resolve_left n1).resolve_left n2
            have h20 : w / 8 = a / 8 := by
              rcases Bool.or_eq_true_iff.mp h18 with h18 | h18
              · exact (decide_eq_true_iff.mp h18).symm
              · exact (decide_eq_true_iff.mp h18).symm.trans (eighth_up h14)
            rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h17), h20,
              Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h14)]
          rw [h16]
          exact (h12.apply hm).read h15
        · cases h8
      · cases h1
    · by_cases g2 : src = .zero
      · subst g2
        cases h1
        exact ⟨0, rfl, Nat.two_pow_pos 64, fun _ _ => rfl⟩
      · rw [none' (fun j p o a => g1 ⟨j, p, o, a⟩) g2] at h1
        cases h1
  · intro src
    by_cases g1 : ∃ j p o, src = .buf j p o
    · obtain ⟨j, p, o, rfl⟩ := g1
      have dead : ∀ s : SState, s.sampleOf hw k none (.buf j p o) = none := by
        intro s
        unfold SState.sampleOf
        dsimp only
        split
        · refine Option.bind_eq_none_iff.mpr fun q _ => Option.bind_eq_none_iff.mpr fun w _ => if_neg fun a => ?_
          rcases a with a | a | a
          · exact n1 a
          · exact n2 a
          · cases a
        · rfl
      rw [dead, dead]
    · by_cases g2 : src = .zero
      · subst g2; rfl
      · rw [none' (fun j p o a => g1 ⟨j, p, o, a⟩) g2, none' (fun j p o a => g1 ⟨j, p, o, a⟩) g2]

theorem lastQuot_told {obs obs' : List (Nat × Nat × Nat)} (h : obs'.filter told2 = obs.filter told2) :
    lastQuot obs' = lastQuot obs := by
  have h1 : ∀ l : List (Nat × Nat × Nat),
      l.filter (fun o => o.1 == 1 && o.2.2 != 0 && decide (o.2.1 / o.2.2 < wordMod)) =
      (l.filter told2).filter (fun o => o.1 == 1 && o.2.2 != 0 && decide (o.2.1 / o.2.2 < wordMod)) := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun o _ => ?_
    cases h2 : o.1 == 1 with
    | false => simp only [Bool.false_and]
    | true =>
      have h3 : told2 o = true := by
        unfold told2
        rw [beq_iff_eq.mp h2]
        rfl
      rw [h3, Bool.and_true]
  unfold lastQuot
  rw [h1 obs', h1 obs, h]

/-- A transient run is taken beside, along every script that differs in the bits an instruction leaves undefined alone,
    and shows the same but for the words it moves. -/
theorem Mirror.spec (V : Veil img hid Γ) (hq : Quiet hw) {s s' u : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat}
    {sc sc' : List SpecStep} {obs : List (Nat × Nat × Nat)} {os' : Os}
    (hZ : Z → sc' = sc) (hs : sc'.map SpecStep.mask = sc.map SpecStep.mask)
    (hx : SStep img.code os hw s (.spec k sc obs) u) :
    ∃ obs' v, SStep img.code os' hw s' (.spec k sc' obs') v ∧
      Beside img ℓ Z hid (.spec k sc obs) (.spec k sc' obs') ∧ Mirror img ℓ hid Γ u v := by
  cases hx with
  | @spec _ t _ _ h1 h2 h3 h4 h5 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    rcases h4 with h4 | h4
    · obtain ⟨obs', h6, h7⟩ := V.levels.transient hq.toTame hq.toTame rfl (hq.source h.threads h.mem k)
        (hq.source h.threads.symm h.mem.symm k) h4 g4 h.mem hs
      rw [h.starts] at h6
      refine ⟨_, _, .spec g1 g3 (g2.blocked ▸ h3) (.inl h6) (h.stopping ▸ h5), .spec k hZ hs h7, { h with quot := ?_ }⟩
      dsimp only
      rw [lastQuot_told h7, h.quot]
    · exact (Bool.false_ne_true (h4.1.symm.trans hq.stable)).elim

end Gabbro.Core.S
