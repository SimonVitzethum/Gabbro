module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutRaceA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.OutNV

/-!
  The race cases of `p_out` that remain: every `StepRace` of a free-start run
  whose steps are allowed is the grant/share-to-revoke case of `OutRaceA`. The
  access-access case is atomic on both sides (the program store is `sc`, outside
  accesses are `rlx`); a use by the program or an outside access before the
  revoke is ordered (program order, resp. the revoke synchronisation edge, with
  a crash in between ordering through the crash); the remaining race shapes
  need steps no allowed step is.
-/

/-- An allowed step of `p_out` is no cryptographic step. -/
theorem out_free_ne_crypto {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {c : Ctx} {key : Cap} {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | rfl | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed access of `p_out` is atomic: the program store is `sc` and an
    outside access is `rlx`. -/
theorem out_access_order_atomic {hw : Hw} {r : Step} (hr : AllowedOutFree hw r)
    {c : Ctx} {v : Cap} {ev : Event} {a : Option Msg} {d : Nat}
    (haccess : r = .access c v ev a d) : ev.order.atomic = true := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, horder, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | rfl | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
  · cases haccess
  · cases haccess
  · cases haccess
    rfl
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
    rw [horder]
    rfl
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess
  · cases haccess

/-- The handle-using forms among the allowed steps of `p_out`. -/
theorem out_capUsed_cases {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {u : Cap}
    (hbind : r.capUsed = some u) :
    (∃ b g d, r = .access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d ∧
      u = ⟨b, g, true⟩) ∨
    (∃ b g, r = .grant 0 1 ⟨b, g, true⟩ none 0 ∧ u = ⟨b, g, true⟩) ∨
    (∃ b g, r = .share 0 1 ⟨b, g, true⟩ 0 ∧ u = ⟨b, g, true⟩) ∨
    (∃ b g, r = .revoke 0 ⟨b, g, true⟩ ∧ u = ⟨b, g, true⟩) ∨
    (∃ cap ev, r = .access 1 cap ev none 0 ∧ u = cap) ∨
    (∃ dd cap, r = .grant 1 dd cap none 0 ∧ u = cap) ∨
    (∃ dd cap, r = .share 1 dd cap 0 ∧ u = cap) := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | rfl | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    simp only [Step.capUsed, Option.bind_some] at hbind
  · cases hbind
  · cases hbind
  · exact Or.inl ⟨b, g, d, rfl, (Option.some.inj hbind).symm⟩
  · exact Or.inr (Or.inl ⟨b, g, rfl, (Option.some.inj hbind).symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨b, g, rfl, (Option.some.inj hbind).symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rfl, (Option.some.inj hbind).symm⟩)))
  · cases hbind
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cap, ev, rfl,
      (Option.some.inj hbind).symm⟩)))))
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl,
      (Option.some.inj hbind).symm⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl,
      (Option.some.inj hbind).symm⟩)))))))
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind

/-- The only allowed step of `p_out` ending a cell is its revoke. -/
theorem out_capEnded_form {hw : Hw} {r : Step} (hr : AllowedOutFree hw r) {e : Cap}
    (hbind : r.capEnded = some e) :
    ∃ b g, r = .revoke 0 ⟨b, g, true⟩ ∧ e = ⟨b, g, true⟩ := by
  rcases hr with ⟨b, d, rfl⟩ | ⟨d, rfl⟩ | ⟨b, g, d, rfl⟩ | ⟨b, g, rfl⟩ | ⟨b, g, rfl⟩ |
    ⟨b, g, rfl⟩ | ⟨q, rfl⟩ | ⟨cap, ev, rfl, -, -, -, -, -, -, -⟩ | ⟨m, rfl, -, -⟩ |
    ⟨loc, gen, rfl⟩ | rfl | ⟨base, size, pup, rfl, -, -, -, -⟩ | ⟨dd, cap, rfl, -, -⟩ |
    ⟨dd, cap, rfl, -, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    simp only [Step.capEnded, Option.bind_some] at hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · exact ⟨b, g, rfl, (Option.some.inj hbind).symm⟩
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind
  · cases hbind

/-- A bind equation on a run entry names the entry and its image. -/
theorem out_bind_some_exists {run : Run} {i : Nat} {f : Step → Option Cap} {u : Cap}
    (hu : (run[i]?).bind f = some u) : ∃ x, run[i]? = some x ∧ f x = some u := by
  cases hxi : run[i]? with
  | none =>
    simp only [hxi, Option.bind_none] at hu
    cases hu
  | some x =>
    exact ⟨x, rfl, by simpa only [hxi, Option.bind_some] using hu⟩

/-- Every race of an allowed run of `p_out` is an outside grant or share of a
    cell followed by its revoke (the case of `OutRaceA`). -/
theorem out_stepRace_cases {hw : Hw} {s : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedOutFree hw r) {i j : Nat}
    (hrace : StepRace s run i j) :
    (∃ dd cap, run[i]? = some (.grant 1 dd cap none 0) ∧
      ∃ e, (run[j]?).bind Step.capEnded = some e ∧ cap.loc = e.loc ∧
        cap.gen = e.gen ∧ i < j ∧ ¬ StepHb run i j) ∨
    (∃ dd cap, run[i]? = some (.share 1 dd cap 0) ∧
      ∃ e, (run[j]?).bind Step.capEnded = some e ∧ cap.loc = e.loc ∧
        cap.gen = e.gen ∧ i < j ∧ ¬ StepHb run i j) := by
  rcases hrace with (⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, -, hatom, -, -⟩ |
    ⟨u, e, hu, he, hloc, hgen, hij, hnot⟩ |
    ⟨c, key, dest, e, hi, -, -, -, -⟩ |
    ⟨c, v, ev, a, d, c', e, hi, hj, -, -, -, -⟩ |
    ⟨ri, l, c2, v2, e2, a2, d2, hi, hri, -, -, -, -⟩ |
    ⟨ri, rj, l, hi, -, hw2, -, -, -, -⟩ |
    ⟨c, a, b, d, e, hi, -, -, -, -⟩ |
    ⟨c, key, n, p, al, d, e, hi, -, -, -, -⟩ |
    ⟨ri, l, c', e, -, -, hj, -, -, -, -⟩)
  · have h1 := out_access_order_atomic (hallowed _ (List.mem_of_getElem? hi)) rfl
    have h2 := out_access_order_atomic (hallowed _ (List.mem_of_getElem? hj)) rfl
    rcases hatom with h | h
    · rw [h1] at h
      cases h
    · rw [h2] at h
      cases h
  · obtain ⟨x, hxeq, hxu⟩ := out_bind_some_exists hu
    obtain ⟨y, hyeq, hyv⟩ := out_bind_some_exists he
    obtain ⟨b2, g2, hyform, heeq⟩ :=
      out_capEnded_form (hallowed _ (List.mem_of_getElem? hyeq)) hyv
    have hj2 : run[j]? = some (.revoke 0 ⟨b2, g2, true⟩) :=
      hyeq.trans (congrArg Option.some hyform)
    rcases out_capUsed_cases (hallowed _ (List.mem_of_getElem? hxeq)) hxu with
      (⟨b, g, d, hrform, hueq⟩ |
      ⟨b, g, hrform, hueq⟩ | ⟨b, g, hrform, hueq⟩ | ⟨b, g, hrform, hueq⟩ |
      ⟨cap, ev, hrform, hueq⟩ | ⟨dd, cap, hrform, hueq⟩ |
      ⟨dd, cap, hrform, hueq⟩)
    · have hi2 : run[i]? = some (.access 0 ⟨b, g, true⟩
          ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) :=
        hxeq.trans (congrArg Option.some hrform)
      exact absurd (StepHb.po hij hi2 hj2 rfl rfl rfl) hnot
    · have hi2 : run[i]? = some (.grant 0 1 ⟨b, g, true⟩ none 0) :=
        hxeq.trans (congrArg Option.some hrform)
      exact absurd (StepHb.po hij hi2 hj2 rfl rfl rfl) hnot
    · have hi2 : run[i]? = some (.share 0 1 ⟨b, g, true⟩ 0) :=
        hxeq.trans (congrArg Option.some hrform)
      exact absurd (StepHb.po hij hi2 hj2 rfl rfl rfl) hnot
    · have hi2 : run[i]? = some (.revoke 0 ⟨b, g, true⟩) :=
        hxeq.trans (congrArg Option.some hrform)
      exact absurd (StepHb.po hij hi2 hj2 rfl rfl rfl) hnot
    · have hi2 : run[i]? = some (.access 1 cap ev none 0) :=
        hxeq.trans (congrArg Option.some hrform)
      rw [hueq, heeq] at hloc hgen
      have hHb : StepHb run i j := by
        by_cases hcrash : ∃ k, i < k ∧ k < j ∧ run[k]? = some .crash
        · obtain ⟨k, hk1, hk2, hkc⟩ := hcrash
          exact StepHb.trans
            (StepHb.sync ⟨hk1, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hi2, hkc⟩)))⟩)
            (StepHb.sync ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkc, _, hj2⟩)))⟩)
        · refine StepHb.sync ⟨hij, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨1, cap, ev, none, 0, 0, ⟨b2, g2, true⟩, hi2, hj2, hloc, hgen,
              by decide, ?_, ?_⟩))))))))))))⟩
          · intro k _ c0 dd0 hsp
            exact out_free_ne_spawn (hallowed _ (List.mem_of_getElem? hsp)) hsp
          · intro k hk1 hk2 hk
            exact hcrash ⟨k, hk1, hk2, hk⟩
      exact absurd hHb hnot
    · have hi2 : run[i]? = some (.grant 1 dd cap none 0) :=
        hxeq.trans (congrArg Option.some hrform)
      exact Or.inl ⟨dd, cap, hi2, e, he, by rw [hueq] at hloc; exact hloc,
        by rw [hueq] at hgen; exact hgen, hij, hnot⟩
    · have hi2 : run[i]? = some (.share 1 dd cap 0) :=
        hxeq.trans (congrArg Option.some hrform)
      exact Or.inr ⟨dd, cap, hi2, e, he, by rw [hueq] at hloc; exact hloc,
        by rw [hueq] at hgen; exact hgen, hij, hnot⟩
  · exact absurd rfl (out_free_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))
  · exact absurd rfl (out_free_ne_erase (hallowed _ (List.mem_of_getElem? hj)))
  · rcases hri with h | h
    · exact (out_free_not_readsMem (hallowed _ (List.mem_of_getElem? hi)) h).elim
    · exact (out_free_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) h).elim
  · exact (out_free_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw2).elim
  · exact absurd rfl (out_free_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)))
  · exact absurd rfl (out_free_ne_crypto (hallowed _ (List.mem_of_getElem? hi)))
  · exact absurd rfl (out_free_ne_erase (hallowed _ (List.mem_of_getElem? hj)))

end Gabbro.Core.Goal.M1.Ac
