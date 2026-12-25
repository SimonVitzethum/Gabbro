module

public import Core.Trusted.Proofs.AB.Several.Kept.Safe

/-
  Locks, points and questions of an execution with several contexts: a context keeps the ranks of its locks
  (`Watch.locks`), a required point was marked before (`Watch.required`), and no question is asked twice
  (`Watch.askOnce`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat}

/-- Two events of one context, the first before the second. -/
theorem Execution.WellFormed.poSame (h : x.WellFormed) {i j : Nat} {e e' : Ev} (hi : x.event i = some e)
    (hj : x.event j = some e') (hc : e.ctx = e'.ctx) (h1 : e.ofHw = false) (h2 : e'.ofHw = false) (hij : i < j) :
    x.po i j := by
  rcases h.poTotal i j e e' (Nat.ne_of_lt hij) hi hj hc h1 h2 with h' | h'
  · exact h'
  · exact absurd (h.hbForward _ _ (.po h')) (Nat.not_lt.mpr (Nat.le_of_lt hij))

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
  (S : Several code decl hw dom x)
include H hK S

/-- What precedes an event of the reading with no crash between comes since the root. -/
theorem Footing.near {p j : Nat} {e₁ e' : Ev} (h1 : (mirror dom R run).event p = some e₁) (h2 : e₁ ≠ .crash)
    (he : (mirror dom R run).event (R.run.length + j) = some e')
    (h : ¬ (mirror dom R run).CrashBetween p (R.run.length + j)) : ∃ i a, p = R.run.length + i ∧ ix[i]? = some a := by
  refine H.origin (Nat.le_of_not_lt fun h3 => h (H.apart hK h3 (Nat.le_add_right _ _) he ?_)) h1
  rw [h1]
  exact fun h => h2 (Option.some.inj h)

/-- A context that holds a lock in the execution holds it in the reading. -/
theorem Footing.lockUp {j i c l : Nat} {e e' : Ev} (hj : ix[j]? = some i) (hx : x.event i = some e)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hc : e.ctx = c) (hs : Same e e')
    (hh : e.ofHw = false) (hcut : ∀ a e', x.event a = some e' → e'.ofHw = false → a < k₀ → x.CrashBetween a i)
    (h : x.HoldsLock c l i) : (mirror dom R run).HoldsLock c l (R.run.length + j) := by
  have hw' : (mirror dom R run).WellFormed := hK.wf
  obtain ⟨s, r, h1, h2, h3, h4⟩ := h
  have h5 : k₀ ≤ s := Nat.le_of_not_lt fun h => h3 (hcut s _ h2 rfl h)
  have h6 := S.wf.hbForward _ _ (.po h1)
  have hin := H.track.below i (List.mem_of_getElem? hj)
  obtain ⟨a, _, h7, h8, h9⟩ := H.mirrored h5 (Nat.lt_trans h6 hin) h2 rfl
  cases h9
  have h10 := H.track.lt h7 hj h6
  refine ⟨_, r, hw'.poSame h8 he (hc.symm.trans hs.ctx) rfl hs.ofHw (Nat.add_lt_add_left h10 _), h8, ?_,
    fun t h11 h12 h13 => ?_⟩
  · rintro ⟨k, h11, h12, -⟩
    exact H.lasts (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hw'.hbForward _ _ h12))) h11
  · have h14 := hw'.hbForward _ _ (.po h11)
    have h15 := hw'.hbForward _ _ (.po h12)
    obtain ⟨b, τ, rfl, h16⟩ := H.origin (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt h14)) h13
    obtain ⟨_, h17, h18⟩ := H.back h16 h13 id
    cases h18
    exact h4 τ (S.wf.poSame h2 h17 rfl rfl rfl (H.strict h7 h16 h13 id (Nat.lt_of_add_lt_add_left h14)))
      (S.wf.poSame h17 hx hc.symm rfl hh (H.strict h16 hj he (fun h => by
        cases hs <;> exact h) (Nat.lt_of_add_lt_add_left h15))) h17

/-- A context that holds a lock in the reading holds it in the execution. -/
theorem Footing.lockDown {j i c l : Nat} {e e' : Ev} (hj : ix[j]? = some i) (hx : x.event i = some e)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hc : e.ctx = c) (hs : Same e e')
    (hh : e.ofHw = false) (h : (mirror dom R run).HoldsLock c l (R.run.length + j)) : x.HoldsLock c l i := by
  have hw' : (mirror dom R run).WellFormed := hK.wf
  have hp : ¬ e'.Paces := fun h => by cases hs <;> exact h
  obtain ⟨s, r, h1, h2, h3, h4⟩ := h
  obtain ⟨a, σ, rfl, h5⟩ := H.near hK S h2 nofun he h3
  obtain ⟨_, h6, h7⟩ := H.back h5 h2 id
  cases h7
  have h8 := H.strict h5 hj he hp (Nat.lt_of_add_lt_add_left (hw'.hbForward _ _ (.po h1)))
  have hin := H.track.below i (List.mem_of_getElem? hj)
  have h9 := H.track.above σ (List.mem_of_getElem? h5)
  refine ⟨σ, r, S.wf.poSame h6 hx hc.symm rfl hh h8, h6, H.up.none S.wf h9 (Nat.le_of_lt hin), fun t h10 h11 h12 => ?_⟩
  have h13 := S.wf.hbForward _ _ (.po h10)
  have h14 := S.wf.hbForward _ _ (.po h11)
  obtain ⟨b, _, h15, h16, h17⟩ := H.mirrored (Nat.le_trans h9 (Nat.le_of_lt h13)) (Nat.lt_trans h14 hin) h12 rfl
  cases h17
  exact h4 _ (hw'.poSame h2 h16 rfl rfl rfl (Nat.add_lt_add_left (H.track.lt h5 h15 h13) _))
    (hw'.poSame h16 he (hc.symm.trans hs.ctx) rfl hs.ofHw (Nat.add_lt_add_left (H.track.lt h15 hj h14) _)) h16

end reading

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- A lock is taken by an instruction of the program. -/
theorem Watch.lockAt {i c l r : Nat} (he : x.event i = some (.lockAcquire c l r)) :
    ∃ pc, code.instr pc = some (.lock l r) := by
  have S := W.several
  cases hc : decl.outside c with
  | true =>
    rcases S.foreign _ _ he rfl hc rfl with ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ |
      ⟨_, _, _, _, h1 | h1, -⟩ | ⟨_, _, _, h1⟩ <;> cases h1
  | false =>
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := W.exec
    obtain ⟨evs, h1, h2, -⟩ := ht c
    obtain ⟨s, s', -, h3⟩ := (h2 hc).1.walk (P := fun _ _ => True) S.wf (fun _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) h1 trivial he (.inl ⟨rfl, rfl⟩)
    cases h3 with
    | emit t t' ins _ dm h5 h6 h7 =>
      cases h7
      exact ⟨_, h6⟩

/-- Every lock has the rank its text gives it. -/
abbrev Ranked (code : Code) (ρ : Nat → Nat) : Prop := ∀ pc l r, code.instr pc = some (.lock l r) → r = ρ l

theorem Watch.ranks {ρ : Nat → Nat} (hρ : Ranked code ρ) : LockRanked x := fun _ _ _ _ _ _ _ h h' => by
  obtain ⟨_, h1⟩ := W.lockAt h
  obtain ⟨_, h2⟩ := W.lockAt h'
  rw [hρ _ _ _ h1, hρ _ _ _ h2]

/-- A lock is released by the context that holds it. -/
theorem Watch.released {i c l : Nat} (he : x.event i = some (.lockRelease c l)) : x.HoldsLock c l i := by
  have S := W.several
  obtain ⟨k, R, u, run, ix, L, H, h1, h2, hK, -⟩ := W.seen he rfl
  obtain ⟨j, _, h3, h4, h5⟩ := H.mirrored h1 (Nat.lt_succ_self i) he rfl
  refine H.lockDown hK S h3 he h4 rfl h5 rfl ?_
  cases h5
  exact (agree_lockDiscipline (ua := fun _ => 0) hK).2 _ _ _ h4

theorem Watch.locks {ρ : Nat → Nat} (hρ : Ranked code ρ) : LockDiscipline x := by
  have S := W.several
  refine ⟨fun i c l r he => ?_, fun i c l he => ?_⟩
  · obtain ⟨k, R, u, run, ix, L, H, h1, h2, hK, -⟩ := W.seen he rfl
    obtain ⟨j, _, h3, h4, h5⟩ := H.mirrored h1 (Nat.lt_succ_self i) he rfl
    have h6 := fun l h => H.lockUp hK S (l := l) h3 he h4 rfl h5 rfl h2 h
    cases h5
    obtain ⟨h7, h8⟩ := (agree_lockDiscipline (ua := fun _ => 0) hK).1 _ _ _ _ h4
    refine ⟨fun h => h7 (h6 l h), fun s l' r' _ h9 h10 => ?_⟩
    have h13 := h6 l' h10
    obtain ⟨s', r₁, h11, h12, h19, -⟩ := id h13
    have h14 := h8 s' l' r₁ h11 h12 h13
    -- both acquisitions carry the rank of the lock
    have h15 : r' = r₁ := by
      obtain ⟨a, σ, rfl, h16⟩ := H.near hK S h12 nofun h4 h19
      obtain ⟨_, h17, h18⟩ := H.back h16 h12 id
      cases h18
      exact W.ranks hρ _ _ _ _ _ _ _ h9 h17
    rw [h15]; exact h14
  · exact W.released he

theorem Watch.required : Required x := fun i c p he => by
  have S := W.several
  obtain ⟨k, R, u, run, ix, L, H, h1, -, hK, -⟩ := W.seen he rfl
  obtain ⟨j, _, h3, h4, h5⟩ := H.mirrored h1 (Nat.lt_succ_self i) he rfl
  cases h5
  obtain ⟨q, c', h6, h7, h8⟩ := agree_required (ua := fun _ => 0) hK hK.guar.required.2 _ _ _ h4
  obtain ⟨a, σ, rfl, h9⟩ := H.near hK S h6 nofun h4 h8
  obtain ⟨_, h10, h11⟩ := H.back h9 h6 id
  cases h11
  exact ⟨σ, c', h10, H.order hK S h9 h3 h4 id h7,
    H.up.none S.wf (H.track.above σ (List.mem_of_getElem? h9)) (Nat.le_succ i)⟩

theorem Watch.askOnce : AskOnce x := fun j c q he => by
  have S := W.several
  have hc : decl.outside c = false := by
    cases hc : decl.outside c with
    | false => rfl
    | true =>
      rcases S.foreign _ _ he rfl hc rfl with ⟨_, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ |
        ⟨_, _, _, _, h1 | h1, -⟩ | ⟨_, _, _, h1⟩ <;> cases h1
  obtain ⟨_, _, u, _, _, _, st, H, h1, -, -, -, h2⟩ := W.step he rfl rfl
  cases h1
  have h3 := h2 _ fun _ hK _ => hK.guar.askProvenance
  refine Nat.le_of_not_lt fun h => ?_
  exact Nat.not_lt.mpr h3 (((H.answered c hc).openAsk S.wf q).mpr h)

end Gabbro.Core.Axiomatic
