module

public import Core.Trusted.Proofs.AB.Inv.Domain
public import Core.Trusted.Proofs.Ideal.MoveB.ButTime

/-
  A device may be handed a cell before it runs. The cell is judged by the level of the domain the device is in at the
  grant, and that is the domain it will start in: while a context has not started since the last crash, it is in its
  starting domain, and every declared spawn names that domain. So no device gets a cell at a level it does not run at.
  On A and on B.
-/

public section

namespace Gabbro.Core.Ref

open Gabbro.Core.AB

variable {decl : Decl} {hw : Hw} {s : State} {run : Run}

/-- A step of code that sets the domain of a context and is no spawn or crash is made by a started context. -/
theorem switch_started {c : Ctx} {d shp : Nat} (h : Origin decl hw s (.switchDomain c d shp)) : s.started c = true := by
  rcases h with ⟨c', hs, -, -, hc, -⟩ | h | ⟨h, -⟩
  · exact (show c = c' from hc) ▸ hs
  · exact h.elim
  · cases h

/-- **Before its start a context of A is in the domain it starts in.** Where the switches are declared, the starting
    domains never change, and a context that has not started since the last crash is in its own. -/
theorem home_until_start (h0 : s.startDom = s.dom) (horig : AllSteps s run (Origin decl hw))
    (hsw : SwitchesDeclared decl s run) (hres : ∀ snap : Snap, .restore snap ∉ run) (c : Ctx) :
    ∀ k, k ≤ run.length → (s.after (run.take k)).startDom c = s.dom c ∧
      ((s.after (run.take k)).started c = false → (s.after (run.take k)).dom c = s.dom c)
  | 0, _ => ⟨congrFun h0 c, fun _ => rfl⟩
  | k + 1, hk => by
    have hl : k < run.length := hk
    obtain ⟨i1, i2⟩ := home_until_start h0 horig hsw hres c k (Nat.le_of_lt hl)
    have ho := allSteps_at horig hl
    have hd := allSteps_at hsw hl
    have hr : ∀ snap : Snap, run[k] ≠ .restore snap := fun snap h => hres snap (h ▸ List.getElem_mem hl)
    rw [after_succ _ run hl]
    generalize run[k] = r at ho hd hr
    generalize s.after (run.take k) = u at i1 i2 ho hd
    cases r with
    | spawn c0 c' d =>
      by_cases hc : c = c'
      · subst hc
        refine ⟨?_, fun h => ?_⟩
        · show (if c = c then d else u.startDom c) = s.dom c
          rw [if_pos rfl, ← i1]
          exact hd
        · rw [apply_spawn_started] at h
          cases h
      · refine ⟨?_, fun h => ?_⟩
        · show (if c = c' then d else u.startDom c) = s.dom c
          rw [if_neg hc, i1]
        · have h' : (if c = c' then true else u.started c) = false := h
          rw [if_neg hc] at h'
          show (if c = c' then d else u.dom c) = s.dom c
          rw [if_neg hc, i2 h']
    | switchDomain c' d shp =>
      refine ⟨i1, fun h => ?_⟩
      have hc : c ≠ c' := by
        rintro rfl
        cases (switch_started ho).symm.trans h
      show (if c = c' then d else u.dom c) = s.dom c
      rw [if_neg hc, i2 h]
    | crash => exact ⟨i1, fun _ => i1⟩
    | crashWarm => exact ⟨i1, fun _ => i1⟩
    | restore snap => exact absurd rfl (hr snap)
    | _ => exact ⟨i1, i2⟩

/-- **A cell given to a context of A before its start is judged by the domain the context then runs in**: any later
    spawn puts it into the domain it is in at the grant. -/
theorem spawn_enters_home (h0 : s.startDom = s.dom) (horig : AllSteps s run (Origin decl hw))
    (hsw : SwitchesDeclared decl s run) (hres : ∀ snap : Snap, .restore snap ∉ run) {c c0 : Ctx} {i k d : Nat}
    (hi : i ≤ run.length) (hn : (s.after (run.take i)).started c = false) (hk : run[k]? = some (.spawn c0 c d)) :
    (s.after (run.take i)).dom c = d ∧ (s.after (run.take (k + 1))).dom c = d := by
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.mp hk
  have hd := allSteps_at hsw hl
  rw [he] at hd
  refine ⟨((home_until_start h0 horig hsw hres c i hi).2 hn).trans
    (((home_until_start h0 horig hsw hres c k (Nat.le_of_lt hl)).1).symm.trans hd.symm), ?_⟩
  rw [after_succ _ run hl, he]
  exact if_pos rfl

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {sw : Nat → Nat → Bool} {c : Ctx}

/-- Where the switches are declared, the starting domain of a context of B never changes. -/
theorem domIdx_start (hsw : x.SwitchesDeclared sw) : ∀ n, (x.domIdxFrom c (x.domain0 c) n).2 = x.domain0 c
  | 0 => rfl
  | n + 1 => by
    have ih := domIdx_start hsw n
    rw [Execution.domIdxFrom]
    split
    · split
      · exact ih
      · exact ih
    · rename_i c0 c' d he
      split
      · rename_i hc
        rw [beq_iff_eq] at hc
        exact (hsw.2 _ _ _ _ he).trans (congrArg x.domain0 hc)
      · exact ih
    · exact ih
    · exact ih
    · exact ih

/-- **Before its start a context of B is in the domain it starts in**, where every switch comes after a spawn of its
    context with no crash between. -/
theorem home_until_startB (hwf : x.WellFormed) (hsw : x.SwitchesDeclared sw)
    (hact : ∀ j d shp, x.event j = some (.switchDomain c d shp) → c ≠ 0 → ∃ s c₀ d',
      x.event s = some (.spawn c₀ c d') ∧ Hb x s j ∧ ¬ x.CrashBetween s j) :
    ∀ n, ¬ x.StartedAt c n → x.domainAtIdx c n = x.domain0 c
  | 0, _ => rfl
  | n + 1, hn => by
    have h2 := domIdx_start (c := c) hsw n
    have on : (x.event n ≠ some .crash ∧ x.event n ≠ some .crashWarm) → ¬ x.StartedAt c n := fun hc h => by
      rcases h with h | ⟨s, c₀, d, hs, hl, hk⟩
      · exact hn (.inl h)
      · refine hn (.inr ⟨s, c₀, d, hs, Nat.lt_succ_of_lt hl, fun k h1 h3 => ?_⟩)
        rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h3 | rfl
        · exact hk k h1 h3
        · exact hc
    show (x.domIdxFrom c (x.domain0 c) (n + 1)).1 = x.domain0 c
    rw [Execution.domIdxFrom]
    split
    · rename_i c' d shp he
      split
      · rename_i hc
        rw [beq_iff_eq] at hc
        subst hc
        obtain ⟨s, c₀, d', hs, hb, hcr⟩ := hact n d shp he fun h => hn (.inl h)
        have hl := hwf.hbForward _ _ hb
        refine absurd (.inr ⟨s, c₀, d', hs, hl, fun k h1 h3 => ?_⟩) (on (by rw [he]; exact ⟨nofun, nofun⟩))
        have no : ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm) := fun hk =>
          hcr ⟨k, hk, hwf.crashIn k s hk h1, hwf.crashOut k n hk ⟨_, he⟩ h3⟩
        exact ⟨fun h => no (.inl h), fun h => no (.inr h)⟩
      · exact home_until_startB hwf hsw hact n (on (by rw [he]; exact ⟨nofun, nofun⟩))
    · rename_i c0 c' d he
      split
      · rename_i hc
        rw [beq_iff_eq] at hc
        exact (hsw.2 _ _ _ _ he).trans (congrArg x.domain0 hc)
      · exact home_until_startB hwf hsw hact n (on (by rw [he]; exact ⟨nofun, nofun⟩))
    · exact h2
    · exact h2
    · rename_i h1 h3 h4 h5
      exact home_until_startB hwf hsw hact n (on ⟨h4, h5⟩)

/-- **A cell given to a context of B before its start is judged by the domain the context then runs in**, in every
    execution of code: the domain at the grant is the one every spawn of the context names. -/
theorem spawn_enters_homeB {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance dom0 : Ctx → Nat}
    {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (h : ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hsw : x.SwitchesDeclared sw) (ho : outside c = false) {i k d : Nat} {c0 : Ctx} (hn : ¬ x.StartedAt c i)
    (hk : x.event k = some (.spawn c0 c d)) : x.domainAtIdx c i = d := by
  have E := h.butTime
  refine (home_until_startB E.wf hsw (fun j d' shp hj hc => ?_) i hn).trans (hsw.2 _ _ _ _ hk).symm
  obtain ⟨evs, h1, h2, -⟩ := E.contexts c
  exact (h2 ho).begun hc _ (h1.1 _ _ hj (.inl ⟨rfl, rfl⟩)) ⟨nofun, nofun⟩

end Gabbro.Core.Axiomatic
