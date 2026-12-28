module
public import Core.Trusted.Proofs.Satisfied.Raise.Program
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremMain
public import Core.Trusted.Proofs.Axiomatic.Extra.New.PreemptSilent
public section
namespace Gabbro.Core.Goal
open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.AB
@[expose] def idleEv (i : Nat) : Ev :=
  if i % 3 = 0 then .tick 0 1 false else if i % 3 = 1 then .touch 0 0 0 else .flushDev (busSide 1) 0 0
@[expose] def idlePref (n : Nat) : List Ev := (List.range n).map idleEv
@[expose] def idleX (dom : Ctx → Nat) (n : Nat) : Execution := Execution.ofList (idlePref n) dom
theorem idle_busSide_ne_zero : busSide 1 ≠ 0 := by
  change (1 + 2 ^ 64 : Nat) ≠ 0
  omega
theorem idle_mod_three_two {n : Nat} (h0 : ¬ n % 3 = 0) (h1 : ¬ n % 3 = 1) : n % 3 = 2 := by
  have h3 : n % 3 < 3 := Nat.mod_lt n (Nat.succ_pos 2)
  rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h | h
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | h''
      · exact absurd h'' (Nat.not_lt_zero _)
      · exact absurd h'' h0
    · exact absurd h' h1
  · exact h
theorem idle_mod_three_one {n : Nat} (h0 : ¬ n % 3 = 0) (h2 : ¬ n % 3 = 2) : n % 3 = 1 := by
  have h3 : n % 3 < 3 := Nat.mod_lt n (Nat.succ_pos 2)
  rcases Nat.lt_succ_iff_lt_or_eq.mp h3 with h | h
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | h''
      · exact absurd h'' (Nat.not_lt_zero _)
      · exact absurd h'' h0
    · exact h'
  · exact absurd h h2
theorem idleEv_cases (i : Nat) :
    idleEv i = .tick 0 1 false ∨ idleEv i = .touch 0 0 0 ∨ idleEv i = .flushDev (busSide 1) 0 0 := by
  unfold idleEv
  by_cases h0 : i % 3 = 0
  · rw [if_pos h0]; exact Or.inl rfl
  · by_cases h1 : i % 3 = 1
    · rw [if_neg h0, if_pos h1]; exact Or.inr (Or.inl rfl)
    · rw [if_neg h0, if_neg h1]; exact Or.inr (Or.inr rfl)
theorem idleEv_mod0 {i : Nat} (h : i % 3 = 0) : idleEv i = .tick 0 1 false := by
  unfold idleEv; rw [if_pos h]
theorem idleEv_mod1 {i : Nat} (h : i % 3 = 1) : idleEv i = .touch 0 0 0 := by
  have hne : ¬ (i % 3 = 0) := fun hh => by rw [hh] at h; cases h
  unfold idleEv; rw [if_neg hne, if_pos h]
theorem idleEv_mod2 {i : Nat} (h : i % 3 = 2) : idleEv i = .flushDev (busSide 1) 0 0 := by
  have hne0 : ¬ (i % 3 = 0) := fun hh => by rw [hh] at h; cases h
  have hne1 : ¬ (i % 3 = 1) := fun hh => by rw [hh] at h; cases h
  unfold idleEv; rw [if_neg hne0, if_neg hne1]
theorem idleX_size (dom : Ctx → Nat) (n : Nat) : (idleX dom n).size = n := by
  show (idlePref n).length = n; simp only [idlePref, List.length_map, List.length_range]
theorem idleX_event_lt (dom : Ctx → Nat) {n i : Nat} (h : i < n) :
    (idleX dom n).event i = some (idleEv i) := by
  show (idlePref n)[i]? = some (idleEv i); rw [idlePref, List.getElem?_map, List.getElem?_range h]
  rfl
theorem idleX_event_cases (dom : Ctx → Nat) {n i : Nat} {e : Ev} (h : (idleX dom n).event i = some e) :
    e = .tick 0 1 false ∨ e = .touch 0 0 0 ∨ e = .flushDev (busSide 1) 0 0 := by
  have hm : e ∈ idlePref n := List.mem_of_getElem? h; simp only [idlePref, List.mem_map, List.mem_range] at hm
  obtain ⟨j, _, rfl⟩ := hm
  exact idleEv_cases j
theorem idleX_handoff_false (dom : Ctx → Nat) (n i j : Nat) : ¬ (idleX dom n).handoff i j := by
  intro hh
  obtain ⟨_, hdisj⟩ := hh
  rcases hdisj with ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩ | ⟨⟨_, _⟩, hj⟩ |
    ⟨_, _, _, _, _, hi, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _, _, _⟩ |
    ⟨_, _, _, hi, _, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases hj with hj | hj <;> rcases idleX_event_cases dom hj with h | h | h <;> cases h
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases hi with hi | hi <;> rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · rcases idleX_event_cases dom hi with h | h | h <;> cases h
theorem idleX_sw_lt (dom : Ctx → Nat) (n i j : Nat) (h : Sw (idleX dom n) i j) : i < j := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij, _, _⟩ := h; exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, _, hij⟩ := h; exact hij
  · exact h.1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, hj⟩ := h; rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · obtain ⟨_, _, _, hi, _, _⟩ := h; rcases idleX_event_cases dom hi with h' | h' | h' <;> cases h'
  · obtain ⟨_, _, _, _, _, _, _, _, hij, _⟩ := h; exact hij
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, hi, _⟩ := h
    rcases idleX_event_cases dom hi with h' | h' | h' <;> cases h'
theorem idleX_po_iff (dom : Ctx → Nat) (n i j : Nat) :
    (idleX dom n).po i j ↔ i < j ∧ i < n ∧ j < n ∧ (idleEv i).ctx = (idleEv j).ctx ∧
      (idleEv i).ofHw = false ∧ (idleEv j).ofHw = false := by
  constructor
  · intro hpo
    obtain ⟨hij, a, b, ha, hb, hctx, haHw, hbHw⟩ := hpo
    have hi : i < n := by
      have hlen := (List.getElem?_eq_some_iff.mp ha).1
      rwa [idlePref, List.length_map, List.length_range] at hlen
    have hj : j < n := by
      have hlen := (List.getElem?_eq_some_iff.mp hb).1
      rwa [idlePref, List.length_map, List.length_range] at hlen
    have hae : a = idleEv i := by
      have h1 := idleX_event_lt dom hi
      exact (Option.some.inj (h1.symm.trans ha)).symm
    have hbe : b = idleEv j := by
      have h1 := idleX_event_lt dom hj
      exact (Option.some.inj (h1.symm.trans hb)).symm
    subst hae; subst hbe
    exact ⟨hij, hi, hj, hctx, haHw, hbHw⟩
  · rintro ⟨hij, hi, hj, hctx, haHw, hbHw⟩
    exact ⟨hij, idleEv i, idleEv j, idleX_event_lt dom hi, idleX_event_lt dom hj, hctx, haHw, hbHw⟩
theorem idleX_wellFormed (dom : Ctx → Nat) (n : Nat) : (idleX dom n).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < n
    · rw [idleX_event_lt dom hi, idleX_size]; exact ⟨fun _ => hi, fun _ => rfl⟩
    · have hnone : (idleX dom n).event i = none := by
        show (idlePref n)[i]? = none
        rw [List.getElem?_eq_none_iff]
        simp only [idlePref, List.length_map, List.length_range]
        omega
      rw [hnone, idleX_size]
      refine ⟨?_, ?_⟩
      · intro h; cases h
      · intro h; exact absurd h hi
  · intro i j e1 e2 hpo hi hj
    have h := (idleX_po_iff dom n i j).mp hpo
    have h1 : e1 = idleEv i := by
      have hlt := idleX_event_lt dom h.2.1
      exact (Option.some.inj (hlt.symm.trans hi)).symm
    have h2 : e2 = idleEv j := by
      have hlt := idleX_event_lt dom h.2.2.1
      exact (Option.some.inj (hlt.symm.trans hj)).symm
    rw [h1, h2]; exact h.2.2.2.1
  · intro i hpo; exact Nat.lt_irrefl i ((idleX_po_iff dom n i i).mp hpo).1
  · intro i j k h1 h2
    have g1 := (idleX_po_iff dom n i j).mp h1
    have g2 := (idleX_po_iff dom n j k).mp h2
    refine (idleX_po_iff dom n i k).mpr ⟨Nat.lt_trans g1.1 g2.1, g1.2.1, g2.2.2.1, ?_, g1.2.2.2.2.1, g2.2.2.2.2.2⟩
    rw [g1.2.2.2.1]; exact g2.2.2.2.1
  · intro i j e1 e2 hij hi hj hctx h1Hw h2Hw
    have hi' : i < n := by
      have hlen := (List.getElem?_eq_some_iff.mp hi).1
      rwa [idlePref, List.length_map, List.length_range] at hlen
    have hj' : j < n := by
      have hlen := (List.getElem?_eq_some_iff.mp hj).1
      rwa [idlePref, List.length_map, List.length_range] at hlen
    have h1 : e1 = idleEv i := by
      have hlt := idleX_event_lt dom hi'
      exact (Option.some.inj (hlt.symm.trans hi)).symm
    have h2 : e2 = idleEv j := by
      have hlt := idleX_event_lt dom hj'
      exact (Option.some.inj (hlt.symm.trans hj)).symm
    subst h1; subst h2
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl ((idleX_po_iff dom n i j).mpr ⟨hlt, hi', hj', hctx, h1Hw, h2Hw⟩)
    · exact absurd heq hij
    · exact Or.inr ((idleX_po_iff dom n j i).mpr ⟨hgt, hj', hi', hctx.symm, h2Hw, h1Hw⟩)
  · intro i j e1 e2 hpo hi hj
    have h := (idleX_po_iff dom n i j).mp hpo
    have h1 : e1 = idleEv i := by
      have hlt := idleX_event_lt dom h.2.1
      exact (Option.some.inj (hlt.symm.trans hi)).symm
    have h2 : e2 = idleEv j := by
      have hlt := idleX_event_lt dom h.2.2.1
      exact (Option.some.inj (hlt.symm.trans hj)).symm
    rw [h1, h2]
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · intro i j hh; exact absurd hh (idleX_handoff_false dom n i j)
  · intro k i hk hi; rcases hk with hk | hk <;> rcases idleX_event_cases dom hk with h | h | h <;> cases h
  · intro k j hk hj; rcases hk with hk | hk <;> rcases idleX_event_cases dom hk with h | h | h <;> cases h
  · intro i j hhb
    induction hhb with
    | po hpo => exact ((idleX_po_iff dom n _ _).mp hpo).1
    | sw hsw => exact idleX_sw_lt dom n _ _ hsw
    | trans _ _ ih1 ih2 => omega
  · intro i j hpo; have h := (idleX_po_iff dom n i j).mp hpo
    exact ⟨by rw [idleX_size]; exact h.2.1, by rw [idleX_size]; exact h.2.2.1⟩
theorem idleX_not_isSc (dom : Ctx → Nat) (n i : Nat) : ¬ (idleX dom n).IsSc i := by
  intro hi; obtain ⟨_, _, _, _, hev, _⟩ := hi
  rcases idleX_event_cases dom hev with h | h | h <;> cases h
theorem idleX_not_isScOrOutside (dom : Ctx → Nat) (outside : Ctx → Bool) (n i : Nat) :
    ¬ (idleX dom n).IsScOrOutside outside i := by
  intro hi; rcases hi with hi | hi
  · exact idleX_not_isSc dom n i hi
  · obtain ⟨_, _, _, _, hev, _, _⟩ := hi
    rcases idleX_event_cases dom hev with h | h | h <;> cases h
theorem idleX_runtime (dom : Ctx → Nat) (n : Nat) : Runtime (idleX dom n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro a b s g o l k p hc
      rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
        rcases idleX_event_cases dom hc with h | h | h <;> cases h
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc _
      rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩ <;>
        rcases idleX_event_cases dom hc with h | h | h <;> cases h
  · intro a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha
    rcases idleX_event_cases dom ha with h | h | h <;> cases h
  · intro j h e a d i hj
    rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro j h e a d w hj
    rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro i j c c' l r r' hi
    rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro j h e a d hj
    rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro k i hk _
    rcases hk with hk | hk <;> rcases idleX_event_cases dom hk with h | h | h <;> cases h
  · intro i j c c' l hi
    rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro w₁ w₂ a₂ c₁ c₂ l r₂ hi
    rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · refine ⟨fun i j => i < j, fun i hi => Nat.lt_irrefl i hi, fun _ _ _ hij hjk => Nat.lt_trans hij hjk, ?_, ?_, ?_, ?_⟩
    · intro i j hsc _
      exact absurd hsc (idleX_not_isSc dom n i)
    · intro i j hsc _ _
      exact absurd hsc (idleX_not_isSc dom n i)
    · intro j h e a d w v hj
      rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
    · intro j h e a d v hj
      rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ hi
    rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro j c c' hj
    rcases idleX_event_cases dom hj with h | h | h <;> cases h
  · intro a c l r ha
    rcases idleX_event_cases dom ha with h | h | h <;> cases h
  · intro w₁ w₂ c l hi
    rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · refine ⟨?_, ?_, ?_⟩
    · intro j h e a d hj
      rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
    · intro i j _ _ _ _ _ _ _ _ hi
      rcases idleX_event_cases dom hi with h | h | h <;> cases h
    · intro j h e a d w u hj
      rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro k hk
    rcases hk with hk | hk <;> rcases idleX_event_cases dom hk with h | h | h <;> cases h
theorem idle_domainAt (dom : Ctx → Nat) (hdom0 : dom 0 = 0) (n i : Nat) :
    (idleX dom n).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, hdom0⟩⟩
  · intro s d' shp _ hev; rcases idleX_event_cases dom hev with h | h | h <;> cases h
  · intro s c0 d' hev; rcases idleX_event_cases dom hev with h | h | h <;> cases h
theorem idle_evsFrom_nil (dom : Ctx → Nat) {n c : Nat} (h0 : c ≠ 0) (hbus : c ≠ busSide 1) :
    evsFrom (idleX dom n) c 0 = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  have hm := (mem_evsFrom (idleX_wellFormed dom n).domain n 0
    (by simp only [idleX_size, Nat.sub_zero]) p).mp hp
  obtain ⟨_, hev, hmine⟩ := hm
  rcases idleX_event_cases dom hev with h | h | h
  · rw [h] at hmine; rcases hmine with ⟨hctx, _⟩ | hcrash
    · exact h0 hctx.symm
    · cases hcrash
  · rw [h] at hmine; rcases hmine with ⟨hctx, _⟩ | hcrash
    · exact h0 hctx.symm
    · cases hcrash
  · rw [h] at hmine; rcases hmine with ⟨hctx, _⟩ | hcrash
    · exact hbus hctx.symm
    · cases hcrash
theorem idle_evsFrom_tick (dom : Ctx → Nat) {N k : Nat} (h : 3 * k < N) : evsFrom (idleX dom N) 0 (3 * k) =
      (3 * k, .tick 0 1 false) :: evsFrom (idleX dom N) 0 (3 * k + 1) := by
  refine evsFrom_cons (by rw [idleX_size]; exact h) ?_ (Or.inl ⟨rfl, rfl⟩)
  rw [idleX_event_lt dom h, idleEv_mod0 (Nat.mul_mod_right 3 k)]
theorem idle_evsFrom_touch (dom : Ctx → Nat) {N k : Nat} (h : 3 * k + 1 < N) : evsFrom (idleX dom N) 0 (3 * k + 1) =
      (3 * k + 1, .touch 0 0 0) :: evsFrom (idleX dom N) 0 (3 * k + 2) := by
  refine evsFrom_cons (by rw [idleX_size]; exact h) ?_ (Or.inl ⟨rfl, rfl⟩)
  rw [idleX_event_lt dom h, idleEv_mod1 (by rw [Nat.add_comm (3 * k) 1, Nat.add_mul_mod_self_left])]
theorem idle_evsFrom_flush (dom : Ctx → Nat) {N k : Nat} (h : 3 * k + 2 < N) :
    evsFrom (idleX dom N) 0 (3 * k + 2) = evsFrom (idleX dom N) 0 (3 * k + 3) := by
  have hnot : ¬ Mine 0 (.flushDev (busSide 1) 0 0) := by
    intro hm; rcases hm with ⟨hctx, _⟩ | hcrash
    · exact idle_busSide_ne_zero hctx
    · cases hcrash
  have hev : (idleX dom N).event (3 * k + 2) = some (.flushDev (busSide 1) 0 0) := by
    rw [idleX_event_lt dom h, idleEv_mod2 (by rw [Nat.add_comm (3 * k) 2, Nat.add_mul_mod_self_left])]
  have hother := evsFrom_other (x := idleX dom N) (c := 0) (τ := 3 * k + 2)
    (fun e he => by rw [hev] at he; cases he; exact hnot)
  rwa [show 3 * k + 2 + 1 = 3 * k + 3 from rfl] at hother
theorem idle_thread_round {dom : Ctx → Nat} {code : Code} {h0 : Hw} {blind : Bool}
    {lvl rev : Nat → Nat} {N s : Nat} {t : TCtl} {rest : List (Nat × Ev)}
    (htpc : t.pc = 0) (htctl : t.ctl = []) (htowed : t.owed = none)
    (hinstr : code.instr 0 = some (.jump 0)) (hdom0 : dom 0 = 0) (hlist : evsFrom (idleX dom N) 0 s =
      (s, .tick 0 1 false) :: (s + 1, .touch 0 0 0) :: rest)
    (htail : ∀ t2 : TCtl, t2.pc = 0 → t2.ctl = [] → t2.owed = none →
      Thread (idleX dom N) code (goodHw h0 blind lvl rev) 0 t2 rest) :
    Thread (idleX dom N) code (goodHw h0 blind lvl rev) 0 t (evsFrom (idleX dom N) 0 s) := by
  rw [hlist]
  refine Thread.silent 0 ((idleX dom N).uarchAt s ((goodHw h0 blind lvl rev).timingCell 0))
    htowed ?_ (Silent.jump 0) ?_ rfl ?_ ?_
  · rw [htpc]; exact hinstr
  · show (idleX dom N).DomainAt 0 s 0
    exact idle_domainAt dom hdom0 N s
  · intro as j c' d rd rest' f _ _ hfree
    have hnone : (idleX dom N).free j = none := rfl; rw [hnone] at hfree; cases hfree
  · refine Thread.tick (p := ⟨.jump 0, t.view (idleX dom N) s (.jump 0),
        t.touchOf (idleX dom N) s { t.atJoin code.joinAt with pc := 0 } (.jump 0),
        (goodHw h0 blind lvl rev).timingCell 0,
        (idleX dom N).uarchAt s ((goodHw h0 blind lvl rev).timingCell 0), false⟩) ?_ ?_ ?_
    · rfl
    · rfl
    · refine Thread.touch (p := ⟨.jump 0, t.view (idleX dom N) s (.jump 0),
          t.touchOf (idleX dom N) s { t.atJoin code.joinAt with pc := 0 } (.jump 0),
        (goodHw h0 blind lvl rev).timingCell 0,
          (idleX dom N).uarchAt s ((goodHw h0 blind lvl rev).timingCell 0), true⟩) ?_ ?_ ?_
      · rfl
      · rfl
      · apply htail
        · rfl
        · show (t.atJoin code.joinAt).ctl = []
          unfold TCtl.atJoin
          rw [htctl]
          rfl
        · rfl
theorem idle_thread_tick_end {dom : Ctx → Nat} {code : Code} {h0 : Hw} {blind : Bool}
    {lvl rev : Nat → Nat} {N s : Nat} {t : TCtl}
    (htpc : t.pc = 0) (htowed : t.owed = none)
    (hinstr : code.instr 0 = some (.jump 0)) (hdom0 : dom 0 = 0)
    (hlist : evsFrom (idleX dom N) 0 s = [(s, .tick 0 1 false)]) :
    Thread (idleX dom N) code (goodHw h0 blind lvl rev) 0 t (evsFrom (idleX dom N) 0 s) := by
  rw [hlist]
  refine Thread.silent 0 ((idleX dom N).uarchAt s ((goodHw h0 blind lvl rev).timingCell 0))
    htowed ?_ (Silent.jump 0) ?_ rfl ?_ ?_
  · rw [htpc]; exact hinstr
  · show (idleX dom N).DomainAt 0 s 0
    exact idle_domainAt dom hdom0 N s
  · intro as j c' d rd rest' f _ _ hfree
    have hnone : (idleX dom N).free j = none := rfl; rw [hnone] at hfree; cases hfree
  · refine Thread.tick (p := ⟨.jump 0, t.view (idleX dom N) s (.jump 0),
        t.touchOf (idleX dom N) s { t.atJoin code.joinAt with pc := 0 } (.jump 0),
        (goodHw h0 blind lvl rev).timingCell 0,
        (idleX dom N).uarchAt s ((goodHw h0 blind lvl rev).timingCell 0), false⟩) ?_ ?_ ?_
    · rfl
    · rfl
    · exact Thread.done _
theorem idle_thread_tails {dom : Ctx → Nat} {code : Code} {h0 : Hw} {blind : Bool}
    {lvl rev : Nat → Nat} (hinstr : code.instr 0 = some (.jump 0)) (hdom0 : dom 0 = 0) :
    ∀ (r k : Nat) (t : TCtl), t.pc = 0 → t.ctl = [] → t.owed = none →
      Thread (idleX dom (3 * k + 3 * r)) code (goodHw h0 blind lvl rev) 0 t
          (evsFrom (idleX dom (3 * k + 3 * r)) 0 (3 * k)) ∧
        Thread (idleX dom (3 * k + 3 * r + 1)) code (goodHw h0 blind lvl rev) 0 t
          (evsFrom (idleX dom (3 * k + 3 * r + 1)) 0 (3 * k)) ∧
        Thread (idleX dom (3 * k + 3 * r + 2)) code (goodHw h0 blind lvl rev) 0 t
          (evsFrom (idleX dom (3 * k + 3 * r + 2)) 0 (3 * k)) := by
  intro r
  induction r with
  | zero =>
    intro k t htpc htctl htowed
    refine ⟨?_, ?_, ?_⟩
    · rw [evsFrom_ge (by simp only [idleX_size, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _)]; exact Thread.done t
    · have hlt : 3 * k < 3 * k + 3 * 0 + 1 := Nat.lt_succ_self _
      refine idle_thread_tick_end htpc htowed hinstr hdom0 ?_
      rw [idle_evsFrom_tick dom hlt,
        evsFrom_ge (by simp only [idleX_size, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _)]
    · have hlt1 : 3 * k < 3 * k + 3 * 0 + 2 := Nat.lt_add_of_pos_right (Nat.succ_pos 1)
      have hlt2 : 3 * k + 1 < 3 * k + 3 * 0 + 2 := Nat.lt_succ_self _
      refine idle_thread_round htpc htctl htowed hinstr hdom0 ?_ (fun t2 _ _ _ => Thread.done t2)
      rw [idle_evsFrom_tick dom hlt1, idle_evsFrom_touch dom hlt2,
        evsFrom_ge (by simp only [idleX_size, Nat.mul_zero, Nat.add_zero]; exact Nat.le_refl _)]
  | succ r ih =>
    intro k t htpc htctl htowed
    have hA1 : 3 * k < 3 * k + 3 * (r + 1) :=
      Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 2) (Nat.succ_pos r))
    have hA2 : 3 * k + 1 < 3 * k + 3 * (r + 1) := Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.succ_lt_succ Nat.zero_lt_one))
        (Nat.le_mul_of_pos_right 3 (Nat.succ_pos r))) (3 * k)
    have hA3 : 3 * k + 2 < 3 * k + 3 * (r + 1) := Nat.add_lt_add_left
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_mul_of_pos_right 3 (Nat.succ_pos r))) (3 * k)
    have hlistA : evsFrom (idleX dom (3 * k + 3 * (r + 1))) 0 (3 * k) =
        (3 * k, .tick 0 1 false) :: (3 * k + 1, .touch 0 0 0) ::
          evsFrom (idleX dom (3 * k + 3 * (r + 1))) 0 (3 * k + 3) := by
      rw [idle_evsFrom_tick dom hA1, idle_evsFrom_touch dom hA2, idle_evsFrom_flush dom hA3]
    have hlistB : evsFrom (idleX dom (3 * k + 3 * (r + 1) + 1)) 0 (3 * k) =
        (3 * k, .tick 0 1 false) :: (3 * k + 1, .touch 0 0 0) ::
          evsFrom (idleX dom (3 * k + 3 * (r + 1) + 1)) 0 (3 * k + 3) := by
      have h1 : 3 * k < 3 * k + 3 * (r + 1) + 1 := Nat.lt_succ_of_lt hA1
      have h2 : 3 * k + 1 < 3 * k + 3 * (r + 1) + 1 := Nat.lt_of_lt_of_le hA2 (Nat.le_succ _)
      have h3 : 3 * k + 2 < 3 * k + 3 * (r + 1) + 1 := Nat.lt_of_lt_of_le hA3 (Nat.le_succ _)
      rw [idle_evsFrom_tick dom h1, idle_evsFrom_touch dom h2, idle_evsFrom_flush dom h3]
    have hlistC : evsFrom (idleX dom (3 * k + 3 * (r + 1) + 2)) 0 (3 * k) =
        (3 * k, .tick 0 1 false) :: (3 * k + 1, .touch 0 0 0) ::
          evsFrom (idleX dom (3 * k + 3 * (r + 1) + 2)) 0 (3 * k + 3) := by
      have h1 : 3 * k < 3 * k + 3 * (r + 1) + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hA1)
      have h2 : 3 * k + 1 < 3 * k + 3 * (r + 1) + 2 := Nat.lt_of_lt_of_le hA2 (Nat.le_add_right _ _)
      have h3 : 3 * k + 2 < 3 * k + 3 * (r + 1) + 2 := Nat.lt_of_lt_of_le hA3 (Nat.le_add_right _ _)
      rw [idle_evsFrom_tick dom h1, idle_evsFrom_touch dom h2, idle_evsFrom_flush dom h3]
    have hlen : 3 * (k + 1) + 3 * r = 3 * k + 3 * (r + 1) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm 3 (3 * r)]
    have hidx : 3 * (k + 1) = 3 * k + 3 := Nat.mul_add 3 k 1
    refine ⟨?_, ?_, ?_⟩
    · refine idle_thread_round htpc htctl htowed hinstr hdom0 hlistA ?_
      intro t2 hpc2 hctl2 hown2; have hA := (ih (k + 1) t2 hpc2 hctl2 hown2).1
      rwa [hlen, hidx] at hA
    · refine idle_thread_round htpc htctl htowed hinstr hdom0 hlistB ?_
      intro t2 hpc2 hctl2 hown2; have hB := (ih (k + 1) t2 hpc2 hctl2 hown2).2.1
      rwa [show 3 * (k + 1) + 3 * r + 1 = 3 * k + 3 * (r + 1) + 1 from
        congrArg (fun x => x + 1) hlen, hidx] at hB
    · refine idle_thread_round htpc htctl htowed hinstr hdom0 hlistC ?_
      intro t2 hpc2 hctl2 hown2; have hC := (ih (k + 1) t2 hpc2 hctl2 hown2).2.2
      rwa [show 3 * (k + 1) + 3 * r + 2 = 3 * k + 3 * (r + 1) + 2 from
        congrArg (fun x => x + 2) hlen, hidx] at hC
theorem idle_thread0 {dom : Ctx → Nat} {code : Code} {h0 : Hw} {blind : Bool}
    {lvl rev : Nat → Nat} (hentry : code.entry 0 = 0)
    (hinstr : code.instr 0 = some (.jump 0)) (hdom0 : dom 0 = 0) (n : Nat) :
    Thread (idleX dom n) code (goodHw h0 blind lvl rev) 0 (TCtl.init code 0)
      (evsFrom (idleX dom n) 0 0) := by
  have htpc : (TCtl.init code 0).pc = 0 := hentry
  have htctl : (TCtl.init code 0).ctl = [] := rfl
  have htowed : (TCtl.init code 0).owed = none := rfl
  by_cases h0mod : n % 3 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k :=
      ⟨n / 3, by have hdiv := Nat.div_add_mod n 3; rw [h0mod, Nat.add_zero] at hdiv; exact hdiv.symm⟩
    have hT := (@idle_thread_tails _ _ h0 blind lvl rev hinstr hdom0 k 0 _ htpc htctl htowed).1
    rwa [show 3 * 0 + 3 * k = 3 * k from Nat.zero_add _, show (3 : Nat) * 0 = 0 from rfl] at hT
  · by_cases h1mod : n % 3 = 1
    · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 :=
        ⟨n / 3, by have hdiv := Nat.div_add_mod n 3; rw [h1mod] at hdiv; exact hdiv.symm⟩
      have hT := (@idle_thread_tails _ _ h0 blind lvl rev hinstr hdom0 k 0 _ htpc htctl htowed).2.1
      rwa [show 3 * 0 + 3 * k + 1 = 3 * k + 1 from congrArg (fun x => x + 1) (Nat.zero_add _),
        show (3 : Nat) * 0 = 0 from rfl] at hT
    · have hn2 : n % 3 = 2 := idle_mod_three_two h0mod h1mod
      obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 :=
        ⟨n / 3, by have hdiv := Nat.div_add_mod n 3; rw [hn2] at hdiv; exact hdiv.symm⟩
      have hT := (@idle_thread_tails _ _ h0 blind lvl rev hinstr hdom0 k 0 _ htpc htctl htowed).2.2
      rwa [show 3 * 0 + 3 * k + 2 = 3 * k + 2 from congrArg (fun x => x + 2) (Nat.zero_add _),
        show (3 : Nat) * 0 = 0 from rfl] at hT
theorem idle_executionOf {code : Code} {dom outside_clearance : Ctx → Nat} {outside device : Ctx → Bool}
    {h0 : Hw} {blind : Bool} {lvl rev : Nat → Nat}
    (hentry : code.entry 0 = 0) (hinstr : code.instr 0 = some (.jump 0)) (hdom0 : dom 0 = 0)
    (hout0 : outside 0 = false) (houtBus : outside (busSide 1) = true) (n : Nat) :
    ExecutionOf code (goodHw h0 blind lvl rev) outside device outside_clearance dom (idleX dom n) := by
  refine ⟨rfl, rfl, idleX_wellFormed dom n, rfl, idleX_runtime dom n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro i l v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i c pc r v h npc hi; rcases idleX_event_cases dom hi with h' | h' | h' <;> cases h'
  · intro i c r v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i vp ps sz hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i c pc nxt hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i k v hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro _
    refine ⟨fun i j => i < j, fun i hi => Nat.lt_irrefl i hi, fun _ _ _ h1 h2 => Nat.lt_trans h1 h2, ?_, ?_, ?_, ?_⟩
    · intro i j hsc _
      exact absurd hsc (idleX_not_isScOrOutside dom outside n i)
    · intro i j hsc _ _
      exact absurd hsc (idleX_not_isScOrOutside dom outside n i)
    · intro j h e a d w v hj; rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
    · intro j h e a d v hj; rcases idleX_event_cases dom hj with h' | h' | h' <;> cases h'
  · intro i cell w hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i c d hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i d hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i l hi; rcases idleX_event_cases dom hi with h | h | h <;> cases h
  · intro i h e v hi; rcases idleX_event_cases dom hi with h' | h' | h' <;> cases h'
  · intro i h e hi; rcases idleX_event_cases dom hi with h' | h' | h' <;> cases h'
  · intro c
    refine ⟨evsFrom (idleX dom n) c 0, eventsOf_evsFrom (idleX_wellFormed dom n) c, ?_, ?_⟩
    · intro hout
      by_cases hc0 : c = 0
      · subst hc0
        refine ⟨idle_thread0 hentry hinstr hdom0 n, ?_, ?_, ?_⟩
        · intro hcne; exact (hcne rfl).elim
        · intro j c0 hs shp hj; rcases idleX_event_cases dom hj with h | h | h <;> cases h
        · intro j c0 hs shp hj; rcases idleX_event_cases dom hj with h | h | h <;> cases h
      · by_cases hcbus : c = busSide 1
        · subst hcbus; rw [houtBus] at hout; cases hout
        · rw [idle_evsFrom_nil dom hc0 hcbus]
          refine ⟨Thread.done _, ?_, ?_, ?_⟩
          · intro _ p hp; cases hp
          · intro j c0 hs shp hj; rcases idleX_event_cases dom hj with h | h | h <;> cases h
          · intro j c0 hs shp hj; rcases idleX_event_cases dom hj with h | h | h <;> cases h
    · intro houtT
      by_cases hcbus : c = busSide 1
      · subst hcbus
        intro p hp
        have hm := (mem_evsFrom (idleX_wellFormed dom n).domain n 0
          (by simp only [idleX_size, Nat.sub_zero]) p).mp hp
        obtain ⟨_, hev, hmine⟩ := hm
        rcases hmine with ⟨hctx, _⟩ | hcrash
        · rcases idleX_event_cases dom hev with h | h | h
          · rw [h] at hctx; exact (idle_busSide_ne_zero hctx.symm).elim
          · rw [h] at hctx; exact (idle_busSide_ne_zero hctx.symm).elim
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ?_)))))))))
            exact Or.inl ⟨0, 0, h⟩
        · rcases idleX_event_cases dom hev with h | h | h <;> rw [h] at hcrash <;> cases hcrash
      · by_cases hc0 : c = 0
        · subst hc0; rw [hout0] at houtT; cases houtT
        · rw [idle_evsFrom_nil dom hc0 hcbus]
          intro p hp; cases hp
end Gabbro.Core.Goal
