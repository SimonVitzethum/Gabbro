module

public import Core.Trusted.Proofs.AB.Runtime.Seen.InLine

/-
  What a crash leaves in the reading of a run of A is one memory (`reading_leavesOne`): the words A holds right after
  the crash. Each is a content the crash may leave on B, and what a later read finds from before the crash is of that word,
  whatever happened since.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat} {dom : Ctx → Domain} {run : Run}

/-- The events of the first `n` steps of a run from the empty state. -/
abbrev firstEvs (dR : Option (Nat × Nat)) (dom : Ctx → Domain) (run : Run) (n : Nat) : List Ev :=
  readRun (State.empty dom dR) [] (run.take n)

/-- What an event before `m` does to a word stays what it is when more events follow. -/
theorem firstEvs_stay (hcov : ∀ n, n ≤ run.length → CovInv (firstEvs dR dom run n)) {m u : Nat} (hu : u < m) (l : Loc) :
    ∀ n, m ≤ n → n ≤ run.length → (firstEvs dR dom run n)[u]? = (firstEvs dR dom run m)[u]? ∧
      setsIn (firstEvs dR dom run n) l u = setsIn (firstEvs dR dom run m) l u ∧
      effIn dR (firstEvs dR dom run n) l u = effIn dR (firstEvs dR dom run m) l u ∧
      persistsIn (firstEvs dR dom run n) l (firstEvs dR dom run n)[u]? =
        persistsIn (firstEvs dR dom run m) l (firstEvs dR dom run m)[u]? := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
  | succ n hmn ih =>
    intro hn
    obtain ⟨h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hn)
    have hl : u < (firstEvs dR dom run n).length := by
      rw [readRun_take_length _ run (Nat.le_of_succ_le hn)]; exact Nat.lt_of_lt_of_le hu hmn
    have hc := hcov n (Nat.le_of_succ_le hn)
    have he : firstEvs dR dom run (n + 1) = firstEvs dR dom run n ++ [readStep ((State.empty dom dR).after (run.take n))
        (firstEvs dR dom run n) run[n]] := by
      unfold firstEvs
      rw [List.take_succ_eq_append_getElem hn, readRun_snoc]
    rw [he]
    exact ⟨(get_snoc_lt hl).trans h1, (setsIn_snoc hc hl l).trans h2, (effIn_snoc hc hl l).trans h3,
      (persistsIn_snoc hc hl l).trans h4⟩

/-- A crash changes no word by itself. -/
theorem effIn_crash {evs : List Ev} {k : Nat} (h : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm) (l : Loc) :
    effIn dR evs l k = false := by
  rcases h with h | h <;>
    simp only [effIn, updatesIn, setsIn, zeroesIn, faultsIn, undWritesIn, drainedAt, h, Bool.or_false, Bool.false_and]

theorem isCrash_of {evs : List Ev} {k : Nat} (h : evs[k]? = some .crash ∨ evs[k]? = some .crashWarm) :
    isCrash evs[k]? = true := by
  rcases h with h | h <;> rw [h] <;> rfl

theorem crash_of_isCrash {o : Option Ev} (h : isCrash o = true) : o = some .crash ∨ o = some .crashWarm := by
  match o, h with
  | some .crash, _ => exact .inl rfl
  | some .crashWarm, _ => exact .inr rfl

/-- Every event of the reading of a memory-safe run touches a byte of the whole word, as far as it writes one. -/
theorem reading_meets (hms : MemorySafe (State.empty dom dR) run) {evs : List Ev} (hpre : ∀ i, i < evs.length →
    (readRun (State.empty dom dR) [] run)[i]? = evs[i]?) {u : Nat} (hu : u < evs.length) :
    meetsIn {} evs[u]? = true := by
  have h := hpre u hu
  cases he : evs[u]? with
  | none => rfl
  | some e =>
    cases e with
    | access hd e a d =>
      have h1 := reading_part_ok hms (h.trans he)
      have h2 := h1.len_pos
      have h3 := h1.2.2
      refine Bytes.meets_iff.mpr (.inl ⟨?_, ?_⟩)
      · show _ < 0 + 8
        omega
      · show 0 < _
        omega
    | _ => rfl

/-- The last place of two tests that agree up to `m`, when that of the longer one lies there. -/
theorem lastWhere_short {P Q : Nat → Bool} {m n : Nat} (hmn : m ≤ n) (h : ∀ u, u < m → P u = Q u)
    (hw : ∀ w, lastWhere n P = some w → w < m) : lastWhere n P = lastWhere m Q := by
  cases h1 : lastWhere n P with
  | none =>
    cases h2 : lastWhere m Q with
    | none => rfl
    | some w =>
      obtain ⟨h3, h4, -⟩ := lastWhere_some h2
      have h5 := lastWhere_none h1 w (Nat.lt_of_lt_of_le h3 hmn)
      rw [h w h3, h4] at h5
      cases h5
  | some w =>
    have hm := hw w h1
    obtain ⟨-, h4, h5⟩ := lastWhere_some h1
    cases h2 : lastWhere m Q with
    | none =>
      have h6 := lastWhere_none h2 w hm
      rw [← h w hm, h4] at h6
      cases h6
    | some v =>
      obtain ⟨h6, h7, h8⟩ := lastWhere_some h2
      rcases Nat.lt_trichotomy w v with h9 | rfl | h9
      · have h10 := h5 v h9 (Nat.lt_of_lt_of_le h6 hmn)
        rw [h v h6, h7] at h10
        cases h10
      · rfl
      · have h10 := h8 w h9 hm
        rw [← h w hm, h4] at h10
        cases h10

/-- What some bytes of a word show at a later point, when it is from before the crash `k`, they showed right after. -/
theorem visible_since (hcov : ∀ n, n ≤ run.length → CovInv (firstEvs dR dom run n)) {k j : Nat} (hkj : k < j)
    (hj : j ≤ run.length) (hk : (firstEvs dR dom run (k + 1))[k]? = some .crash ∨
      (firstEvs dR dom run (k + 1))[k]? = some .crashWarm) {l : Loc} {p : Bytes}
    (hw : ∀ w, visibleUpdate dR (firstEvs dR dom run j) l p = some w → w < k) :
    visibleUpdate dR (firstEvs dR dom run j) l p = visibleUpdate dR (firstEvs dR dom run (k + 1)) l p := by
  have S {u : Nat} (hu : u < k + 1) := firstEvs_stay hcov hu l j hkj hj
  have l1 := readRun_take_length (State.empty dom dR) run hj
  have l2 := readRun_take_length (State.empty dom dR) run (Nat.le_trans hkj hj)
  rw [visibleUpdate_eq] at hw
  rw [visibleUpdate_eq, visibleUpdate_eq]
  refine lastWhere_short (by rw [l1, l2]; exact hkj) (fun u hu => ?_)
    fun w h => by rw [l2]; exact Nat.lt_succ_of_lt (hw w h)
  rw [l2] at hu
  obtain ⟨h1, h2, h3, -⟩ := S hu
  rw [h1, h3]
  rcases Nat.lt_or_ge u k with hu' | hu'
  · have h5 : survivesIn (firstEvs dR dom run j) l u = survivesIn (firstEvs dR dom run (k + 1)) l u := by
      rw [Bool.eq_iff_iff, survivesIn_iff, survivesIn_iff, h2]
      refine or_congr Iff.rfl ⟨fun h i hi hui hc => ?_, fun h i hi hui hc => ?_⟩
      · rw [l2] at hi
        obtain ⟨q, h6, h7, h8⟩ := h i (by rw [l1]; omega) hui (by rw [(S hi).1]; exact hc)
        exact ⟨q, h6, h7, by rw [← (S (Nat.lt_trans h6 hi)).2.2.2]; exact h8⟩
      · rcases Nat.lt_or_ge i (k + 1) with hi' | hi'
        · obtain ⟨q, h6, h7, h8⟩ := h i (by rw [l2]; exact hi') hui (by rw [← (S hi').1]; exact hc)
          exact ⟨q, h6, h7, by rw [(S (Nat.lt_trans h6 hi')).2.2.2]; exact h8⟩
        · obtain ⟨q, h6, h7, h8⟩ := h k (by rw [l2]; exact Nat.lt_succ_self k) hu' (isCrash_of hk)
          exact ⟨q, Nat.lt_trans h6 hi', h7, by rw [(S (Nat.lt_succ_of_lt h6)).2.2.2]; exact h8⟩
    rw [h5]
  · cases Nat.le_antisymm (Nat.le_of_lt_succ hu) hu'
    rw [effIn_crash hk]
    rfl

/-- What an event of the reading takes from memory is what the word shows before it. -/
theorem readStep_takes {s : State} {evs : List Ev} {r : Step} {l : Nat} {o : Option Nat} {p : Bytes}
    (h : (readStep s evs r).Takes l o p) : o = visibleUpdate s.durRegion evs l p := by
  cases r with
  | access c via ev authBy dur =>
    obtain ⟨rfl, ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩⟩ := h
    · by_cases hk : ev.kind = .write
      · exact absurd (h1.trans (if_pos hk)) (h2 hk)
      · exact h1.trans (if_neg hk)
    · by_cases hk : ev.kind = .read ∨ ev.part = {}
      · refine absurd (h1.trans (if_pos hk)) (h2 (hk.imp (fun hk => ?_) id))
        show ev.kind.writes = false
        rw [hk]; rfl
      · exact h1.trans (if_neg hk)
  | crypto c key nonce purpose algoFrom dur =>
    obtain ⟨rfl, h1, v, h2⟩ := h
    cases nonce with
    | none => cases h2
    | some n => cases h2; exact h1
  | ctEq c a b dur told =>
    obtain ⟨rfl, ⟨rfl, h1⟩ | ⟨rfl, h1⟩⟩ := h <;> exact h1
  | _ => exact h.elim

/-- **A crash of a run of A leaves one memory in its reading**: the words right after it. -/
theorem reading_leavesOne (hms : MemorySafe (State.empty dom dR) run) (hft : Faithful (State.empty dom dR) run)
    (hfwd : ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j)
    (hfresh : FreshGen (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)))
    (hres : ∀ snap : Snap, .restore snap ∉ run) (huw : ∀ l v, .undWrite l v ∉ run) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).LeavesOne := by
  intro k hk
  have V := vis_run dom run hms hft hres huw
  have hcov : ∀ n, n ≤ run.length → CovInv (firstEvs dR dom run n) := fun n hn => (V n hn).2.1
  have hkl : k < run.length := by
    rcases hk with hk | hk <;> exact (reading_at (hk : (readRun (State.empty dom dR) [] run)[k]? = _)).choose
  have hlen : (firstEvs dR dom run (k + 1)).length = k + 1 := readRun_take_length (State.empty dom dR) run hkl
  have hlt {i : Nat} (hi : i < k + 1) : i < (firstEvs dR dom run (k + 1)).length := by rw [hlen]; exact hi
  have hpre : ∀ i, i < (firstEvs dR dom run (k + 1)).length →
      (readRun (State.empty dom dR) [] run)[i]? = (firstEvs dR dom run (k + 1))[i]? := fun i hi =>
    reading_get_prefix _ run (by rw [hlen] at hi; exact hi) hkl
  have hkE : (firstEvs dR dom run (k + 1))[k]? = some .crash ∨ (firstEvs dR dom run (k + 1))[k]? = some .crashWarm := by
    rw [← hpre k (hlt (Nat.lt_succ_self k))]; exact hk
  have hvis := (V (k + 1) hkl).1
  have hdur : ((State.empty dom dR).after (run.take (k + 1))).durRegion = dR :=
    empty_after_durRegion _ _ _ fun snap h => hres snap (List.mem_of_mem_take h)
  have hval (l : Nat) (p : Bytes) := readValue_in (dR := dR) (ua := ua) (domB := dom) (dur := dR) (p := p)
    (evs := readRun (State.empty dom dR) [] run) (pre := firstEvs dR dom run (k + 1)) (τ := k + 1)
    (fun i hi => (hpre i (hlt hi)).symm) hlen (fun l' v i h => reading_noUnd huw l' v i
      ((hpre i (List.getElem?_eq_some_iff.mp h).choose).trans h)) l
  have hto {u : Nat} (hu : u < k) :
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) u k := by
    have hs : ((readRun (State.empty dom dR) [] run)[u]?).isSome = true := by
      rw [readRun_get _ run u (Nat.lt_trans hu hkl)]; rfl
    exact hk.elim (fun h => hb_to_crash hu hs h) fun h => hb_to_crashWarm hu hs h
  have hlate {u l : Nat} (hu : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).Updates u l)
      (huk : Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) u k)
      (hm : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).MustPersist u l k)
      (hw : ∀ w, visibleUpdate dR (firstEvs dR dom run (k + 1)) l = some w → w < u) : False := by
    have h1 := hfwd u k huk
    have hul : u < (firstEvs dR dom run (k + 1)).length := by rw [hlen]; exact Nat.lt_succ_of_lt h1
    have h2 := updates_to_in hpre hfresh (hcov _ hkl) hul hu
    obtain ⟨q, c, h, h3, h4, h5, h6, h7⟩ := hm
    have h8 := hfwd u q h5
    have h9 := hfwd q k h6
    have hsv : survivesIn (firstEvs dR dom run (k + 1)) l u = true := by
      refine survivesIn_iff.mpr (.inr fun i hi hui hc => ⟨q, ?_, h8, persists_to_in hpre hfresh (hcov _ hkl)
        (by rw [hlen]; exact Nat.lt_succ_of_lt h9) (.inl ⟨c, h, h3, h4⟩)⟩)
      rcases Nat.lt_trichotomy q i with h10 | rfl | h10
      · exact h10
      · rw [← hpre q hi] at hc
        rw [show (readRun (State.empty dom dR) [] run)[q]? = _ from h3] at hc
        cases hc
      · have hs {i : Nat} (hi : i < k + 1) : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
          rw [readRun_get _ run i (Nat.lt_of_lt_of_le hi hkl)]; rfl
        have hi' := hlen ▸ hi
        have hie : (readRun (State.empty dom dR) [] run)[i]? = some .crash ∨
            (readRun (State.empty dom dR) [] run)[i]? = some .crashWarm := by
          rw [hpre i hi]; exact crash_of_isCrash hc
        exact (h7 i hie (hie.elim (fun h => hb_to_crash hui (hs (by omega)) h)
          fun h => hb_to_crashWarm hui (hs (by omega)) h) (hie.elim (fun h => hb_from_crash h10 h (hs (by omega)))
          fun h => hb_from_crashWarm h10 h (hs (by omega)))).elim
    cases hv : visibleUpdate dR (firstEvs dR dom run (k + 1)) l with
    | none =>
      have h10 := lastWhere_none (visibleUpdate_eq .. ▸ hv) u hul
      rw [h2, hsv, reading_meets hms hpre hul] at h10
      cases h10
    | some w =>
      have h10 := (lastWhere_some (visibleUpdate_eq .. ▸ hv)).2.2 u (hw w hv) hul
      rw [h2, hsv, reading_meets hms hpre hul] at h10
      cases h10
  refine ⟨((State.empty dom dR).after (run.take (k + 1))).word, fun l => ?_, fun j e l r p hj ht hkj hr => ?_⟩
  · have h1 := hval l {}
    have h2 := hvis.word l
    rw [hdur] at h2
    rw [← h2] at h1
    cases hv : visibleUpdate dR (firstEvs dR dom run (k + 1)) l with
    | none =>
      rw [hv] at h1
      exact .inr ⟨h1, fun u hu huk hm => hlate hu huk hm fun w hw => by rw [hv] at hw; cases hw⟩
    | some u =>
      rw [hv] at h1
      have hv' := hv
      rw [visibleUpdate_eq] at hv'
      obtain ⟨h3, h4, -⟩ := lastWhere_some hv'
      rw [Bool.and_eq_true, Bool.and_eq_true] at h4
      have huk : u < k := by
        rcases Nat.lt_or_ge u k with h | h
        · exact h
        · rw [hlen] at h3
          cases Nat.le_antisymm (Nat.le_of_lt_succ h3) h
          rw [effIn_crash hkE] at h4
          cases h4.1.1
      have h5 := h4.1.1
      unfold effIn at h5
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h5
      exact .inl ⟨u, updates_of_in hpre h3 h4.1.1, h1, hto huk,
        mayPersist_of_in hpre hfwd hk huk (hlt (Nat.lt_succ_self k)) h4.1.2 h5.2, fun u' hu' h6 h7 h8 =>
          hlate hu' h7 h8 fun w hw => by rw [hv] at hw; cases hw; exact hfwd _ _ h6⟩
  · obtain ⟨hjl, he⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
    subst he
    have h1 := readStep_takes ht
    rw [empty_after_durRegion _ _ _ fun snap h => hres snap (List.mem_of_mem_take h)] at h1
    have h2 := visible_since hcov (hfwd k j hkj) (Nat.le_of_lt hjl) hkE (l := l) (p := p)
      fun w hw => hfwd w k (hr w (h1.trans hw))
    have h3 := (hvis.parts l p).1
    rw [hdur] at h3
    exact ⟨_, by rw [h1, h2]; exact hval l p, h3.symm⟩

end Gabbro.Core.AB
