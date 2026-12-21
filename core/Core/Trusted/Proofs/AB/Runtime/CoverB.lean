module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Inv.LastCreation
public import Core.Trusted.Proofs.AB.Runtime.CoverA

/-
  What the reading says about updates, persists and crashes among the events read so far is what B says about
  them in the whole reading, as long as the earlier events are those of the whole reading: an allocation or
  erasure zeroes a word in both or in neither, and so for persists, since an erasure or persist names a cell
  with one allocation; every event comes before a later crash and after an earlier one.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}
variable {R evs : List Ev} {dom : Ctx → Nat}

theorem zeroes_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (hform : ∀ c base size gen o lb k p du ly shp content, evs[u]? ≠ some (.allocFresh c base size gen o lb k p du ly shp content))
    (hform2 : ∀ d, evs[u]? ≠ some (.resetDev d))
    (h : zeroesIn evs l u = true) (hk : keepsIn dR evs u = false) :
    (Execution.ofList R dom dR).Zeroes u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  have hnk : ¬ (Execution.ofList R dom dR).KeepsAt u := fun h' => by rw [(keepsAt_iff hpre hu).mp h'] at hk; cases hk
  cases he : evs[u]? with
  | none =>
    unfold zeroesIn at h
    rw [he] at h
    cases h
  | some e =>
    unfold zeroesIn at h
    rw [he] at h hx
    cases e with
    | allocFresh c base size gen o lb k p du ly shp content =>
      exact absurd he (hform c base size gen o lb k p du ly shp content)
    | alloc c base size gen o lb k p du ly shp =>
      change (decide (base ≤ l) && decide (l < base + size)) = true at h
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
      exact Or.inl ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, hx, h.1, h.2, hnk⟩
    | erase c hh => exact Or.inr ⟨c, hh, hx, covers_of_in hpre h⟩
    | resetDev d => exact absurd he (hform2 d)
    | _ => cases h

theorem persists_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : persistsIn evs l evs[u]? = true) : (Execution.ofList R dom dR).Persists u l := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h hx
    cases e with
    | persist c hh => exact Or.inl ⟨c, hh, hx, covers_of_in hpre h⟩
    | writeBack l' =>
      have hl : l' = l := decide_eq_true_iff.mp h
      subst hl
      exact Or.inr hx
    | _ => cases h

theorem covers_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    {h : Handle} {l : Loc} (hs : (cellSizeIn evs h).isSome = true) (hc : (Execution.ofList R dom dR).Covers h l) :
    coversIn evs h l = true := by
  cases hsz : cellSizeIn evs h with
  | none => rw [hsz] at hs; cases hs
  | some sz =>
    obtain ⟨n, c, o, lb, k, p, du, shp, ly, hn⟩ := cellSizeIn_alloc evs hsz
    obtain ⟨m, size, owner, label, kind, purpose, hcr, h1, h2⟩ := hc
    have hsize : size = sz ∨ size = sz := Or.inl (by
      rcases hn with hn | ⟨cv, hn⟩ <;> rcases hcr with ⟨c', dur, ly', q', hm⟩ | ⟨c', dur, ly', q', cv2, hm⟩
      · have hn' : (Execution.ofList R dom dR).event n = some (.alloc c h.base sz h.gen o lb k p du ly shp) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
          rfl
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp (fun _ => 0) (fun _ => 0) hmn (Or.inl hm) (Or.inl hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.alloc c h.base sz h.gen o lb k p du ly shp) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            cv2 (fun _ => 0) hmn (Or.inr hm) (Or.inl hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.allocFresh c h.base sz h.gen o lb k p du ly shp cv) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          cases hn'
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            (fun _ => 0) cv hmn (Or.inl hm) (Or.inr hn')).elim
      · have hn' : (Execution.ofList R dom dR).event n = some (.allocFresh c h.base sz h.gen o lb k p du ly shp cv) := by
          show R[n]? = _
          rw [hpre n (List.getElem?_eq_some_iff.mp hn).1, hn]
        by_cases hmn : m = n
        · subst hmn
          rw [hm] at hn'
          exact (Ev.allocFresh.inj (Option.some.inj hn')).2.2.1
        · exact (hfresh m n c' c h.base size sz h.gen owner o label lb kind k purpose p dur du ly' ly q' shp
            cv2 cv hmn (Or.inr hm) (Or.inr hn')).elim)
    have hsize : size = sz := hsize.elim id id
    unfold coversIn
    rw [hsz, ← hsize]
    show (decide (h.base ≤ l) && decide (l < h.base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl

theorem zeroes_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Zeroes u l) :
    zeroesIn evs l u = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, he, h1, h2, _⟩ | ⟨c, hh, he, hc⟩
  · rw [hx] at he
    unfold zeroesIn
    rw [he]
    show (decide (base ≤ l) && decide (l < base + size)) = true
    rw [decide_eq_true h1, decide_eq_true h2]
    rfl
  · rw [hx] at he
    unfold zeroesIn
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inl he)) hc

/-- A zeroing of B is no creation of the durable cell again in the reading. -/
theorem zeroes_not_keeps (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Zeroes u l) : keepsIn dR evs u = false := by
  cases hk : keepsIn dR evs u with
  | false => rfl
  | true =>
    exfalso
    have hka := (keepsAt_iff (dom := dom) hpre hu).mpr hk
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hn⟩ | ⟨c, hh, he, _⟩
    · exact hn hka
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, he', _⟩ := hka
      rw [he] at he'
      rcases he' with he' | ⟨cv, he'⟩ <;> cases he'

theorem persists_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length) (h : (Execution.ofList R dom dR).Persists u l) :
    persistsIn evs l evs[u]? = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with ⟨c, hh, he, hc⟩ | he
  · rw [hx] at he
    rw [he]
    exact covers_to_in hpre hfresh (hcov u c hh (Or.inr he)) hc
  · rw [hx] at he
    rw [he]
    exact decide_eq_true rfl

theorem faults_of_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : faultsIn evs l u = true) : ∃ v, (Execution.ofList R dom dR).Faults u l v := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  cases he : evs[u]? with
  | none => simp only [faultsIn, he, Bool.false_eq_true] at h
  | some e =>
    simp only [faultsIn, he] at h
    rw [he] at hx
    cases e with
    | fault l' v =>
      change decide (l' = l) = true at h
      rw [decide_eq_true_eq] at h
      subst h
      exact ⟨v, hx⟩
    | _ => cases h
theorem faults_to_in (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) {u : Nat} {l v : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Faults u l v) : faultsIn evs l u = true := by
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  have hf : evs[u]? = some (.fault l v) := by rw [← hx]; exact h
  simp only [faultsIn, hf]
  rfl
/-- An event that creates no cell creates no durable cell again. -/
theorem keepsIn_none_of {evs : List Ev} {u : Nat} (h : allocExtent evs[u]? = none) : keepsIn dR evs u = false := by
  rcases dR with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) = false
    rw [h, decide_eq_false (fun (h : (none : Option Nat) = some n) => Option.some_ne_none n h.symm), Bool.and_false,
      Bool.false_and]
theorem updates_to_upd (hpre : ∀ i, i < evs.length → R[i]? = evs[i]?) (hfresh : FreshGen (Execution.ofList R dom dR))
    (hcov : CovInv evs) {u : Nat} {l : Loc} (hu : u < evs.length)
    (h : (Execution.ofList R dom dR).Updates u l) :
    effIn dR evs l u = true := by
  unfold effIn
  have hx : (Execution.ofList R dom dR).event u = evs[u]? := hpre u hu
  rcases h with hup | hz | hfreshAt | hreset | hfault
  · rcases hup with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh, e, he, hl', hw2ev, hw, hl, hlt, hmax2, hnod2, hnoc2⟩ | ⟨hh, e, v, w, he, hl', hw2ev, hw, hl, hlt, hseg⟩ | ⟨l', v, he, hl'⟩
    · rw [hx] at he
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      simp only [updatesIn, he]
      show (e.kind.writes && decide (e.loc = l)) = true
      simp only [hw, decide_eq_true hl, Bool.and_true]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx, he]; rfl)⟩
      rw [Bool.or_eq_true]
      right
      have hevE : evs[u]? = some (.drainDev l') := by rw [← hx]; exact he
      unfold drainedAt
      rw [hevE]
      show (decide (l' = l) && (List.range u).any (fun w => match evs[w]? with
        | some (.devWrite h' e') => e'.kind.writes && decide (e'.loc = l) &&
            ((List.range u).all fun w' => match evs[w']? with
              | some (.devWrite h'' e'') => !(decide (w < w') && e''.kind.writes && decide (e''.loc = l) &&
                  !((List.range u).any fun k => decide (w' < k) && consumesEntryAt evs h'' e'' k))
              | _ => true) &&
            ((List.range u).all fun k => !(decide (w < k) && consumesEntryAt evs h' e' k))
        | _ => false)) = true
      rw [hl', decide_eq_true rfl, Bool.true_and]
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hlt, ?_⟩
      have hw3 : evs[w]? = (Execution.ofList R dom dR).event w := (hpre w (hlt.trans hu)).symm
      rw [hw3, hw2ev]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hw, hl⟩, ?_⟩, ?_⟩
      · apply List.all_eq_true.mpr
        intro w' hw'mem
        have hw2'u : w' < u := List.mem_range.mp hw'mem
        cases hew' : evs[w']? with
        | none => simp only [hew']
        | some e2 =>
          cases e2 with
          | devWrite h' e' =>
            by_cases hwlt : w < w'
            · by_cases hwk' : e'.kind.writes = true
              · by_cases hloc' : e'.loc = l
                · rcases hmax2 w' h' e' hwlt hw2'u ((hpre w' (hw2'u.trans hu)).trans hew') hwk' with hh | hh
                  · exact absurd hloc' hh
                  · obtain ⟨k, hk1, hk2, hk3⟩ := hh
                    have hany : ((List.range u).any fun k =>
                        decide (w' < k) && consumesEntryAt evs h' e' k) = true := by
                      apply List.any_eq_true.mpr
                      refine ⟨k, List.mem_range.mpr hk2, ?_⟩
                      simp only [decide_eq_true hk1, Bool.true_and]
                      unfold consumesEntryAt
                      rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨v, hk3⟩
                      · rw [(hpre k (hk2.trans hu)).symm.trans hk3]
                        exact decide_eq_true hloc'.symm
                      · rw [(hpre k (hk2.trans hu)).symm.trans hk3]
                      · rw [(hpre k (hk2.trans hu)).symm.trans hk3]
                      · rw [(hpre k (hk2.trans hu)).symm.trans hk3]
                        simp only [decide_eq_true rfl, Event.same_self, Bool.true_and, decide_true]
                    simp only [decide_eq_true hwlt, hwk', decide_eq_true hloc', hany, Bool.not_true,
                      Bool.and_false, Bool.false_and, Bool.not_false] <;> rfl
                · simp only [decide_eq_false hloc', Bool.and_false, Bool.false_and, Bool.not_false] <;> rfl
              · have hwf : e'.kind.writes = false := by
                  cases hwv : e'.kind.writes with
                  | false => rfl
                  | true => exact absurd hwv hwk'
                simp only [hwf, Bool.and_false, Bool.false_and, Bool.not_false] <;> rfl
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | _ => rfl
      · apply List.all_eq_true.mpr
        intro k hkmem
        have hku : k < u := List.mem_range.mp hkmem
        cases hek : evs[k]? with
        | none => simp only [consumesEntryAt, hek, Bool.and_false, Bool.not_false]
        | some e2 =>
          cases e2 with
          | drainDev l'' =>
            by_cases hwlt : w < k
            · by_cases hlk : l'' = l
              · exfalso
                exact hnod2 k hwlt hku (by rw [← hlk]; exact (hpre k (hku.trans hu)).trans hek)
              · simp only [consumesEntryAt, hek, decide_eq_false (fun hh : l'' = e.loc => hlk (hh.trans hl)), Bool.and_false, Bool.not_false]
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | crash =>
            by_cases hwlt : w < k
            · exfalso
              exact hnoc2.1 k hwlt hku ((hpre k (hku.trans hu)).trans hek)
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | resetDev d'' =>
            by_cases hwlt : w < k
            · exfalso
              exact hnoc2.2.1 k hwlt hku d'' ((hpre k (hku.trans hu)).trans hek)
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | drainDevTo h' e' v' =>
            by_cases hwlt : w < k
            · rcases hnoc2.2.2 k hwlt hku h' e' v' with hh1 | hh1
              · exfalso
                exact hh1 ((hpre k (hku.trans hu)).trans hek)
              · by_cases hh2 : h' = hh
                · have hs : e'.same e = false := by
                    cases hs2 : e'.same e with
                    | false => rfl
                    | true => exact absurd ⟨hh2, Event.same_eq hs2⟩ hh1
                  simp only [consumesEntryAt, hek, decide_eq_true hwlt, Bool.true_and,
                    decide_eq_true hh2, hs, Bool.true_and, Bool.and_false, Bool.not_false]
                · simp only [consumesEntryAt, hek, decide_eq_true hwlt, Bool.true_and,
                    decide_eq_false hh2, Bool.false_and, Bool.not_false]
            · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
          | _ => simp only [consumesEntryAt, hek, Bool.and_false, Bool.not_false]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx, he]; rfl)⟩
      rw [Bool.or_eq_true]
      right
      have hevE : evs[u]? = some (.drainDevTo hh e v) := by rw [← hx]; exact he
      unfold drainedAt
      rw [hevE]
      show (e.kind.writes && decide (e.loc = l) && (List.range u).any (fun w => match evs[w]? with
        | some (.devWrite h' e') => decide (h' = hh) && e'.same e && e'.kind.writes &&
            decide (e'.loc = l) &&
            ((List.range u).all fun k => !(decide (w < k) && consumesEntryAt evs hh e k))
        | _ => false)) = true
      simp only [Bool.and_eq_true]
      refine ⟨⟨hw, decide_eq_true hl'⟩, ?_⟩
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_range.mpr hlt, ?_⟩
      have hw3 : evs[w]? = (Execution.ofList R dom dR).event w := (hpre w (hlt.trans hu)).symm
      rw [hw3, hw2ev]
      dsimp only
      have hsame : e.same e = true := by cases e <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]
      rw [decide_eq_true (rfl : hh = hh), hsame, hw, decide_eq_true hl']
      simp only [Bool.true_and]
      apply List.all_eq_true.mpr
      intro k hkmem
      have hku : k < u := List.mem_range.mp hkmem
      cases hek : evs[k]? with
      | none => simp only [consumesEntryAt, hek, Bool.and_false, Bool.not_false]
      | some e2 =>
        cases e2 with
        | drainDev l'' =>
          by_cases hwlt : w < k
          · by_cases hlk : l'' = l
            · exfalso
              exact (hseg k hwlt hku).1 (by rw [hl', ← hlk]; exact (hpre k (hku.trans hu)).trans hek)
            · simp only [consumesEntryAt, hek, decide_eq_false (fun hh : l'' = e.loc => hlk (hh.trans hl')), Bool.and_false, Bool.not_false]
          · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
        | drainDevTo h' e' v' =>
          by_cases hwlt : w < k
          · have hseg2 := (hseg k hwlt hku).2.2.2 h' e' v' ((hpre k (hku.trans hu)).trans hek)
            by_cases hh1 : h' = hh
            · have hs : e'.same e = false := by
                cases hs2 : e'.same e with
                | false => rfl
                | true => exact absurd ⟨hh1, Event.same_eq hs2⟩ hseg2
              simp only [consumesEntryAt, hek, decide_eq_true hwlt, Bool.true_and,
                decide_eq_true hh1, hs, Bool.true_and, Bool.and_false, Bool.not_false]
            · simp only [consumesEntryAt, hek, decide_eq_true hwlt, Bool.true_and,
                decide_eq_false hh1, Bool.false_and, Bool.not_false]
          · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
        | crash =>
          by_cases hwlt : w < k
          · exfalso
            exact (hseg k hwlt hku).2.1 ((hpre k (hku.trans hu)).trans hek)
          · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
        | resetDev d'' =>
          by_cases hwlt : w < k
          · exfalso
            exact (hseg k hwlt hku).2.2.1 d'' ((hpre k (hku.trans hu)).trans hek)
          · simp only [decide_eq_false hwlt, Bool.false_and, Bool.not_false]
        | _ => simp only [consumesEntryAt, hek, Bool.and_false, Bool.not_false]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx, he]; rfl)⟩
      rw [Bool.or_eq_true]
      left
      have hevE : evs[u]? = some (.undWrite l' v) := by rw [← hx]; exact he
      simp only [updatesIn, hevE, hl', decide_eq_true trivial]
  · have hz' := zeroes_to_in hpre hfresh hcov hu hz
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Bool.not_eq_true']; exact zeroes_not_keeps hpre hu hz⟩
    rw [Bool.or_eq_true]
    left
    cases he : evs[u]? with
    | none => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
    | some e =>
      cases e with
      | access => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | devWrite _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | drainDev _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | flushDev _ _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | undWrite _ _ => simp only [zeroesIn, he, Bool.false_eq_true] at hz'
      | _ => simp only [updatesIn, he, setsIn, hz', Bool.or_true, Bool.true_or]
  · obtain ⟨c, base, size, gen, o, lb, k, p, du, ly, shp, cv, hev, h1, h2, hnk⟩ := hfreshAt
    rw [hx] at hev
    rw [Bool.and_eq_true]
    refine ⟨?_, by
      rw [Bool.not_eq_true']
      cases hc : keepsIn dR evs u with
      | false => rfl
      | true => exact absurd ((keepsAt_iff hpre hu).mpr hc) hnk⟩
    simp only [updatesIn, hev, setsIn, zeroesIn, decide_eq_true h1, decide_eq_true h2, Bool.true_and,
      Bool.true_or]
  · obtain ⟨d, a, c, base, size, gen, o, lb, k, p, hevU, hcd, h1, h2, hcr, hau, hno⟩ := hreset
    rw [Bool.and_eq_true]
    refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [← hx]; exact congrArg allocExtent hevU)⟩
    have hevE : evs[u]? = some (.resetDev d) := by rw [← hx]; exact hevU
    rw [Bool.or_eq_true]
    left
    simp only [updatesIn, hevE, setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or, Bool.or_false]
    unfold resetZeroes
    apply List.any_eq_true.mpr
    refine ⟨base, List.mem_range.mpr (by omega), ?_⟩
    have hlast : lastCreationAt evs base u = some (d, size) := by
      apply lastCreationAt_stable hau
      · rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩ <;>
          simp only [lastCreationAt, (hpre a (by omega)).symm.trans hea, hcd, ↓reduceIte]
      · intro i h1 h2 c' sz' g' o' l' k' p' d' y' q'
        refine ⟨fun hev => ?_, fun content hev => ?_⟩
        · exact (hno i c' sz' g' o' l' k' p' d' y' q' h1 h2).1 ((hpre i (by omega)).trans hev)
        · exact (hno i c' sz' g' o' l' k' p' d' y' q' h1 h2).2 content ((hpre i (by omega)).trans hev)
    rw [hlast]
    simp only [Bool.and_eq_true]
    exact ⟨decide_eq_true trivial, decide_eq_true h2⟩
  · cases hfault with
    | intro v hf =>
      have hf' : evs[u]? = some (.fault l v) := by rw [← hx]; exact hf
      rw [Bool.and_eq_true]
      refine ⟨?_, by rw [Bool.not_eq_true']; exact keepsIn_none_of (by rw [hf']; rfl)⟩
      simp only [updatesIn, hf', setsIn, zeroesIn, faultsIn, undWritesIn, Bool.false_or]
      rfl

end Gabbro.Core.AB
