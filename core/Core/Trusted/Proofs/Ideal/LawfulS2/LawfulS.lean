module

public import Core.Trusted.Platform.S.IdealS

/- Machine S under its transported equivalence (`equivS`: every field equal except `stale` as a
   multiset, sampled sources and transient scripts renumbered by `staleIdxS`): sampling, fitting,
   transient runs, drains, calls and touched words are preserved, and a step from one side has a
   transported step from the other. The `Lawful` assembly is in `Lawful`. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.S

/-- `equivS` is symmetric, componentwise. -/
theorem equivS_symm {a b : SState} (h : equivS a b) : equivS b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.2.symm⟩

/-- The renumbered index holds the same entry: `b.stale` agrees with `a.stale` as a multiset, so
    the entry at `i` occurs in `b.stale` (and both are `none` past their common length). -/
theorem staleIdxS_spec {a b : SState} (h : equivS a b) (i : Nat) :
    b.stale[staleIdxS a b i]? = a.stale[i]? := by
  have hstale := h.2.2.2.2.2.2.2.2.2.2.2
  by_cases hex : ∃ j : Nat, b.stale[j]? = a.stale[i]?
  · simp only [staleIdxS, dif_pos hex]; exact Classical.choose_spec hex
  · simp only [staleIdxS, dif_neg hex]
    cases hi : a.stale[i]? with
    | none =>
        have hlen : b.stale.length ≤ i := by
          rw [← hstale.length_eq]; exact List.getElem?_eq_none_iff.1 hi
        rw [List.getElem?_eq_none_iff.2 hlen]
    | some e =>
        exfalso; apply hex
        have hmem : e ∈ a.stale := List.mem_iff_getElem?.2 ⟨i, hi⟩
        have hmem' : e ∈ b.stale := hstale.mem_iff.1 hmem
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hmem'
        exact ⟨j, hj.trans hi.symm⟩

/-- Sampling under a renumbered source in an equivalent state gives the same word: only the stale
    source reads `stale`, and there the renumbered index holds the same entry. -/
theorem sampleOf_congr {a b : SState} (h : equivS a b) (hw : SHw) (k : Nat) (addr : Option Nat)
    (src : Src) :
    b.sampleOf hw k addr (renumberSrcS a b src) = a.sampleOf hw k addr src := by
  have hthr := h.1
  have hmem := h.2.1
  have hquot := h.2.2.2.2.1
  cases src <;> simp only [renumberSrcS, SState.sampleOf, hthr, hmem, hquot, staleIdxS_spec h]

/-- A transient choice fits in `b` renumbered exactly when it fits in `a`: the fits conditions read
    only the starts and memory (equal) and the sampling function (congruent by `sampleOf_congr`). -/
theorem fits_congr {a b : SState} (h : equivS a b) {code : Nat → Option SInstr} {hw : SHw}
    {k : Nat} {t : Thread} {m : Bytes} {ch : SpecStep} :
    SpecStep.Fits code hw (b.sampleOf hw k) b.starts t m (renumberSpecStepS a b ch) ↔
      SpecStep.Fits code hw (a.sampleOf hw k) a.starts t m ch := by
  have hstart := h.2.2.2.1
  constructor
  · intro hfit
    rw [← hstart] at hfit
    cases ch <;> simp only [SpecStep.Fits, renumberSpecStepS] at hfit ⊢ <;>
      first
        | exact hfit
        | (rcases hfit with ⟨d, o, v, hc, henc, hb, hs⟩ | ⟨o, r, v, hc, henc, hb, hs⟩
           · exact Or.inl ⟨d, o, v, hc, henc, hb, by rwa [sampleOf_congr h] at hs⟩
           · exact Or.inr ⟨o, r, v, hc, henc, hb, by rwa [sampleOf_congr h] at hs⟩)
        | (obtain ⟨r, q, v, hc, hn, hq, hv, hsq, hsv⟩ := hfit
           rw [sampleOf_congr h] at hsq hsv
           exact ⟨r, q, v, hc, hn, hq, hv, hsq, hsv⟩)
  · intro hfit
    rw [hstart] at hfit
    cases ch <;> simp only [SpecStep.Fits, renumberSpecStepS] at hfit ⊢ <;>
      first
        | exact hfit
        | (rcases hfit with ⟨d, o, v, hc, henc, hb, hs⟩ | ⟨o, r, v, hc, henc, hb, hs⟩
           · exact Or.inl ⟨d, o, v, hc, henc, hb, by rw [sampleOf_congr h]; exact hs⟩
           · exact Or.inr ⟨o, r, v, hc, henc, hb, by rw [sampleOf_congr h]; exact hs⟩)
        | (obtain ⟨r, q, v, hc, hn, hq, hv, hsq, hsv⟩ := hfit
           exact ⟨r, q, v, hc, hn, hq, hv, by rw [sampleOf_congr h]; exact hsq,
             by rw [sampleOf_congr h]; exact hsv⟩)

/-- A transient run in `a` is a transient run in `b` along the renumbered script, showing the same
    observations: induction on the run, rewriting the sampling hypotheses by `sampleOf_congr` and
    the squash case by `fits_congr`. -/
theorem transient_transportS {a b : SState} (h : equivS a b) {code : Nat → Option SInstr}
    {hw : SHw} {k : Nat} :
    ∀ {t : Thread} {m : Bytes} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)},
      Transient code hw (a.sampleOf hw k) a.starts t m sc obs →
      Transient code hw (b.sampleOf hw k) b.starts t m (sc.map (renumberSpecStepS a b)) obs := by
  have hstart := h.2.2.2.1
  intro t m sc obs htr
  induction htr with
  | stop t m => exact Transient.stop t m
  | exec hc henc hlf hns hexec _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      rw [hstart] at hexec
      exact Transient.exec hc henc hlf hns hexec ih
  | redirect hf _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.redirect hf ih
  | sls hc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.sls hc ih
  | branch hc ht _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.branch hc ht ih
  | bypass nb hd hc henc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.bypass nb hd hc henc ih
  | skip hc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.skip hc ih
  | sample src v hc henc hb hs _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.sample (renumberSrcS a b src) v hc henc hb (by rw [sampleOf_congr h]; exact hs) ih
  | xchgBuf hc henc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.xchgBuf hc henc ih
  | cmpxchgBuf hc henc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.cmpxchgBuf hc henc ih
  | clflush hc henc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.clflush hc henc ih
  | divFault qs vs q v hc hn hq hv hsq hsv _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.divFault (renumberSrcS a b qs) (renumberSrcS a b vs) q v hc hn hq hv
        (by rw [sampleOf_congr h]; exact hsq) (by rw [sampleOf_congr h]; exact hsv) ih
  | pastCall hc _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.pastCall hc ih
  | squash hnf =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.squash (fun hf => hnf ((fits_congr h).1 hf))
  | xchgSample src v hc henc hb hs _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.xchgSample (renumberSrcS a b src) v hc henc hb (by rw [sampleOf_congr h]; exact hs) ih
  | cmpxchgSample src v hc henc hb hs _ ih =>
      simp only [List.map_cons, renumberSpecStepS]
      exact Transient.cmpxchgSample (renumberSrcS a b src) v hc henc hb
        (by rw [sampleOf_congr h]; exact hs) ih

/-- Draining a list of buffered stores from a permuted stale list reaches the same memory and
    leaves a permuted stale list: induction on the stores, the fold prepending the same entries. -/
theorem drainAll_congr (j : Nat) :
    ∀ {bs : List Pending} {m m' : Bytes} {st st' : List (Option Nat × Nat × Nat × List Nat)},
      m = m' → st.Perm st' →
      (drainAll j bs m st).1 = (drainAll j bs m' st').1 ∧
        (drainAll j bs m st).2.Perm (drainAll j bs m' st').2 := by
  intro bs
  induction bs with
  | nil =>
      intro m m' st st' hm hst
      exact ⟨hm, hst⟩
  | cons p bs ih =>
      intro m m' st st' hm hst
      have h1 : drainAll j (p :: bs) m st = drainAll j bs (p.apply m) (staleOf j p m ++ st) := rfl
      have h2 : drainAll j (p :: bs) m' st' =
          drainAll j bs (p.apply m') (staleOf j p m' ++ st') := rfl
      rw [h1, h2]
      refine ih (by rw [hm]) ?_
      rw [hm]
      exact List.Perm.append (List.Perm.refl _) hst

/-- Renumbering an event does not change its thread (the renumbered constructors are the same). -/
theorem transportSEvS_thread {a b : SState} (e : SEv) :
    (transportSEvS a b e).thread = e.thread := by
  cases e <;> rfl

/-- Renumbering an event does not change its visibility (visibility reads the constructor and, for
    a sampled source, only which source it is -- renumbering keeps the source constructor). -/
theorem visible_transport {img : SImage} {os : Os} {hw : SHw} {a b : SState} (e : SEv)
    (ws ws' : List (Nat × Nat × Nat)) :
    (implS img os hw).visible (some (transportSEvS a b e, ws)) =
      (implS img os hw).visible (some (e, ws')) := by
  cases e <;> first | rfl | (rename_i src v; cases src <;> rfl)

/-- The words a step touches agree under transport: they read the threads and memory (equal) and,
    for a stale sample, the sampled entry (the same entry by `staleIdxS_spec`). -/
theorem touchedWords_transport {img : SImage} {os : Os} {a b : SState} (h : equivS a b) (e : SEv) :
    touchedWords img os a e = touchedWords img os b (transportSEvS a b e) := by
  have hthr := h.1
  have hmem := h.2.1
  cases e <;> simp only [touchedWords, transportSEvS, renumberSrcS, hthr, hmem, staleIdxS_spec h] <;>
    first
      | rfl
      | (rename_i src v; cases src <;>
          simp only [touchedWords, transportSEvS, renumberSrcS, hthr, hmem, staleIdxS_spec h])

/-- A system call from equivalent states reaches equivalent states: the stopped thread, the caller
    and the answer's stores drain the same memories (`drainAll_congr`), the fresh range and mapped
    list are the same, and every other field is copied from the (equal) state. -/
theorem callState_equiv {os : Os} {hw : SHw} {a b : SState} (h : equivS a b) {k : Nat} {t : Thread}
    {r : Nat} {ps : List Pending} :
    equivS (callState os hw a k t r ps) (callState os hw b k t r ps) := by
  have hthr := h.1
  have hmem := h.2.1
  have hdur := h.2.2.1
  have hstart := h.2.2.2.1
  have hquot := h.2.2.2.2.1
  have hflush := h.2.2.2.2.2.1
  have hmapped := h.2.2.2.2.2.2.1
  have hoffer := h.2.2.2.2.2.2.2.1
  have hhist := h.2.2.2.2.2.2.2.2.1
  have hstopping := h.2.2.2.2.2.2.2.2.2.1
  have haliases := h.2.2.2.2.2.2.2.2.2.2.1
  have hstale := h.2.2.2.2.2.2.2.2.2.2.2
  have hstop : a.stopped os k t = b.stopped os k t := by simp only [SState.stopped, hthr, hstopping]
  cases hsa : a.stopped os k t with
  | none =>
      have hsb : b.stopped os k t = none := by rw [← hstop, hsa]
      cases hrng : os.maps (t.reg .rax) t.args r with
      | none =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [callState, hsa, hsb, hrng, hthr, hhist]
          · simp only [callState, hsa, hsb, hrng]; exact hmem
          · simp only [callState]; exact hdur
          · simp only [callState]; exact hstart
          · simp only [callState]; exact hquot
          · simp only [callState]; exact hflush
          · simp only [callState, hrng]; rw [hmapped]
          · simp only [callState, hsa, hsb, hrng, hoffer]
          · simp only [callState, hsa, hsb, hrng, hhist]
          · simp only [callState, hsa, hsb, hrng, hstopping]
          · simp only [callState, hsa, hsb, hrng]; exact haliases
          · simp only [callState, hsa, hsb, hrng]; exact hstale
      | some p =>
          obtain ⟨aa, len⟩ := p
          have hd1 := drainAll_congr k (bs := t.buf) hmem hstale
          have hd2 := drainAll_congr k (bs := ps) hd1.1 hd1.2
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [callState, hsa, hsb, hrng, hthr, hhist]
          · funext x
            by_cases hx : aa ≤ x ∧ x < aa + len ∧ os.persistent x = false ∧ os.zeroesMaps = true <;>
              simp only [callState, hsa, hsb, hrng, hx, ↓reduceIte] <;>
              first | rfl | exact congrFun hd2.1 x
          · simp only [callState]; exact hdur
          · simp only [callState]; exact hstart
          · simp only [callState]; exact hquot
          · simp only [callState]; exact hflush
          · simp only [callState, hrng]; rw [hmapped]
          · simp only [callState, hoffer]
          · simp only [callState, hsa, hsb, hrng, hhist]
          · simp only [callState, hsa, hsb, hrng, hstopping]
          · simp only [callState, hsa, hsb, hrng]; exact haliases
          · simp only [callState, hsa, hsb, hrng]; exact hd2.2
  | some ju =>
      obtain ⟨j, u⟩ := ju
      have hsb : b.stopped os k t = some (j, u) := by rw [← hstop, hsa]
      cases hrng : os.maps (t.reg .rax) t.args r with
      | none =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [callState, hsa, hsb, hrng, hthr, hhist]
          · simp only [callState, hsa, hsb, hrng]; exact hmem
          · simp only [callState]; exact hdur
          · simp only [callState]; exact hstart
          · simp only [callState]; exact hquot
          · simp only [callState]; exact hflush
          · simp only [callState, hrng]; rw [hmapped]
          · simp only [callState, hoffer]
          · simp only [callState, hsa, hsb, hrng, hhist]
          · simp only [callState, hsa, hsb, hrng, hstopping]
          · simp only [callState, hsa, hsb, hrng]; exact haliases
          · simp only [callState, hsa, hsb, hrng]; exact hstale
      | some p =>
          obtain ⟨aa, len⟩ := p
          have hd1 := drainAll_congr k (bs := t.buf) hmem hstale
          have hd2 := drainAll_congr k (bs := ps) hd1.1 hd1.2
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [callState, hsa, hsb, hrng, hthr, hhist]
          · funext x
            by_cases hx : aa ≤ x ∧ x < aa + len ∧ os.persistent x = false ∧ os.zeroesMaps = true <;>
              simp only [callState, hsa, hsb, hrng, hx, ↓reduceIte] <;>
              first | rfl | exact congrFun hd2.1 x
          · simp only [callState]; exact hdur
          · simp only [callState]; exact hstart
          · simp only [callState]; exact hquot
          · simp only [callState]; exact hflush
          · simp only [callState, hrng]; rw [hmapped]
          · simp only [callState, hoffer]
          · simp only [callState, hsa, hsb, hrng, hhist]
          · simp only [callState, hsa, hsb, hrng, hstopping]
          · simp only [callState, hsa, hsb, hrng]; exact haliases
          · simp only [callState, hsa, hsb, hrng]; exact hd2.2

end Gabbro.Core.IdealRun
