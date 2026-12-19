module

public import Core.Trusted.Proofs.K3.B.PortableBSim
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The built execution of the portability replay over machine B at `p0` (assignment K3-B5) is
  well formed and keeps the runtime guarantees: its events are sends, ticks, touches, answers
  and crashes only, so every access, allocation, lock, join, spawn, switch and write-back
  clause is vacuous, and the crash clauses are the canonical handoff edges of the list.
-/

/-- No access stands in a list of built events. -/
theorem forms_no_access {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i : Nat} {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} (hi : (Execution.ofList evs dom dur).event i = some (.access hh e a d)) :
    False := by
  have hi' : evs[i]? = some (.access hh e a d) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No allocation stands in a list of built events. -/
theorem forms_no_alloc {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : (Execution.ofList evs dom dur).event i = some (.alloc c b s g o l k p du ly shp)) :
    False := by
  have hi' : evs[i]? = some (.alloc c b s g o l k p du ly shp) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No fault stands in a list of built events. -/
theorem forms_no_fault {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i l v : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.fault l v)) : False := by
  have hi' : evs[i]? = some (.fault l v) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No lock wait stands in a list of built events. -/
theorem forms_no_lockWait {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c l : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.lockWait c l)) : False := by
  have hi' : evs[i]? = some (.lockWait c l) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No lock acquisition stands in a list of built events. -/
theorem forms_no_lockAcquire {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c l r : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.lockAcquire c l r)) : False := by
  have hi' : evs[i]? = some (.lockAcquire c l r) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No join stands in a list of built events. -/
theorem forms_no_join {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c c' : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.join c c')) : False := by
  have hi' : evs[i]? = some (.join c c') := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No spawn stands in a list of built events. -/
theorem forms_no_spawn {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c c' d : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.spawn c c' d)) : False := by
  have hi' : evs[i]? = some (.spawn c c' d) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No forced exit stands in a list of built events. -/
theorem forms_no_preempt {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c c' : Nat} {hs : List Handle}
    (hi : (Execution.ofList evs dom dur).event i = some (.preempt c c' hs)) : False := by
  have hi' : evs[i]? = some (.preempt c c' hs) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No domain switch stands in a list of built events. -/
theorem forms_no_switch {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i c d : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.switchDomain c d)) : False := by
  have hi' : evs[i]? = some (.switchDomain c d) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No write-back stands in a list of built events. -/
theorem forms_no_writeBack {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i l : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.writeBack l)) : False := by
  have hi' : evs[i]? = some (.writeBack l) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No drain stands in a list whose events all have form `YEvForm`. -/
theorem forms_no_drainDev {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i l : Nat}
    (hi : (Execution.ofList evs dom dur).event i = some (.drainDev l)) : False := by
  have hi' : evs[i]? = some (.drainDev l) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- No device write stands in a list whose events all have form `YEvForm`. -/
theorem forms_no_devWrite {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) {i : Nat} {h : Handle} {e : Event}
    (hi : (Execution.ofList evs dom dur).event i = some (.devWrite h e)) : False := by
  have hi' : evs[i]? = some (.devWrite h e) := hi
  have hc := hforms _ (List.mem_of_getElem? hi')
  rcases hc with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [sendEvN, reduceCtorEq] at hcase

/-- An execution from a list of built events is well formed. -/
theorem ofList_wellFormed_forms {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) : (Execution.ofList evs dom dur).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [ofList_event, ofList_size]
    constructor
    · intro h
      by_contra hc
      have hc' : evs.length ≤ i := not_lt.mp hc
      rw [List.getElem?_eq_none_iff.mpr hc'] at h
      cases h
    · intro h
      have hne : evs[i]? ≠ none := by
        intro he
        rw [List.getElem?_eq_none_iff] at he
        exact absurd he (not_le.mpr h)
      cases h' : evs[i]? with
      | none => exact absurd h' hne
      | some _ => rfl
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb2, hctx, _, _⟩ := h
    rw [he1] at ha
    rw [he2] at hb2
    have ha' : e1 = a := Option.some_inj.mp ha
    have hb' : e2 = b := Option.some_inj.mp hb2
    rw [ha', hb']
    exact hctx
  · intro i h
    rw [ofList_po] at h
    exact absurd h.1 (Nat.lt_irrefl i)
  · intro i j k h1 h2
    simp only [ofList_po] at h1 h2 ⊢
    obtain ⟨lt1, a, b, ha, hb, hctx, hfa, _⟩ := h1
    obtain ⟨lt2, c, d, hc, hd, hctx2, _, hfd⟩ := h2
    rw [hc] at hb
    have hbc : c = b := Option.some_inj.mp hb
    subst hbc
    exact ⟨Nat.lt_trans lt1 lt2, a, d, ha, hd, hctx.trans hctx2, hfa, hfd⟩
  · intro i j e1 e2 hne he1 he2 hctx hf1 hf2
    simp only [ofList_po, ofList_event] at he1 he2 ⊢
    by_cases h : i < j
    · exact Or.inl ⟨h, e1, e2, he1, he2, hctx, hf1, hf2⟩
    · have h' : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      exact Or.inr ⟨h', e2, e1, he2, he1, hctx.symm, hf2, hf1⟩
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb, _, hfa, hfb⟩ := h
    rw [he1] at ha
    rw [he2] at hb
    cases ha
    cases hb
    exact ⟨hfa, hfb⟩
  · intro i j h
    simp only [ofList_event] at h ⊢
    rcases h with ⟨_, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, c', p, hi, hj⟩ | ⟨c, d, h, a, e, hi, hj, he⟩ |
      ⟨⟨e, hi⟩, hj⟩ | ⟨c, d, h, e, hi, hj, he⟩ |
      ⟨c, h, d, sz, a, shf, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _, _⟩, sha, hj, _, _⟩ |
      ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, c', p, hi, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, d, h, a, e, hi, hj, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, h, e, hi, hj, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, h, d, shf, hi⟩, c2, b, s, g, o, l, k, p, du,
        ly, sha, hj⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', lw, hi, hj⟩)))))))
  · intro k i hk hik
    have hk' : evs[k]? = some .crash := hk
    have hkl : k < evs.length := (List.getElem_of_getElem? hk').1
    cases he : evs[i]? with
    | none =>
      rw [List.getElem?_eq_none_iff] at he
      omega
    | some e =>
      exact Hb.sw (Or.inr (Or.inl ⟨hik, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, he⟩, hk'⟩)))⟩))
  · intro k j hk hj hkj
    obtain ⟨e, he⟩ := hj
    have hk' : evs[k]? = some .crash := hk
    have he' : evs[j]? = some e := he
    exact Hb.sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨hk', e, he'⟩)))))))⟩))
  · intro i j h
    induction h with
    | po h =>
      rw [ofList_po] at h
      exact h.1
    | sw h =>
      rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -, -, -, -, -, hij⟩ |
        h | ⟨c, c', d, e, hij, -, -⟩ | ⟨c, c', -, -, hij⟩ | ⟨hij, -⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, hij, _⟩ | ⟨_, _, _, _, _, _, _, _, hij, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ |
        ⟨_, _, _, _, _, _, hij, _, _, _⟩
      · exact hij
      · exact h.1
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- An execution from a list of built events is multi-copy atomic under any outside reading. -/
theorem forms_mca {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} (hforms : ∀ e ∈ evs, YEvForm e) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact forms_no_access hforms hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact forms_no_access hforms hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (forms_no_access hforms hj).elim
  · intro j hh e a d v hj
    exact (forms_no_access hforms hj).elim

/-- The runtime of an execution from a list of built events: no allocation, access, lock or
    join occurs, so every runtime clause is vacuous except the crashes, which the canonical
    handoff edges order. -/
theorem forms_runtime {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, YEvForm e) : Runtime (Execution.ofList evs dom dur) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)} {shp : Nat},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => forms_no_alloc hforms hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh e a d) → False :=
    fun hk => forms_no_access hforms hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => forms_no_lockWait hforms hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs dom dur).event k = some (.join c c') → False :=
    fun hk => forms_no_join hforms hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => forms_no_lockAcquire hforms hk
  have hwf := ofList_wellFormed_forms (dom := dom) (dur := dur) hforms
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, _, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj => (hnoAcc hj).elim,
    fun i j c c' l r r' hi => (hnoAcq hi).elim,
    fun j hh e a d hj => (hnoAcc hj).elim,
    ?_, fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun i j hi _ h => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun j hh e a d w v hj => (hnoAcc hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  · intro j hh e a d i hj
    exact (hnoAcc hj).elim
  · intro k i hk hik hikne
    by_cases hlt : i < k
    · exact Or.inl (hwf.crashIn k i hk hlt)
    · have hgt : k < i := by omega
      have hik' : i < evs.length := hik
      refine Or.inr (hwf.crashOut k i hk ⟨evs[i]'hik', ?_⟩ hgt)
      rw [ofList_event]
      exact List.getElem?_eq_getElem hik'

end Gabbro.Core.Goal
