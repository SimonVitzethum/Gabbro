module

public import Core.Trusted.Proofs.K3.PG.PrefixB
public import Core.Trusted.Proofs.K3.B.PortableB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Classified-event infrastructure for executions built by appending to `p0` (assignment K3-PG):
  an event-list execution whose events all have the classified form of `p0` is well formed and
  keeps the runtime and multi-copy atomicity (no access, allocation, lock or join occurs), and
  a context other than `0` does nothing but crash in it.
-/

/-- A built event has the classified form at `p0`. -/
theorem yEvForm_bform {e : Ev} (h : YEvForm e) : BEventForm e := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- A classified event is no access. -/
theorem bform_not_access {e : Ev} (h : BEventForm e) {hh : Handle} {ea : Event}
    {a : Option Nat} {d : Nat} : e ≠ .access hh ea a d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no device write. -/
theorem bform_not_devWrite {e : Ev} (h : BEventForm e) {hh : Handle} {ea : Event} :
    e ≠ .devWrite hh ea := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no grant. -/
theorem bform_not_grant {e : Ev} (h : BEventForm e) {c d : Ctx} {hh : Handle}
    {a : Option Nat} {shp : Nat} : e ≠ .grant c d hh a shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no share. -/
theorem bform_not_share {e : Ev} (h : BEventForm e) {c d : Ctx} {hh : Handle}
    {shp : Nat} : e ≠ .share c d hh shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no allocation. -/
theorem bform_not_alloc {e : Ev} (h : BEventForm e) {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} {shp : Nat} : e ≠ .alloc c b s g o l k p du ly shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no memory fault. -/
theorem bform_not_fault {e : Ev} (h : BEventForm e) {l v : Nat} : e ≠ .fault l v := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l', hcase⟩ | ⟨ld, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no spawn. -/
theorem bform_not_spawn {e : Ev} (h : BEventForm e) {c c' d : Nat} :
    e ≠ .spawn c c' d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no forced exit. -/
theorem bform_not_preempt {e : Ev} (h : BEventForm e) {c c' : Nat} {hs : List Handle} :
    e ≠ .preempt c c' hs := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no domain switch. -/
theorem bform_not_switch {e : Ev} (h : BEventForm e) {c d : Nat} :
    e ≠ .switchDomain c d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no join. -/
theorem bform_not_join {e : Ev} (h : BEventForm e) {c c' : Nat} : e ≠ .join c c' := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no lock acquisition. -/
theorem bform_not_lockAcquire {e : Ev} (h : BEventForm e) {c l r : Nat} :
    e ≠ .lockAcquire c l r := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no lock wait. -/
theorem bform_not_lockWait {e : Ev} (h : BEventForm e) {c l : Nat} :
    e ≠ .lockWait c l := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified event is no end of a context. -/
theorem bform_not_endCtx {e : Ev} (h : BEventForm e) {c : Nat} : e ≠ .endCtx c := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- Every classified event is filed under context `0`. -/
theorem ctx0_of_bform {e : Ev} (h : BEventForm e) : e.ctx = 0 := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- An execution from any event list is well formed. -/
theorem ofList_wellFormed_any {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    (Execution.ofList evs dom dur).WellFormed := by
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
        ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hij, _⟩ | hdrain
      · exact hij
      · exact h.1
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · exact hij
      · obtain ⟨h', e', l', hnew, -⟩ := hdrain
        exact hnew.2.2.2.1
    | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- An execution from a list of classified events is multi-copy atomic under any outside
    reading: no access stands in it. -/
theorem bforms_mca {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} (hforms : ∀ e ∈ evs, BEventForm e) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact bform_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact bform_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (bform_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim
  · intro j hh e a d v hj
    exact (bform_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim

/-- The runtime of an execution from a list of classified events: no allocation, access, lock
    or join occurs, so every runtime clause is vacuous except the crashes, which the canonical
    handoff edges order. -/
theorem bforms_runtime {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, BEventForm e) : Runtime (Execution.ofList evs dom dur) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => bform_not_alloc (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh e a d) → False :=
    fun hk => bform_not_access (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => bform_not_lockWait (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs dom dur).event k = some (.join c c') → False :=
    fun hk => bform_not_join (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => bform_not_lockAcquire (hforms _ (List.mem_of_getElem? hk)) rfl
  have hwf := ofList_wellFormed_any (evs := evs) (dom := dom) (dur := dur)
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

/-- The crash predicate in `crashPairs` holds exactly at crashes. -/
theorem match_crash_eq_true_pg {e : Ev} :
    (match e with | .crash => true | _ => false) = true ↔ e = .crash := by
  cases e <;> constructor <;> intro h <;> first | rfl | cases h

/-- The crash pairs of a suffix of an execution from classified events are pairwise in
    happens-before: a crash happens-before every later event, and every event before a crash. -/
theorem crashPairs_pairwise_bform {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventForm e) →
      (crashPairs pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons e evs ih =>
    intro hforms
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      rw [hfilter]
      apply List.Pairwise.cons
      · intro p hp
        obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
        obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
        have hcrashP : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
        rw [hcrashP] at hk
        have hevHead : (pre ++ .crash :: evs)[pre.length]? = some .crash := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
        have hevP : (pre ++ .crash :: evs)[p.1]? = some .crash := by
          rw [hik, List.getElem?_append_right (by omega)]
          have hsub : pre.length + 1 + k - pre.length = k + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hk
        exact hb_crash_left_pg (by omega) hevHead ⟨.crash, hevP⟩
      · exact ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | hcase |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      rw [hfilter]
      exact ih'

/-- The crash events of an execution from classified events are the events of any other
    context. -/
theorem eventsOf_ne_bform {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0) (hforms : ∀ e ∈ evs, BEventForm e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := ctx0_of_bform hform
      exact (hc (hctx0.symm.trans hctx).symm).elim
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact crashPairs_pairwise_bform (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context does nothing but crash in an execution from classified events: its thread is
    its crashes. -/
theorem thread_crashPairs_bform {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {h' : Hw} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, BEventForm e) → ∀ (t : TCtl) (c : Ctx),
      Thread (Execution.ofList (pre ++ evs) dom dur) (M0.code p0) h' c t
        (crashPairs pre.length evs) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _ t _
    exact Thread.done t
  | cons e evs ih =>
    intro hforms t c
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) (TCtl.init (M0.code p0) c) c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      show Thread (Execution.ofList (pre ++ .crash :: evs) dom dur) (M0.code p0) h' c t
        (crashPairs pre.length (.crash :: evs))
      rw [hfilter]
      exact Thread.crash ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | hcase |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd hcase hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) t c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      show Thread (Execution.ofList (pre ++ e :: evs) dom dur) (M0.code p0) h' c t
        (crashPairs pre.length (e :: evs))
      rw [hfilter]
      exact ih'

end Gabbro.Core.Goal
