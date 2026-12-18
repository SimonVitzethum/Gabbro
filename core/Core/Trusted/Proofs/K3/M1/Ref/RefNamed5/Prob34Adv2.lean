module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34Adv

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Changing the payload of the last receive event (keeping question and label)
  preserves the canonical handoffs, and the execution built from the changed
  event list is the old execution with that one event updated.
-/

/-- Canonical hand-offs agree when the last event changes only its receive
    payload, keeping the question and label. -/
theorem canonicalHandoff_recv_congr {l : List Ev} {c : Ctx} {m m' : Message}
    (hq : m'.qid = m.qid) (hl : m'.label = m.label) (i j : Nat)
    (hne : ∀ k, k ≠ l.length → (l ++ [Ev.recv c m'])[k]? = (l ++ [Ev.recv c m])[k]?)
    (hlenm : (l ++ [Ev.recv c m'])[l.length]? = some (Ev.recv c m'))
    (hlenm0 : (l ++ [Ev.recv c m])[l.length]? = some (Ev.recv c m)) :
    canonicalHandoff (fun k => (l ++ [Ev.recv c m'])[k]?) i j ↔
      canonicalHandoff (fun k => (l ++ [Ev.recv c m])[k]?) i j := by
  have aux : ∀ {ms mt : Message},
      (∀ k, k ≠ l.length → (l ++ [Ev.recv c ms])[k]? = (l ++ [Ev.recv c mt])[k]?) →
      (l ++ [Ev.recv c ms])[l.length]? = some (Ev.recv c ms) →
      (l ++ [Ev.recv c mt])[l.length]? = some (Ev.recv c mt) →
      mt.qid = ms.qid →
      canonicalHandoff (fun k => (l ++ [Ev.recv c ms])[k]?) i j →
      canonicalHandoff (fun k => (l ++ [Ev.recv c mt])[k]?) i j := by
    intro ms mt hne hls hlt hqid hh
    obtain ⟨hltij, hdisj⟩ := hh
    simp only [] at hdisj
    refine ⟨hltij, ?_⟩
    simp only []
    rcases hdisj with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · obtain ⟨c1, c2, ll, rank, e1, e2, hk⟩ := h1
      refine Or.inl ⟨c1, c2, ll, rank, ?_, ?_, ?_⟩
      · by_cases hi : i = l.length
        · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
        · rw [← hne i hi]; exact e1
      · by_cases hj : j = l.length
        · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
        · rw [← hne j hj]; exact e2
      · intro k hk1 hk2 c'' r
        by_cases hkk : k = l.length
        · subst hkk
          rw [hlt]
          constructor <;> intro hh <;>
            simp only [Option.some.injEq, reduceCtorEq] at hh
        · rw [← hne k hkk]
          exact hk k hk1 hk2 c'' r
    · obtain ⟨c1, c2, p, e1, e2⟩ := h1
      refine Or.inr (Or.inl ⟨c1, c2, p, ?_, ?_⟩)
      · by_cases hi : i = l.length
        · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
        · rw [← hne i hi]; exact e1
      · by_cases hj : j = l.length
        · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
        · rw [← hne j hj]; exact e2
    · obtain ⟨c1, d, hh2, aa, shp, e, e1, e2, he⟩ := h1
      by_cases hj : j = l.length
      · subst hj
        rw [hls] at e2
        simp only [Option.some.injEq] at e2
        have hd : c = d := by
          rw [← e2] at he
          exact he
        refine Or.inr (Or.inr (Or.inl ⟨c1, d, hh2, aa, shp, Ev.recv c mt, ?_, ?_, ?_⟩))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · exact hlt
        · exact hd
      · refine Or.inr (Or.inr (Or.inl ⟨c1, d, hh2, aa, shp, e, ?_, ?_, he⟩))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · rw [← hne j hj]; exact e2
    · obtain ⟨⟨e, e1⟩, e2⟩ := h1
      by_cases hi : i = l.length
      · subst hi
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨Ev.recv c mt, ?_⟩, ?_⟩)))
        · exact hlt
        · by_cases hj : j = l.length
          · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
          · rw [← hne j hj]; exact e2
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
        · rw [← hne i hi]; exact e1
        · by_cases hj : j = l.length
          · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
          · rw [← hne j hj]; exact e2
    · obtain ⟨c1, d, hh2, shp, e, e1, e2, he⟩ := h1
      by_cases hj : j = l.length
      · subst hj
        rw [hls] at e2
        simp only [Option.some.injEq] at e2
        have hd : c = d := by
          rw [← e2] at he
          exact he
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d, hh2, shp, Ev.recv c mt, ?_, ?_, ?_⟩))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · exact hlt
        · exact hd
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c1, d, hh2, shp, e, ?_, ?_, he⟩))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · rw [← hne j hj]; exact e2
    · obtain ⟨c1, hh2, d, sz, aa, shf, c2, bb, s, g, o, ll, kk, p, du, ly, e1, halt, hex,
          shp2, e2, hb1, hb2⟩ := h1
      obtain ⟨c', o', l', kk', p', d', shp', ly', ea, haa⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c1, hh2, d, sz, aa, shf, c2, bb, s, g, o, ll, kk, p, du, ly, ?_, halt,
          ⟨c', o', l', kk', p', d', shp', ly', ?_, ?_⟩, shp2, ?_, hb1, hb2⟩)))))
      · by_cases hi : i = l.length
        · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
        · rw [← hne i hi]; exact e1
      · by_cases haa2 : aa = l.length
        · subst haa2; rw [hls] at ea; simp only [Option.some.injEq, reduceCtorEq] at ea
        · rw [← hne aa haa2]; exact ea
      · intro a' c'' sz'' o'' l'' kk'' p'' d'' shp'' ly'' ha1 ha2
        by_cases hakk : a' = l.length
        · subst hakk
          rw [hlt]
          intro hbad
          simp only [Option.some.injEq, reduceCtorEq] at hbad
        · rw [← hne a' hakk]
          exact haa a' c'' sz'' o'' l'' kk'' p'' d'' shp'' ly'' ha1 ha2
      · by_cases hj : j = l.length
        · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
        · rw [← hne j hj]; exact e2
    · obtain ⟨c1, q, mm, e1, e2, hq2⟩ := h1
      by_cases hj : j = l.length
      · subst hj
        rw [hls] at e2
        simp only [Option.some.injEq, Ev.recv.injEq] at e2
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c, q, mt, ?_, ?_, ?_⟩))))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]
            rw [show Ev.ask c q = Ev.ask c1 q from by rw [e2.1]]
            exact e1
        · exact hlt
        · rw [hqid, e2.2]; exact hq2
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨c1, q, mm, ?_, ?_, hq2⟩))))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · rw [← hne j hj]; exact e2
    · obtain ⟨e1, e, e2⟩ := h1
      by_cases hj : j = l.length
      · subst hj
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨?_, Ev.recv c mt, ?_⟩)))))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · exact hlt
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨?_, e, ?_⟩)))))))
        · by_cases hi : i = l.length
          · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
          · rw [← hne i hi]; exact e1
        · rw [← hne j hj]; exact e2
    · obtain ⟨c1, c2, ll, e1, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c1, c2, ll, ?_, ?_⟩)))))))
      · by_cases hi : i = l.length
        · subst hi; rw [hls] at e1; simp only [Option.some.injEq, reduceCtorEq] at e1
        · rw [← hne i hi]; exact e1
      · by_cases hj : j = l.length
        · subst hj; rw [hls] at e2; simp only [Option.some.injEq, reduceCtorEq] at e2
        · rw [← hne j hj]; exact e2
  constructor
  · intro hh
    exact aux hne hlenm hlenm0 hq.symm hh
  · intro hh
    exact aux (fun k hk => (hne k hk).symm) hlenm0 hlenm hq hh

/-- Replacing the last event by a receive with the same question and label
    gives the execution with its event updated there. -/
theorem ofList_recv_replace {l : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Ctx} {m m' : Message}
    (hq : m'.qid = m.qid) (hl : m'.label = m.label) :
    Execution.ofList (l ++ [Ev.recv c m']) dom dur =
      {Execution.ofList (l ++ [Ev.recv c m]) dom dur with
        event := fun i => if i = (l ++ [Ev.recv c m]).length - 1 then some (Ev.recv c m')
          else (Execution.ofList (l ++ [Ev.recv c m]) dom dur).event i} := by
  have hlen : (l ++ [Ev.recv c m]).length - 1 = l.length := by
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hne : ∀ k, k ≠ l.length →
      (l ++ [.recv c m'])[k]? = (l ++ [.recv c m])[k]? := by
    intro k hk
    by_cases hk2 : k < l.length
    · rw [List.getElem?_append_left hk2, List.getElem?_append_left hk2]
    · have hkle : l.length < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hk2) (Ne.symm hk)
      rw [List.getElem?_append_right hkle.le, List.getElem?_append_right hkle.le]
      simp only [List.getElem?_singleton, show ¬ (k - l.length = 0) by omega, ↓reduceIte]
  have hlenm : (l ++ [.recv c m'])[l.length]? = some (.recv c m') := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, ↓reduceIte]
  have hlenm0 : (l ++ [.recv c m])[l.length]? = some (.recv c m) := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, ↓reduceIte]
  simp only [Execution.ofList]
  congr 1
  case e_size => simp only [List.length_append, List.length_singleton]
  case e_event =>
    funext i
    by_cases hi : i = l.length
    · subst hi
      simp only [hlen, ↓reduceIte]
      exact hlenm
    · simp only [hlen, hi, ↓reduceIte]
      exact hne i hi
  case e_po =>
    have auxPo : ∀ {m₁ m₂ : Message},
        (∀ k, k ≠ l.length → (l ++ [Ev.recv c m₁])[k]? = (l ++ [Ev.recv c m₂])[k]?) →
        (l ++ [Ev.recv c m₁])[l.length]? = some (Ev.recv c m₁) →
        (l ++ [Ev.recv c m₂])[l.length]? = some (Ev.recv c m₂) →
        ∀ {i j : Nat},
          (i < j ∧ ∃ a b, (l ++ [Ev.recv c m₁])[i]? = some a ∧
            (l ++ [Ev.recv c m₁])[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧
            b.ofHw = false) →
          (i < j ∧ ∃ a b, (l ++ [Ev.recv c m₂])[i]? = some a ∧
            (l ++ [Ev.recv c m₂])[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧
            b.ofHw = false) := by
      intro m₁ m₂ hne h1 h2 i j hpo
      obtain ⟨hlt, a, b, ha, hb, hctx, hfa, hfb⟩ := hpo
      have key : ∀ k : Nat, ((l ++ [Ev.recv c m₁])[k]?).bind (fun e : Ev => some (e.ctx, e.ofHw)) =
          ((l ++ [Ev.recv c m₂])[k]?).bind (fun e : Ev => some (e.ctx, e.ofHw)) := by
        intro k
        by_cases hk : k = l.length
        · subst hk
          simp only [h1, h2, Option.bind_some, Ev.ctx, Ev.ofHw]
        · rw [hne k hk]
      refine ⟨hlt, ((l ++ [Ev.recv c m₂])[i]?).getD a,
        ((l ++ [Ev.recv c m₂])[j]?).getD b, ?_, ?_, ?_, ?_, ?_⟩
      · cases hg : (l ++ [Ev.recv c m₂])[i]? with
        | none =>
          have hk := key i
          rw [hg, ha] at hk
          simp only [Option.bind_none, Option.bind_some] at hk
          cases hk
        | some a' =>
          simp only [Option.getD_some]
      · cases hg : (l ++ [Ev.recv c m₂])[j]? with
        | none =>
          have hk := key j
          rw [hg, hb] at hk
          simp only [Option.bind_none, Option.bind_some] at hk
          cases hk
        | some b' =>
          simp only [Option.getD_some]
      · cases hg1 : (l ++ [Ev.recv c m₂])[i]? with
        | none =>
          have hk := key i
          rw [hg1, ha] at hk
          simp only [Option.bind_none, Option.bind_some] at hk
          cases hk
        | some a' =>
          cases hg2 : (l ++ [Ev.recv c m₂])[j]? with
          | none =>
            have hk := key j
            rw [hg2, hb] at hk
            simp only [Option.bind_none, Option.bind_some] at hk
            cases hk
          | some b' =>
            have hk1 := key i
            have hk2 := key j
            rw [hg1, ha] at hk1
            rw [hg2, hb] at hk2
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hk1 hk2
            simp only [hg1, hg2, Option.getD_some]
            rw [← hk1.1, ← hk2.1]
            exact hctx
      · cases hg : (l ++ [Ev.recv c m₂])[i]? with
        | none =>
          have hk := key i
          rw [hg, ha] at hk
          simp only [Option.bind_none, Option.bind_some] at hk
          cases hk
        | some a' =>
          have hk1 := key i
          rw [hg, ha] at hk1
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hk1
          simp only [hg, Option.getD_some]
          rw [← hk1.2]
          exact hfa
      · cases hg : (l ++ [Ev.recv c m₂])[j]? with
        | none =>
          have hk := key j
          rw [hg, hb] at hk
          simp only [Option.bind_none, Option.bind_some] at hk
          cases hk
        | some b' =>
          have hk2 := key j
          rw [hg, hb] at hk2
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hk2
          simp only [hg, Option.getD_some]
          rw [← hk2.2]
          exact hfb
    funext i j
    show (Execution.ofList (l ++ [Ev.recv c m']) dom dur).po i j =
      (Execution.ofList (l ++ [Ev.recv c m]) dom dur).po i j
    simp only [ofList_po]
    apply propext
    exact ⟨auxPo hne hlenm hlenm0, auxPo (fun k hk => (hne k hk).symm) hlenm0 hlenm⟩
  case e_handoff =>
    funext i j
    show canonicalHandoff (fun k => (l ++ [Ev.recv c m'])[k]?) i j =
      canonicalHandoff (fun k => (l ++ [Ev.recv c m])[k]?) i j
    exact propext (canonicalHandoff_recv_congr hq hl i j hne hlenm hlenm0)

end Gabbro.Core.Goal.M1.RefNamed
