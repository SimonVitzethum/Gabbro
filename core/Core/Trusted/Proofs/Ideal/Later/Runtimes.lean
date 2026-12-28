module

public import Core.Trusted.Proofs.Ideal.Later.Reads

/-
  The runtime of the language and the one order of the sequentially consistent accesses hold in every execution that
  goes on after one where they hold, with ticks and touches.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Later

variable {x y : Execution} (L : Later x y)
include L

theorem lt_created {a b s g o l p : Nat} {k : CellKind} (h : x.Created a b s g o l k p) : a < x.size := by
  rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact L.lt h

theorem lt_writes {u l : Nat} (h : x.WritesAt u l) : u < x.size := L.lt_updates (Or.inl h)

theorem disjoint (h : Disjoint x) : Disjoint y := by
  rw [Disjoint, L.created, L.frees]
  refine ⟨h.1, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5 => ?_⟩
  have ha := L.lt_created h1
  have hb := L.lt_created h2
  obtain ⟨h6, h7, h8⟩ := h.2 a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5
  refine ⟨h6, h7, ?_⟩
  rcases h8 with ⟨f, h8, h9⟩ | ⟨f, h8, h9⟩ | h8 | h8
  · have hf : f < x.size := by obtain ⟨_, _, _, _, h, _⟩ := h8; exact L.lt h
    exact Or.inl ⟨f, h8, (L.hb hf hb).mpr h9⟩
  · have hf : f < x.size := by obtain ⟨_, _, _, _, h, _⟩ := h8; exact L.lt h
    exact Or.inr (Or.inl ⟨f, h8, (L.hb hf ha).mpr h9⟩)
  · exact Or.inr (Or.inr (Or.inl ((L.crashB ha hb).mpr h8)))
  · exact Or.inr (Or.inr (Or.inr ((L.crashB hb ha).mpr h8)))

theorem rf_lt (h : ReadsFromReal x) {j i : Nat} {hd : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (h1 : x.event j = some (.access hd e a d)) (h2 : e.rf = some i) : i < j := by
  rcases h j hd e a d i h1 h2 with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, h, _⟩ <;> exact h

theorem readsFrom (h : ReadsFromReal x) : ReadsFromReal y := by
  intro j hd e a d i h1 h2
  have h1 := L.ev.mp h1
  have hj := L.lt h1
  have hi := Nat.lt_trans (L.rf_lt h h1 h2) hj
  simp only [L.ev, L.zeroes, L.faults, L.identAlive, L.pending, L.resetsAt, L.hb hj hi, ne_eq]
  exact h j hd e a d i h1 h2

theorem lockExclusive (h : LockExclusive x) : LockExclusive y := by
  intro i j c c' l r r' h1 h2 h3
  have h1 := L.ev.mp h1
  have h2 := L.ev.mp h2
  have hi := L.lt h1
  have hj := L.lt h2
  rw [L.crashB hi hj, L.crashB hj hi]
  rcases h i j c c' l r r' h1 h2 h3 with ⟨t, h4, h5, h6⟩ | ⟨t, h4, h5, h6⟩ | h4
  · exact Or.inl ⟨t, L.old h4, (L.hb hi (L.lt h4)).mpr h5, (L.hb (L.lt h4) hj).mpr h6⟩
  · exact Or.inr (Or.inl ⟨t, L.old h4, (L.hb hj (L.lt h4)).mpr h5, (L.hb (L.lt h4) hi).mpr h6⟩)
  · exact Or.inr (Or.inr h4)

theorem isSc : y.IsSc = x.IsSc := by
  funext i
  simp only [Execution.IsSc, L.ev]

theorem lt_sc {i : Nat} (h : x.IsSc i) : i < x.size := by
  obtain ⟨_, _, _, _, h, _⟩ := h
  exact L.lt h

theorem meets : y.Meets = x.Meets := by
  funext u p
  simp only [Execution.Meets, L.ev]

theorem madeInto {l w u : Nat} : y.MadeInto l w u ↔ x.MadeInto l w u := by
  constructor
  · intro h
    induction h with
    | here h1 h2 h3 h4 => exact .here (L.ev.mp h1) h2 h3 h4
    | next _ h1 h2 h3 h4 ih => exact .next ih (L.ev.mp h1) h2 h3 h4
  · intro h
    induction h with
    | here h1 h2 h3 h4 => exact .here (L.ev.mpr h1) h2 h3 h4
    | next _ h1 h2 h3 h4 ih => exact .next ih (L.ev.mpr h1) h2 h3 h4

theorem partsInLine (h : x.PartsInLine) : y.PartsInLine where
  into := by
    intro j hd e a d h1 h2 h3
    have h1 := L.ev.mp h1
    obtain ⟨old, h4, h5⟩ := h.into j hd e a d h1 h2 h3
    exact ⟨old, (L.readsAt (L.lt h1)).mpr h4, h5⟩
  one := by
    intro i j hd1 e1 a1 d1 hd2 e2 a2 d2 h1 h2 h3 h4 h5 h6 h7 h8
    have h1 := L.ev.mp h1
    have h2 := L.ev.mp h2
    rw [L.crashB (L.lt h1) (L.lt h2), L.crashB (L.lt h2) (L.lt h1)]
    exact h.one i j hd1 e1 a1 d1 hd2 e2 a2 d2 h1 h2 h3 h4 h5 h6 h7 h8
  seen := by
    intro j hd e a d w u h1 h2 h3 h4
    have h1 := L.ev.mp h1
    have hj := L.lt h1
    have h3 := L.madeInto.mp h3
    have hu : u < x.size := by cases h3 with | here h | next _ h => exact L.lt h
    rw [L.meets] at h2
    rw [L.surely hu hj]
    exact h.seen j hd e a d w u h1 h2 h3 ((L.hb hu hj).mp h4)

theorem latestWrite {P : Nat → Prop} {S : Nat → Nat → Prop} {l j v : Nat} {p : Bytes} (hj : j < x.size)
    (h : y.LatestWriteIn P S l j v p) : x.LatestWriteIn P S l j v p := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [L.writesAt] at h2 h6
  rw [L.meets] at h3 h6
  refine ⟨h1, h2, h3, h4, fun h => h5 ((L.crashB (L.lt_writes h2) hj).mpr h), fun v' h7 h8 h9 h10 h11 => ?_⟩
  exact (L.crashB (L.lt_writes h8) hj).mp (h6 v' h7 h8 h9 h10 h11)

theorem durableImage {k : Nat} {img : Nat → Nat} (hk : k < x.size) (h : x.DurableImage k img true) :
    y.DurableImage k img true := by
  intro l
  rcases h l with ⟨u, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · have hu := L.lt_updates h1
    refine .inl ⟨u, L.updates ▸ h1, L.updateValue ▸ h2, (L.hb hu hk).mpr h3, (L.mayPersist hu hk).mpr h4,
      fun u' h6 h7 h8 h9 => ?_⟩
    rw [L.updates] at h6
    have hu' := L.lt_updates h6
    exact h5 u' h6 ((L.hb hu hu').mp h7) ((L.hb hu' hk).mp h8) ((L.mustPersist hu' hk).mp h9)
  · refine .inr ⟨h1.trans (congrFun L.seedVal l).symm, fun u h6 h8 h9 => ?_⟩
    rw [L.updates] at h6
    have hu := L.lt_updates h6
    exact h2 u h6 ((L.hb hu hk).mp h8) ((L.mustPersist hu hk).mp h9)

theorem takes {j l : Nat} {e : Ev} {r : Option Nat} {p : Bytes} (h : y.event j = some e) (ht : e.Takes l r p) :
    x.event j = some e := by
  rcases L.cases j with h1 | ⟨-, e', h1, h2⟩
  · exact h1 ▸ h
  · cases h1.symm.trans h
    cases e with
    | access => cases h2
    | ctEq => cases h2
    | crypto => cases h2
    | _ => exact ht.elim

theorem leavesOne (h : x.LeavesOne) : y.LeavesOne := by
  intro k hk
  rw [L.ev, L.ev] at hk
  have hks := hk.elim L.lt L.lt
  obtain ⟨img, h1, h2⟩ := h k hk
  refine ⟨img, L.durableImage hks h1, fun j e l r p hj ht hkj hr => ?_⟩
  have hj := L.takes hj ht
  rw [L.readValue]
  refine h2 j e l r p hj ht ((L.hb hks (L.lt hj)).mp hkj) fun w hw => ?_
  have hwk := hr w hw
  exact (L.hb (Nat.lt_trans (L.forward _ _ hwk) hks) hks).mp hwk

theorem runtime (hw : y.WellFormed) (h : Runtime x) : Runtime y where
  disjoint := L.disjoint h.disjoint
  freshGen := by simp only [L.ev]; exact h.freshGen
  readsFrom := L.readsFrom h.readsFrom
  coherent := by
    intro j hd e a d w h1 h2
    have h1 := L.ev.mp h1
    have hj := L.lt h1
    have hw := Nat.lt_trans (L.rf_lt h.readsFrom h1 h2) hj
    have h3 := h.coherent j hd e a d w h1 h2
    rw [L.survives hw hj, L.updates, L.meets]
    refine ⟨h3.1, fun u h4 h5 h6 h7 => ?_⟩
    have hu := L.lt_updates h4
    rw [L.surely hu hj]
    exact h3.2 u h4 h5 ((L.hb hw hu).mp h6) ((L.hb hu hj).mp h7)
  lockExclusive := L.lockExclusive h.lockExclusive
  fresh := by
    intro j hd e a d h1 h2 h3
    have h1 := L.ev.mp h1
    rw [L.updates, L.meets]
    intro u h4 h5 h6
    have hu := L.lt_updates h4
    rw [L.surely hu (L.lt h1)]
    exact h.fresh j hd e a d h1 h2 h3 u h4 h5 ((L.hb hu (L.lt h1)).mp h6)
  crashTotal := by
    intro k i hk hi hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact Or.inl (hw.crashIn k i hk h1)
    · exact Or.inr (hw.crashOut k i hk (Option.isSome_iff_exists.mp ((hw.domain i).mpr hi)) h1)
  waitsOrdered := by
    intro i j c c' l h1 h2 h3
    have h1 := L.ev.mp h1
    have h2 := L.ev.mp h2
    rw [L.hb (L.lt h1) (L.lt h2), L.hb (L.lt h2) (L.lt h1)]
    exact h.waitsOrdered i j c c' l h1 h2 h3
  lockFifo := by
    intro w1 w2 a2 c1 c2 l r2 h1 h2 h3 h4 h5 h6 h7
    have h1 := L.ev.mp h1
    have h2 := L.ev.mp h2
    have h5 := L.ev.mp h5
    rw [L.hb (L.lt h1) (L.lt h2)] at h4
    rw [L.hb (L.lt h2) (L.lt h5)] at h6
    rw [L.crashB (L.lt h1) (L.lt h5)] at h7
    obtain ⟨a1, r1, h8, h9, h10⟩ := h.lockFifo w1 w2 a2 c1 c2 l r2 h1 h2 h3 h4 h5 h6 h7
    exact ⟨a1, r1, L.old h8, (L.hb (L.lt h1) (L.lt h8)).mpr h9, (L.hb (L.lt h8) (L.lt h5)).mpr h10⟩
  scOrder := by
    obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := h.scOrder
    refine ⟨S, h1, h2, by rw [L.isSc]; exact h3, ?_, ?_, ?_⟩
    · rw [L.isSc]
      intro i j hi hj hb
      exact h4 i j hi hj ((L.hb (L.lt_sc hi) (L.lt_sc hj)).mp hb)
    · intro j hd e a d w v h7 h8 h9 h10 h11
      have h7 := L.ev.mp h7
      have hj := L.lt h7
      have hw := Nat.lt_trans (L.rf_lt h.readsFrom h7 h10) hj
      have h12 : x.LatestScWrite S e.loc j v e.part := by
        have h12 : y.LatestWriteIn y.IsSc S e.loc j v e.part := h11
        rw [L.isSc] at h12
        exact L.latestWrite hj h12
      rw [L.isSc, L.hb hw (L.lt_sc h12.1)]
      exact h5 j hd e a d w v h7 h8 h9 h10 h12
    · intro j hd e a d v h7 h8 h9 h10 h11 h12 h13 h14
      have h7 := L.ev.mp h7
      rw [L.isSc] at h11
      rw [L.writesAt] at h12
      rw [L.meets] at h13
      exact (L.crashB (L.lt_sc h11) (L.lt h7)).mpr (h6 j hd e a d v h7 h8 h9 h10 h11 h12 h13 h14)
  rmwAtomic := by
    intro i j hd1 e1 a1 d1 hd2 e2 a2 d2 h1 h2 h3 h4 h5 h6
    have h1 := L.ev.mp h1
    have h2 := L.ev.mp h2
    rw [L.crashB (L.lt h1) (L.lt h2), L.crashB (L.lt h2) (L.lt h1)]
    exact h.rmwAtomic i j hd1 e1 a1 d1 hd2 e2 a2 d2 h1 h2 h3 h4 h5 h6
  joinEnded := by simp only [L.ev, ne_eq]; exact h.joinEnded
  waitBeforeAcquire := by
    intro a c l r h1
    have h1 := L.ev.mp h1
    have ha := L.lt h1
    obtain ⟨w, h2, h3, h4, h5⟩ := h.waitBeforeAcquire a c l r h1
    have hw := L.lt h2
    refine ⟨w, L.old h2, (L.hb hw ha).mpr h3, fun h6 => h4 ((L.crashB hw ha).mp h6), fun k r' h6 h7 h8 => ?_⟩
    have h6 := L.ev.mp h6
    have hk := L.lt h6
    exact h5 k r' h6 ((L.hb hw hk).mp h7) ((L.hb hk ha).mp h8)
  waitOnce := by
    intro w1 w2 c l h1 h2 h3
    have h1 := L.ev.mp h1
    have h2 := L.ev.mp h2
    have h1' := L.lt h1
    have h2' := L.lt h2
    rw [L.crashB h1' h2']
    refine (h.waitOnce w1 w2 c l h1 h2 ((L.hb h1' h2').mp h3)).imp id ?_
    rintro ⟨a, r, h4, h5, h6⟩
    exact ⟨a, r, L.old h4, (L.hb h1' (L.lt h4)).mpr h5, (L.hb (L.lt h4) h2').mpr h6⟩
  partsInLine := L.partsInLine h.partsInLine
  leavesOne := L.leavesOne h.leavesOne

theorem scOrOutside {outside : Ctx → Bool} : y.IsScOrOutside outside = x.IsScOrOutside outside := by
  funext i
  simp only [Execution.IsScOrOutside, L.isSc, L.ev]

theorem lt_outside {outside : Ctx → Bool} {i : Nat} (h : x.IsScOrOutside outside i) : i < x.size := by
  rcases h with h | ⟨_, _, _, _, h, _⟩
  · exact L.lt_sc h
  · exact L.lt h

theorem multiCopy {outside : Ctx → Bool} (hr : ReadsFromReal x) (h : x.MultiCopyAtomic outside) :
    y.MultiCopyAtomic outside := by
  obtain ⟨S, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨S, h1, h2, by rw [L.scOrOutside]; exact h3, ?_, ?_, ?_⟩
  · rw [L.scOrOutside]
    intro i j hi hj hb
    exact h4 i j hi hj ((L.hb (L.lt_outside hi) (L.lt_outside hj)).mp hb)
  · intro j hd e a d w v h7 h8 h9 h10 h11
    have h7 := L.ev.mp h7
    have hj := L.lt h7
    have hw := Nat.lt_trans (L.rf_lt hr h7 h10) hj
    rw [L.scOrOutside] at h11 ⊢
    have h12 := L.latestWrite hj h11
    rw [L.hb hw (L.lt_outside h12.1)]
    exact h5 j hd e a d w v h7 h8 h9 h10 h12
  · intro j hd e a d v h7 h8 h9 h10 h11 h12 h13 h14
    have h7 := L.ev.mp h7
    rw [L.scOrOutside] at h11
    rw [L.writesAt] at h12
    rw [L.meets] at h13
    exact (L.crashB (L.lt_outside h11) (L.lt h7)).mpr (h6 j hd e a d v h7 h8 h9 h10 h11 h12 h13 h14)

end Later

end Gabbro.Core.Axiomatic
