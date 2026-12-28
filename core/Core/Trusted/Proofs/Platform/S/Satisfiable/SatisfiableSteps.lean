module

public import Core.Trusted.Platform.S.Contract
public import Core.Trusted.Platform.S.Legs
public import Core.Trusted.Platform.S.Machine
public import Core.Trusted.Platform.S.System
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.S

/-- Happens-before on S goes forward in the indices. -/
theorem shb_lt {tr : STrace} {img : SImage} {a b : Nat} (h : SHb tr img a b) : a < b := by
  induction h with
  | po hlt _ _ _ => exact hlt
  | sync hs =>
    obtain ⟨hlt, -⟩ := hs
    exact hlt
  | trans _ _ ih1 ih2 => omega

/-- The thread of the witnessed trace: it named the mapping at `2 ^ 32` of `4096` bytes in its call. -/
def witThread : Thread where
  rip := 0
  reg := fun q => if q = .rax then 5 else if q = .rdi then 2 ^ 32 else if q = .rsi then 4096 else 0
  flags := ⟨false, false, false, false, false, false⟩
  buf := []
  done := false
  entry := 0

/-- A state of the witnessed trace: thread `0` as above, zero memory, no start yet. -/
def witState (rip : Nat) : SState where
  threads := fun j => if j = 0 then some { witThread with rip := rip } else none
  mem := fun _ => 0
  durable := fun _ => 0

/-- The image of the witnessed trace: at `0` an allocation of the mapped range, whose layout is read from its runtime size, and at `1` a load of its first word. -/
def witImg : SImage where
  code := fun a => if a = 0 then some (.movRI .rax 0) else if a = 1 then some (.load .rax ⟨.rdi, 0⟩) else none
  ann := fun a => if a = 0 then some (.alloc .rdi .rsi 0 0 0) else none
  decl :=
    { ctxOf := fun _ => some 0, outside := fun _ => false, domain0 := fun _ => 0, level := fun _ => 0,
      clearance := fun _ => 0, memLimit := fun _ => none, budget := fun _ => none, share := fun _ => none,
      holdLimit := fun _ => none, reach := fun _ => none, release := fun _ _ => false,
      protocol := fun _ => none, session := fun _ => none, ctDuration := none, recover := fun _ => false,
      deterministic := false, faults := none, items := fun _ => false, random := fun _ => [], ends := [],
      terminates := fun _ => false, expected := fun _ => none, privacy := fun _ => none,
      guess := fun _ => none, qlabel := fun _ => 0, durable := none }
  io := genericContract.io

/-- The witnessed trace: the mapping call, the allocation step and the load of the first word. -/
def witTrace : STrace :=
  [(witState 3, .call 0 5 [2 ^ 32, 4096] (2 ^ 32) []), (witState 0, .exec 0 0), (witState 1, .exec 0 1)]

theorem wit_word32 : word (2 ^ 32) = 2 ^ 32 := Nat.mod_eq_of_lt (show (2 : Nat) ^ 32 < (2 : Nat) ^ 64 by omega)

theorem wit_op_alloc : witTrace.op witImg 1 = some (.alloc (2 ^ 32) 4096 0 0 0 (layoutBytes 4096)) := rfl

theorem wit_op_none (i : Nat) (hi : ¬ i < 3) : witTrace.op witImg i = none := by
  have hlen : witTrace.length = 3 := rfl
  have hnone : witTrace[i]? = none := List.getElem?_eq_none (by omega)
  simp only [STrace.op, hnone]

theorem wit_alloc_unique {c b s l : Nat} {ly : List (Nat × Nat)}
    (h : witTrace.op witImg c = some (.alloc b s l 0 0 ly)) :
    c = 1 ∧ b = 2 ^ 32 ∧ s = 4096 ∧ l = 0 ∧ ly = layoutBytes 4096 := by
  have hc : c < 3 := by
    by_contra hn
    rw [wit_op_none c hn] at h
    cases h
  interval_cases c
  · have hop : witTrace.op witImg 0 = none := rfl
    rw [hop] at h; cases h
  · rw [wit_op_alloc] at h
    simp only [Option.some.injEq, SOpV.alloc.injEq] at h
    obtain ⟨hb, hs, hl, -, -, hly⟩ := h
    exact ⟨rfl, hb.symm, hs.symm, hl.symm, hly.symm⟩
  · have hop : witTrace.op witImg 2 = none := rfl
    rw [hop] at h; cases h

theorem wit_alloc_of {c b s l : Nat} (h : Allocates witTrace witImg c b s l) :
    c = 1 ∧ b = 2 ^ 32 ∧ s = 4096 ∧ l = 0 ∧
      ∃ k p ly, witTrace.op witImg c = some (.alloc b s l k p ly) ∧ ly = layoutBytes 4096 := by
  obtain ⟨k, p, ly, hh⟩ := h
  have hk : ∀ {c b s l : Nat} {ly : List (Nat × Nat)},
      witTrace.op witImg c = some (.alloc b s l k p ly) → c = 1 ∧ b = 2 ^ 32 ∧ s = 4096 ∧ l = 0 ∧ ly = layoutBytes 4096 := by
    intro c b s l ly hh
    have hc : c < 3 := by
      by_contra hn
      rw [wit_op_none c hn] at hh
      cases hh
    interval_cases c
    · have hop : witTrace.op witImg 0 = none := rfl
      rw [hop] at hh; cases hh
    · rw [wit_op_alloc] at hh
      simp only [Option.some.injEq, SOpV.alloc.injEq] at hh
      obtain ⟨hb, hs, hl, -, -, hly⟩ := hh
      exact ⟨rfl, hb.symm, hs.symm, hl.symm, hly.symm⟩
    · have hop : witTrace.op witImg 2 = none := rfl
      rw [hop] at hh; cases hh
  obtain ⟨hc1, hb, hs, hl, hly⟩ := hk hh
  exact ⟨hc1, hb, hs, hl, k, p, ly, hh, hly⟩

/-- Every slot of the layout read from a runtime size on S has width `8`. -/
theorem layoutBytes_width (size : Nat) (o : Nat × Nat) (ho : o ∈ layoutBytes size) : o.2 = 8 := by
  simp only [layoutBytes, List.mem_map, List.mem_range] at ho; obtain ⟨i, -, hi⟩ := ho; rw [← hi]

/-- Satisfiable: `Disjoint` holds on a trace with a real allocation whose layout slot has width `8`. -/
theorem disjoint_erfuellbar : ∃ img tr, Disjoint tr img ∧
    ∃ c b s lb k p ly, Allocates tr img c b s lb ∧ tr.op img c = some (.alloc b s lb k p ly) ∧
      (0, 8) ∈ ly ∧ s = 4096 := by
  refine ⟨witImg, witTrace, ⟨?_, ?_, ?_, ?_⟩, 1, 2 ^ 32, 4096, 0, 0, 0, layoutBytes 4096,
    ⟨0, 0, layoutBytes 4096, wit_op_alloc⟩, wit_op_alloc,
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, rfl⟩
  · intro c b s l halloc
    obtain ⟨hc, hb, hs, -, -⟩ := wit_alloc_of halloc
    subst hc; subst hb; subst hs
    exact ⟨⟨by omega, by omega, by omega⟩, fun _ h => absurd h List.not_mem_nil⟩
  · intro c b s l k p ly hh
    have hcu : ∀ {c b s l k p : Nat} {ly : List (Nat × Nat)},
        witTrace.op witImg c = some (.alloc b s l k p ly) → c = 1 ∧ ly = layoutBytes 4096 := by
      intro c b s l k p ly hh
      have hc : c < 3 := by
        by_contra hn
        rw [wit_op_none c hn] at hh
        cases hh
      interval_cases c
      · have hop : witTrace.op witImg 0 = none := rfl
        rw [hop] at hh; cases hh
      · rw [wit_op_alloc] at hh
        simp only [Option.some.injEq, SOpV.alloc.injEq] at hh
        obtain ⟨-, -, -, -, -, hly⟩ := hh
        exact ⟨rfl, hly.symm⟩
      · have hop : witTrace.op witImg 2 = none := rfl
        rw [hop] at hh; cases hh
    obtain ⟨-, hly⟩ := hcu hh
    intro o ho
    exact layoutBytes_width 4096 o (hly ▸ ho)
  · intro i c c' b s l b' s' l' _ _ halloc halloc' _ _
    obtain ⟨hc, -, -, -, -⟩ := wit_alloc_of halloc
    obtain ⟨hc', -, -, -, -⟩ := wit_alloc_of halloc'
    rw [hc, hc']
  · intro c c' b s l b' s' l' hlt halloc halloc' _ _
    obtain ⟨hc, -, -, -, -⟩ := wit_alloc_of halloc
    obtain ⟨hc', -, -, -, -⟩ := wit_alloc_of halloc'
    omega

/-- Satisfiable: `MemSafe` holds on a trace with a real allocation and a real load of its first word. -/
theorem memSafe_erfuellbar : ∃ img tr, MemSafe tr img ∧
    ∃ i a, tr.access img i = some a ∧ a.addr = 2 ^ 32 ∧ a.writes = false := by
  have hcall : ∀ {i s k n args r ps}, witTrace[i]? = some (s, SEv.call k n args r ps) →
      i = 0 ∧ s = witState 3 ∧ k = 0 ∧ n = 5 ∧ args = [2 ^ 32, 4096] ∧ r = 2 ^ 32 ∧ ps = [] := by
    intro i s k n args r ps h
    have hi : i < 3 := by
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simpa only [witTrace, List.length_cons, List.length_nil] using hlt
    interval_cases i
    · have h0 : witTrace[0]? = some (witState 3, SEv.call 0 5 [2 ^ 32, 4096] (2 ^ 32) []) := rfl
      rw [h0] at h
      simp only [Option.some.injEq, Prod.mk.injEq, SEv.call.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have h1 : witTrace[1]? = some (witState 0, SEv.exec 0 0) := rfl
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
    · have h2 : witTrace[2]? = some (witState 1, SEv.exec 0 1) := rfl
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
  have hflush : ∀ {i : Nat} {s : SState} {k a : Nat}, witTrace[i]? = some (s, SEv.flush k a) → False := by
    intro i s k a h
    have hi : i < 3 := by
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simpa only [witTrace, List.length_cons, List.length_nil] using hlt
    interval_cases i
    · have h0 : witTrace[0]? = some (witState 3, SEv.call 0 5 [2 ^ 32, 4096] (2 ^ 32) []) := rfl
      rw [h0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
    · have h1 : witTrace[1]? = some (witState 0, SEv.exec 0 0) := rfl
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
    · have h2 : witTrace[2]? = some (witState 1, SEv.exec 0 1) := rfl
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
  have htrap : ∀ {i : Nat} {s : SState} {k : Nat}, witTrace[i]? = some (s, SEv.trap k) → False := by
    intro i s k h
    have hi : i < 3 := by
      have hlt := (List.getElem?_eq_some_iff.mp h).1
      simpa only [witTrace, List.length_cons, List.length_nil] using hlt
    interval_cases i
    · have h0 : witTrace[0]? = some (witState 3, SEv.call 0 5 [2 ^ 32, 4096] (2 ^ 32) []) := rfl
      rw [h0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
    · have h1 : witTrace[1]? = some (witState 0, SEv.exec 0 0) := rfl
      rw [h1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
    · have h2 : witTrace[2]? = some (witState 1, SEv.exec 0 1) := rfl
      rw [h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, hev⟩ := h
      cases hev
  have haccess : ∀ {i a}, witTrace.access witImg i = some a →
      i = 2 ∧ a = ⟨0, 2 ^ 32, false, 0, false, false⟩ := by
    intro i a h
    have hi : i < 3 := by
      by_contra hn
      have hn3 : witTrace[i]? = none := List.getElem?_eq_none (by
        simp only [witTrace, List.length_cons, List.length_nil]
        omega)
      have hnone : witTrace.access witImg i = none := by simp only [STrace.access, hn3]
      rw [hnone] at h
      cases h
    interval_cases i
    · have h0 : witTrace.access witImg 0 = none := rfl
      rw [h0] at h; cases h
    · have h1 : witTrace.access witImg 1 = none := rfl
      rw [h1] at h; cases h
    · have h2 : witTrace.access witImg 2 = some ⟨0, word (2 ^ 32), false, 0, false, false⟩ := rfl
      rw [h2, wit_word32] at h
      simp only [Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  have hends : ∀ {f b : Nat}, ¬ EndsRegion witTrace witImg f b := by
    intro f b hend
    have hf : f < 3 := by
      by_contra hn
      have hop := wit_op_none f hn
      rcases hend with ⟨r, hh⟩ | hh | hh <;> rw [hop] at hh <;> cases hh
    interval_cases f
    · have hop : witTrace.op witImg 0 = none := rfl
      rcases hend with ⟨r, hh⟩ | hh | hh <;> rw [hop] at hh <;> cases hh
    · rcases hend with ⟨r, hh⟩ | hh | hh <;> rw [wit_op_alloc] at hh <;> cases hh
    · have hop : witTrace.op witImg 2 = none := rfl
      rcases hend with ⟨r, hh⟩ | hh | hh <;> rw [hop] at hh <;> cases hh
  have hthread0 : witTrace.thread 0 = some 0 := rfl
  have hthread1 : witTrace.thread 1 = some 0 := rfl
  have hthread2 : witTrace.thread 2 = some 0 := rfl
  have hnc01 : ¬ CrashBetween witTrace 0 1 := by
    rintro ⟨k, s, h1, h2, -⟩
    omega
  have hnc12 : ¬ CrashBetween witTrace 1 2 := by
    rintro ⟨k, s, h1, h2, -⟩
    omega
  have hb01 : SHb witTrace witImg 0 1 := SHb.po (by omega) hthread0 hthread1 hnc01
  have hb12 : SHb witTrace witImg 1 2 := SHb.po (by omega) hthread1 hthread2 hnc12
  have halloc1 : Allocates witTrace witImg 1 (2 ^ 32) 4096 0 := ⟨0, 0, layoutBytes 4096, wit_op_alloc⟩
  have hlive12 : LiveAt witTrace witImg 1 2 := by
    refine ⟨2 ^ 32, 4096, 0, halloc1, hb12, hnc12, ?_⟩
    intro f hf hendsf _
    by_cases hf2 : f = 2
    · exact Or.inl hf2
    · exact absurd hendsf hends
  have hmapped1 : Mapped witTrace witImg 1 := by
    refine .inr ⟨2 ^ 32, 4096, 0, 0, 0, witState 3, 5, [2 ^ 32, 4096], 2 ^ 32, [], 2 ^ 32, 4096,
      halloc1, rfl, ?_, hb01, hnc01, by omega, by omega, fun u h1 h2 => absurd h1 (by omega)⟩
    show witImg.io.maps 5 [2 ^ 32, 4096] (2 ^ 32) = some (2 ^ 32, 4096)
    rfl
  have hholds12 : HoldsWith witTrace witImg 0 (2 ^ 32) 2 false := by
    refine HoldsBy.given (w' := true) hb12 hnc12 ?_ (fun h => by cases h) ?_
    · exact Or.inl ⟨4096, 0, halloc1, hthread1, rfl⟩
    · intro l hl1 hl2 _
      have h1 : 1 < l := shb_lt hl1
      have h2 : l < 2 := shb_lt hl2
      omega
  refine ⟨witImg, witTrace, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    2, ⟨0, 2 ^ 32, false, 0, false, false⟩, ?_, rfl, rfl⟩
  · intro c base size label s e k t halloc htr hthread ht x hx1 hx2 _ _
    obtain ⟨hc, hb, hs, -, -⟩ := wit_alloc_of halloc
    subst hc; subst hb; subst hs
    have hs_eq : s = witState 0 := by
      have h1 : witTrace[1]? = some (witState 0, SEv.exec 0 0) := rfl
      rw [h1] at htr
      simp only [Option.some.injEq, Prod.mk.injEq] at htr
      exact htr.1.symm
    have hk_eq : k = 0 := by
      have h1 : witTrace.thread 1 = some 0 := rfl
      rw [h1] at hthread
      exact (Option.some.inj hthread).symm
    subst hs_eq; subst hk_eq
    have ht0 : (witState 0).threads 0 = some { witThread with rip := 0 } := rfl
    rw [ht0] at ht
    have ht_eq : { witThread with rip := 0 } = t := Option.some.inj ht
    cases ht_eq
    refine ⟨rfl, ?_⟩
    intro j t' ht'
    by_cases hj : j = 0
    · subst hj
      rw [ht0] at ht'
      have ht_eq' : { witThread with rip := 0 } = t' := Option.some.inj ht'
      cases ht_eq'
      rfl
    · have hnone : (witState 0).threads j = none := by
        show (if j = 0 then some { witThread with rip := 0 } else none) = none
        rw [if_neg hj]
      rw [hnone] at ht'
      cases ht'
  · intro c base size label b n _ hd
    change (none : Option (Nat × Nat)) = some (b, n) at hd
    cases hd
  · intro c c' b n size l k p ly size' l' k' p' ly' hd
    change (none : Option (Nat × Nat)) = some (b, n) at hd
    cases hd
  · intro j s k n args r ps a len hj _ q hq
    obtain ⟨-, rfl, -, -, -, -, -⟩ := hcall hj
    cases hq
  · intro u s k n args r ps a len hu hm
    obtain ⟨-, -, -, rfl, rfl, -, -⟩ := hcall hu
    cases (show (none : Option (Nat × Nat)) = some (a, len) from hm)
  · intro i s k n args r ps a len b m _ _ hd
    change (none : Option (Nat × Nat)) = some (b, m) at hd
    cases hd
  · intro i a hacc
    obtain ⟨rfl, rfl⟩ := haccess hacc
    exact .inl ⟨1, 2 ^ 32, 4096, 0, halloc1, by show (2 : Nat) ^ 32 ≤ 2 ^ 32; omega,
      by show (2 : Nat) ^ 32 + 8 ≤ 2 ^ 32 + 4096; omega, hlive12, hmapped1, hholds12⟩
  · intro i s k n args r ps a len hi w hw
    obtain ⟨-, -, -, rfl, rfl, -, -⟩ := hcall hi
    have hr : witImg.io.reads 5 [2 ^ 32, 4096] = none := rfl
    have hf : witImg.io.fills 5 [2 ^ 32, 4096] = none := rfl
    rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hr] at h1; cases h1
    · rw [hf] at h1; cases h1
  · intro i s k a hi
    exact (hflush hi).elim
  · intro f k b _ hend
    exact absurd hend hends
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i s k htr
      exact htrap htr
    · intro i s party a v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s party a hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k r v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k npc hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s a v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s a v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k r v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s k rip nxt hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s vp ps sz hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
    · intro i s e a htr ha vp ps sz hm
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at htr
        cases htr
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at htr
      all_goals rcases htr with ⟨rfl, -⟩
      all_goals simp only [witState] at hm
      all_goals cases hm
    · intro i s e x htr hx vp ps sz hm
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at htr
        cases htr
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq] at htr
      all_goals rcases htr with ⟨rfl, -⟩
      all_goals simp only [witState] at hm
      all_goals cases hm
    · intro i s k v hi
      have hi3 : i < 3 := by
        by_contra hn
        rw [List.getElem?_eq_none (by simp only [witTrace, List.length_cons, List.length_nil]; omega)] at hi
        cases hi
      interval_cases i <;> simp only [witTrace, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;> exact hi.2.elim
  · have h2 : witTrace.access witImg 2 = some ⟨0, word (2 ^ 32), false, 0, false, false⟩ := rfl
    rw [h2, wit_word32]

theorem undRegRead_erfuellbar :
    ∃ hw, SStep (fun _ => none) genericOs hw (witState 0) (.undRegRead 0 .rax 5) (witState 0) :=
  ⟨{ shwZero with noUndeclaredAccess := false }, SStep.undRegRead rfl (by omega) rfl rfl⟩

theorem undFlagsRead_erfuellbar :
    ∃ hw, SStep (fun _ => none) genericOs hw (witState 0) (.undFlagsRead 0 0) (witState 0) :=
  ⟨{ shwZero with noUndeclaredAccess := false, rflags := fun _ => 0 },
    SStep.undFlagsRead rfl (by omega) rfl rfl⟩

theorem undFlagsSet_erfuellbar :
    ∃ hw t, SStep (fun _ => none) genericOs hw (witState 0) (.undFlagsSet 0 0) t :=
  ⟨{ shwZero with noUndeclaredAccess := false }, _, SStep.undFlagsSet rfl (by omega) rfl⟩

theorem aliasPage_erfuellbar :
    ∃ hw t, SStep (fun _ => none) genericOs hw (witState 0) (.aliasPage 0 1 4096) t :=
  ⟨{ shwZero with residentPrivate := false }, _,
    SStep.aliasPage rfl (by decide) (by omega) (by omega) (by omega)⟩

theorem physObsCF_erfuellbar :
    ∃ hw, SStep (fun _ => none) genericOs hw (witState 0) (.physObsCF 0 0 1) (witState 0) :=
  ⟨{ shwZero with noPhysicalObservation := false }, SStep.physObsCF rfl rfl rfl⟩

theorem hwFlip_erfuellbar :
    ∃ hw, SStep (fun _ => none) genericOs hw (witState 0) (.hwFlip 0 0) (witState 0) :=
  ⟨shwZero, SStep.hwFlip (.inl rfl)⟩

theorem fork_erfuellbar :
    ∃ hw, SStep (fun _ => none) genericOs hw (witState 0) .fork (witState 0) :=
  ⟨{ shwZero with noRestore := false }, SStep.fork rfl⟩

theorem glitchPc_erfuellbar :
    ∃ hw t, SStep (fun _ => none) genericOs hw (witState 0)
      (.glitchPc 0 .rax 0 0 ⟨false, false, false, false, false, false⟩) t :=
  ⟨{ shwZero with cpuFaults := true }, _, SStep.glitchPc (Or.inl rfl) (by omega) (by omega) rfl rfl rfl
    List.not_mem_nil⟩

end Gabbro.Core.S
