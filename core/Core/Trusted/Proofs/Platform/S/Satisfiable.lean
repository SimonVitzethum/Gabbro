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
  flags := ⟨false, false, false, false, false, false, false⟩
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
      deterministic := false, faults := none, random := fun _ => [], ends := [],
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
  refine ⟨witImg, witTrace, ⟨?_, ?_, ?_⟩, 1, 2 ^ 32, 4096, 0, 0, 0, layoutBytes 4096,
    ⟨0, 0, layoutBytes 4096, wit_op_alloc⟩, wit_op_alloc,
    List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩, rfl⟩
  · intro c b s l halloc
    obtain ⟨hc, hb, hs, -, -⟩ := wit_alloc_of halloc
    subst hc; subst hb; subst hs
    refine ⟨by omega, by omega, by omega⟩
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
      rcases hend with ⟨r, hh⟩ | hh <;> rw [hop] at hh <;> cases hh
    interval_cases f
    · have hop : witTrace.op witImg 0 = none := rfl
      rcases hend with ⟨r, hh⟩ | hh <;> rw [hop] at hh <;> cases hh
    · rcases hend with ⟨r, hh⟩ | hh <;> rw [wit_op_alloc] at hh <;> cases hh
    · have hop : witTrace.op witImg 2 = none := rfl
      rcases hend with ⟨r, hh⟩ | hh <;> rw [hop] at hh <;> cases hh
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
    refine ⟨2 ^ 32, 4096, 0, 0, 0, witState 3, 5, [2 ^ 32, 4096], 2 ^ 32, [], 2 ^ 32, 4096,
      halloc1, rfl, ?_, hb01, hnc01, by omega, by omega⟩
    show witImg.io.maps 5 [2 ^ 32, 4096] (2 ^ 32) = some (2 ^ 32, 4096)
    rfl
  have hholds12 : HoldsWith witTrace witImg 0 (2 ^ 32) 2 false := by
    refine HoldsWith.given (w' := true) hb12 hnc12 ?_ (fun h => by cases h) ?_
    · exact Or.inl ⟨4096, 0, halloc1, hthread1, rfl⟩
    · intro l hl1 hl2 _
      have h1 : 1 < l := shb_lt hl1
      have h2 : l < 2 := shb_lt hl2
      omega
  refine ⟨witImg, witTrace, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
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
  · intro i j s s' k k' n n' args args' r r' ps ps' a len a' len' hij _ hi hj _ _
    obtain ⟨rfl, -, -, -, -, -, -⟩ := hcall hi
    obtain ⟨rfl, -, -, -, -, -, -⟩ := hcall hj
    omega
  · intro i s k n args r ps a len b m _ _ hd
    change (none : Option (Nat × Nat)) = some (b, m) at hd
    cases hd
  · intro i a hacc
    obtain ⟨rfl, rfl⟩ := haccess hacc
    exact ⟨1, 2 ^ 32, 4096, 0, halloc1, by show (2 : Nat) ^ 32 ≤ 2 ^ 32; omega,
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
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · have h2 : witTrace.access witImg 2 = some ⟨0, word (2 ^ 32), false, 0, false, false⟩ := rfl
    rw [h2, wit_word32]

/-- Satisfiable: an architecture step of an unblocked thread runs (`SStep.exec`, `blocked = false`). -/
theorem exec_erfuellbar : ∃ s e s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero s e s' ∧
    e = .exec 0 0 := by
  have hstep : ∃ s', SStep (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs)
      (.exec 0 0) s' := ⟨_, @SStep.exec (fun _ => some (.cmp .rax .rax)) genericOs shwZero (SState.start genericOs) 0 (Thread.start genericOs.startRegs genericOs.startFlags) _ (.cmp .rax .rax) _ rfl rfl rfl rfl rfl (Exec.cmp .rax .rax)
        (fun n h => by change (none : Option Nat) = some n at h; cases h)
        (by intro h; cases h)
        (by intro o r h; rcases h with h | h <;> cases h) List.not_mem_nil⟩
  obtain ⟨s', hs'⟩ := hstep
  exact ⟨SState.start genericOs, .exec 0 0, s', hs', rfl⟩

/-- Satisfiable: `movRI` runs transiently in a real step of S (`SStep.spec`, script `[.exec]`). -/
theorem transient_movRI_erfuellbar : ∃ s s' obs,
    SStep (fun _ => some (.movRI .rax 5)) genericOs shwZero s (.spec 0 [.exec] obs) s' ∧
      (SInstr.movRI .rax 5).encodable = true ∧ 5 < 2 ^ 64 := by
  refine ⟨SState.start genericOs,
    { (SState.start genericOs) with quot := (lastQuot [(2, 5, 0)]).getD (SState.start genericOs).quot },
    [(2, 5, 0)], ?_, ?_, Nat.le_of_ble_eq_true rfl⟩
  · refine SStep.spec rfl rfl rfl ?_ List.not_mem_nil
    exact Transient.exec rfl (by simp only [SInstr.encodable, decide_eq_true_eq]; exact Nat.le_of_ble_eq_true rfl)
      (fun h => by cases h) (fun h => by cases h) (fun d k a h => by cases h)
      (Exec.movRI .rax 5) (Transient.stop _ _)
  · simp only [SInstr.encodable, decide_eq_true_eq]
    exact Nat.le_of_ble_eq_true rfl

/-- Satisfiable: a faulting division ends every thread (`SStep.trap`: the whole program ends), with every
    register but `rsp` and the flags cleared, as `Erasure` demands at a trap. -/
theorem trap_erfuellbar : ∃ s s', SStep (fun a => if a = 0 then some (.div .rax) else none) genericOs
    shwZero s (.trap 0) s' ∧ ∀ j t, s'.threads j = some t → t.done = true ∧ t.buf = [] ∧
      (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 := by
  refine ⟨SState.start genericOs, _, SStep.trap rfl rfl rfl rfl (fun h => h.1 rfl) List.not_mem_nil, ?_⟩
  · intro j t hj
    change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun q => if q = .rsp then u.reg q else 0, flags := cmpFlags 0 0 }) = some t at hj
    cases h : (SState.start genericOs).threads j with
    | none => rw [h] at hj; cases hj
    | some u =>
      have hj0 : j = 0 := by
        by_contra hj0
        change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags) else none) = some u at h
        rw [if_neg hj0] at h; cases h
      rw [h, Option.map_some] at hj
      injection hj with hj'
      rw [← hj']
      refine ⟨rfl, by show (if j = 0 then ([] : List Pending) else u.buf) = []; rw [if_pos hj0], ?_, rfl⟩
      intro r hr
      show (if r = .rsp then u.reg r else 0) = 0
      rw [if_neg hr]

/-- Satisfiable: a session walk on S is existential: from state `0` the second of two transitions on the
    same question may continue the walk, and a crash marker restarts it from `0`. -/
theorem sessionWalksStarts_erfuellbar :
    SessionWalksStarts [(0, false, 0, 1), (0, false, 0, 2)] 0 [none, some (false, 0)] ∧
    SessionWalksStarts [(0, false, 0, 1), (0, false, 0, 2)] 0 [some (false, 0)] :=
  ⟨.crash (.step (List.mem_cons_of_mem _ List.mem_cons_self) (.nil 2)),
    .step List.mem_cons_self (.nil 1)⟩

/-- Satisfiable: `Erasure` holds on a one-step trap trace from the start state: the trap drains the only
    thread's buffer, every buffer is empty in the end state, no secret was stored before the trap, and the
    `rsp` and quotient taints after it are zero. -/
theorem erasureTrap_erfuellbar : ∃ (s s' : SState),
    SStep (fun a => if a = 0 then some (.div .rax) else none) genericOs shwZero s (.trap 0) s' ∧
    Erasure [(s, SEv.trap 0)] witImg s' := by
  refine ⟨SState.start genericOs, _, SStep.trap rfl rfl rfl rfl (fun h => h.1 rfl) List.not_mem_nil, ⟨?_, ?_⟩⟩
  · intro i k kt st htr
    cases i with
    | succ n =>
      rw [List.getElem?_cons_succ, List.getElem?_nil] at htr
      cases htr
    | zero =>
      cases htr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        change (none : Option Thread) = some t at ht
        cases ht
      · intro t _ ht
        change ((SState.start genericOs).threads k).map (fun u => { u with done := true, buf := if k = 0 then [] else u.buf, reg := fun q => if q = .rsp then u.reg q else 0, flags := cmpFlags 0 0 }) = some t at ht
        cases h : (SState.start genericOs).threads k with
        | none => rw [h] at ht; cases ht
        | some u =>
          have hk0 : k = 0 := by
            by_contra hk0
            change (if k = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
              else none) = some u at h
            rw [if_neg hk0] at h; cases h
          rw [h, Option.map_some] at ht
          injection ht with ht'
          rw [← ht']
          refine ⟨?_, rfl, fun _ => ?_⟩
          · intro r hr
            show (if r = .rsp then u.reg r else 0) = 0
            rw [if_neg hr]
          · show (if k = 0 then ([] : List Pending) else u.buf) = []
            rw [if_pos hk0]
      · intro j t ht
        change ((SState.start genericOs).threads j).map (fun u => { u with done := true, buf := if j = 0 then [] else u.buf, reg := fun q => if q = .rsp then u.reg q else 0, flags := cmpFlags 0 0 }) = some t at ht
        cases h : (SState.start genericOs).threads j with
        | none => rw [h] at ht; cases ht
        | some u =>
          have hj0 : j = 0 := by
            by_contra hj0
            change (if j = 0 then some (Thread.start genericOs.startRegs genericOs.startFlags)
              else none) = some u at h
            rw [if_neg hj0] at h; cases h
          rw [h, Option.map_some] at ht
          injection ht with ht'
          rw [← ht']
          show (if j = 0 then ([] : List Pending) else u.buf) = []
          rw [if_pos hj0]
      · intro w _ _ hw
        exact absurd hw (Nat.not_lt_zero w)
      · have h0 : (STrace.taint [(SState.start genericOs, SEv.trap 0)] witImg (0 + 1)).reg k .rsp = 0 := rfl
        simp only [LFlows, h0]
        rfl
      · have h0 : (STrace.taint [(SState.start genericOs, SEv.trap 0)] witImg (0 + 1)).quot = 0 := rfl
        simp only [LFlows, h0]
        rfl
  · intro i k d' hthread hop
    cases i with
    | succ n =>
      change (none : Option Nat) = some k at hthread
      cases hthread
    | zero =>
      have hop0 : STrace.op [(SState.start genericOs, SEv.trap 0)] witImg 0 = none := rfl
      rw [hop0] at hop
      cases hop

/-- Satisfiable: a line-crossing locked instruction traps under split-lock detection. -/
theorem splitTrap_erfuellbar : ∃ s s', SStep
    (fun a => if a = 0 then some (.xchg ⟨.rax, 60⟩ .rax) else none) genericOs
    { shwZero with splitDetect := true } s (.trap 0) s' := by
  exact ⟨SState.start genericOs, _, SStep.splitTrap rfl rfl rfl rfl rfl (Or.inl rfl) (by decide) List.not_mem_nil⟩

/-- Satisfiable: the answer to a call unblocks its caller (`callState` sets `blocked := false`), so a
    further blocking call waits again. -/
theorem blocked_callState_erfuellbar (os : Os) (hw : SHw) (s : SState) (t : Thread) (r : Nat)
    (ps : List Pending) :
    ((callState os hw s 0 t r ps).threads 0).map Thread.blocked = some false := rfl

/-- Satisfiable: an outside write unblocks nobody (it releases no waiting thread). -/
theorem outside_blocked_erfuellbar : ∃ s s', SStep (fun _ => none) genericOs shwZero s (.outside 0 0 7) s' ∧
    ∀ j, (s'.threads j).map Thread.blocked = (s.threads j).map Thread.blocked := by
  exact ⟨SState.start genericOs, _, SStep.outside (by omega), fun j => rfl⟩

/-- Satisfiable: a fixed mapping is recorded in `mapped` like a host-chosen one, and a mapping call
    drains the caller's buffered stores before zeroing the fresh range (a buffered store into the fresh
    range does not show past the nulling; one outside it lands). -/
theorem mapped_erfuellbar : ∃ t, t.reg .rax = 5 ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mapped = [(2 ^ 32, 4096)] ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mem (2 ^ 32) = 0 ∧
    (callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).mem 0 = 9 ∧
    ((callState genericOs shwZero (SState.start genericOs) 0 t (2 ^ 32) []).threads 0).map Thread.buf =
      some [] := by
  refine ⟨{ (((Thread.start (fun _ => 0) ⟨false, false, false, false, false, false, false⟩).set .rax 5).set .rdi (2 ^ 32)).set .rsi
      4096 with buf := [⟨0, [9]⟩, ⟨2 ^ 32, [7]⟩] }, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

end Gabbro.Core.S
