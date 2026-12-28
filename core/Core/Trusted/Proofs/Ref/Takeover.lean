module

public import Core.Trusted.Runs.CodeOutside
public import Core.Trusted.Proofs.Ref.Independent.Tools
public import Core.Trusted.Proofs.Ref.Satisfiable.Cells

/-
  A compromised device is possible and a driver stays race free against it: the environment may take a declared
  device over and write through its bus side any value into the window the device holds, and a driver that
  revokes the handle orders everything the device did, before and after the takeover, before the end of the cell.
-/

public section

namespace Gabbro.Core.Ref

theorem busSide_ne (c : Ctx) : busSide c ≠ c := by
  change (c + 2 ^ 64 : Nat) ≠ c
  omega

theorem busSide_ne_zero (c : Ctx) : busSide c ≠ 0 := by
  change (c + 2 ^ 64 : Nat) ≠ 0
  omega

/-- The environment may take a started declared device over at any time, and right after it the bus side may write
    any value into the first word of every live, unrevoked data cell the device could write. -/
theorem takeover_write_erfuellbar {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {c : Ctx} {cap : Cap} {cell : Cell} {v ty width : Nat} (hdev : decl.device c = true)
    (hbus : decl.outside (busSide c) = true) (hprog : decl.outside c = false) (hstart : s.started c = true)
    (hcoh : hw.dmaCoherent = true) (hheld : cap ∈ s.held c) (hwr : cap.write = true)
    (hrev : (cap.loc, cap.gen) ∉ s.revoked) (hcell : s.cells cap.loc = some cell) (hgen : cap.gen = cell.gen)
    (hkind : cell.kind ≠ .key) (hpage : OnPages hw cap.loc cell.size cap.loc)
    (hslot : cell.layout 0 = some (ty, width)) (hv : v < 2 ^ 64) :
    OutsideStep decl hw conf faults crashes s (.preempt (busSide c) c 0) ∧
      OutsideStep decl hw conf faults crashes (Step.apply s (.preempt (busSide c) c 0)) (.access (busSide c) cap
        { ctx := busSide c, kind := .write, loc := cap.loc, order := .rlx, value := v, rf := none, width := width,
          ty := ty } none 0) := by
  have hmem : cap ∈ (Step.apply s (.preempt (busSide c) c 0)).held (busSide c) := by
    change cap ∈ (if busSide c = c then [] else
      if busSide c = busSide c then s.held c ++ s.held (busSide c) else s.held (busSide c))
    rw [if_neg (busSide_ne c), if_pos rfl]
    exact List.mem_append_left _ hheld
  refine ⟨⟨hbus, hprog, hstart, Or.inr ⟨hdev, rfl, rfl⟩⟩, hbus, fun _ => hcoh, fun _ => Or.inl ⟨hmem, fun _ => hwr,
    Or.inl ⟨hrev, cell, hcell, hgen, hkind, hpage, fun _ _ => Or.inr ?_⟩⟩, rfl, Or.inl rfl, rfl, rfl, rfl, rfl,
        ⟨rfl, rfl⟩,
    rfl, rfl, hv, fun h => by cases h⟩
  change cell.layout (cap.loc - cap.loc) = some (ty, width)
  rw [Nat.sub_self]
  exact hslot

/-- The steps whose races are accesses against accesses and uses against ends of a cell only. -/
def Step.useOrEnd : Step → Bool
  | .erase .. | .wrap .. | .ctEq .. | .crypto .. | .drainDev .. | .drainDevTo .. | .endCtx .. | .switchDomain .. =>
    false
  | _ => true

/-- A run of such steps has no race if any two of them are ordered, except a sharing before a step that ends no
    cell. -/
theorem raceFree_of_ordered {init : State} {run : Run} (hall : ∀ r ∈ run, r.useOrEnd = true)
    (hord : ∀ i j a b, i < j → run[i]? = some a → run[j]? = some b →
      StepHb run i j ∨ (∃ c d v shp, a = .share c d v shp) ∧ b.capEnded = none) : RaceFree init run := by
  have hno : ∀ {i : Nat} {r : Step}, run[i]? = some r → r.useOrEnd = false → False := fun hi hf =>
    absurd ((hall _ (List.mem_of_getElem? hi)).symm.trans hf) (by decide)
  have htouch : ∀ {r : Step} {l : Loc}, r.ReadsMem l ∨ r.WritesMem l → r.useOrEnd = false := by
    intro r l h
    cases r <;> first | rfl | (rcases h with h | h <;> cases h)
  refine ⟨fun i j hr => ?_, fun i f c cap e shp hi _ _ _ _ _ => (hno hi rfl).elim,
    fun i c d z cz e shp hi _ _ _ => (hno hi rfl).elim,
    fun w z c v ev a d cz e _ _ _ _ hz _ _ _ _ => (hno hz rfl).elim,
    fun i f c d cap e shp hi _ _ _ _ _ => (hno hi rfl).elim, fun i f via cz e _ hf _ _ => (hno hf rfl).elim⟩
  rcases hr with ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hi, hj, hc, _, hn1, hn2⟩ |
    ⟨u, e, hu, he, _, _, hij, hn⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, _, hj, _⟩ |
    ⟨ri, l, _, _, _, _, _, hri, ht, _⟩ | ⟨ri, rj, l, hri, _, hw, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _⟩ | ⟨ri, l, _, _, hri, ht, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hj, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _⟩ |
    ⟨_, _, _, _, _, _, hj, _⟩
  · rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · rcases hord i j _ _ hlt hi hj with h | ⟨⟨_, _, _, _, h⟩, _⟩
      · exact hn1 h
      · cases h
    · subst heq
      cases hi.symm.trans hj
      exact hc.2.1 rfl
    · rcases hord j i _ _ hgt hj hi with h | ⟨⟨_, _, _, _, h⟩, _⟩
      · exact hn2 h
      · cases h
  · cases ha : run[i]? with
    | none =>
      rw [ha] at hu
      cases hu
    | some a =>
      cases hb : run[j]? with
      | none =>
        rw [hb] at he
        cases he
      | some b =>
        rw [hb] at he
        rcases hord i j a b hij ha hb with h | ⟨_, h⟩
        · exact hn h
        · cases h.symm.trans he
  · exact hno hi rfl
  · exact hno hj rfl
  · exact hno hri (htouch ht)
  · exact hno hri (htouch (Or.inr hw))
  · exact hno hi rfl
  · exact hno hi rfl
  · exact hno hri (htouch ht)
  · exact hno hj rfl
  · exact hno hi rfl
  · exact hno hj rfl
  · exact hno hi rfl
  · exact hno hj rfl
  · exact hno hi rfl
  · exact hno hi rfl
  · exact hno hj rfl

/-- A plain write of the device's own program and a write of its bus side, both into the cell at `1`. -/
def deviceWrite : Event :=
  { ctx := 1, kind := .write, loc := 1, order := .na, value := 6, rf := none, width := 1, ty := 0 }
def rogueWrite : Event :=
  { ctx := busSide 1, kind := .write, loc := 1, order := .rlx, value := 9, rf := none, width := 1, ty := 0 }

/-- The driver `0` starts the device `1` and shares a buffer with it; the device writes, is taken over, and its bus
    side writes; the driver revokes the buffer. -/
def takeoverRun : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .spawn 0 1 0, .share 0 1 (capAt 1) 0,
   .access 1 (capAt 1) deviceWrite none 0, .preempt (busSide 1) 1 0,
   .access (busSide 1) (capAt 1) rogueWrite none 0, .revoke 0 (capAt 1) 0]

theorem takeoverRun_noCrash {i j : Nat} : ∀ k, i < k → k < j → takeoverRun[k]? ≠ some .crash ∧
    takeoverRun[k]? ≠ some .crashWarm := by
  intro k _ _
  constructor
  all_goals
    intro h
    have hm := List.mem_of_getElem? h
    simp only [takeoverRun, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false] at hm

/-- The bus side is no context of the program: no step starts it. -/
theorem takeoverRun_notSpawned : ∀ k, k < 6 → ∀ c₀ d, takeoverRun[k]? ≠ some (.spawn c₀ (busSide 1) d) := by
  intro k _ c₀ d h
  have hm := List.mem_of_getElem? h
  simp only [takeoverRun, List.mem_cons, List.not_mem_nil, reduceCtorEq, or_false, false_or, Step.spawn.injEq] at hm
  exact busSide_ne 1 hm.2.1

/-- A driver stays race free against a device compromised while it holds the buffer: the takeover orders what the
    device did before it, and the revoke comes after the takeover and after everything the bus side did. -/
theorem takeover_raceFree_erfuellbar : RaceFree (State.empty fun _ => 0) takeoverRun := by
  have h01 : StepHb takeoverRun 0 1 := .po (by omega) rfl rfl rfl rfl rfl
  have h12 : StepHb takeoverRun 1 2 := .po (by omega) rfl rfl rfl rfl rfl
  have h13 : StepHb takeoverRun 1 3 := .sync ⟨by omega, Or.inr (Or.inl ⟨0, 1, 0, _, rfl, rfl, rfl⟩)⟩
  have h24 : StepHb takeoverRun 2 4 := .sync ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨busSide 1, 1, _, 0, rfl, rfl, Or.inr (Or.inr ⟨0, capAt 1, 0, rfl⟩),
      takeoverRun_noCrash⟩)))))))))⟩
  have h34 : StepHb takeoverRun 3 4 := .sync ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inl ⟨busSide 1, 1, _, 0, rfl, rfl, Or.inl ⟨rfl, rfl⟩, takeoverRun_noCrash⟩)))))))))⟩
  have h45 : StepHb takeoverRun 4 5 := .po (by omega) rfl rfl rfl rfl rfl
  have h56 : StepHb takeoverRun 5 6 := .sync ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨busSide 1, capAt 1, rogueWrite, none, 0, 0, capAt 1, 0, rfl, rfl, rfl,
      rfl, busSide_ne_zero 1, takeoverRun_notSpawned, takeoverRun_noCrash⟩)))))))))))⟩
  have h14 := h13.trans h34
  have h46 := h45.trans h56
  refine raceFree_of_ordered (fun r hr => ?_) fun i j a b hij ha hb => ?_
  · simp only [takeoverRun, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hj : j < 7 := (List.getElem?_eq_some_iff.mp hb).1
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl : i = 0 := by omega
      exact Or.inl h01
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Or.inl (h01.trans h12)
      · exact Or.inl h12
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl (h01.trans h13)
      · exact Or.inl h13
      · cases ha
        cases hb
        exact Or.inr ⟨⟨_, _, _, _, rfl⟩, rfl⟩
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
      · exact Or.inl (h01.trans h14)
      · exact Or.inl h14
      · exact Or.inl h24
      · exact Or.inl h34
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ((h01.trans h14).trans h45)
      · exact Or.inl (h14.trans h45)
      · exact Or.inl (h24.trans h45)
      · exact Or.inl (h34.trans h45)
      · exact Or.inl h45
    · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ((h01.trans h14).trans h46)
      · exact Or.inl (h14.trans h46)
      · exact Or.inl (h24.trans h46)
      · exact Or.inl (h34.trans h46)
      · exact Or.inl h46
      · exact Or.inl h56

/-- The buffer lies on its page. -/
theorem takeoverRun_onPages : OnPages { unitPageHw with dmaCoherent := true } 1 1 1 := by
  change (1 : Nat) / 1 * 1 ≤ 1 ∧ (1 : Nat) < (1 + 1 + 1 - 1) / 1 * 1
  omega

theorem takeoverRun_word : rogueWrite.value < 2 ^ 64 := by
  change (9 : Nat) < 2 ^ 64
  omega

/-- The takeover of the run and the write of the bus side are steps the environment may take there, whatever value
    it writes. -/
theorem takeoverRun_outside_erfuellbar {decl : Decl} {conf : Ctx → Bool} (hdev : decl.device 1 = true)
    (hbus : decl.outside (busSide 1) = true) (hprog : decl.outside 1 = false) :
    OutsideStep decl { unitPageHw with dmaCoherent := true } conf false false
        ((State.empty fun _ => 0).after (takeoverRun.take 4)) (.preempt (busSide 1) 1 0) ∧
      OutsideStep decl { unitPageHw with dmaCoherent := true } conf false false
        (Step.apply ((State.empty fun _ => 0).after (takeoverRun.take 4)) (.preempt (busSide 1) 1 0))
        (.access (busSide 1) (capAt 1) rogueWrite none 0) :=
  takeover_write_erfuellbar (cap := capAt 1) hdev hbus hprog rfl rfl (List.mem_cons_self ..) rfl
    (fun h => by cases h) rfl rfl (fun h => by cases h) takeoverRun_onPages rfl takeoverRun_word

end Gabbro.Core.Ref
