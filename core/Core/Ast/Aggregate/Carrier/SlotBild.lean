/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotBild.lean
  Subject:   THE SLOT IMAGE IS MEMORY-SAFE (proof of PERFECT-MODEL §8.3 items 1, 2, 10).

  The induction behind `SlotBildSicherAussage` in `SlotDisziplin`: every `Ref` step of a
  disciplined, object-agreeing slot trace satisfies `memorySafeAt`. The per-step safety
  lemmas live in `SlotDisziplin`; this module shows that each image step preserves the
  state correspondence (`entspricht`), the reservation, the layout and the invariant, and
  threads them through the trace. The object agreement (`SpurStimmtMitObj`) names the
  allocator map the stand alone cannot own; the Vorgang layer discharges it.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotDisziplin

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref

/-- An `alloc` image step preserves the state correspondence: the fresh counter slot owns
    the new cell with the bumped generation, held; every other live slot keeps its cell;
    generations stay in lockstep. -/
theorem entspricht_nachAlloc (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (objC dur : Nat)
    (hent : st.entspricht s c obj)
    (hdis : ObjekteDisjunkt obj) (hobjC : objC = obj st.arena.belegt)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.alloc c objC dur) = some (st', r)) :
    st'.entspricht (Step.apply s r) c obj := by
  obtain ⟨slot, a', halloc, hslot⟩ := schritt_alloc_slot st c objC dur st' r hsch
  simp only [schritt_alloc_eq, halloc] at hsch
  cases hsch
  subst hslot
  have hcells : (Step.apply s (.alloc c objC 1 0 .data 0 dur SlotWortLayout false)).cells =
      upd s.cells objC (some (slotAllocZelle s c objC)) := rfl
  have hheld : (Step.apply s (.alloc c objC 1 0 .data 0 dur SlotWortLayout false)).held c =
      slotAllocCap s objC :: s.held c := by
    have hfun : (Step.apply s (.alloc c objC 1 0 .data 0 dur SlotWortLayout false)).held =
        upd s.held c (slotAllocCap s objC :: s.held c) := rfl
    rw [hfun]
    unfold upd
    rw [if_pos rfl]
  have hgenalloc : (slotAllocZelle s c objC).gen =
      (s.cells objC).elim 0 fun cell => cell.gen + 1 := rfl
  have hstleb : ({ st with arena := a', gen := Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1), lebend := Function.update st.lebend st.arena.belegt true } : SlotStand).lebend = Function.update st.lebend st.arena.belegt true := rfl
  have hstgen : ({ st with arena := a', gen := Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1), lebend := Function.update st.lebend st.arena.belegt true } : SlotStand).gen = Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1) := rfl
  have helimSome : ∀ (c0 : Cell), ((some c0).elim 0 fun cell => cell.gen + 1) = c0.gen + 1 := fun _ => rfl
  refine ⟨fun slot' hleb => ?_, fun slot' hdead cell hcell => ?_, fun slot' => ?_⟩
  · by_cases heq : slot' = st.arena.belegt
    · subst heq
      have hof : obj st.arena.belegt = objC := hobjC.symm
      rw [hcells, hof]
      unfold upd
      rw [if_pos rfl]
      refine ⟨slotAllocZelle s c objC, rfl, rfl, ?_, rfl, ?_⟩
      · have hg3 := hent.2.2 st.arena.belegt
        rw [hof] at hg3
        simp only [Function.update_self]
        rw [hgenalloc, hg3]
      · have hcap : slotAllocCap s objC =
            { loc := objC, gen := (s.cells objC).elim 0 fun cell => cell.gen + 1,
              write := true } := rfl
        simp only [hheld, hof, hgenalloc, hcap]
        exact List.mem_cons_self
    · have hleb0 : st.lebend slot' = true := by
        rw [hstleb] at hleb
        rw [Function.update_of_ne heq] at hleb
        exact hleb
      obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 slot' hleb0
      have hne2 : obj slot' ≠ objC := by
        rw [hobjC]
        exact hdis slot' st.arena.belegt heq
      have hupd : (upd s.cells objC (some (slotAllocZelle s c objC))) (obj slot') =
          s.cells (obj slot') := by
        unfold upd
        rw [if_neg hne2]
      rw [hcells, hupd] at ⊢
      have hgen0 : (Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1)) slot' =
          st.gen slot' := Function.update_of_ne heq _ _
      refine ⟨cell, hcell, hlive, ?_, hsize, ?_⟩
      · rw [hstgen, hgen0]
        exact hg1
      · rw [hheld]
        exact List.mem_cons_of_mem _ hmem
  · rw [hcells] at hcell
    by_cases heq2 : obj slot' = objC
    · have hslot' : slot' = st.arena.belegt := by
        by_contra hne
        exact hdis slot' st.arena.belegt hne (by rw [heq2, hobjC])
      subst hslot'
      rw [hstleb, Function.update_self] at hdead
      cases hdead
    · unfold upd at hcell
      rw [if_neg heq2] at hcell
      have hdead0 : st.lebend slot' = false := by
        rw [hstleb] at hdead
        by_cases heq : slot' = st.arena.belegt
        · subst heq
          simp only [Function.update_self] at hdead
          cases hdead
        · rw [Function.update_of_ne heq] at hdead
          exact hdead
      exact hent.2.1 slot' hdead0 cell hcell
  · rw [hstgen, hcells]
    by_cases heq : slot' = st.arena.belegt
    · subst heq
      have hg3 := hent.2.2 st.arena.belegt
      have hof : obj st.arena.belegt = objC := hobjC.symm
      rw [hof] at hg3 ⊢
      unfold upd
      rw [if_pos rfl, Function.update_self, helimSome, hgenalloc, hg3]
    · have hgen0 : (Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1)) slot' =
          st.gen slot' := Function.update_of_ne heq _ _
      rw [hgen0]
      have hne2 : obj slot' ≠ objC := by
        rw [hobjC]
        exact hdis slot' st.arena.belegt heq
      unfold upd
      rw [if_neg hne2]
      exact hent.2.2 slot'

/-- An `alloc` image step preserves the reservation: the new live cell is a single point,
    disjoint from every other object by construction; every other cell is untouched. -/
theorem reserviert_nachAlloc (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (objC dur : Nat)
    (hres : SlotBereichReserviert s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.alloc c objC dur) = some (st', r)) :
    SlotBereichReserviert (Step.apply s r) obj := by
  obtain ⟨_, a', halloc, _⟩ := schritt_alloc_slot st c objC dur st' r hsch
  simp only [schritt_alloc_eq, halloc] at hsch
  cases hsch
  have hcells : (Step.apply s (.alloc c objC 1 0 .data 0 dur SlotWortLayout false)).cells =
      upd s.cells objC (some (slotAllocZelle s c objC)) := rfl
  have hsize0 : (slotAllocZelle s c objC).size = 1 := rfl
  intro b cell hcell hne slot hne2
  rw [hcells] at hcell
  by_cases heq : b = objC
  · rw [heq] at hcell ⊢
    unfold upd at hcell
    rw [if_pos rfl] at hcell
    obtain rfl := Option.some.inj hcell
    intro hcon
    rw [hsize0] at hcon
    have heq' : obj slot = objC :=
      Nat.le_antisymm (Nat.le_of_lt_succ hcon.2) hcon.1
    exact hne2 (heq.trans heq'.symm)
  · unfold upd at hcell
    rw [if_neg heq] at hcell
    exact hres b cell hcell hne slot hne2

/-- An `alloc` image step preserves the layout: the new cell carries the slot word layout;
    every other cell is untouched. -/
theorem layout_nachAlloc (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (objC dur : Nat)
    (hdis : ObjekteDisjunkt obj) (hobjC : objC = obj st.arena.belegt)
    (hlay : SlotLayoutEingehalten st s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.alloc c objC dur) = some (st', r)) :
    SlotLayoutEingehalten st' (Step.apply s r) obj := by
  obtain ⟨slot, a', halloc, hslot⟩ := schritt_alloc_slot st c objC dur st' r hsch
  simp only [schritt_alloc_eq, halloc] at hsch
  cases hsch
  subst hslot
  have hcells : (Step.apply s (.alloc c objC 1 0 .data 0 dur SlotWortLayout false)).cells =
      upd s.cells objC (some (slotAllocZelle s c objC)) := rfl
  have hstleb : ({ st with arena := a', gen := Function.update st.gen st.arena.belegt (st.gen st.arena.belegt + 1), lebend := Function.update st.lebend st.arena.belegt true } : SlotStand).lebend = Function.update st.lebend st.arena.belegt true := rfl
  intro slot' hleb cell hcell
  rw [hcells] at hcell
  by_cases heq : slot' = st.arena.belegt
  · subst heq
    have hof : obj st.arena.belegt = objC := hobjC.symm
    rw [hof] at hcell
    unfold upd at hcell
    rw [if_pos rfl] at hcell
    obtain rfl := Option.some.inj hcell
    refine ⟨?_, ?_⟩
    · rfl
    · rfl
  · have hleb0 : st.lebend slot' = true := by
      rw [hstleb] at hleb
      rw [Function.update_of_ne heq] at hleb
      exact hleb
    have hne2 : obj slot' ≠ objC := by
      rw [hobjC]
      exact hdis slot' st.arena.belegt heq
    unfold upd at hcell
    rw [if_neg hne2] at hcell
    exact hlay slot' hleb0 cell hcell

/-- A `free` image step preserves the state correspondence: the freed slot's cell is marked
    freed, every other cell and the generations are untouched, holdings persist. -/
theorem entspricht_nachFree (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o dur : Nat)
    (hent : st.entspricht s c obj)
    (hdis : ObjekteDisjunkt obj) (hobjEq : o = obj h.slot)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.free c h o dur) = some (st', r)) :
    st'.entspricht (Step.apply s r) c obj := by
  have hfree := schritt_free_bedingung st c h o dur st' r hsch
  simp only [schritt_free_eq, if_pos hfree] at hsch
  cases hsch
  have hloc : (h.cap o).loc = o := rfl
  have hcells : (Step.apply s (.free c (h.cap o) dur)).cells =
      upd s.cells (h.cap o).loc
        ((s.cells (h.cap o).loc).map fun cell => ({ cell with state := CellState.freed } : Cell)) := rfl
  have hheld : (Step.apply s (.free c (h.cap o) dur)).held = s.held := rfl
  have hstleb : ({ st with lebend := Function.update st.lebend h.slot false } : SlotStand).lebend =
      Function.update st.lebend h.slot false := rfl
  have hstgen : ({ st with lebend := Function.update st.lebend h.slot false } : SlotStand).gen =
      st.gen := rfl
  have hmapgen : ∀ (o0 : Option Cell),
      (o0.map fun cell => ({ cell with state := CellState.freed } : Cell)).elim 0
        (fun cell => cell.gen + 1) = o0.elim 0 fun cell => cell.gen + 1 := by
    intro o0
    cases o0 with
    | none => rfl
    | some cell => rfl
  refine ⟨fun slot' hleb => ?_, fun slot' hdead cell hcell => ?_, fun slot' => ?_⟩
  · by_cases heq : slot' = h.slot
    · subst heq
      rw [hstleb, Function.update_self] at hleb
      cases hleb
    · have hleb0 : st.lebend slot' = true := by
        rw [hstleb] at hleb
        rw [Function.update_of_ne heq] at hleb
        exact hleb
      obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 slot' hleb0
      have hne2 : obj slot' ≠ (h.cap o).loc := by
        rw [hloc, hobjEq]
        exact hdis slot' h.slot heq
      have hupd : (upd s.cells (h.cap o).loc
          ((s.cells (h.cap o).loc).map fun cell => ({ cell with state := CellState.freed } : Cell))) (obj slot') =
          s.cells (obj slot') := by
        unfold upd
        rw [if_neg hne2]
      rw [hcells, hupd] at ⊢
      refine ⟨cell, hcell, hlive, ?_, hsize, ?_⟩
      · rw [hstgen]
        exact hg1
      · rw [hheld]
        exact hmem
  · rw [hcells] at hcell
    by_cases heq : slot' = h.slot
    · subst heq
      have hof : obj h.slot = (h.cap o).loc := by
        rw [hobjEq]
        rfl
      rw [hof] at hcell
      unfold upd at hcell
      rw [if_pos rfl] at hcell
      cases hcold : s.cells (h.cap o).loc with
      | none =>
        rw [hcold] at hcell
        change none = some cell at hcell
        cases hcell
      | some cell0 =>
        rw [hcold] at hcell
        change some ({ cell0 with state := CellState.freed } : Cell) = some cell at hcell
        obtain rfl := Option.some.inj hcell
        rfl
    · have hdead0 : st.lebend slot' = false := by
        rw [hstleb] at hdead
        rw [Function.update_of_ne heq] at hdead
        exact hdead
      have hne2 : obj slot' ≠ (h.cap o).loc := by
        rw [hloc, hobjEq]
        exact hdis slot' h.slot heq
      unfold upd at hcell
      rw [if_neg hne2] at hcell
      exact hent.2.1 slot' hdead0 cell hcell
  · rw [hstgen, hcells]
    by_cases heq : obj slot' = (h.cap o).loc
    · have h3 := hent.2.2 slot'
      rw [heq] at h3
      rw [heq]
      unfold upd
      rw [if_pos rfl, hmapgen]
      exact h3
    · unfold upd
      rw [if_neg heq]
      exact hent.2.2 slot'

/-- A `free` image step preserves the reservation: the freed cell leaves the live set;
    every other cell is untouched. -/
theorem reserviert_nachFree (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o dur : Nat)
    (hres : SlotBereichReserviert s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.free c h o dur) = some (st', r)) :
    SlotBereichReserviert (Step.apply s r) obj := by
  have hfree := schritt_free_bedingung st c h o dur st' r hsch
  simp only [schritt_free_eq, if_pos hfree] at hsch
  cases hsch
  have hcells : (Step.apply s (.free c (h.cap o) dur)).cells =
      upd s.cells (h.cap o).loc
        ((s.cells (h.cap o).loc).map fun cell => ({ cell with state := CellState.freed } : Cell)) := rfl
  intro b cell hcell hne slot hne2
  rw [hcells] at hcell
  by_cases heq : b = (h.cap o).loc
  · rw [heq] at hcell ⊢
    unfold upd at hcell
    rw [if_pos rfl] at hcell
    cases hcold : s.cells (h.cap o).loc with
    | none =>
      rw [hcold] at hcell
      change none = some cell at hcell
      cases hcell
    | some cell0 =>
      rw [hcold] at hcell
      change some ({ cell0 with state := CellState.freed } : Cell) = some cell at hcell
      obtain rfl := Option.some.inj hcell
      have hfr : (({ cell0 with state := CellState.freed } : Cell)).state =
          CellState.freed := rfl
      rw [hfr] at hne
      exact (hne rfl).elim
  · unfold upd at hcell
    rw [if_neg heq] at hcell
    exact hres b cell hcell hne slot hne2

/-- A `free` image step preserves the layout: only the liveness mark changes. -/
theorem layout_nachFree (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o dur : Nat)
    (hlay : SlotLayoutEingehalten st s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.free c h o dur) = some (st', r)) :
    SlotLayoutEingehalten st' (Step.apply s r) obj := by
  have hfree := schritt_free_bedingung st c h o dur st' r hsch
  simp only [schritt_free_eq, if_pos hfree] at hsch
  cases hsch
  have hcells : (Step.apply s (.free c (h.cap o) dur)).cells =
      upd s.cells (h.cap o).loc
        ((s.cells (h.cap o).loc).map fun cell => ({ cell with state := CellState.freed } : Cell)) := rfl
  have hstleb : ({ st with lebend := Function.update st.lebend h.slot false } : SlotStand).lebend =
      Function.update st.lebend h.slot false := rfl
  intro slot' hleb cell hcell
  rw [hcells] at hcell
  have hleb0 : st.lebend slot' = true := by
    rw [hstleb] at hleb
    by_cases heq : slot' = h.slot
    · subst heq
      simp only [Function.update_self] at hleb
      cases hleb
    · rw [Function.update_of_ne heq] at hleb
      exact hleb
  by_cases heq : obj slot' = (h.cap o).loc
  · rw [heq] at hcell
    unfold upd at hcell
    rw [if_pos rfl] at hcell
    cases hcold : s.cells (h.cap o).loc with
    | none =>
      rw [hcold] at hcell
      change none = some cell at hcell
      cases hcell
    | some cell0 =>
      rw [hcold] at hcell
      change some ({ cell0 with state := CellState.freed } : Cell) = some cell at hcell
      obtain rfl := Option.some.inj hcell
      rw [←heq] at hcold
      exact hlay slot' hleb0 cell0 hcold
  · unfold upd at hcell
    rw [if_neg heq] at hcell
    exact hlay slot' hleb0 cell hcell

/-- A `zugriff` image step preserves the correspondence: cells, holdings and generations
    are untouched. -/
theorem entspricht_nachZugriff (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o : Nat) (ev : Event) (dur : Nat)
    (hent : st.entspricht s c obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.zugriff c h o ev dur) = some (st', r)) :
    st'.entspricht (Step.apply s r) c obj := by
  have hcon := schritt_zugriff_bedingung st c h o ev dur st' r hsch
  simp only [schritt_zugriff_eq, if_pos hcon] at hsch
  cases hsch
  have hcells : (Step.apply s (.access c (h.cap o) ev none dur)).cells = s.cells := rfl
  have hheld : (Step.apply s (.access c (h.cap o) ev none dur)).held = s.held := rfl
  refine ⟨fun slot' hleb => ?_, fun slot' hdead cell hcell => ?_, fun slot' => ?_⟩
  · obtain ⟨cell, hcell, hlive, hg1, hsize, hmem⟩ := hent.1 slot' hleb
    rw [hcells, hheld] at ⊢
    exact ⟨cell, hcell, hlive, hg1, hsize, hmem⟩
  · rw [hcells] at hcell
    exact hent.2.1 slot' hdead cell hcell
  · rw [hcells]
    exact hent.2.2 slot'

/-- A `zugriff` image step preserves the reservation. -/
theorem reserviert_nachZugriff (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o : Nat) (ev : Event) (dur : Nat)
    (hres : SlotBereichReserviert s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.zugriff c h o ev dur) = some (st', r)) :
    SlotBereichReserviert (Step.apply s r) obj := by
  have hcon := schritt_zugriff_bedingung st c h o ev dur st' r hsch
  simp only [schritt_zugriff_eq, if_pos hcon] at hsch
  cases hsch
  have hcells : (Step.apply s (.access c (h.cap o) ev none dur)).cells = s.cells := rfl
  intro b cell hcell hne slot hne2
  rw [hcells] at hcell
  exact hres b cell hcell hne slot hne2

/-- A `zugriff` image step preserves the layout. -/
theorem layout_nachZugriff (st : SlotStand) (s : State) (c : Ctx)
    (obj : Nat → Nat) (h : SlotHandle) (o : Nat) (ev : Event) (dur : Nat)
    (hlay : SlotLayoutEingehalten st s obj)
    (st' : SlotStand) (r : Step)
    (hsch : st.schritt (.zugriff c h o ev dur) = some (st', r)) :
    SlotLayoutEingehalten st' (Step.apply s r) obj := by
  have hcon := schritt_zugriff_bedingung st c h o ev dur st' r hsch
  simp only [schritt_zugriff_eq, if_pos hcon] at hsch
  cases hsch
  have hcells : (Step.apply s (.access c (h.cap o) ev none dur)).cells = s.cells := rfl
  intro slot' hleb cell hcell
  rw [hcells] at hcell
  exact hlay slot' hleb cell hcell

/-- **The induction: every `Ref` step of a disciplined, object-agreeing slot trace is
    memory-safe.** With the per-step safety and the preservation above, induction over the
    trace generalizing the stand and the state. -/
theorem slotBildSicher : SlotBildSicherAussage := by
  intro st spur s c obj hinv hent hres hdis hlay hagr st' rs hlauf
  revert hinv hent hres hdis hlay hagr st' rs hlauf
  induction spur generalizing st s with
  | nil =>
    intro hinv hent hres hdis hlay hagr st' rs hlauf
    simp only [lauf_nil_eq] at hlauf
    cases hlauf
    intro k stk hk
    simp only [List.getElem?_nil] at hk
    cases hk
  | cons e rest ih =>
    intro hinv hent hres hdis hlay hagr st' rs hlauf
    cases hsch0 : st.schritt e with
    | none =>
      simp only [lauf_cons_eq, hsch0] at hlauf
      cases hlauf
    | some p =>
      obtain ⟨st1, r⟩ := p
      cases hlauf1 : st1.lauf rest with
      | none =>
        simp only [lauf_cons_eq, hsch0, hlauf1] at hlauf
        cases hlauf
      | some q =>
        obtain ⟨st2, rs1⟩ := q
        simp only [lauf_cons_eq, hsch0, hlauf1] at hlauf
        cases hlauf
        cases e with
        | alloc ec objC dur =>
          obtain ⟨hctx, hagr0, hagr1⟩ := hagr
          rw [hctx] at hsch0 hagr1
          have hsafe := slotAlloc_bildSicher st s c objC obj dur hinv hent hres hdis hagr0
            st1 r hsch0
          have hinv1 := slotSchritt_erhaelt st _ st1 r hsch0 hinv
          have hent1 := entspricht_nachAlloc st s c obj objC dur hent hdis hagr0 st1 r hsch0
          have hres1 := reserviert_nachAlloc st s c obj objC dur hres st1 r hsch0
          have hlay1 := layout_nachAlloc st s c obj objC dur hdis hagr0 hlay st1 r hsch0
          have hagr1' := hagr1 st1 r hsch0
          have hih : MemorySafe (Step.apply s r) rs1 :=
            ih st1 (Step.apply s r) hinv1 hent1 hres1 hdis hlay1 hagr1' st' rs1 hlauf1
          exact memorySafe_cons s r rs1 hsafe hih
        | free ec h o dur =>
          obtain ⟨hctx, hagr0, hagr1⟩ := hagr
          rw [hctx] at hsch0 hagr1
          have hfree := schritt_free_bedingung st c h o dur st1 r hsch0
          have hsafe := slotFree_bildSicher st s c h obj o dur hfree hent hagr0 st1 r hsch0
          have hinv1 := slotSchritt_erhaelt st _ st1 r hsch0 hinv
          have hent1 := entspricht_nachFree st s c obj h o dur hent hdis hagr0 st1 r hsch0
          have hres1 := reserviert_nachFree st s c obj h o dur hres st1 r hsch0
          have hlay1 := layout_nachFree st s c obj h o dur hlay st1 r hsch0
          have hagr1' := hagr1 st1 r hsch0
          have hih : MemorySafe (Step.apply s r) rs1 :=
            ih st1 (Step.apply s r) hinv1 hent1 hres1 hdis hlay1 hagr1' st' rs1 hlauf1
          exact memorySafe_cons s r rs1 hsafe hih
        | zugriff ec h o ev dur =>
          obtain ⟨hctx, hagr0, hagr1⟩ := hagr
          rw [hctx] at hsch0 hagr1
          have hcon := schritt_zugriff_bedingung st c h o ev dur st1 r hsch0
          have hobj : ∀ slot, obj slot = o → slot = h.slot := by
            intro slot' hcon'
            rw [hagr0] at hcon'
            by_contra hne
            exact hdis slot' h.slot hne hcon'
          have hsafe := slotZugriff_bildSicher st s c h obj o ev dur hent hobj hagr0 hlay
            st1 r hsch0
          have hinv1 := slotSchritt_erhaelt st _ st1 r hsch0 hinv
          have hent1 := entspricht_nachZugriff st s c obj h o ev dur hent st1 r hsch0
          have hres1 := reserviert_nachZugriff st s c obj h o ev dur hres st1 r hsch0
          have hlay1 := layout_nachZugriff st s c obj h o ev dur hlay st1 r hsch0
          have hagr1' := hagr1 st1 r hsch0
          have hih : MemorySafe (Step.apply s r) rs1 :=
            ih st1 (Step.apply s r) hinv1 hent1 hres1 hdis hlay1 hagr1' st' rs1 hlauf1
          exact memorySafe_cons s r rs1 hsafe hih

end Gabbro.Core.Ast.Semantik
