module

public import Core.Trusted.Properties2
public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Proofs.Ref.Takeover
public import Core.Trusted.Proofs.Ref.Satisfiable.BaseCore

/-
  What a compromised device cannot do, on A and on B: it is taken over only after its start, its bus side creates
  and ends no cell and raises no shape label, and a declared device forces out no context that holds the durable
  cell. A driver whose buffer fills its pages without gaps stays memory safe whatever the bus side of a taken over
  attestation unit accesses.
-/

public section

namespace Gabbro.Core.Ref

theorem busSide_not_word (c : Ctx) : ¬ busSide c < 2 ^ 64 := by
  change ¬ (c + 2 ^ 64 : Nat) < 2 ^ 64
  omega

/-- A: the environment takes no device over that was not started. -/
theorem takeover_needs_start {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State} {c : Ctx}
    {shp : Label} (hs : s.started c = false) :
    ¬ OutsideStep decl hw conf faults crashes s (.preempt (busSide c) c shp) := fun h => by
  cases h.2.2.1.symm.trans hs

/-- A: no step of a bus side raises the shape label, changes a cell or charges a domain. -/
theorem busSide_shape {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State} {c : Ctx}
    {r : Step} (hns : hw.noSignals = true) (h : OutsideStep decl hw conf faults crashes s r)
    (hc : r.ctx = busSide c) :
    (r.apply s).shapeLab = s.shapeLab ∧ (r.apply s).cells = s.cells ∧ (r.apply s).archElapsed = s.archElapsed := by
  cases r with
  | preempt a b shp =>
    rcases h.2.2.2 with ⟨_, hn, _⟩ | ⟨_, _, h0⟩
    · cases hns.symm.trans hn
    · subst h0
      exact ⟨Nat.or_zero _, rfl, rfl⟩
  | alloc a b size label kind purpose dur layout exec shape =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h
    exact absurd (hc ▸ hlt.1) (busSide_not_word c)
  | allocFresh a b size label kind purpose dur layout exec shape content =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h
    exact absurd (hc ▸ hlt.1) (busSide_not_word c)
  | grant a d cap au shp => exact absurd (hc ▸ h.2.2.2.2.2) (busSide_not_word c)
  | share a d cap shp => exact absurd (hc ▸ h.2.2.2.2) (busSide_not_word c)
  | crash => exact absurd hc.symm (busSide_ne_zero c)
  | crashWarm => exact absurd hc.symm (busSide_ne_zero c)
  | _ => first | exact ⟨rfl, rfl, rfl⟩ | exact h.elim

/-- A: a declared device, such as a virtual machine's unit, forces out no context that holds the durable cell. -/
theorem preempt_durable_refused {decl : Decl} {hw : Hw} {s : State} {d c' : Ctx} {cap : Cap} {cell : Cell}
    {b n : Nat} {shp : Label} (hprog : decl.outside d = false) (hdev : decl.device d = true) (hu : Usable s c' cap)
    (hcell : s.cells cap.loc = some cell) (hdur : s.durRegion = some (b, n))
    (hin : cap.loc < b + n ∧ b < cap.loc + cell.size) : ¬ outsideClearAt decl hw s (.preempt d c' shp) := fun h => by
  rcases ((h.2.2 hprog cap hu (Or.inr hdev)).2.2.2 cell hcell).2.2 b n hdur with h1 | h1
  · exact Nat.not_lt.mpr h1 hin.2
  · exact Nat.not_lt.mpr h1 hin.1

/-- B: an event that takes a device over lies after a start of the device. -/
theorem takeover_needs_startB {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance : Ctx → Nat}
    {dom0 : Ctx → Nat} {t0 : Ctx → Axiomatic.TCtl} {img ua0 : Nat → Nat} {x : Axiomatic.Execution} {c : Ctx} {i : Nat}
    {hs : List Axiomatic.Handle} {shp : Nat}
    (hx : Axiomatic.ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hbus : outside (busSide c) = true) (hev : x.event i = some (.preempt (busSide c) c hs shp)) :
    x.StartedAt c i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hper, _⟩ := hx
  obtain ⟨evs, ⟨hevOf, -, -⟩, -, hout⟩ := hper (busSide c)
  rcases hout hbus _ (hevOf i _ hev (Or.inl ⟨rfl, rfl⟩)) with
    (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | h | h | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ |
     ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _, hst, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h
  exact hst

/-- B: no event of a bus side raises the shape label or changes a cell. -/
theorem busSide_shapeB {code : Code} {hw : Hw} {outside device : Ctx → Bool} {clearance : Ctx → Nat}
    {dom0 : Ctx → Nat} {t0 : Ctx → Axiomatic.TCtl} {img ua0 : Nat → Nat} {x : Axiomatic.Execution} {c : Ctx} {i : Nat}
    {e : Axiomatic.Ev} (hx : Axiomatic.ExecutionOfFrom code hw outside device clearance dom0 t0 img ua0 x)
    (hns : hw.noSignals = true) (hbus : outside (busSide c) = true) (hev : x.event i = some e)
    (hctx : e.ctx = busSide c) (hhw : e.ofHw = false) :
    x.shapeAt (i + 1) = x.shapeAt i ∧ x.cellsAt (i + 1) = x.cellsAt i := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hper, _⟩ := hx
  obtain ⟨evs, ⟨hevOf, -, -⟩, -, hout⟩ := hper (busSide c)
  rcases hout hbus _ (hevOf i _ hev (Or.inl ⟨hctx, hhw⟩)) with
    (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | h | h | ⟨_, _, _, _, _, _, _, _, h, _, _, _, _, _, _, _, _, _, hlt⟩ |
     ⟨_, _, _, _, _, _, _, _, _, h, _, hlt, _⟩ | ⟨_, _, _, h, _, _, _, _, hlt⟩ | ⟨_, _, _, h, _, _, _, _, hlt⟩ |
     ⟨_, _, _, h, _, _, _, hor⟩ | ⟨_, _, h⟩ | ⟨_, h⟩)
  case inr.inr.inr.inl => subst h; cases hhw
  case inr.inr.inr.inr.inl => subst h; cases hhw
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    subst h
    rcases hor with ⟨hn, _⟩ | ⟨_, _, h0⟩
    · cases hns.symm.trans hn
    · subst h0
      exact ⟨by rw [Axiomatic.Execution.shapeAt, hev]; exact Nat.or_zero _,
        by funext b; rw [Axiomatic.Execution.cellsAt, hev]; rfl⟩
  all_goals first | exact absurd hlt (busSide_not_word c) | exact absurd hlt.1 (busSide_not_word c) |
    (subst h; exact ⟨by rw [Axiomatic.Execution.shapeAt, hev],
    by funext b; rw [Axiomatic.Execution.cellsAt, hev]; rfl⟩)

/-- B: a declared device, such as a virtual machine's unit, forces out no context that holds the durable cell. -/
theorem preempt_durable_refusedB {x : Axiomatic.Execution} {hw : Hw} {outside device : Ctx → Bool}
    {clearance : Ctx → Nat} {level : Nat → Nat} {d c' : Ctx} {i a z size owner l purpose b n shp : Nat}
    {k : Axiomatic.CellKind} {h : Axiomatic.Handle} {hs : List Axiomatic.Handle}
    (hprog : outside d = false) (hdev : device d = true) (hev : x.event i = some (.preempt d c' hs shp)) (hm : h ∈ hs)
    (hlive : x.cellsAt i h.base = some (z, h.gen, .live)) (hcr : x.Created a h.base size h.gen owner l k purpose)
    (hdur : x.durRegion = some (b, n)) (hin : h.base < b + n ∧ b < h.base + size) :
    ¬ Axiomatic.OutsideCleared x hw outside clearance device level := fun ho => by
  rcases ((ho.1 i d d h (Or.inr (Or.inr ⟨rfl, c', hs, shp, z, hev, hm, hlive⟩)) hprog
    (Or.inr hdev)).2.2.2 a size owner l k purpose hcr).2.2 b n hdur with h1 | h1
  · exact Nat.not_lt.mpr h1 hin.2
  · exact Nat.not_lt.mpr h1 hin.1

/-- Every access a confined outside party can make through a handle whose cell is live, fills its pages and has a layout
    without gaps is memory safe. -/
theorem busAccess_memorySafe {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State} {c : Ctx}
    {cap : Cap} {ev : Event} {a : Option Msg} {dur : Nat} {cell : Cell}
    (h : OutsideStep decl hw conf faults crashes s (.access c cap ev a dur)) (hconf : conf c = true)
    (hcache : ∀ sz, (c, cap.loc, cap.gen, sz) ∉ s.devCache) (hcell : s.cells cap.loc = some cell)
    (hlive : cell.state = .live) (hpos : 0 < hw.pageWords) (hbase : cap.loc % hw.pageWords = 0)
    (hsize : cell.size % hw.pageWords = 0) (hfull : ∀ o, o < cell.size → cell.layout o ≠ none)
    (hlay : LayoutOk cell.size cell.layout) (hexec : cell.exec = false) (hword : cap.loc + cell.size ≤ 2 ^ 64)
    (hal : s.aliases = []) : memorySafeAt s (.access c cap ev a dur) := by
  obtain ⟨_, _, hreach, _, hkind, _, _, _, hpt, ⟨_, hx⟩, _⟩ := h
  rcases hreach hconf with ⟨hheld, hw', ⟨_, cell', hcell', hgen, _, hpage, hslot⟩ | ⟨_, sz, hsz, _⟩⟩ | ⟨_, _, sz, hsz, _⟩
  · cases hcell.symm.trans hcell'
    obtain ⟨h1, h2⟩ := hpage
    have hb : cap.loc / hw.pageWords * hw.pageWords = cap.loc := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hbase)
    have he : (cap.loc + cell.size + hw.pageWords - 1) / hw.pageWords * hw.pageWords = cap.loc + cell.size := by
      obtain ⟨p, hp⟩ := Nat.dvd_add (Nat.dvd_of_mod_eq_zero hbase) (Nat.dvd_of_mod_eq_zero hsize)
      rw [hp, show hw.pageWords * p + hw.pageWords - 1 = (hw.pageWords - 1) + hw.pageWords * p by omega,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega), Nat.zero_add, Nat.mul_comm]
    rw [hb] at h1
    rw [he] at h2
    have hoff : ev.loc - cap.loc < cell.size := Nat.sub_lt_left_of_lt_add h1 h2
    have hs := (hslot h1 h2).resolve_left (hfull _ hoff)
    refine ⟨⟨hheld, cell, hcell, hlive, hgen⟩, Nat.lt_of_lt_of_le h2 hword, cell, hcell, h1, h2, fun hwr => hw' ?_, hs, fun _ => hexec,
      (hlay _ _ _ hoff hs).2, fun _ _ _ hm => ?_, hpt ▸ Bytes.ok_whole⟩
    · rcases hkind with hk | hk
      · exact hk
      · rw [hk, hx] at hwr
        rcases hwr with hwr | hwr <;> cases hwr
    · rw [hal] at hm
      cases hm
  · exact absurd hsz (hcache sz)
  · exact absurd hsz (hcache sz)

/-- Hardware with pages of 512 words. -/
def widePageHw : Hw := { unitPageHw with pageWords := 512 }

/-- The driver `0` starts an attestation unit `1` and shares one page with it, the unit creates its key, and is taken
    over. -/
def tpmTakeover : Run :=
  [.alloc 0 0 512 0 .data 0 0 (rawLayout 512) false 0, .spawn 0 1 0, .share 0 1 (capAt 0) 0,
   .alloc 1 1024 1 0 .key 7 0 (rawLayout 1) false 0, .preempt (busSide 1) 1 0]

theorem rawLayout_ok (size : Nat) : LayoutOk size (rawLayout size) := fun off ty w ho h => by
  unfold rawLayout at h
  rw [if_pos ho] at h
  cases h
  omega

theorem tpmTakeover_safe : MemorySafe (State.empty fun _ => 0) tpmTakeover := by
  refine allSteps_step ⟨fun b cell h => (by cases h), fun cell h => (by cases h), fun h => (by cases h), by omega,
    by omega, rawLayout_ok 512, fun b n h => (by cases h)⟩ (allSteps_step trivial (allSteps_step
      ⟨List.mem_cons_self, _, rfl, rfl, rfl⟩ (allSteps_step ⟨fun b cell h _ => ?_, fun cell h => (by cases h),
        fun h => (by cases h), by omega, by omega, rawLayout_ok 1, fun b n h => (by cases h)⟩
        (allSteps_step trivial (allSteps_done _)))))
  by_cases hb : b = 0
  · subst hb
    cases h
    exact Or.inl (by change (0 : Nat) + 512 ≤ 1024; omega)
  · change (if b = 0 then _ else none) = some cell at h
    rw [if_neg hb] at h
    cases h

/-- Whatever the bus side of the taken over unit accesses, the run stays memory safe: it reaches the page of the driver
    and nothing else, not the key either. -/
theorem tpmTakeover_access_safe {decl : Decl} {conf : Ctx → Bool} {faults crashes : Bool} {cap : Cap} {ev : Event}
    {a : Option Msg} {dur : Nat} (hconf : conf (busSide 1) = true)
    (h : OutsideStep decl widePageHw conf faults crashes ((State.empty fun _ => 0).after tpmTakeover)
      (.access (busSide 1) cap ev a dur)) :
    MemorySafe (State.empty fun _ => 0) (tpmTakeover ++ [.access (busSide 1) cap ev a dur]) := by
  have hcache : ((State.empty fun _ => 0).after tpmTakeover).devCache = [] := rfl
  have hno : ∀ sz, (busSide 1, cap.loc, cap.gen, sz) ∉ ((State.empty fun _ => 0).after tpmTakeover).devCache := by
    intro sz hm
    rw [hcache] at hm
    cases hm
  have hheld : ((State.empty fun _ => 0).after tpmTakeover).held (busSide 1) = [capAt 1024, capAt 0] := rfl
  have hacc : memorySafeAt ((State.empty fun _ => 0).after tpmTakeover) (.access (busSide 1) cap ev a dur) := by
    rcases h.2.2.1 hconf with ⟨hm, _, ⟨_, cell, hcell, _, hk, _⟩ | ⟨_, sz, hsz, _⟩⟩ | ⟨_, _, sz, hsz, _⟩
    · rw [hheld] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · cases hcell
        exact absurd rfl hk
      · obtain rfl := List.mem_singleton.mp hm
        exact busAccess_memorySafe (cell := _) h hconf hno rfl rfl (by change 0 < 512; omega) rfl rfl
          (fun o ho hn => by
            change (if o < 512 then some (0, 1) else none) = none at hn
            rw [if_pos ho] at hn
            cases hn) (rawLayout_ok 512) rfl (by change (0 : Nat) + 512 ≤ 2 ^ 64; omega) rfl
    · exact absurd hsz (hno sz)
    · exact absurd hsz (hno sz)
  intro k st hk
  rcases Nat.lt_or_ge k tpmTakeover.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hk
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
    exact tpmTakeover_safe k st hk
  · rw [List.getElem?_append_right hge] at hk
    have hk0 : k - tpmTakeover.length = 0 := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      rw [List.length_singleton] at this
      omega
    rw [hk0] at hk
    cases hk
    have : k = tpmTakeover.length := by omega
    subst this
    rw [List.take_left]
    exact hacc

end Gabbro.Core.Ref
