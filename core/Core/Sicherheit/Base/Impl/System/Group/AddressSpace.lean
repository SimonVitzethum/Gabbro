module

public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Base.External
public import Core.Sicherheit.Ref.Properties2

/-
  Address space rules: `map`, `unmap`, `protect`, `flush`. A map is a `Ref.alloc`, an unmap is a
  `Ref.free`, and a flush is recorded as an SC `Ref.access` at the space base; the flush event is
  exactly what a later `map` at the same base checks in `ReusableAt`, which enforces the
  flush-before-reuse obligation. `protect` has no counterpart in `Ref.Step` (rights are absent from
  `Ref.State` and `Shared`): its success is a silent step and the needed reference extension is
  reported to the lead. No construct in this group consumes an outside answer, so all of them keep
  a success channel and an error channel and none can halt.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

/-- The parameters of a map step. `space` names the address space; its number is carried by the
    rule because `Shared` has no address-space field yet. -/
structure MapReq where
  c : Ref.Ctx
  space : Nat
  base : Nat
  size : Nat
  label : Ref.Label
  dur : Nat

def mapOk (s : BaseSystem) (p : MapReq) : Prop :=
  Active s p.c ∧ ReusableAt s p.base p.size

def mapStep (p : MapReq) : Ref.Step :=
  Ref.Step.alloc p.c p.base p.size p.label .data 0 p.dur

def mapRule : GroupRule := fun s e t =>
  ∃ p : MapReq, ruleFrom (fun u => mapOk u p) (some (mapStep p))
    (fun u => applyStep u (mapStep p)) ErrorKind.accessWithoutHandle s e t

theorem map_memorySafe (s : BaseSystem) (p : MapReq) (h : mapOk s p) :
    Ref.memorySafeAt s.toRef (mapStep p) := by
  rcases p with ⟨c, space, base, size, label, dur⟩
  simp only [mapOk, Active, ReusableAt, FreeAt, BaseSystem.toRef, mapStep, Ref.memorySafeAt] at h ⊢
  exact h.2.1

theorem map_guarantees (s : BaseSystem) (p : MapReq) (h : mapOk s p) :
    RefGuarantees s.toRef (mapStep p) := by
  rcases p with ⟨c, space, base, size, label, dur⟩
  simp only [mapStep]
  exact allocGuarantees s.toRef c base size label dur
    (map_memorySafe s ⟨c, space, base, size, label, dur⟩ h)

def mapCase : Prop := StepRuleCase mapOk mapStep mapRule

theorem map_case : mapCase := by
  exact stepRule_case (fun p s h => map_guarantees s p h) (fun _ _ _ => Iff.rfl)

def mapErrorIff : Prop := RuleErrorIff mapOk ErrorKind.accessWithoutHandle mapRule

theorem map_errorIff : mapErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def mapFrame : Prop := RuleFrame mapRule

theorem map_frame : mapFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The parameters of an unmap step. -/
structure UnmapReq where
  c : Ref.Ctx
  base : Nat
  via : Ref.Cap
  dur : Nat

def unmapOk (s : BaseSystem) (p : UnmapReq) : Prop :=
  Active s p.c ∧ Ref.Usable s.toRef p.c p.via ∧ p.via.write = true ∧ p.via.loc = p.base

def unmapStep (p : UnmapReq) : Ref.Step :=
  Ref.Step.free p.c p.via p.dur

def unmapRule : GroupRule := fun s e t =>
  ∃ p : UnmapReq, ruleFrom (fun u => unmapOk u p) (some (unmapStep p))
    (fun u => applyStep u (unmapStep p)) ErrorKind.releaseOfFreedOrForeign s e t

theorem unmap_memorySafe (s : BaseSystem) (p : UnmapReq) (h : unmapOk s p) :
    Ref.memorySafeAt s.toRef (unmapStep p) := by
  rcases p with ⟨c, base, via, dur⟩
  simp only [unmapOk, Active, BaseSystem.toRef, unmapStep, Ref.memorySafeAt] at h ⊢
  exact ⟨h.2.1, h.2.2.1⟩

theorem unmap_guarantees (s : BaseSystem) (p : UnmapReq) (h : unmapOk s p) :
    RefGuarantees s.toRef (unmapStep p) := by
  rcases p with ⟨c, base, via, dur⟩
  simp only [unmapStep]
  exact freeGuarantees s.toRef c via dur
    (unmap_memorySafe s ⟨c, base, via, dur⟩ h)

def unmapCase : Prop := StepRuleCase unmapOk unmapStep unmapRule

theorem unmap_case : unmapCase := by
  exact stepRule_case (fun p s h => unmap_guarantees s p h) (fun _ _ _ => Iff.rfl)

def unmapErrorIff : Prop := RuleErrorIff unmapOk ErrorKind.releaseOfFreedOrForeign unmapRule

theorem unmap_errorIff : unmapErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def unmapFrame : Prop := RuleFrame unmapRule

theorem unmap_frame : unmapFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The bit of one checked protection right in the rights set of a handle. -/
def rightBit : BRight → Nat
  | .read => 1
  | .write => 2
  | .execute => 4

/-- The rights set carried by a `Ref.Step.protect`. -/
def rightsNat : List BRight → Nat
  | [] => 0
  | r :: rs => rightBit r + rightsNat rs

structure ProtectReq where
  c : Ref.Ctx
  base : Nat
  via : Ref.Cap
  rights : List BRight

/-- A protect needs a usable handle and must only shrink its rights: the encoded rights must already
    be contained in the rights of the held handle of the same generation. -/
def protectOk (s : BaseSystem) (p : ProtectReq) : Prop :=
  Active s p.c ∧ Ref.Usable s.toRef p.c p.via ∧ p.via.loc = p.base ∧
    ∃ old ∈ s.toRef.held p.c, old.loc = p.via.loc ∧ old.gen = p.via.gen ∧
      Nat.land (rightsNat p.rights) old.rights = rightsNat p.rights

/-- The reference step of a protect. -/
def protectStep (p : ProtectReq) : Ref.Step :=
  Ref.Step.protect p.c p.via (rightsNat p.rights)

def protectRule : GroupRule := fun s e t =>
  ∃ p : ProtectReq, ruleFrom (fun u => protectOk u p) (some (protectStep p))
    (fun u => applyStep u (protectStep p)) ErrorKind.accessWithoutHandle s e t

/-- The shrink premise implies the reference rights guarantee. -/
theorem protect_rights (s : BaseSystem) (p : ProtectReq) (h : protectOk s p) :
    Ref.rightsOnlyShrinkAt s.toRef (protectStep p) := by
  rcases h with ⟨_, _, _, old, hold, hloc, hgen, hshrink⟩
  simp only [protectStep, Ref.rightsOnlyShrinkAt]
  exact ⟨old, hold, hloc, hgen, hshrink⟩

theorem protect_guarantees (s : BaseSystem) (p : ProtectReq) (h : protectOk s p) :
    RefGuarantees s.toRef (protectStep p) := by
  simp only [protectStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
    Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self, and_true]
  exact h.2.1

def protectCase : Prop := StepRuleCase protectOk protectStep protectRule

theorem protect_case : protectCase := by
  exact stepRule_case (fun p s h => by
    simp only [protectStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt, Ref.leakFreeAt,
      Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt, and_self, and_true]
    exact h.2.1)
    (fun _ _ _ => Iff.rfl)

/-- The rights guarantee of a successful protect follows from its premises. -/
def ProtectRightsAussage : Prop :=
  ∀ s e t, protectRule s e t →
    (∃ p : ProtectReq, protectOk s p ∧ Ref.rightsOnlyShrinkAt s.toRef (protectStep p)) ∨
    (e = some (.error ErrorKind.accessWithoutHandle) ∧ t = s)

theorem protect_rights_aussage : ProtectRightsAussage := by
  intro s e t hr
  rcases hr with ⟨p, hp | hp⟩
  · exact Or.inl ⟨p, hp.1, protect_rights s p hp.1⟩
  · exact Or.inr ⟨hp.2.1, hp.2.2⟩

def protectErrorIff : Prop := RuleErrorIff protectOk ErrorKind.accessWithoutHandle protectRule

theorem protect_errorIff : protectErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def protectFrame : Prop := RuleFrame protectRule

theorem protect_frame : protectFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The protect premises are jointly satisfiable: a live context with a held handle and no added
    rights. -/
theorem protect_erfuellbar : ∃ (s : BaseSystem) (p : ProtectReq), protectOk s p := by
  let cell : Ref.Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
  let cap : Ref.Cap := { loc := 10, gen := 0, write := true }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        cells := fun b => if b = 10 then some cell else none
        held := fun c => if c = 0 then [cap] else [] } }
  refine ⟨s, ⟨0, 10, cap, []⟩, ?_⟩
  refine ⟨?_, ?_, rfl, ?_⟩
  · refine ⟨?_, ?_⟩
    · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
      rw [if_pos rfl]
      exact Option.some_ne_none c0
    · rfl
  · refine ⟨?_, ?_⟩
    · simp only [s, BaseSystem.toRef, cap, if_pos, List.mem_singleton]
    · refine ⟨cell, ?_, ?_, ?_⟩
      · simp only [s, BaseSystem.toRef, cap, if_pos]
      · simp only [cell]
      · simp only [cap, cell]
  · refine ⟨cap, ?_, rfl, rfl, ?_⟩
    · simp only [s, BaseSystem.toRef, cap, if_pos, List.mem_singleton]
    · simp only [rightsNat, cap]; rfl

/-- The parameters of a flush step. -/
structure FlushReq where
  c : Ref.Ctx
  base : Nat
  via : Ref.Cap
  dur : Nat

def flushOk (s : BaseSystem) (p : FlushReq) : Prop :=
  Active s p.c ∧ Ref.Usable s.toRef p.c p.via ∧ p.via.loc = p.base ∧
    (∀ cell, s.shared.cells p.base = some cell → 0 < cell.size ∧ cell.kind ≠ .key)

def flushStep (p : FlushReq) : Ref.Step :=
  Ref.Step.access p.c p.via (flushEvent p.c p.base) none p.dur

def flushRule : GroupRule := fun s e t =>
  ∃ p : FlushReq, ruleFrom (fun u => flushOk u p) (some (flushStep p))
    (fun u => applyStep u (flushStep p)) ErrorKind.accessWithoutHandle s e t

theorem flush_memorySafe (s : BaseSystem) (p : FlushReq) (h : flushOk s p) :
    Ref.memorySafeAt s.toRef (flushStep p) := by
  rcases p with ⟨c, base, via, dur⟩
  simp only [flushOk, Active, BaseSystem.toRef, flushStep, flushEvent,
    Ref.memorySafeAt, Ref.AccessKind.writes] at h ⊢
  rcases h with ⟨_, husable, hloc, hcellProp⟩
  change via.loc = base at hloc
  subst base
  change ∀ cell, s.shared.cells via.loc = some cell → 0 < cell.size ∧ cell.kind ≠ .key at hcellProp
  rcases husable with ⟨hheld, hex⟩
  rcases hex with ⟨cell, hcell, hstate, hgen⟩
  have hsize : 0 < cell.size := (hcellProp cell hcell).1
  refine ⟨⟨hheld, cell, hcell, hstate, hgen⟩, ?_⟩
  refine ⟨cell, hcell, le_rfl, ?_, ?_⟩
  · exact Nat.lt_add_of_pos_right hsize
  · intro hw
    change false = true at hw
    cases hw

theorem flush_guarantees (s : BaseSystem) (p : FlushReq) (h : flushOk s p) :
    RefGuarantees s.toRef (flushStep p) := by
  rcases p with ⟨c, base, via, dur⟩
  simp only [flushStep]
  apply accessGuarantees
  · exact flush_memorySafe s ⟨c, base, via, dur⟩ h
  · intro cell' hcell'
    rcases h with ⟨_, _, hloc, hcellProp⟩
    change via.loc = base at hloc
    change ∀ cell, s.shared.cells base = some cell → 0 < cell.size ∧ cell.kind ≠ .key at hcellProp
    have hcellBase : s.shared.cells base = some cell' := by
      rw [← hloc]
      simpa only [BaseSystem.toRef] using hcell'
    exact (hcellProp cell' hcellBase).2

def flushCase : Prop := StepRuleCase flushOk flushStep flushRule

theorem flush_case : flushCase := by
  exact stepRule_case (fun p s h => flush_guarantees s p h) (fun _ _ _ => Iff.rfl)

def flushErrorIff : Prop := RuleErrorIff flushOk ErrorKind.accessWithoutHandle flushRule

theorem flush_errorIff : flushErrorIff := by
  exact stepRule_errorIff (fun _ _ _ => Iff.rfl)

def flushFrame : Prop := RuleFrame flushRule

theorem flush_frame : flushFrame := by
  exact stepRule_frame (fun _ _ _ => Iff.rfl)

/-- The flush is on record in the successor state, which is what the next map at the same base
    checks. This is the flush-before-reuse obligation made concrete over the recorded events. -/
theorem flush_records (s t : BaseSystem) (p : FlushReq)
    (ht : t = applyStep s (flushStep p)) : FlushedAt t p.base := by
  rw [ht]
  refine ⟨flushEvent p.c p.base, ?_, ?_, ?_⟩
  · simp only [applyStep, BaseSystem.toRef, Ref.Step.apply, State.charge, flushStep, flushEvent,
      List.mem_append, List.mem_singleton]
    exact Or.inr trivial
  · simp only [flushEvent]
  · simp only [flushEvent]

end Gabbro.Core.Base.Impl.Group
