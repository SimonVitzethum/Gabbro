module

public import Core.Ast.LowLevel.Exec.SeparateImages.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SeparateImages

open Gabbro.Core.Text
open Gabbro.Core.Ast.LowLevel.ModuleLoad
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Katalog

theorem sepPrint : SepPrintAussage :=
  fun _ tree => separateTree_production_print tree

theorem sepElaborate : SepElaborateAussage := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩
  intro sigs kind name sig helab
  simp only [elaborateSeparateMember] at helab
  cases hfind : sigs.find? (fun entry => entry.1.val == name.val) with
  | none =>
    simp only [hfind, Option.map_none] at helab
    cases helab
  | some entry =>
    simp only [hfind, Option.map_some] at helab
    cases helab
    exact ⟨rfl, rfl, entry.2, rfl, by simp only [hfind, Option.map_some]⟩

theorem sepAssign : SepAssignAussage := by
  intro prog h
  simp only [assignOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

theorem sepCrossCall_exists :
    ∀ prog caller callee viaIface, callAcrossOk prog caller callee viaIface = true →
      ∃ callerImage calleeImage, prog.imageOf caller = some callerImage ∧
        prog.imageOf callee = some calleeImage ∧
        (callerImage.val = calleeImage.val ∨
          ∃ ifaceName, viaIface = some ifaceName ∧
            (prog.images.find? (fun image => image.name.val == calleeImage.val)).map
              (fun image => image.iface.map (fun entry => entry.val)) =
              some (some ifaceName.val)) := by
  intro prog caller callee viaIface h
  simp only [callAcrossOk] at h
  cases hcaller : prog.imageOf caller with
  | none =>
    simp only [hcaller] at h
    cases h
  | some callerImage =>
    cases hcallee : prog.imageOf callee with
    | none =>
      simp only [hcaller, hcallee] at h
      cases h
    | some calleeImage =>
      simp only [hcaller, hcallee] at h
      cases heq : callerImage.val == calleeImage.val with
      | true =>
        exact ⟨callerImage, calleeImage, hcaller, hcallee, Or.inl (beq_iff_eq.mp heq)⟩
      | false =>
        simp only [heq, Bool.false_eq_true, reduceIte] at h
        cases hvia : viaIface with
        | none =>
          simp only [hvia] at h
          cases h
        | some ifaceName =>
          simp only [hvia] at h
          cases hfind : prog.images.find? (fun image => image.name.val == calleeImage.val) with
          | none =>
            simp only [hfind] at h
            cases h
          | some calleeEntry =>
            simp only [hfind, Option.map_some] at h
            obtain ⟨hiface, _⟩ := Bool.and_eq_true.mp h
            refine ⟨callerImage, calleeImage, hcaller, hcallee, Or.inr ⟨ifaceName, hvia, ?_⟩⟩
            simp only [hfind, Option.map_some, beq_iff_eq.mp hiface]

theorem sepCrossCall_same :
    ∀ prog caller callee, callAcrossOk prog caller callee none = true →
      (prog.imageOf caller).map (fun image => image.val) =
        (prog.imageOf callee).map (fun image => image.val) := by
  intro prog caller callee h
  obtain ⟨callerImage, calleeImage, hcaller, hcallee, hor⟩ :=
    sepCrossCall_exists prog caller callee none h
  rcases hor with heq | ⟨ifaceName, hvia, _⟩
  · simp only [hcaller, hcallee, heq]
  · cases hvia

theorem sepCrossCall : SepCrossCallAussage :=
  ⟨sepCrossCall_exists, sepCrossCall_same⟩

theorem sepImplements : SepImplementsAussage := by
  refine ⟨?_, ?_⟩
  · intro image iface h required hmem
    simp only [implementsOk, List.all_eq_true] at h
    have hreq := h required hmem
    simp only [List.any_eq_true] at hreq
    obtain ⟨member, hmem, hcond⟩ := hreq
    obtain ⟨hab, hsig⟩ := Bool.and_eq_true.mp hcond
    obtain ⟨hname, hkind⟩ := Bool.and_eq_true.mp hab
    refine ⟨member, hmem, beq_iff_eq.mp hname, decide_eq_true_eq.mp hkind,
      decide_eq_true_eq.mp hsig⟩
  · intro image iface required hmem hall h
    have hany : image.members.any (fun member =>
        member.name.val == required.name.val &&
          decide (member.kind = required.kind) &&
            decide (member.sig = required.sig)) = false := by
      rw [List.any_eq_false]
      intro member hmem'
      have h1 := (List.all_eq_true.mp hall) member hmem'
      simp only [Bool.not_eq_true'] at h1
      intro htrue
      rw [h1] at htrue
      cases htrue
    simp only [implementsOk, List.all_eq_false]
    exact ⟨required, hmem, by intro htrue; rw [hany] at htrue; cases htrue⟩

theorem sepFamilies : SepFamiliesAussage := by
  refine ⟨?_, ?_⟩
  · intro image h
    cases hfmt : image.format with
    | elf =>
      simp only [familiesOk, hfmt] at h
      cases hfams : image.families with
      | nil =>
        refine ⟨fun _ => hfams, fun hcon => ?_, fun hcon => ?_⟩ <;>
          (exfalso; exact absurd hcon (by simp only [hfmt, reduceCtorEq]))
      | cons _ _ =>
        simp only [hfams, List.isEmpty_cons] at h
        cases h
    | modul =>
      simp only [familiesOk, hfmt] at h
      cases hfams : image.families with
      | nil =>
        refine ⟨fun hcon => ?_, fun _ => hfams, fun hcon => ?_⟩ <;>
          (exfalso; exact absurd hcon (by simp only [hfmt, reduceCtorEq]))
      | cons _ _ =>
        simp only [hfams, List.isEmpty_cons] at h
        cases h
    | accel =>
      simp only [familiesOk, hfmt] at h
      obtain ⟨hrest, hmma⟩ := Bool.and_eq_true.mp h
      obtain ⟨hnonempty, hdoc⟩ := Bool.and_eq_true.mp hrest
      have hne : image.families ≠ [] :=
        List.isEmpty_eq_false_iff.mp (Bool.not_eq_true'.mp hnonempty)
      refine ⟨fun hcon => absurd hcon (by simp only [hfmt, reduceCtorEq]),
        fun hcon => absurd hcon (by simp only [hfmt, reduceCtorEq]),
        fun _ => ⟨hne, ?_, ?_⟩⟩
      · intro family hmem
        exact (List.all_eq_true.mp hdoc) family hmem
      · intro required hreq family hfam
        have h1 := (List.all_eq_true.mp hmma) required hreq
        exact (List.all_eq_true.mp h1) family hfam
  · intro image hfmt hfams
    simp only [familiesOk, hfmt, hfams, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      List.all_cons, List.all_nil, RenderFamily.documented, Bool.false_and]

theorem sepLoadFor : SepLoadForAussage := by
  intro exec row provided space region image declared family h
  simp only [loadForOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h6, hspace⟩ := h
  obtain ⟨h5, hexec⟩ := h6
  obtain ⟨h4, hnoalias⟩ := h5
  obtain ⟨h3, hdesc⟩ := h4
  obtain ⟨h2, hfmt⟩ := h3
  obtain ⟨hdoc, hprov⟩ := h2
  exact ⟨hdoc, hprov, hfmt, beq_iff_eq.mp hdesc, hnoalias, hexec, hspace⟩

theorem sepExtract : SepExtractAussage := by
  refine ⟨?_, ?_⟩
  · intro ifaces ifaceName member sig h
    simp only [extractSig] at h
    cases hfind : ifaces.find? (fun iface => iface.name.val == ifaceName.val) with
    | none =>
      simp only [hfind, Option.bind_none] at h
      cases h
    | some iface =>
      simp only [hfind, Option.bind_some] at h
      cases hmem : iface.members.find? (fun entry =>
          entry.name.val == member.val && decide (entry.kind = .kernel)) with
      | none =>
        simp only [hmem, Option.map_none] at h
        cases h
      | some entry =>
        simp only [hmem, Option.map_some] at h
        cases h
        obtain ⟨hname, hkind⟩ := Bool.and_eq_true.mp
          (List.find?_some (p := fun entry : SepMemberSig =>
            entry.name.val == member.val && decide (entry.kind = .kernel)) hmem)
        refine ⟨iface, List.mem_of_find?_eq_some hfind, beq_iff_eq.mp
          (List.find?_some (p := fun iface : SepInterface =>
            iface.name.val == ifaceName.val) hfind), entry,
          List.mem_of_find?_eq_some hmem, beq_iff_eq.mp hname,
          decide_eq_true_eq.mp hkind, rfl⟩
  · intro ifaces ifaceName member h
    simp only [extractOk, Option.isSome_some] at h
    cases he : extractSig ifaces ifaceName member with
    | none =>
      simp only [he, Option.isSome_none] at h
      cases h
    | some sig =>
      exact ⟨sig, he⟩

theorem sepDispatchSig : SepDispatchSigAussage := by
  intro dispatch slots argSigs exec retired device code args h
  simp only [sepDispatchChecks, Bool.and_eq_true] at h
  obtain ⟨hadm, hrest⟩ := h
  refine ⟨hadm, ?_⟩
  cases hslot : slotOf slots code with
  | none =>
    simp only [hslot] at hrest
    cases hrest
  | some slot =>
    cases harg : argSigOf argSigs args with
    | none =>
      simp only [hslot, harg] at hrest
      cases hrest
    | some asig =>
      simp only [hslot, harg] at hrest
      cases hcode : dispatch.codes[code]? with
      | none =>
        simp only [hcode] at hrest
        cases hrest
      | some codeValue =>
        cases hargs : dispatch.argumentRecords[args]? with
        | none =>
          simp only [hcode, hargs] at hrest
          cases hrest
        | some argsValue =>
          simp only [hcode, hargs] at hrest
          obtain ⟨hrest4, hnoalias⟩ := Bool.and_eq_true.mp hrest
          obtain ⟨hrest3, hlive⟩ := Bool.and_eq_true.mp hrest4
          obtain ⟨hrest2, hsig⟩ := Bool.and_eq_true.mp hrest3
          obtain ⟨hslotk, hkern⟩ := Bool.and_eq_true.mp hrest2
          refine ⟨slot, asig, codeValue, argsValue, hslot, harg, hcode, hargs,
            beq_iff_eq.mp hslotk, beq_iff_eq.mp hkern,
            decide_eq_true_eq.mp hsig, hlive,
            decide_eq_true_eq.mp hnoalias⟩

theorem sepOriginInterchange : SepOriginInterchangeAussage := by
  intro dispatch slots1 slots2 argSigs exec retired device code args slot1 slot2
    hs1 hs2 hkernel hsig hregion hlive1 hlive2
  simp only [sepDispatchChecks, hs1, hs2]
  cases hcode : dispatch.codes[code]? with
  | none => rfl
  | some codeValue =>
    cases hargs : dispatch.argumentRecords[args]? with
    | none => rfl
    | some argsValue =>
      simp only [hkernel, hsig, hregion, hlive1, hlive2]

theorem sepRetire : SepRetireAussage := by
  intro modules mod pending h
  simp only [retireReady, Bool.and_eq_true] at h
  exact h

theorem sepUpdateOk : SepUpdateOkAussage := by
  intro modules mod pending region image declared row slot retired h
  simp only [updateOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h5, hlive⟩ := h
  obtain ⟨h4, hregion⟩ := h5
  obtain ⟨h3, horigin⟩ := h4
  obtain ⟨h2, hexec⟩ := h3
  obtain ⟨hretire, hfmtdec⟩ := h2
  obtain ⟨hfmt, hdesc⟩ := Bool.and_eq_true.mp hfmtdec
  exact ⟨hretire, hfmt, beq_iff_eq.mp hdesc, hexec, horigin, hregion, hlive⟩

/-- A genuine load publishes: the format and descriptor gate decides the loaded branch. -/
theorem loadModule_loaded (s : ModuleState) (region : CodeRegion) (declared : Identifier)
    (image : ModuleImage) (executeOnly : Bool)
    (h : (image.formatOk region && image.descriptor.val == declared.val) = true) :
    ∃ successor handles, s.loadModule region declared image executeOnly =
      .loaded successor handles := by
  have hmod : s.loadModule region declared image executeOnly =
      .loaded ((s.publish region image executeOnly).1)
        ((s.publish region image executeOnly).2) := by
    simp only [ModuleState.loadModule, h, Bool.true_eq_false, Bool.false_eq_true, reduceIte]
  exact ⟨_, _, hmod⟩

/-- Revocation then publication publishes executable authority with the row's execute-only
    choice. -/
theorem makeExecutable_published (s : ExecutableState) (region : CodeRegion)
    (producer : CodeProducer) (row : CodePublicationRow) (cores : Identifier)
    (hrevoke : s.writableAlias region = none) (hrow : CodePublicationRow.publishes row = true) :
    s.makeExecutable (.produced producer region) row cores =
      .published ⟨region, true, CodePublicationRow.executeOnly row⟩ ⟨row, cores, row.steps⟩ := by
  cases hpub : CodePublicationRow.publishes row with
  | false =>
    simp only [hpub] at hrow
    cases hrow
  | true =>
    simp only [ExecutableState.makeExecutable, hrevoke, hpub, Bool.true_eq_false,
      Bool.false_eq_true, reduceIte]

/-- A retired module unloads: handles are back and the grace period is complete. -/
theorem unloadModule_unloaded (s : ModuleState) (id : Nat) (loaded : LoadedModule)
    (hmod : s.module id = some loaded) (hretire : s.canRetire id = true) :
    s.unloadModule id = .unloaded
      { s with modules := s.modules.filter (fun entry => entry.id != id),
        grace := s.grace.filter (fun entry => entry.module != id),
        revoked := ⟨loaded.authority.region, true⟩ :: s.revoked } := by
  simp only [ModuleState.unloadModule, hmod, hretire, Bool.true_eq_false,
    Bool.false_eq_true, reduceIte]

/-- A ready update swaps the code atomically: one new module with fresh handles. -/
theorem updateModule_updated (s : ModuleState) (id : Nat) (region : CodeRegion)
    (declared : Identifier) (image : ModuleImage) (old : LoadedModule)
    (hmod : s.module id = some old)
    (hcond : (s.canRetire id && image.formatOk region &&
      image.descriptor.val == declared.val && true) = true) :
    ∃ successor handles, s.updateModule id region declared image true true =
      .updated successor handles := by
  have hupd : s.updateModule id region declared image true true =
      .updated
        ({ s with modules := (s.modules.filter (fun entry => entry.id != id)) ++
            [{ id := id, image := image, authority := ⟨region, true, true⟩,
              handles := image.newHandles id s.nextId }],
          grace := s.grace.filter (fun entry => entry.module != id),
          outstanding := (s.outstanding.filter (fun handle => handle.module != id)) ++
            image.newHandles id s.nextId,
          revoked := ⟨old.authority.region, true⟩ :: s.revoked,
          nextId := s.nextId + image.entries.length })
        (image.newHandles id s.nextId) := by
    simp only [ModuleState.updateModule, hmod, hcond, Bool.true_eq_false,
      Bool.false_eq_true, reduceIte]
  exact ⟨_, _, hupd⟩

/-- An admitted packet is submitted by the shared dispatch machine. -/
theorem evaluateLaunch_submitted (s : AccelDispatchState) (device code args fence handler : Nat)
    (h : dispatchAdmissible s device code args = true) :
    ∃ entry next, evaluateLaunch s device code args fence handler =
      some (next, .submitted entry) := by
  refine ⟨⟨device, s.codes[code]?.getD ⟨0, 0⟩, s.argumentRecords[args]?.getD ⟨0, 0⟩,
    fence⟩, { s with pc := s.pc + 1,
      submitted := ⟨device, s.codes[code]?.getD ⟨0, 0⟩,
        s.argumentRecords[args]?.getD ⟨0, 0⟩, fence⟩ :: s.submitted }, ?_⟩
  simp only [evaluateLaunch, h, Bool.true_eq_false, Bool.false_eq_true, reduceIte]

end Gabbro.Core.Ast.LowLevel.SeparateImages
