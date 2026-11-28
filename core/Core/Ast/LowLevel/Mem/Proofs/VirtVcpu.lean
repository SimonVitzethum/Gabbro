module

public import Core.Ast.LowLevel.Mem.Proofs.VirtNewReach
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

theorem vmVcpuOrigin : VmVcpuOriginAussage := by
  intro form k scope tree vm id pc width resolved
  cases tree
  case vmVcpu name sid spc swidth =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    obtain ⟨index, found, equal⟩ := Option.map_eq_some_iff.mp resolved
    cases equal
    exact ⟨name, HEq.rfl, found⟩
  case vmNew =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    split at resolved <;>
      simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at resolved
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at resolved
    all_goals
      first
      | (split at resolved <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at resolved)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at resolved
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at resolved

theorem vmVcpuMeaning : VmVcpuMeaningAussage := by
  intro z s c vmId id pc width next evaluated
  change evaluateVmVcpu z s c vmId id pc width = some next at evaluated
  obtain ⟨vm, authorized, found, bits, entry, unique, rfl⟩ := evaluateVmVcpu_exact.mp evaluated
  refine ⟨vm, initialVcpu z id pc width, found, authorized, bits, entry, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · intro old member
    exact bne_iff_ne.mp (List.all_eq_true.mp unique old member)
  · exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp found).1

theorem memHead_append_of_some {z code s c op} (suffix : List MemInstruction)
    (head : memHead z code s c = some op) : memHead z (code ++ suffix) s c = some op := by
  obtain ⟨running, checked, selected⟩ := memHead_auswahl head
  rcases selected with ⟨context, source, fetched, dispatched⟩ | ⟨context, handler⟩
  · simp only [memHead, running, if_pos context, Option.bind_eq_bind,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp fetched).1,
      fetched, Option.bind_some, dispatched, checked, if_true]
  · obtain ⟨name, _, _, _, fetched, _⟩ := memHandlerHead_site handler
    have extended : memHandlerHead (code ++ suffix) s c = some op := by
      cases c <;> try cases handler
      simpa only [memHandlerHead, List.getElem?_append_left (List.getElem?_eq_some_iff.mp fetched).1]
        using handler
    simp only [memHead, running, if_neg context, Option.bind_eq_bind, extended,
      Option.bind_some, checked, if_true]

theorem vmVcpu_erfuellbar : VmVcpuJointAussage := by
  obtain ⟨k, h, unit, start, hw, originalScope, originalTree, _, tables, newVm, before, made,
    hardware, row, admitted, _, _, _, _, resolved, started, loaded, _, first, _, reached,
    headVm, evalVm, _, second, result⟩ := vmNew_erfuellbar true
  cases originalTree with
  | vmNew name clauses =>
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem] at resolved
    split at resolved
    · obtain ⟨guestSpace, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
      let create := MemInstruction.newGuestSpace tables
      let createVm := MemInstruction.vmNew guestSpace clauses
      let c := entryContext
      let z := k.plattform.ziel
      let host := some (MemVirtHost.ofUnit h unit)
      let old := memProgram k [create, createVm] host
      let initial := (I.startzustand old start).2
      let s := made.advance c before
      let scope : MemScope := { regionen := [], raeume := [], marken := [], vmNames := [name] }
      let op := MemInstruction.vmVcpu 0 0 65520 64
      let tree := MemTree.vmVcpu name 0 65520 64
      let E := memProgram k [create, createVm, op] host
      let config := VirtConfig.ofClauses z.physicalBits clauses
      obtain ⟨_, _, _, _, _, _, outcome⟩ := vmNewRun (start := start) hardware row reached headVm second
      have output : (s.lokal c).result = some (.vm 0) := result
      obtain ⟨appended, length⟩ :
          (s.lokal c).vms = (before.lokal c).vms ++ [{ space := guestSpace, config := config }] ∧
          (before.lokal c).vms.length = 0 := by
        rcases outcome with success | unsupported
        · exact ⟨success.2.1, MemResult.vm.inj (Option.some.inj (success.1.symm.trans output))⟩
        · cases Option.some.inj (output.symm.trans unsupported.1)
      let vm : MemVm := { space := guestSpace, config := config }
      have found : (s.lokal c).vms[0]? = some vm := by
        rw [appended, List.getElem?_append_right (Nat.le_of_eq length), length]
        rfl
      have authorized : MemFrame.virtCoreReady s c = true := by
        have prior : MemFrame.virtCoreReady before c = true :=
          MemInstruction.coreReady_of_evaluate evalVm
        change (s.lokal c).virtHost.any (fun (core, _) =>
          decide ((before.kerne core).laeuft = some c ∧ (before.kerne core).stufe = .hyper)) = true
        rw [show (s.lokal c).virtHost = (before.lokal c).virtHost from made.advance_virtHost c c before]
        exact prior
      let frame : MemFrame := { s.lokal c with
        vms := (s.lokal c).vms.set 0 { vm with vcpus := [initialVcpu z 0 65520 64] }
        result := some (.vcpu 0 0) }
      have evaluated : op.evaluate z s c = some frame :=
        evaluateVmVcpu_exact.mpr ⟨vm, authorized, found, rfl,
          by change 65520 < 2 ^ (64 : Nat); omega, rfl, rfl⟩
      obtain ⟨firstOp, intermediate, firstHead, firstEval, _, firstNext⟩ := memKontextSchrittGenau first
      have headShape : firstOp = create := by
        change (if (create.evaluate z initial c).isSome then some create else none) =
          some firstOp at firstHead
        split at firstHead
        · exact (Option.some.inj firstHead).symm
        · cases firstHead
      subst firstOp
      have firstHead' : E.system.kopf initial c = some create :=
        memHead_append_of_some (z := z) (code := [create, createVm]) (s := initial) (c := c) [op] firstHead
      have middleHead' : E.system.kopf before c = some createVm :=
        memHead_append_of_some (z := z) (code := [create, createVm]) (s := before) (c := c) [op] headVm
      have afterPc : (s.lokal c).pc = 2 := by
        simp only [s, MemFrame.advance, Function.update_self]
        rw [firstNext]
        simp only [create, MemInstruction.successor, MemInstruction.interior,
          MemFrame.advance, Function.update_self]
        rfl
      have live : s.status c = .laeuft := by
        rw [show s.status c = before.status c from rfl, firstNext]
        rfl
      have lastHead : E.system.kopf s c = some op := by
        change memHead z [create, createVm, op] s c = some op
        unfold memHead
        rw [live, if_pos rfl, afterPc]
        change (if (op.evaluate z s c).isSome then some op else none) = some op
        rw [evaluated]
        rfl
      have firstRule : create.step z c initial () [create.schrittPlan initial c] before :=
        ⟨intermediate, firstEval, rfl, firstNext⟩
      have vmRule : createVm.step z c before () [createVm.schrittPlan before c] s :=
        ⟨made, evalVm, rfl, rfl⟩
      have rule : op.step z c s () [op.schrittPlan s c] (frame.advance c s) :=
        ⟨frame, evaluated, rfl, rfl⟩
      have parsed := (memDruckKern .vmVcpu tree).2
      have elaborated : elaborateMemIn k scope tree = some op := by
        change (List.idxOf? name.val [name.val]).map (fun vm => .vmVcpu vm 0 65520 64) = some op
        simp only [List.idxOf?_cons, beq_self_eq_true, if_true, Option.map_some, op]
      refine ⟨k, h, unit, start, scope, tree, tables, createVm, op, s, frame, hardware, row,
        admitted, memProgramAkzeptiert k [create, createVm, op] hardware.katalog host, started, loaded,
        ⟨tree, parsed, op, elaborated, rfl⟩, parsed, elaborated, ?_, ?_, lastHead, evaluated,
        ⟨op, lastHead, rule⟩, ⟨op, lastHead, rule⟩, rfl⟩
      · exact .schritt c () [createVm.schrittPlan before c]
          (.schritt c () [create.schrittPlan initial c] .start ⟨create, firstHead', firstRule⟩)
          ⟨createVm, middleHead', vmRule⟩
      · exact .schritt c () [createVm.schrittPlan before c]
          (.schritt c () [create.schrittPlan initial c] .start ⟨create, firstHead', firstRule⟩)
          ⟨createVm, middleHead', vmRule⟩
    · cases resolved

end Gabbro.Core.Ast.LowLevel
