module

public import Core.Ast.LowLevel.Mem.Proofs.Map.DeviceMapping
public import Core.Ast.LowLevel.Mem.Proofs.Kern
public import Core.Ast.LowLevel.Mem.Proofs.Unmap.UnmapSat

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine Annahme

private def tableName : Identifier := keywordName 't' [] (by decide) (by intro c mem; cases mem)
private def spaceName : Identifier := keywordName 's' [] (by decide) (by intro c mem; cases mem)
private def deviceName : Identifier := keywordName 'd' [] (by decide) (by intro c mem; cases mem)
private def deviceScope : MemScope := { regionen := [tableName], raeume := [spaceName], marken := [], deviceWindows := [(deviceName, .uart)] }
private def deviceTree : MemTree .mapSpace := .mapSpace spaceName 0 deviceName [.read] .device
private def deviceK : Katalog := Plattform.aarch64.katalog
private def deviceEnv : Katalog.Umgebung := .referenz deviceK 1 (fun _ _ => AussenSicht.leer)
private def tableExtent : Strecke := ⟨0, 4096⟩
private def deviceStart : AussenStart :=
  ⟨0, fun i => if i = 0 then some 0 else none, [tableExtent],
    fun _ => none, deviceEnv.politik.sicht 0 []⟩

private theorem deviceHardware : Hardware deviceK deviceEnv :=
  Katalog.Umgebung.referenz_hardware deviceK 1 _ (Plattform.katalog_wohlgeformt .aarch64) (by omega)

private theorem deviceStart_ok : Katalog.ZulStart deviceK deviceEnv image deviceStart := by
  refine ⟨?_, deviceHardware.kerne, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨List.Mem.head _, ?_, ?_⟩
    · intro a byte present
      change (if a = 0 then some 0 else none) = some byte at present
      split at present
      · rename_i atZero
        subst a
        exact Nat.pow_pos (Nat.zero_lt_succ _)
      · cases present
    · intro a mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨0, rfl⟩
  · intro i bound
    have zero : i = 0 := by
      change i < 1 at bound
      omega
    subst i
    exact ⟨0, rfl⟩
  · intro i c assigned
    change (if i = 0 then some 0 else none) = some c at assigned
    split at assigned
    · rename_i zero
      subst i
      cases assigned
      exact ⟨Nat.zero_lt_succ _, deviceHardware.kerne⟩
    · cases assigned
  · exact List.Pairwise.cons (by intro a absent; cases absent) List.Pairwise.nil
  · intro extent member
    obtain rfl := List.mem_singleton.mp member
    refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ 48; omega, ?_⟩
    intro endpoint row found mmio
    cases endpoint with
    | uart =>
      change some deviceK.plattform.uart = some row at found
      cases found
      left
      change 4096 ≤ 0x09000000
      omega
    | virtio =>
      change some deviceK.plattform.virtio = some row at found
      cases found
      left
      change 4096 ≤ 0x0A000000
      omega
    | bios | uefi | psci | sbi | hosted | cProcess =>
      change none = some row at found
      cases found
  · intro addr byte present
    cases present

private def deviceOp : MemInstruction := .mapDevice 0 0 .uart [.read]
private def devicePrefix : List MemInstruction := [.newSpace 0]
private def deviceProgram : MemUnit := memProgram deviceK (devicePrefix ++ [deviceOp])
private def deviceS0 : MemState := (I.startzustand deviceProgram deviceStart).2
private def firstSpace : Adressraum := ⟨tableExtent, [], 0, [], false⟩
private def deviceFrame1 : MemFrame :=
  { deviceS0.lokal entryContext with result := some (.space 0), spaces := [firstSpace] }
private def deviceS1 : MemState := deviceFrame1.advance entryContext deviceS0

private theorem deviceStep1 :
    (MemInstruction.newSpace 0).evaluate deviceK.plattform.ziel deviceS0 entryContext =
      some deviceFrame1 := by
  rfl

private def deviceFrame2 : MemFrame :=
  let mapped : Adressraum := { firstSpace with entries := [(0, ⟨0x9000, [.read], 0, .device⟩)] }
  { deviceS1.lokal entryContext with result := some .mapped, spaces := [mapped] }

private theorem armUart_window : deviceK.deviceWindow .uart = some ⟨0x09000000, 0x09001000⟩ := by
  rfl

private theorem deviceStep2 :
    deviceOp.evaluate deviceK.plattform.ziel deviceS1 entryContext = some deviceFrame2 := by
  have target : deviceK.plattform.ziel = deviceK.plattform.ziel := rfl
  have nonExecutable : Speicherdienst.execute ∉ ([.read] : List Speicherdienst) := by
    simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true]
  have catalogue : (deviceS1.lokal entryContext).deviceCatalogue = some deviceK := rfl
  have space : (deviceS1.lokal entryContext).spaces[0]? = some firstSpace := rfl
  have permitted : deviceK.plattform.ziel = deviceK.plattform.ziel ∧
      Speicherdienst.execute ∉ ([.read] : List Speicherdienst) := ⟨target, nonExecutable⟩
  simp only [deviceOp, MemInstruction.evaluate, space, catalogue, armUart_window,
    Option.bind_eq_bind, Option.bind_some, decide_eq_true permitted]
  rfl

private theorem deviceElaborates : elaborateMemIn deviceK deviceScope deviceTree = some deviceOp := by
  rfl

private theorem deviceHead0 : deviceProgram.system.kopf deviceS0 entryContext = some (.newSpace 0) := by
  have live : deviceS0.status entryContext = .laeuft := rfl
  have pc : (deviceS0.lokal entryContext).pc = 0 := rfl
  change memHead deviceK.plattform.ziel (devicePrefix ++ [deviceOp]) deviceS0 entryContext = _
  simp only [memHead, MemInstruction.dispatch, Nat.reduceEqDiff, if_true, if_false, if_pos rfl, live, pc, devicePrefix, List.cons_append, List.nil_append,
    List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some, deviceStep1,
    Option.isSome_some, if_true]

private theorem deviceHead1 : deviceProgram.system.kopf deviceS1 entryContext = some deviceOp := by
  have live : deviceS1.status entryContext = .laeuft := rfl
  have pc : (deviceS1.lokal entryContext).pc = 1 := rfl
  have dispatched : deviceOp.dispatch (deviceS1.lokal entryContext) = some deviceOp := by
    simp only [MemInstruction.dispatch, deviceOp, pc, Nat.reduceEqDiff, if_false]
  change memHead deviceK.plattform.ziel (devicePrefix ++ [deviceOp]) deviceS1 entryContext = _
  simp only [memHead, if_pos rfl, live, pc, devicePrefix, List.cons_append, List.nil_append, dispatched,
    List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_eq_bind, Option.bind_some,
    deviceStep2, Option.isSome_some, if_true]

theorem mapDevice_erfuellbar : MapDeviceJointAussage := by
  refine ⟨deviceK, deviceScope, deviceTree, deviceOp, deviceEnv, deviceStart,
    deviceTree.print, devicePrefix, deviceS1, deviceFrame2, ?_⟩
  refine ⟨⟨0, 0, .uart, [.read], rfl, rfl⟩, deviceHardware, deviceStart_ok,
    memProgramAkzeptiert _ _ (Plattform.katalog_wohlgeformt .aarch64), ?_, ?_, List.nodup_nil,
    ?_, (memDruckKern .mapSpace deviceTree).2, deviceElaborates, ?_, deviceHead1, deviceStep2, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · exact ⟨deviceTree, (memDruckKern .mapSpace deviceTree).2, deviceOp, deviceElaborates, rfl⟩
  · exact System.IErreichbar.schritt entryContext () [plan] .start
      ⟨.newSpace 0, deviceHead0, deviceFrame1, deviceStep1, rfl, rfl⟩
  · exact ⟨deviceOp, deviceHead1, deviceFrame2, deviceStep2, rfl, rfl⟩
  · exact ⟨deviceOp, deviceHead1, deviceFrame2, deviceStep2, rfl, rfl⟩

theorem mapDevice_aussage : MapDeviceAussage :=
  ⟨mapDevice_origin, mapDevice_meaning, mapDevice_run, mapDevice_erfuellbar⟩

end Gabbro.Core.Ast.LowLevel
