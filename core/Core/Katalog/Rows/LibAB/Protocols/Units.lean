module

public import Core.Katalog.Rows.LibAB.Protocol
public import Core.Katalog.Rows.LibAB.Accel.Barrier
public import Core.Katalog.Rows.LibAB.Accel.CommandProcessor
public import Core.Katalog.Rows.LibAB.Accel.Matrix
public import Core.Katalog.Rows.LibAB.Accel.RayTracing
public import Core.Katalog.Rows.LibAB.Accel.Texture
public import Core.Katalog.Rows.LibAB.Virt.Vcpu
public import Core.Katalog.Rows.LibAB.Virt.Monitor
public import Core.Katalog.Rows.LibAB.Drivers.Generic

/-
  libAB: the protocols of the accelerator units, the virtualisation units and the generic driver, read off
  their code (see `Protocol`).
-/

@[expose] public section

namespace Gabbro.Core.LibAB

open Gabbro.Core.Ref

/-- The barrier unit acts only when all lanes arrived (count read with acquire order), resets the count
    atomically and advances the generation (release) only after the reset. -/
theorem barrier_protocol :
    barrierProgram[4]? = some (.load 3 0 0 .afterDevice 0 1) ∧ barrierProgram[6]? = some (.arith .eq 5 3 4) ∧
    barrierProgram[7]? = some (.branch 5 9) ∧ entersOnlyFrom barrierProgram 5 7 [4] = true ∧
    entersOnlyFrom barrierProgram 9 13 [7] = true ∧ barrierProgram[9]? = some (.rmw .swap 6 0 0 0 .afterDevice 0 1) ∧
    barrierProgram[12]? = some (.store 0 2 7 .beforeDevice 0 1 none) ∧ entersOnlyFrom barrierProgram 10 12 [9] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The command processor starts lanes only on a doorbell it read nonzero with acquire order, waits for
    the lanes only after starting them, stops starting at the first lane that did not start and then waits only for
    those before it, and sets the completion flag (release) only when the join loop is left. -/
theorem commandProcessor_protocol (dom : Nat) :
    (commandProcessorProgram dom)[5]? = some (.load 4 0 0 .afterDevice 0 1) ∧
    (commandProcessorProgram dom)[6]? = some (.branch 4 8) ∧
    entersOnlyFrom (commandProcessorProgram dom) 6 6 [5] = true ∧
    entersOnlyFrom (commandProcessorProgram dom) 8 32 [6] = true ∧
    onlyAt (commandProcessorProgram dom) (sameKind (.spawn 0 0 0)) [15] = true ∧
    onlyAt (commandProcessorProgram dom) (sameKind (.join 0)) [26] = true ∧
    entersOnlyFrom (commandProcessorProgram dom) 13 13 [12] = true ∧
    (commandProcessorProgram dom)[16]? = some (.branch 10 19) ∧ (commandProcessorProgram dom)[17]? = some (.arith .add 5 7 0) ∧
    entersOnlyFrom (commandProcessorProgram dom) 17 18 [16] = true ∧
    entersOnlyFrom (commandProcessorProgram dom) 21 28 [13, 18] = true ∧
    entersOnlyFrom (commandProcessorProgram dom) 24 24 [23] = true ∧
    entersOnlyFrom (commandProcessorProgram dom) 29 32 [24] = true ∧
    (commandProcessorProgram dom)[29]? = some (.store 0 1 5 .rlx 0 1 none) ∧
    (commandProcessorProgram dom)[30]? = some (.store 0 3 1 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The matrix unit computes only on a doorbell it read nonzero with acquire order, and clears the
    doorbell (release) only when the outer loop is left. -/
theorem matrix_protocol :
    matrixProgram[8]? = some (.load 10 0 0 .afterDevice 0 1) ∧ matrixProgram[9]? = some (.branch 10 11) ∧
    entersOnlyFrom matrixProgram 9 9 [8] = true ∧ entersOnlyFrom matrixProgram 11 41 [9] = true ∧
    matrixProgram[37]? = some (.store 3 9 8 .rlx 0 1 none) ∧
    entersOnlyFrom matrixProgram 15 15 [14] = true ∧ entersOnlyFrom matrixProgram 42 43 [15] = true ∧
    matrixProgram[42]? = some (.store 0 0 0 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The ray-tracing core traverses only on a doorbell it read nonzero with acquire order, records a hit or
    a miss only from the traversal, and clears the doorbell (release) only after recording both words. -/
theorem rayTracing_protocol :
    rayTracingProgram[6]? = some (.load 3 0 0 .afterDevice 0 1) ∧ rayTracingProgram[7]? = some (.branch 3 9) ∧
    entersOnlyFrom rayTracingProgram 7 7 [6] = true ∧ entersOnlyFrom rayTracingProgram 9 31 [7] = true ∧
    entersOnlyFrom rayTracingProgram 27 27 [14] = true ∧ entersOnlyFrom rayTracingProgram 28 31 [24, 27] = true ∧
    entersOnlyFrom rayTracingProgram 29 29 [28] = true ∧ entersOnlyFrom rayTracingProgram 30 30 [29] = true ∧
    rayTracingProgram[30]? = some (.store 0 0 0 .beforeDevice 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The texture unit reads a texel only on a doorbell it read nonzero with acquire order, and only at the
    coordinate after the test that it is below the width or after clamping it to the last texel. -/
theorem texture_protocol (width : Nat) :
    (textureProgram width)[6]? = some (.load 4 0 0 .afterDevice 0 1) ∧ (textureProgram width)[7]? = some (.branch 4 9) ∧
    entersOnlyFrom (textureProgram width) 7 7 [6] = true ∧ entersOnlyFrom (textureProgram width) 9 16 [7] = true ∧
    (textureProgram width)[10]? = some (.arith .lt 6 5 9) ∧ (textureProgram width)[11]? = some (.branch 6 13) ∧
    entersOnlyFrom (textureProgram width) 11 11 [10] = true ∧
    (textureProgram width)[12]? = some (.arith .sub 5 9 1) ∧ entersOnlyFrom (textureProgram width) 12 12 [11] = true ∧
    (textureProgram width)[13]? = some (.load 7 1 5 .rlx 0 1) ∧
    entersOnlyFrom (textureProgram width) 13 13 [11, 12] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The vCPU unit acts only on a run request it read with acquire order; it marks the vCPU running before it
    starts the guest, forces the guest out only on an exit request it read nonzero with acquire order and only
    the guest it started, waits for the exit to complete, grants back to the driver only the handles it took,
    one at a time while any remain, and only then marks it exited; a guest that did not start it neither waits
    for nor forces out, and reports. -/
theorem vcpu_protocol (dom : Nat) :
    (vcpuProgram dom)[5]? = some (.load 4 0 0 .afterDevice 0 1) ∧ (vcpuProgram dom)[7]? = some (.branch 5 9) ∧
    entersOnlyFrom (vcpuProgram dom) 6 7 [5] = true ∧ entersOnlyFrom (vcpuProgram dom) 9 32 [7] = true ∧
    (vcpuProgram dom)[10]? = some (.store 0 0 2 .beforeDevice 0 1 none) ∧ entersOnlyFrom (vcpuProgram dom) 10 10 [9] =
        true ∧
    (vcpuProgram dom)[11]? = some (.spawn 12 6 dom) ∧ entersOnlyFrom (vcpuProgram dom) 11 11 [10] = true ∧
    (vcpuProgram dom)[12]? = some (.branch 12 16) ∧ (vcpuProgram dom)[14]? = some (.store 0 0 12 .beforeDevice 0 1
        none) ∧
    entersOnlyFrom (vcpuProgram dom) 13 15 [12] = true ∧
    (vcpuProgram dom)[16]? = some (.load 7 0 3 .afterDevice 0 1) ∧ (vcpuProgram dom)[17]? = some (.branch 7 19) ∧
    entersOnlyFrom (vcpuProgram dom) 16 18 [12, 18] = true ∧ entersOnlyFrom (vcpuProgram dom) 19 23 [17] = true ∧
    (vcpuProgram dom)[20]? = some (.arith .add 8 6 0) ∧ (vcpuProgram dom)[21]? = some (.preempt 6) ∧
    (vcpuProgram dom)[22]? = some (.join 8) ∧
    (vcpuProgram dom)[25]? = some (.branch 11 27) ∧ entersOnlyFrom (vcpuProgram dom) 27 30 [25] = true ∧
    (vcpuProgram dom)[28]? = some (.grant 9 10 none) ∧
    (vcpuProgram dom)[31]? = some (.store 0 0 3 .beforeDevice 0 1 none) ∧ entersOnlyFrom (vcpuProgram dom) 31 32 [26] =
        true ∧
    onlyAt (vcpuProgram dom) (sameKind (.spawn 0 0 0)) [11] = true ∧
    onlyAt (vcpuProgram dom) (sameKind (.preempt 0)) [21] = true ∧
    onlyAt (vcpuProgram dom) (sameKind (.grant 0 0 none)) [28] = true ∧
    onlyAt (vcpuProgram dom) (sameKind (.store 0 0 0 .beforeDevice 0 1 none)) [10, 14, 19, 31] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The secure monitor enters the secure domain only on a call it read nonzero with acquire order, leaves it
    only after the secure world answered and only right after erasing its scratch, and reads and publishes the
    result only in the normal domain. -/
theorem monitor_protocol (normalDom secureDom : Nat) :
    (monitorProgram normalDom secureDom)[6]? = some (.load 3 0 0 .afterDevice 0 1) ∧ (monitorProgram normalDom
        secureDom)[7]? = some (.branch 3 9) ∧
    entersOnlyFrom (monitorProgram normalDom secureDom) 7 7 [6] = true ∧ entersOnlyFrom (monitorProgram normalDom secureDom) 9 31 [7] = true ∧
    onlyAt (monitorProgram normalDom secureDom) (sameKind (.switchDomain 0)) [9, 22] = true ∧
    (monitorProgram normalDom secureDom)[20]? = some (.branch 5 19) ∧ entersOnlyFrom (monitorProgram normalDom secureDom) 21 31 [20] = true ∧
    (monitorProgram normalDom secureDom)[21]? = some (.erase 2) ∧ entersOnlyFrom (monitorProgram normalDom secureDom) 21 21 [20] = true ∧
    (monitorProgram normalDom secureDom)[22]? = some (.switchDomain normalDom) ∧ entersOnlyFrom (monitorProgram normalDom secureDom) 22 22 [21] = true ∧
    entersOnlyFrom (monitorProgram normalDom secureDom) 23 31 [22] = true ∧
    onlyAt (monitorProgram normalDom secureDom) (sameKind (.erase 0)) [21] = true ∧
    (monitorProgram normalDom secureDom)[29]? = some (.store 0 2 6 .rlx 0 1 none) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The generic driver shares the register window only right after allocating it; it writes the command
    before it polls, reads the status only after the device signalled with acquire order, and reports
    success only when the status is below the bound and failure only on a timeout or a bad status. -/
theorem driver_protocol (size device label cmd limit bound : Nat) :
    entersOnlyFrom (driverSetupProgram size device label) 6 6 [4] = true ∧
    (driverCommandProgram cmd limit bound)[7]? = some (.store 0 0 4 .beforeDevice 0 1 none) ∧
    entersOnlyFrom (driverCommandProgram cmd limit bound) 8 8 [7] = true ∧
    (driverCommandProgram cmd limit bound)[9]? = some (.load 6 0 1 .afterDevice 0 1) ∧
    (driverCommandProgram cmd limit bound)[10]? = some (.branch 6 15) ∧
    entersOnlyFrom (driverCommandProgram cmd limit bound) 10 10 [9] = true ∧
    entersOnlyFrom (driverCommandProgram cmd limit bound) 15 20 [10] = true ∧
    (driverCommandProgram cmd limit bound)[17]? = some (.branch 7 19) ∧
    entersOnlyFrom (driverCommandProgram cmd limit bound) 19 20 [17] = true ∧
    (driverCommandProgram cmd limit bound)[19]? = some (.const 11 1) ∧
    entersOnlyFrom (driverCommandProgram cmd limit bound) 21 22 [14, 18] = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.LibAB
