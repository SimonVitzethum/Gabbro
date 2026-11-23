module

public import Stage0.Senke.Bild.Ruf.RuntimeMemory
import Stage0.Senke.Bild.Mehr.StoreBuffer

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- A returning host operation keeps a dormant worker's committed
    stack whenever its contract keeps that stack in the issuing view.
    No pending store can hide a host write to those bytes. -/
theorem ImageIRState.host_keeps_dormant_stack {history ir state memory issuer request answer}
    (matched : ImageIRState output E O history ir state) {worker : Nat}
    (dormant : ir.ths.length ≤ worker)
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      GleichAuf (imageStackFootprint output worker) (ir.ms.1.view issuer) (memory.1.view issuer)) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  have response := answered.2
  change (if request = cloneReq then _ else _) at response
  split at response
  · rw [response.1]
    exact fun byte _ => GleichAt.refl _ byte
  · rename_i ordinary
    intro byte stack
    have before := TSt.view_agrees_at (state := ir.ms.1) (issuer := issuer) (byte := byte)
      (fun _ pending => matched.unallocated_stack_not_buffered dormant pending stack)
    have after := TSt.view_agrees_at (state := memory.1) (issuer := issuer) (byte := byte)
      (fun store pending => matched.unallocated_stack_not_buffered dormant
        (show store ∈ ir.ms.1.buf issuer from response.2 ▸ pending) stack)
    exact before.symm.trans ((keeps ordinary response.1 byte stack).trans after)

/-- The declared gate can change the world or its issuing stack. Both
    regions are disjoint from the stack of an unallocated worker. -/
theorem ImageIRState.gate_keeps_dormant_stack {history ir state memory issuer request answer resume}
    (matched : ImageIRState output E O history ir state) {worker : Nat} {writes : W → Prop}
    (dormant : ir.ths.length ≤ worker)
    (running : ir.ths[issuer]? = some (some (.ask (.sys request) resume)))
    (answered : imageTSO.ans ir.ms issuer (.sys request) answer memory)
    (regions : ∀ byte, writes byte → imageStackFootprint output issuer byte ∨ InWelt output.image.Y byte)
    (keeps : request ≠ cloneReq → Kern.ans request (ir.ms.1.view issuer) answer (memory.1.view issuer) →
      NurIn writes (ir.ms.1.view issuer) (memory.1.view issuer)) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  have issuerBound := (List.getElem?_eq_some_iff.mp running).1
  have separate : issuer ≠ worker := Nat.ne_of_lt (issuerBound.trans_le dormant)
  apply matched.host_keeps_dormant_stack dormant answered
  intro ordinary reply byte stack
  refine ((keeps ordinary reply).gleichAt ?_).symm
  intro written
  rcases regions byte written with issuerStack | world
  · exact separate (imageStackFootprint_disjoint issuerStack stack)
  · exact (Nat.not_le_of_lt (imageStackFootprint_before_world stack)) world.1

/-- The exact futex host contract leaves a dormant worker frame intact. -/
theorem ImageIRState.futex_keeps_dormant_stack {history ir state memory issuer address mode value answer}
    (matched : ImageIRState output E O history ir state) {worker : Nat}
    (dormant : ir.ths.length ≤ worker) (host : ImageFutexAnswers) (known : mode = 128 ∨ mode = 129)
    (answered : imageTSO.ans ir.ms issuer (.sys (futexReq address mode value)) answer memory) :
    GleichAuf (imageStackFootprint output worker) ir.ms.1.m memory.1.m := by
  apply matched.host_keeps_dormant_stack dormant answered
  intro _ response byte _
  rw [(host.unchanged address mode value answer _ _ known response).1]
  exact GleichAt.refl _ _

end Gabbro.Stage0
