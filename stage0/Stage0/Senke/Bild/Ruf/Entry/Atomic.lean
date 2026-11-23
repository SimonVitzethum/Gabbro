module

public import Stage0.Senke.Bild.Ruf.Entry.Commit
public import Stage0.Senke.Bild.Mehr.Ort.AtomicRead

@[expose] public section

namespace Gabbro.Stage0

open Gabbro.Grammatik Gabbro.Grammatik.Zielsatz Gabbro.Grammatik.Parser.UebersetzeAllg
  Senke Senke.BildMehr Runner Runner.IR Runner.Beweis Runner.Mach

variable {src : String} {reserve : Nat} {options : Profil.Options} [Kern]
  {output : Emitted src reserve options} {E : Einheit (declOf output.compiled.unit)}
  {O : Orakel (declOf output.compiled.unit)}

/-- The actual shared load advances the GX head before the local
    result copy. The installed continuation is checked against the
    typed encoding of that same answer. -/
theorem ImageIRState.advance_awaits
    {history ir state body snapshots positions committed thread snapshot memory answer pointer dest}
    (matched : ImageIRState output E O history ir state)
    (partition : ImageRuntimePartition (Faeden.imageRuntimeFootprint output E state.m)
      output E O history ir state body (ImagePendingRoot output E history state))
    (related : MTRel E.P.mitRuhe O.mitRuhe output.image.passes output.image.Y.withIdle
      ⟨(projectSCState (Faeden.imageRuntimeFootprint output E state.m) ir.ms).1, body⟩
      state snapshots positions committed)
    (indices : ∀ i s, snapshots i = some s →
      (positions i).thr = i ∧ SoloFootprint (Faeden.imageRuntimeFootprint output E state.m) i s)
    (pastLoader : ir.ths[0]? ≠ some (some Runner.Beweis.t4))
    (registered : snapshots thread = some snapshot)
    {global : (declOf output.compiled.unit).mitRuhe.Glob} {l : Bool} {Γ : Ctx}
    {Λ Λ' : List (Grammatik.Res (declOf output.compiled.unit).mitRuhe)}
    (allowed : gdarf (declOf output.compiled.unit).mitRuhe global Λ)
    (atomic : (declOf output.compiled.unit).mitRuhe.atomar global = true)
    (unguarded : ∀ lock, ¬ Bewacht (.inr global) lock)
    (single : aggregateFits ((declOf output.compiled.unit).mitRuhe.gtyp global) = true)
    (env : Env (declOf output.compiled.unit).mitRuhe Γ)
    (rest : Block (declOf output.compiled.unit).mitRuhe (vertragVon _ (state.m.faeden thread).kopf.f)
      l ((declOf output.compiled.unit).mitRuhe.gtyp global :: Γ) Λ Λ')
    (tail : GRest (declOf output.compiled.unit).mitRuhe (vertragVon _ (state.m.faeden thread).kopf.f) l Γ Λ')
    (head : (state.m.faeden thread).kopf.rest =
      ⟨l, Γ, Λ, env, .dann (.awaits global ((declOf output.compiled.unit).mitRuhe.nutzlast global) rfl allowed atomic rest) tail⟩)
    (held : Gabbro.Grammatik.HeldIn Λ (offen (state.m.faeden thread).spur))
    (visible : SichtOK O.mitRuhe)
    (running : ir.ths[thread]? = some (some (.ask (.rd 8 (BitVec.ofNat 64 (output.image.Y.withIdle.ga global)))
      (fun reply => opt reply fun pair => ret1 pointer pair.1))))
    (answered : imageTSO.ans ir.ms thread (.rd 8 (BitVec.ofNat 64 (output.image.Y.withIdle.ga global))) answer memory)
    (destination : snapshot.m.rd32 (pointer.pc + 4) = some dest)
    (writable : Mem.all snapshot.m.wr (slot pointer.fp (sx dest)) 8 = true)
    (operand : ∀ offset, offset < 4 → snapshot.F (pointer.pc + 4 + BitVec.ofNat 64 offset))
    (resultSlot : ∀ byte, fenster (slot pointer.fp (sx dest)) byte → snapshot.Wr byte)
    (bound : output.image.Y.sye ≤ 2 ^ 64)
    (continuation : ∀ machine word,
      Enc output.image.Y.withIdle ((declOf output.compiled.unit).mitRuhe.gtyp global) ((state.m.weltVon thread).globs global) word →
      AwaitedBlock state.m thread global env rest tail machine →
      ∃ next : MLage (declOf output.compiled.unit).mitRuhe, next.Ok ∧ next.thr = thread ∧
        (next.B.P = E.P.mitRuhe ∧ next.B.O = O.mitRuhe ∧ next.B.passes = output.image.passes ∧
          next.B.L = output.image.Y.withIdle) ∧
        machine.faeden thread = next.M.faeden thread ∧ next.start = nxt pointer ∧
        next.mb = Mem.write snapshot.m (slot pointer.fp (sx dest)) 8 word.toNat) :
    let after : Cfg imageTSO (Res T) := ⟨memory, ir.ths.set thread
      (some (opt answer fun pair => ret1 pointer pair.1))⟩
    ProcessStep imageTSO actI ir [] after ∧
      ∃ next, ImageIRState output E O history after next ∧ ImageReach output E O state next ∧
        imageSourceForeignEvents next.m.lauf = imageSourceForeignEvents state.m.lauf := by
  intro after
  letI : SichtOK O.mitRuhe := visible
  let footprint := Faeden.imageRuntimeFootprint output E state.m
  have scopes i s present := (indices i s present).2
  have represented := related.shared_atomic_cell scopes atomic unguarded thread
  obtain ⟨outside, _, _⟩ := related.shared_atomic_request scopes atomic unguarded single
  have threadId := (indices thread snapshot registered).1
  obtain ⟨live, ready⟩ := related.lebtG thread snapshot registered
  rw [threadId] at live ready
  obtain ⟨step, memoryEq, ⟨word, extra, returned, encoded⟩, machine, advanced, storage, trace, fixed, holds, exactHead⟩ :=
    image_awaits_GX (P := E.P.mitRuhe) (O := O.mitRuhe) (passes := output.image.passes)
      (shared := GeteiltV (D := declOf output.compiled.unit) E.P E.ws) (footprint := footprint)
      allowed atomic rest tail env head live ready held single represented partition.1 outside running answered
  obtain ⟨next, valid, owner, program, exactMatch, pointerEq, written⟩ := continuation machine word encoded exactHead
  have resultScope := SlotLauf.resultStore (s := { snapshot with r := ret1 pointer word })
    rfl destination writable (related.mem.wrF thread snapshot registered) operand resultSlot
  have reached : ImageReach output E O state { state with m := machine } :=
    .schritt _ _ .start advanced
  have retained := matched.reanchor_answer partition related indices pastLoader registered
    (control := ret1 pointer word) (by simpa only [returned, memoryEq, opt_some] using step)
    reached fixed holds trace storage valid owner program exactMatch
    (by rw [pointerEq, written]; exact resultScope) bound
  refine ⟨step, { state with m := machine }, ?_, reached, retained.2⟩
  simpa only [after, returned, memoryEq, opt_some] using retained.1

end Gabbro.Stage0
