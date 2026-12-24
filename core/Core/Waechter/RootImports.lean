/-
  File:      Core/Waechter/RootImports.lean
  Subject:   The first block of package-root imports, moved out of `Core.lean` to keep it below the
             file size limit. `Core.lean` imports this module publicly; the import set is unchanged.
-/
module
public import Core.Text.Model
public import Core.Assumption.DomainProofs.Undecidable
public import Core.Trusted.Ref.Control
public import Core.Trusted.Ref.Order
public import Core.Trusted.Axiomatic.Thread.Device
public import Core.Trusted.Proofs.Memory.Order.OnA
public import Core.Trusted.Proofs.Memory.Order.OnB
public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Memory.Order.Forward
public import Core.Trusted.Proofs.Memory.Order.Parts
public import Core.Trusted.Proofs.Memory.Order.LoneA
public import Core.Trusted.Proofs.Decl.RoundTripAccess
public import Core.Trusted.Proofs.AB.Runtime.Seen.ShownIn
public import Core.Trusted.Proofs.AB.Runtime.Seen.ReadsAtIn
public import Core.Trusted.Proofs.AB.Runtime.Seen.InLine
public import Core.Trusted.Proofs.AB.Agree.Step.DeviceCells
public import Core.Trusted.Proofs.Ref.Independent.Runs2b
public import Core.Trusted.Proofs.Satisfied.Raise.Text
public import Core.Trusted.Proofs.Satisfied.Raise.Ask
public import Core.Trusted.Proofs.Satisfied.Raise.Timer
public import Core.Trusted.Proofs.Satisfied.Raise.Order
public import Core.Trusted.Proofs.Satisfied.Raise.Program
public import Core.Trusted.Proofs.Satisfied.Raise.Kept
public import Core.Trusted.Proofs.Satisfied.Raise.Late
public import Core.Trusted.Proofs.Satisfied.Raise.Idle
public import Core.Trusted.Proofs.Satisfied.Raise.Stray
public import Core.Trusted.Proofs.Memory.Litmus.ForbidB
public import Core.Trusted.Proofs.Memory.Litmus.ScB
public import Core.Trusted.Proofs.Memory.Litmus.Build
public import Core.Trusted.Proofs.Memory.Litmus.AllowB
public import Core.Trusted.Proofs.Memory.Litmus.ReadersB
public import Core.Trusted.Proofs.Memory.Litmus.SeqA
public import Core.Trusted.Proofs.Memory.Litmus.RaceA
public import Core.Trusted.Proofs.Memory.Litmus.BytesB
public import Core.Trusted.Proofs.Memory.Litmus.FreshB
