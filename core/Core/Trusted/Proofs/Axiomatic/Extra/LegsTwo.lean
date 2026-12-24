module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Proofs.Ideal.Whole

/- A foreign access inside a unit of B is refused: context `0` updates a word in two plain steps of one unit and
   context `1` reads it in between. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A plain access of the word `5` by context `c` through a handle that was never shared. -/
def plainAt (c : Nat) (k : AccessKind) : Ev :=
  .access ⟨5, 0, true⟩ ⟨c, k, 5, .na, 0, none, 8, 0, 0, {}, none, none⟩ none 0

/-- Context `0` writes the word, context `1` reads it, context `0` writes it again. -/
def tornEvents : List Ev := [plainAt 0 .write, plainAt 1 .read, plainAt 0 .write]

/-- The machine of that one execution. -/
def tornImpl : IdealRun.Impl :=
  implB (fun x => x = Execution.ofList tornEvents (fun _ => 0)) (fun _ => false) none

/-- The run of that execution. -/
def tornRun : List (List Ev × Option (Ev × Bool)) :=
  [([], some (plainAt 0 .write, false)), ([plainAt 0 .write], some (plainAt 1 .read, false)),
    ([plainAt 0 .write, plainAt 1 .read], some (plainAt 0 .write, false))]

theorem torn_path : IdealRun.Path tornImpl [] tornRun tornEvents :=
  .cons ⟨plainAt 0 .write, _, rfl, fun i hi => by
      match i, hi with
      | 0, _ => rfl, rfl, rfl⟩
    (.cons ⟨plainAt 1 .read, _, rfl, fun i hi => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl, rfl, rfl⟩
      (.cons ⟨plainAt 0 .write, _, rfl, fun i hi => by
          match i, hi with
          | 0, _ => rfl
          | 1, _ => rfl
          | 2, _ => rfl, rfl, rfl⟩ (.nil _)))

/-- The refinement of B is not degenerate: it refuses the read between the two writes of one unit. -/
theorem implB_refutable : ¬ IdealRun.RefinesIdeal tornImpl [] := by
  intro h
  refine IdealRun.not_whole (c := 0) (i := 0) (j := 1) (a := 5) rfl rfl rfl rfl ?_ rfl rfl ?_ (h _ _ torn_path)
  · rintro (h1 | h1) <;> cases h1
  · intro k z _ hk; omega

end Gabbro.Core.Axiomatic
