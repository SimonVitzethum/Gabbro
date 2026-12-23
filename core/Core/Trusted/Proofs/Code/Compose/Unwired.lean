module

public import Core.Trusted.Runs.Compose
public import Core.Trusted.Axiomatic.ComposeB

/-
  Programs without a link between them keep every clause about links, on machine A (`systemKept_unwired`) and on machine
  B (`systemKeptB_unwired`): no message goes over a wire, and no context waits at one.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem deliver_unwired (e : Option CEv) : deliver [] e = none := by
  unfold deliver
  split <;> rfl

theorem not_feeds_unwired {k' k q : Nat} {c : Ctx} : ¬ Wiring.Feeds [] k' k c q := fun ⟨_, h, _⟩ => nomatch h

/-- Programs without a link keep every clause about links on machine A. -/
theorem systemKept_unwired {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw} {n : Nat} {u₀ : Nat → CSys} :
    SystemKept codes decls hws n [] u₀ := by
  intro state label _ _
  refine ⟨fun t k j c m _ h => (nomatch (deliver_unwired _).symm.trans h), nofun, fun _ => ?_, fun m g hg h => ?_⟩
  · rintro ⟨t₀, g, hg, -, -, h⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    rcases h p hp with ⟨p', -, ⟨-, h⟩, -⟩ | ⟨l, h, -⟩
    · obtain ⟨t', -, h⟩ := h t₀ (Nat.le_refl _)
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      exact not_feeds_unwired h
    · cases h
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨-, p', -, _, _, _, _, _, _, h⟩ := h p hp
    exact (not_feeds_unwired h).elim

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem not_waitsOnB_unwired {code : Code} {hw : Hw} {k k' : Nat} {x : Execution} {c : Ctx} :
    ¬ WaitsOnB [] code hw k k' x c := by
  rintro ⟨_, _, _, _, _, -, -, -, -, -, -, -, h, -⟩
  exact not_feeds_unwired h

/-- Programs without a link keep every clause about links on machine B. -/
theorem systemKeptB_unwired {E : Nat → Execution → Prop} {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw}
    {n : Nat} : SystemKeptB E codes decls hws n [] := by
  refine ⟨fun xs dlv _ => ⟨nofun, fun g hg h => ?_⟩, fun xs dlv _ k i j c m ch r a x _ _ h => (nomatch h), ?_⟩
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨-, p', -, h⟩ := h p hp
    exact (not_waitsOnB_unwired h).elim
  · rintro xs dlvs _ _ ⟨t₀, g, hg, -, -, h⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    rcases (h p hp).2 with ⟨p', -, -, h, -⟩ | ⟨l, h, -⟩
    · obtain ⟨_, -, h⟩ := h t₀ (Nat.le_refl _)
      exact not_waitsOnB_unwired h
    · cases h

end Gabbro.Core.Axiomatic
