module

public import Core.Trusted.Proofs.Bridge.Control.Domain2

/-
  Erasure in the reading of every admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem fdInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} {dom0 : Nat} :
    Kept d0 m0 d budget (fun P rd k => FInv P rd k ∧ DomInv dom0 P rd) := by
  intro P rd k r hw ⟨hf, hdi⟩ hb hg hadm
  exact ⟨fInv_kept P rd k r hw hf hb hg hadm, domInv_step hdi hf.1.1.1 hb hg hadm⟩

theorem domInv_start (p : Program) : DomInv p.dom0 [] (startReader p) := by
  refine ⟨fun c => Or.inr ⟨fun s hs => absurd hs (Nat.not_lt_zero _), rfl⟩, ?_⟩
  intro i c d' hi
  cases hi

theorem domainAt_to_da {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {c i d : Nat} {e : Ev}
    (hi : L[i]? = some e) (hec : e.ctx = c) (h : (Execution.ofList L d0 m0).DomainAt c i d) : DA L (d0 c) c i d := by
  rcases h with ⟨s, hpo, hs, hn⟩ | ⟨hn, hd⟩
  · refine Or.inl ⟨s, hpo.1, hs, fun t hst hti d' ht => ?_⟩
    exact hn t d' ⟨hst, _, _, hs, ht, rfl⟩ ⟨hti, _, e, ht, hi, hec.symm⟩ ht
  · refine Or.inr ⟨fun s hs d' hsw => hn s d' ⟨hs, _, e, hsw, hi, hec.symm⟩ hsw, hd⟩

/-- Erasure in the reading of every admitted run: a domain switch leaves no secret cell of its domain. -/
theorem erasure_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : Erasure (readB p run) := by
  obtain ⟨_, _, _, hdi⟩ := kept_readB (fdInv_kept (dom0 := p.dom0))
    ⟨⟨⟨memInv_start p, holdInv_start p⟩, hext_start⟩, domInv_start p⟩ h
  obtain ⟨_, _, hw⟩ := (fInv_readB h).2
  intro i c d' hi dd hdom n base size gen label kind purpose hcr hlab hhb
  obtain ⟨c0, dur, hn⟩ := hcr
  have hda := domainAt_to_da hi rfl hdom
  have hl := hdi.erase i c d' hi dd hda n c0 base size gen label purpose dur kind (hb_lt hw.swf hhb) hn
  subst hl
  exact absurd hlab (Nat.lt_irrefl 0)

end Gabbro.Core.Bridge
