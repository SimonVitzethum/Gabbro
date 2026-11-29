/-
  File:      Core/Ast/Protocol/Progress.lean
  Subject:   A dual connected pair is either finished or one endpoint can move
             (`dokumente/PERFECT-MODEL.md` §2.6 `gabbro_compose`, preparatory model step).
-/
module

public import Core.Ast.Protocol.Duality

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- For every well-formed protocol, the pair with its dual has reached `done` on both sides or
    admits a channel step. This is the local progress obligation a composed run must discharge. -/
def ChanPairProgressAussage : Prop :=
  ∀ p : Protocol, p.wellFormed → p = .done ∨ ∃ c : ChanConfig, ChanStep ⟨p, p.dual, []⟩ c

theorem chanPair_progress : ChanPairProgressAussage := by
  intro p hp
  cases p with
  | done => exact Or.inl rfl
  | send t k =>
      exact Or.inr ⟨⟨k, (send t k).dual, [Message.data t 0]⟩,
        ChanStep.sendL t k (send t k).dual [] 0⟩
  | recv t k =>
      exact Or.inr ⟨⟨recv t k, k.dual, [Message.data t 0]⟩,
        ChanStep.sendR t k.dual (recv t k) [] 0⟩
  | choose arms =>
      cases arms with
      | nil =>
          simp only [Protocol.wellFormed, Protocol.wfAux] at hp
      | cons a rest =>
          exact Or.inr ⟨⟨a.2, (choose (a :: rest)).dual, [Message.label a.1]⟩,
            ChanStep.chooseL (a :: rest) 0 a.1 a.2 (choose (a :: rest)).dual [] rfl⟩
  | offer arms =>
      cases arms with
      | nil =>
          simp only [Protocol.wellFormed, Protocol.wfAux] at hp
      | cons a rest =>
          exact Or.inr ⟨⟨offer (a :: rest), a.2.dual, [Message.label a.1]⟩,
            ChanStep.chooseR ((a :: rest).map (fun e => (e.1, e.2.dual))) 0 a.1 a.2.dual
              (offer (a :: rest)) [] rfl⟩
  | mu n body =>
      exact Or.inr ⟨⟨(mu n body).unfold, (mu n body).dual, []⟩,
        ChanStep.tauL n body (mu n body).dual []⟩
  | var n =>
      simp only [Protocol.wellFormed, Protocol.wfAux] at hp

end Gabbro.Core.Ast.Protocol
