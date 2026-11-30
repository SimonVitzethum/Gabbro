/-
  File:      Core/Ast/Aggregate/Protocol/Syntax.lean
  Subject:   Session protocol syntax and its involution (`dokumente/PLAN-COMPILER-READY.md` B34,
             `dokumente/PERFECT-MODEL.md` §2.6). The two endpoints of a channel carry dual
             protocols; `dual_dual` is the involution law of that pairing.
-/
module

public import Core.Ast.Aggregate.Types.Model

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- A branch name. Connection to the source spelling is a later stage; here labels are abstract. -/
abbrev Label := String

/-- The type of one endpoint of a channel. `mu` is the recursion binder (named rather than
    de-Bruijn), `var` a recursive reference; `done` closes the endpoint. -/
inductive Protocol where
  | send (t : Ty .value) (k : Protocol)
  | recv (t : Ty .value) (k : Protocol)
  | choose (arms : List (Label × Protocol))
  | offer (arms : List (Label × Protocol))
  | mu (name : Label) (body : Protocol)
  | var (name : Label)
  | done

/-- The peer of a protocol: every action mirrors, branch lists map pointwise, recursion keeps
    its binder and name. -/
def Protocol.dual : Protocol → Protocol
  | .send t k => .recv t k.dual
  | .recv t k => .send t k.dual
  | .choose arms => .offer (arms.map (fun entry => (entry.1, entry.2.dual)))
  | .offer arms => .choose (arms.map (fun entry => (entry.1, entry.2.dual)))
  | .mu n body => .mu n body.dual
  | .var n => .var n
  | .done => .done
termination_by p => sizeOf p
decreasing_by
  all_goals
    first
    | simp_wf; omega
    | (rename_i hmem
       have hfield : sizeOf entry.snd < sizeOf entry := by
         cases entry with
         | mk l p =>
             simp_wf
             omega
       have hlist : sizeOf entry < sizeOf arms := List.sizeOf_lt_of_mem hmem
       simp_wf
       omega)

/-- Duality is an involution: dual endpoints reconnect to the original protocols. -/
def ProtocolDualAussage : Prop := ∀ p : Protocol, p.dual.dual = p

mutual
  theorem Protocol.dual_dual : ProtocolDualAussage
    | .send t k => by
        simp only [Protocol.dual]
        rw [Protocol.dual_dual k]
    | .recv t k => by
        simp only [Protocol.dual]
        rw [Protocol.dual_dual k]
    | .choose arms => by
        simp only [Protocol.dual, List.map_map]
        change Protocol.choose (arms.map (fun e => (e.1, e.2.dual.dual))) = Protocol.choose arms
        exact congrArg Protocol.choose (Protocol.dual_dual_arms arms)
    | .offer arms => by
        simp only [Protocol.dual, List.map_map]
        change Protocol.offer (arms.map (fun e => (e.1, e.2.dual.dual))) = Protocol.offer arms
        exact congrArg Protocol.offer (Protocol.dual_dual_arms arms)
    | .mu n body => by
        simp only [Protocol.dual]
        rw [Protocol.dual_dual body]
    | .var n => by simp only [Protocol.dual]
    | .done => by simp only [Protocol.dual]

  theorem Protocol.dual_dual_arms (arms : List (Label × Protocol)) :
      arms.map (fun e => (e.1, e.2.dual.dual)) = arms := by
    cases arms with
    | nil => rfl
    | cons entry rest =>
        simp only [List.map_cons]
        have he : entry.2.dual.dual = entry.2 := Protocol.dual_dual entry.2
        cases entry with
        | mk l p =>
            simp only [he, Protocol.dual_dual_arms rest]
end

end Gabbro.Core.Ast.Protocol
