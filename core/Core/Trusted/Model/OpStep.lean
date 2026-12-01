module

public import Core.Trusted.Model.Op

/-
  The reference step each operation names, with the control after it. `ch` is the choice of the
  outside where an operation reads one (the payload of an answer, a clock reading); every other
  operation ignores it.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

/-- The outcome of operation `o` by context `c` with control `cs` in state `s`, the outside choosing
    `ch`. -/
def opOutcome (s : Sys) (c : Ctx) (cs : CtxState) (ch : Nat) : Op → Outcome
  | .alloc base size label kind purpose dur dst =>
      let b := base.eval cs
      let gen : Nat := (s.ref.cells b).elim 0 fun cell => cell.gen + 1
      .here s c (.alloc c b (size.eval cs) label kind purpose dur)
        { cs.adv with caps := upd cs.caps dst (some { loc := b, gen := gen, write := true }) }
  | .free k dur => .viaCap s c cs k true fun cap => .free c cap dur
  | .load k off order r auth dur => .access s c cs k off .read order 0 (some r) auth dur
  | .store k off order v auth dur => .access s c cs k off .write order (v.eval cs) none auth dur
  | .rmw k off order v r auth dur => .access s c cs k off .rmw order (v.eval cs) (some r) auth dur
  | .send qid label payload channel released auth =>
      match citeAnswer cs auth with
      | none => .fail
      | some m =>
          .here s c (.send c { qid := qid, label := label, payload := payload.eval cs } channel released m)
            cs.adv
  | .recv qid label r q =>
      let m : Msg := { qid := qid, label := label, payload := ch }
      .here s c (.recv c m) { cs.adv with regs := upd cs.regs r ch, msgs := upd cs.msgs q (some m) }
  | .grant to k auth =>
      match cs.caps k, citeAnswer cs auth with
      | some cap, some m =>
          let d := to.eval cs
          let ctxs1 := upd s.ctxs c (some { cs.adv with caps := upd cs.caps k none })
          let ctxs2 := match ctxs1 d with
            | none => ctxs1
            | some ds => upd ctxs1 d (some { ds with inbox := ds.inbox ++ [cap] })
          .go (.grant c d cap m) ctxs2 s.next
      | _, _ => .fail
  | .quarantine k => .viaCap s c cs k true fun cap => .quarantine c cap
  | .halt => .here s c (.endCtx c) { cs with done := true }
  | .spawn entry d r =>
      let c' := s.next
      .go (.spawn c c' d)
        (upd (upd s.ctxs c (some { cs.adv with regs := upd cs.regs r c' })) c' (some (CtxState.start entry)))
        (s.next + 1)
  | .join other =>
      let o := other.eval cs
      match s.ctxs o with
      | some _ => if s.ref.ended o = true then .here s c (.join c o) cs.adv else .wait
      | none => .fail
  | .switchDomain d => .here s c (.switchDomain c d) cs.adv
  | .clockRead r => .here s c (.clockRead c ch) { cs.adv with regs := upd cs.regs r ch }
  | .crypto key nonce purpose algoFrom dur =>
      let nonceLoc : Option (Option Loc) := match nonce with
        | none => some none
        | some k => (cs.caps k).map fun cap => some cap.loc
      match cs.caps key, nonceLoc, citeAnswer cs algoFrom with
      | some kc, some nl, some af => .here s c (.crypto c kc nl purpose af dur) cs.adv
      | _, _, _ => .fail
  | .wrap key dest =>
      match cs.caps key, cs.caps dest with
      | some kc, some dc => .here s c (.wrap c kc dc.loc) cs.adv
      | _, _ => .fail
  | .lockAcquire l rank =>
      .here s c (.lockAcquire c l rank) (if s.ref.locks l = none then cs.adv else cs)
  | .lockRelease l => .here s c (.lockRelease c l) cs.adv
  | .ask qid => .here s c (.ask c qid) cs.adv
  | .devicePhase k phase => .viaCap s c cs k false fun cap => .devicePhase c cap.loc (phase.eval cs)
  | .suspend => .here s c (.suspend c) cs.adv
  | .resume core => .here s c (.resume c core) cs.adv
  | .stopCore core => .here s c (.stopCore c core) { cs with done := true }
  | .persist k => .viaCap s c cs k false fun cap => .persist c cap
  | .ctEq a b dur =>
      match cs.caps a, cs.caps b with
      | some ca, some cb => .here s c (.ctEq c ca.loc cb.loc dur) cs.adv
      | _, _ => .fail
  | .barrier grp => .here s c (.barrier c grp) cs.adv
  | .protect k rights =>
      match cs.caps k with
      | none => .fail
      | some cap =>
          .here s c (.protect c cap rights) { cs.adv with caps := upd cs.caps k (some { cap with rights := rights }) }
  | .declare target => .here s c (.declare c target) cs.adv
  | .jump target => .here s c (.jump c target) { cs with pc := target }
  | .fence order => .here s c (.fence c order) cs.adv
  | .revoke k => .viaCap s c cs k true fun cap => .revoke c cap
  | .erase k => .viaCap s c cs k false fun cap => .erase c cap
  | .takeBack k => .viaCap s c cs k true fun cap => .takeBack c cap
  | .arrive grp => .here s c (.arrive c grp) cs.adv

/-- How many answers of the outside an operation takes: one for a receive and a clock reading. -/
def Op.inputs : Op → Nat
  | .recv .. => 1
  | .clockRead .. => 1
  | _ => 0

end Gabbro.Core.Model
