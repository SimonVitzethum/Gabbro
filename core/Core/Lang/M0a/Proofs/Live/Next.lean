module

public import Core.Lang.M0a.Proofs.Live.Count
public import Core.Trusted.Proofs.Solo.Next.Adds
public import Core.Trusted.Proofs.Runs.Flow.Same.Events

/-
  Wherever the program context stands in an execution of B in which it has not ended, it can go on by one event of its
  own (`Ran.next`): no instruction of an accepted text waits for another context or breaks a guarantee.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

/-- The event neither accesses memory nor frees a cell. -/
def _root_.Gabbro.Core.Axiomatic.Ev.bare : Ev → Bool
  | .access .. | .free .. => false
  | _ => true

/-- An instruction with a bare event is what the context does next. -/
theorem _root_.Gabbro.Core.Axiomatic.Solo.bare {code : Code} {t t' : TCtl} {ins : Instr} {e : Ev} (S : Solo x hw)
    (hh : x.handoff = canonicalHandoff x.event) (h1 : t.owed = none) (h2 : code.instr t.pc = some ins)
    (h3 : Emits (x.snoc 0 e) hw (x.lasts hw t) 0 x.size (t.atJoin code.joinAt) ins e t') (ha : e.Adds)
    (hb : e.bare = true) : x.Adds code hw t e :=
  S.does hh h1 h2 ha (fun _ _ _ _ he => by subst he; cases hb) (fun _ _ _ he => by subst he; cases hb) h3

/-- From a control on a path of the machine of registers the context can do its next event. -/
theorem Joined.goes (hp : p.Accepted) (S : Solo x hw) (hh : x.handoff = canonicalHandoff x.event) {t : TCtl}
    {z len : Nat}
    {M0 M : Regs} {tr : List Exchange} (J : Joined p x x.size t z len M0 M tr) :
    ∃ e, x.Adds (elaborateText p.text) hw t e := by
  cases h0 : t.owed with
  | some q => exact S.owes hh h0
  | none =>
  rcases hp.stand J.reset J.path with hq | ⟨s, h1, ⟨h2, h3⟩, -⟩
  · rcases hq with ⟨r, v, h1⟩ | ⟨o, r, a, b, h1⟩ | ⟨k, h1⟩ | ⟨r, k, h1⟩
    · exact S.ticks hh h0 h1 fun _ _ => .const r v
    · exact S.ticks hh h0 h1 fun _ _ => .arith o r a b
    · exact S.ticks hh h0 h1 fun _ _ => .jump k
    · by_cases hr : t.reg r = 0
      · exact S.ticks hh h0 h1 fun _ _ => .branchNext r k hr
      · exact S.ticks hh h0 h1 fun _ _ => .branchTaken r k hr
  · cases s with
    | load r k off =>
      obtain ⟨ws, h5, h6, h7⟩ := J.place S h2
      obtain ⟨a, H⟩ := J.cells.has k ws h5
      have al := H.alive S J.cells.up
      obtain ⟨w, N⟩ := H.word _ _ (List.getElem?_eq_getElem h6)
      obtain ⟨h8, h9, h10⟩ := S.takes (h := t.cap k) (d := x.lasts hw t (.load r k off .na 0 1)) J.cells.tidy H.mine al
        (Nat.le_add_right _ _) (Nat.add_lt_add_left h6 _) N
      rw [← h7] at h8 h10
      refine ⟨_, S.does hh h0 h1 ?_ h8 ?_ (.load r k off .na 0 1 (some w) _ 0 ?_ (fun _ h => ?_) ?_)⟩
      · exact rfl
      · exact fun _ _ _ h => nomatch h
      · refine (S.twin hh ?_).updateValue h9 h10
        exact rfl
      · cases h; exact h9
      · refine S.mark hh ?_ H.mine J.cells.tidy al
        exact rfl
    | store k off v =>
      refine ⟨_, S.does hh h0 h1 ?_ ?_ ?_ (.store k off v .na 0 1 none none none 0 rfl
        ((if_pos (rfl : (1 : Width).bytes (t.atJoin (elaborateText p.text).joinAt).reg = {})).mpr rfl))⟩
      · exact rfl
      · exact fun _ _ _ _ h => by cases h; exact ⟨⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
      · exact fun _ _ _ h => nomatch h
    | free k =>
      obtain ⟨ws, h5⟩ := Option.ne_none_iff_exists'.mp h2
      obtain ⟨a, H⟩ := J.cells.has k ws h5
      refine ⟨_, S.does hh h0 h1 ?_ ?_ ?_ (.free k 0 ?_)⟩
      · exact rfl
      · exact fun _ _ _ _ h => nomatch h
      · exact fun _ _ _ h => by cases h; exact ⟨a, _, H.mine⟩
      · refine S.mark hh ?_ H.mine J.cells.tidy (H.alive S J.cells.up)
        exact rfl
    | allocS k st sz =>
      refine ⟨_, S.bare hh h0 h1 (.allocSFail k st sz 0 0 0 _ false (x.domain0 0) ?_) rfl rfl⟩
      refine (domain_plain (S.twin hh ?_).py).mpr rfl
      exact rfl
    | send q v c =>
      exact ⟨_, S.bare hh h0 h1 (.send q v 0 c false none none rfl) rfl rfl⟩
    | ask q =>
      exact ⟨_, S.bare hh h0 h1 (.ask q) rfl rfl⟩
    | more x on => exact (x.not_form on _ (hp.instrForm h1)).elim
    | assert r =>
      exact ⟨_, S.bare hh h0 h1 (.assert r) rfl rfl⟩
    | take m q =>
      obtain ⟨t', h4⟩ := S.takeAtEnd hh hw.hash m q (t.atJoin (elaborateText p.text).joinAt)
      exact S.ticks hh h0 h1 h4
    | present r m => exact S.ticks hh h0 h1 fun _ _ => .msgPresent r m
    | payload r m => exact S.ticks hh h0 h1 fun _ _ => .msgPayload r m
    | stop => exact S.halts hh h0 h1

/-- An execution of the text in which the program context has not ended goes on by one event of the context. -/
theorem Ran.next (hp : p.Accepted) (hs : Selected p.text hw) {t1 : Ctx → TCtl} {img ua0 : Nat → Nat} (R : Ran p hw t0 x)
    (X : ExecutionOfFrom (elaborateText p.text) hw (Decl.ofText p.text).outside (Decl.ofText p.text).device
      (Decl.ofText p.text).clearance (domainsOfText p.text) t1 img ua0 x) (h1 : t1 0 = t0 0) (hn : x.NotEnded 0) :
    ∃ e : Ev, e.Adds ∧ ExecutionOfFrom (elaborateText p.text) hw (Decl.ofText p.text).outside
        (Decl.ofText p.text).device
      (Decl.ofText p.text).clearance (domainsOfText p.text) t1 img ua0 (x.snoc 0 e) := by
  have S := R.solo hp hs
  have hm := (hp.calm hs).main
  have hh := X.parts.2.2.2.2.2
  obtain ⟨evs, u, h2, ⟨_, _, _, _, _, J, -⟩, h3⟩ := R.paced hp hs hn
  obtain ⟨e, A⟩ := J.goes hp S hh
  refine ⟨e, A.adds, X.snoc S hm (fun c h1 h2 => ?_) A.adds A.takes A.frees h2 ?_⟩
  · rw [h2, hm] at h1; cases h1
  · rw [h1]
    exact h3 (S.carries hh A.adds) _ A.runs

end Gabbro.Core.Lang.M0a
