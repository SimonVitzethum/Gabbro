module

public import Core.Trusted.Runs.CodeOutside
public import Core.Trusted.Proofs.Platform.S.Looks

/-!
  Two facts about answers that a stage with several contexts and with waiting calls has to respect. An answer reaches a
  context of A whether or not that context has ended, but on S only a running thread that nobody stops makes a call.
  And a waiting call that a signal cuts short leaves the thread as an answer with the payload `2 ^ 64 - 4` does, while
  only the answer is an exchange: an image has to treat this one payload as no answer.
-/

@[expose] public section

namespace Gabbro.Core

open Ref in
/-- Whether a context has ended plays no part in whether an answer may reach it. -/
theorem recv_ignores_end {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State} {c : Ctx}
    {m : Msg} (e : Ctx → Bool) :
    OutsideStep decl hw conf faults crashes { s with ended := e } (.recv c m) ↔
      OutsideStep decl hw conf faults crashes s (.recv c m) := Iff.rfl

namespace S

/-- Only a thread that has not finished and that nobody stops makes a system call. -/
theorem call_needs_running {os : Os} {code : Nat → Option SInstr} {hw : SHw} {s s' : SState} {k n r : Nat}
    {args : List Nat} {ps : List Pending} (h : SStep code os hw s (.call k n args r ps) s') :
    ∃ t, s.threads k = some t ∧ t.done = false ∧ k ∉ s.stopping.map Prod.fst := by
  cases h with
  | call ht hd _ _ _ _ _ _ _ _ hs _ => exact ⟨_, ht, hd, hs⟩

/-- Where a waiting call may answer `2 ^ 64 - 4` and signals come, a signal may cut the call short instead, and the
    thread and the memory are then the same as after that answer. -/
theorem signal_as_answer {c : OsContract} {os : Os} (ho : OsOk c os) {code : Nat → Option SInstr} {hw : SHw}
    {s s' : SState} {k n : Nat} {args : List Nat} {t : Thread}
    (h : SStep code os hw s (.call k n args (wordMod - 4) []) s') (ht : s.threads k = some t)
    (hb : os.blocks n args = true) (hg : os.signals = true) (hm : os.maps n args (wordMod - 4) = none)
    (hx : os.exits n = false) (hk : ∀ r, c.io.keeps r = true) (hf : c.io.keepsFlags = true)
    (hr : ∀ r, t.reg r < wordMod) :
    ∃ s'', SStep code os hw s (.intr k) s'' ∧ s''.threads k = s'.threads k ∧ s''.mem = s'.mem := by
  cases h with
  | call ht' hd hc _ _ _ ho' _ _ _ hs _ =>
    obtain rfl := Option.some.inj (ht.symm.trans ht')
    refine ⟨_, SStep.intr ht hd (ho' hb).1 hc hb hg hs, ?_, ?_⟩
    · have h1 : ∀ q, word (os.callRegs (t.reg .rax) t.args t.reg t.flags q) = t.reg q := by
        intro q
        rw [ho.keepsRegs _ _ _ _ _ (hk q)]
        exact Nat.mod_eq_of_lt (hr q)
      have h2 : ((wordMod - 4 : Nat) == 0) = false := rfl
      simp only [callState, if_true, hm, h1, h2, hx, hd, ho.keepsFlags _ _ _ _ hf, Option.isSome_none, Bool.and_false,
        Bool.or_self, Bool.false_eq_true, if_false, wordPendings, List.flatMap_nil, List.append_nil, Thread.set,
        Thread.next]
    · have h2 : ((wordMod - 4 : Nat) == 0) = false := rfl
      simp only [callState, hm, h2, Option.isSome_none, Bool.and_false, Bool.or_self, Bool.false_eq_true, if_false]

/-- A signal that cuts a waiting call short exchanges nothing. -/
theorem signal_no_exchange {img : SImage} (tr : STrace) {s : SState} {k : Nat} :
    exchangesAll img (tr ++ [(s, .intr k)]) = exchangesAll img tr := by
  unfold exchangesAll
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  refine (congrArg₂ (· ++ ·) (filterMap_range_congr _ fun i hi => ?_) (show _ = [] from ?_)).trans (List.append_nil _)
  · rw [List.getElem?_append_left hi]
  · simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_concat_length]

end S

end Gabbro.Core
