module

public import Core.Lang.M0a.Proofs.Refuted.ListB3
public import Core.Trusted.Proofs.Memory.Litmus.OwnB

/-
  A run of a text whose last load finds an older word on machine B (`late_fit`): where the run goes on with a plain load
  of context `0`, B also goes on with that load of a plain write of the context itself, whatever another context wrote
  meanwhile.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- The events of a run without answers, locks, crashes and accesses that order anything. -/
def ordinary : Axiomatic.Ev → Bool
  | .access _ e a _ => (e.order == .na || e.order == .rlx) && !(e.kind == .rmw) && a.isNone && e.part == {} &&
      e.base.isNone
  | .spawn _ _ d => d == 0
  | .spawnFail .. | .alloc .. | .allocFail .. | .share .. | .tick .. | .touch .. => true
  | _ => false

theorem ordinary_shared {e : Axiomatic.Ev} (h : ordinary e = true) : e.Shared := by
  cases e with
  | access _ e a _ =>
    obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(Bool.or_eq_true_iff.mp h1).imp beq_iff_eq.mp beq_iff_eq.mp, fun g => (by rw [g] at h2; cases h2),
      Option.isNone_iff_eq_none.mp h3, beq_iff_eq.mp h4, Option.isNone_iff_eq_none.mp h5⟩
  | _ => first | trivial | cases h

theorem ordinary_lockless {e : Axiomatic.Ev} (h : ordinary e = true) : e.lockless = true := by
  cases e <;> first | rfl | cases h

theorem ordinary_goesOn {e : Axiomatic.Ev} (h : ordinary e = true) : e.goesOn = true := by
  cases e <;> first | rfl | cases h

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- An execution without answers goes on with an access of a context of the program: what `execsB` asks beside the
    axioms holds of the longer one. -/
theorem execsB_snoc {M : CodeModel} {p : String} {x : Execution} {k : Handle} {ev : Event} {d : Nat}
    (hx : M.execsB p h x) (hr : ∀ i c m, x.event i ≠ some (.recv c m)) (hc : ev.ctx = 0)
    (ho : (M.decl p).outside 0 = false)
    (hE : ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p)
      (x.snoc 0 (.access k ev none d))) : M.execsB p h (x.snoc 0 (.access k ev none d)) := by
  obtain ⟨h0, h1, -, -, h4, h5, h6, h7, h8, h9⟩ := hx
  have hW := h0.2.2.1
  have old : ∀ {i e}, (x.snoc 0 (.access k ev none d)).event i = some e → x.event i = some e ∨
      e = .access k ev none d := fun h => (snoc_cases hW h).imp And.right And.right
  refine ⟨hE, h1, fun i c m h => ?_, fun _ i c m h => ?_, fun i k' e a d' h h' => ?_, fun i l v h => ?_,
    fun i c b s g o l kd p' du ly sh h => ?_, fun i c b s g o l kd p' du ly sh w h => ?_, fun i c d' k' a sh h => ?_,
    fun i c d' k' sh h => ?_⟩
  · rcases old h with h | h
    · exact absurd h (hr _ _ _)
    · cases h
  · rcases old h with h | h
    · exact absurd h (hr _ _ _)
    · cases h
  · rcases old h with h | h
    · exact h4 _ _ _ _ _ h h'
    · cases h
      rw [hc, ho] at h'
      cases h'
  · rcases old h with h | h
    · exact h5 _ _ _ h
    · cases h
  · rcases old h with h | h
    · exact h6 _ _ _ _ _ _ _ _ _ _ _ _ h
    · cases h
  · rcases old h with h | h
    · exact h7 _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · cases h
  · rcases old h with h | h
    · exact h8 _ _ _ _ _ _ h
    · cases h
  · rcases old h with h | h
    · exact h9 _ _ _ _ _ h
    · cases h

/-- **A load of an older word.** The run `es` goes on with a plain load of context `0`; machine B then has the execution
    in which this load finds the write `w` of the same context, behind which the context wrote nothing. -/
theorem late_fit (S : Solo ds ss)
    (hr : ∀ pc op r k off v o ty w, refInstr ds.length ss pc ≠ some (.rmw op r k off v o ty w))
    {es : List (Option CEv)} {e₁ : Option CEv} (h0 : stage.execsB (refText ds ss) h (readOf ds es))
    (h1 : stage.execsB (refText ds ss) h (readOf ds (es ++ [e₁]))) {k k' : Handle} {ev e' : Event} {d d' w : Nat}
    {a' : Option Nat} {N : List Axiomatic.Ev}
    (hN : eventsOf ds (es ++ [e₁]) = eventsOf ds es ++ .access k ev none d :: N)
    (ha : (eventsOf ds (es ++ [e₁])).all ordinary = true) (hq : N.all Ev.resting = true)
    (T : Endmost (eventsOf ds es) 0 w) (hw : (eventsOf ds es)[w]? = some (.access k' e' a' d'))
    (hw' : e'.kind.writes = true) (hl : e'.loc = ev.loc) (hc : ev.ctx = 0) (hk : ev.kind = .read) (hp : ev.part = {})
    (hb : ev.base = none) (hna : ev.order = .na) :
    stage.execsB (refText ds ss) h
      ((readOf ds es).snoc 0 (.access k { ev with value := e'.value, rf := some w } none d)) := by
  have ho : ∀ i e, (readOf ds (es ++ [e₁])).event i = some e → ordinary e = true := fun i e he =>
    List.all_eq_true.mp ha e (List.mem_of_getElem? he)
  have ho' : ∀ i e, (readOf ds es).event i = some e → ordinary e = true := fun i e he =>
    ho i e (by
      show (eventsOf ds (es ++ [e₁]))[i]? = _
      rw [hN, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
      exact he)
  have hz : readOf ds (es ++ [e₁]) = Execution.ofList (eventsOf ds es ++ .access k ev none d :: N) (fun _ => 0)
      (durableIn ds) := congrArg (fun L => Execution.ofList L (fun _ => 0) (durableIn ds)) hN
  have hd : stage.initDom (refText ds ss) = fun _ => 0 := S.dom
  have hs : ∀ {c₁ c' d}, ordinary (.spawn c₁ c' d) = true → d = 0 := fun h => beq_iff_eq.mp h
  have he : (readOf ds (es ++ [e₁])).event (readOf ds es).size = some (.access k ev none d) := by
    show (eventsOf ds (es ++ [e₁]))[(eventsOf ds es).length]? = _
    rw [hN, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  refine execsB_snoc h0 (fun i c m h => by cases ho' _ _ h) hc S.inside ?_
  exact ExecutionOfFrom.late h0.1 h1.1 (hz ▸ ofList_extends _) rfl (fun i e h => ordinary_shared (ho' i e h))
    (fun i e h => ordinary_shared (ho i e h)) (fun s c₁ c' d h => hs (ho' _ _ h))
    (fun s c₁ c' d h => hs (ho _ _ h)) S.inside
    (fun pc op r k off v o ty w g => hr pc op r k off v o ty w ((S.instr pc).symm.trans g)) he hc hk hp hb hna
    (fun j b s g o l kd p hj => Nat.lt_of_not_le fun hle => by
      have h3 : ∀ {e : Axiomatic.Ev}, (readOf ds (es ++ [e₁])).event j = some e → e.resting = false → False := by
        intro e g1 g2
        rcases Nat.eq_or_lt_of_le hle with rfl | hlt
        · cases he.symm.trans g1
          change (ev.order == .na && !ev.kind.writes) = false at g2
          rw [hna, hk] at g2
          cases g2
        · have g3 : (eventsOf ds (es ++ [e₁]))[j]? = some e := g1
          have hlt : (eventsOf ds es).length < j := hlt
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hlt
          rw [hN, List.getElem?_append_right (by omega),
            show (eventsOf ds es).length + n + 1 - (eventsOf ds es).length = n + 1 by omega,
            List.getElem?_cons_succ] at g3
          rw [List.all_eq_true.mp hq e (List.mem_of_getElem? g3)] at g2
          cases g2
      rcases hj with ⟨_, _, _, _, hj⟩ | ⟨_, _, _, _, _, hj⟩ <;> exact h3 hj rfl)
    (fun i _ _ h => by rcases h with h | h <;> cases ho' _ _ h) (fun i e h => ordinary_lockless (ho' i e h))
    (fun i e h _ => ordinary_goesOn (ho' i e h)) (List.getElem?_eq_some_iff.mp hw).1 ⟨_, _, _, _, hw, hw', hl, rfl⟩
    (fun u _ hu => T.no_later hw u _ hu)

end Gabbro.Core.Lang.M0a
