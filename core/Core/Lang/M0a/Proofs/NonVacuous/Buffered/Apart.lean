module

public import Core.Lang.M0a.Proofs.Refuted.ListB3
public import Core.Trusted.Proofs.Memory.Litmus.ThreadsA
public import Core.Trusted.Proofs.Goal.ScSatisfiable
public import Core.Trusted.Proofs.Solo.Next.Snoc

/-
  An execution of B no run of A shows (`no_run_shows`): context `0` loads a word twice and finds two values, though the
  threads of the other contexts write nothing but the first value.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- The events of a list with one more behind them. -/
theorem snoc_events {L : List Axiomatic.Ev} {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)} {img ua : Nat → Nat} {c : Ctx}
    {e : Axiomatic.Ev} : ((Execution.ofList L dom0 dur img ua).snoc c e).eventsTo (L.length + 1) = L ++ [e] := by
  refine (Execution.eventsTo_succ (e := e) _ snoc_last).trans ?_
  refine congrArg (· ++ [e]) (Eq.trans ?_ (events_get L))
  exact List.filterMap_congr fun i hi => snoc_event (List.mem_range.mp hi)

theorem no_run_shows (S : Solo ds ss) (C : Still h) {x : Execution} (hx : ∀ i e, x.event i = some e → i < x.size)
    {A B : List Axiomatic.Ev} {k k' : Handle} {e e' : Event}
    (ht : threadOf 0 (x.eventsTo x.size) = A ++ .access k e none 0 :: .access k' e' none 0 :: B)
    (h1 : e.kind = .read) (h1' : e'.kind = .read) (h2 : e.part = {}) (h2' : e'.part = {}) (h3 : e'.loc = e.loc)
    (hc : e.ctx = 0) (hc' : e'.ctx = 0) (hne : e'.value ≠ e.value)
    (others : ∀ c, c ≠ 0 → (stage.decl (refText ds ss)).outside c = false → ∀ z ∈ threadOf c (x.eventsTo x.size),
      z.spares e.loc e.value = true)
    (hout : ∀ es u, ReachesBy (stage.step (refText ds ss) h) (beginAt ds) es u →
      (∀ c, (stage.decl (refText ds ss)).outside c = false →
        threadOf c (eventsOf ds es) = threadOf c (x.eventsTo x.size)) → ∀ (n : Nat) (r : Step),
      (emitted CEv.emit es)[n]? = some r → (stage.decl (refText ds ss)).outside r.ctx = true → ¬ r.sets e.loc) :
    ∀ y, stage.execsA (refText ds ss) h y → ¬ SameThreadsComm (stage.decl (refText ds ss)).outside x y := by
  rintro y ⟨es, u, hr, rfl⟩ hs
  rw [S.init] at hr
  rw [S.start] at hs
  have hy : ∀ c, (stage.decl (refText ds ss)).outside c = false →
      threadOf c (eventsOf ds es) = threadOf c (x.eventsTo x.size) := fun c hc => by
    have h5 := hs c _ _ hc (threadIsC_courseOf hx c)
      (threadIsC_courseOf (fun i e he => (List.getElem?_eq_some_iff.mp he).1) c)
    rw [(threadIsC_courseOf hx c).eq hx,
      (threadIsC_courseOf (fun i e he => (List.getElem?_eq_some_iff.mp he).1) c).eq
        (fun i e he => (List.getElem?_eq_some_iff.mp he).1)] at h5
    exact (h5.trans (congrArg (threadOf c) (events_get _))).symm
  refine no_other_word (u₀ := beginAt ds) hr (fun _ h => by cases h) C S.inside ((hy 0 S.inside).trans ht) h1 h1' h2 h2'
    h3 hc hc' hne (fun c hc ho z hz => others c hc ho z ?_)
    fun n r h1 h2 _ => hout es u hr hy n r h1 h2
  rw [← hy c ho]
  exact hz

/-- The events `L`, the last of context `0` a load, with one more load of the same word that finds another value. -/
theorem late_apart (S : Solo ds ss) (C : Still h) {L A : List Axiomatic.Ev}
    {dom0 : Ctx → Nat} {dur : Option (Nat × Nat)}
    {img ua : Nat → Nat} {k k' : Handle} {e ev : Event} {d : Nat}
    (hx : ((Execution.ofList L dom0 dur img ua).snoc 0 (.access k' ev none d)).WellFormed)
    (ht : threadOf 0 L = A ++ [.access k e none 0])
    (h1 : e.kind = .read) (h1' : ev.kind = .read) (h2 : e.part = {}) (h2' : ev.part = {}) (h3 : ev.loc = e.loc)
    (hc : e.ctx = 0) (hc' : ev.ctx = 0) (hne : ev.value ≠ e.value)
    (others : ∀ c, c ≠ 0 → (stage.decl (refText ds ss)).outside c = false → ∀ z ∈ threadOf c L,
      z.spares e.loc e.value = true)
    (hout : ∀ es u, ReachesBy (stage.step (refText ds ss) h) (beginAt ds) es u →
      (∀ c, (stage.decl (refText ds ss)).outside c = false →
        threadOf c (eventsOf ds es) = threadOf c (L ++ [.access k' ev none d])) → ∀ (n : Nat) (r : Step),
      (emitted CEv.emit es)[n]? = some r → (stage.decl (refText ds ss)).outside r.ctx = true → ¬ r.sets e.loc) :
    ∀ y, stage.execsA (refText ds ss) h y → ¬ SameThreadsComm (stage.decl (refText ds ss)).outside
      ((Execution.ofList L dom0 dur img ua).snoc 0 (.access k' ev none d)) y := by
  have hs := fun c => congrArg (threadOf c) (snoc_events (L := L) (dom0 := dom0) (dur := dur) (img := img) (ua := ua)
    (c := 0) (e := .access k' ev none d))
  refine no_run_shows S C (A := A) (B := []) (k := k) (e := e) (k' := k') (e' := { ev with rf := none, base := none })
    (fun i e h => hx.lt h) ((hs 0).trans ?_) h1 h1' h2 h2' h3 hc hc' hne (fun c hc₁ ho z hz => ?_)
    fun es u hr h => hout es u hr fun c hc => (h c hc).trans (hs c)
  · rw [threadOf_append, ht, List.append_assoc, threadOf_single,
      if_pos ⟨Ev.inThread_iff.mpr ⟨rfl, .inr (.inr ⟨hc', rfl⟩)⟩, rfl⟩]
    rfl
  · have hz : z ∈ threadOf c (L ++ [.access k' ev none d]) := hs c ▸ hz
    rw [threadOf_append, threadOf_single, if_neg fun g => ?_, List.append_nil] at hz
    · exact others c hc₁ ho z hz
    · rcases Ev.inThread_iff.mp g.1 with ⟨-, h | h | ⟨h, -⟩⟩
      · cases h
      · cases h
      · exact hc₁ (h.symm.trans hc')

end Gabbro.Core.Lang.M0a
