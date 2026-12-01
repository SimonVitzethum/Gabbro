module

public import Core.Trusted.Proofs.Bridge.Control.Local

/-
  Barriers, answer provenance and declared jumps in the reading of an admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem event_eq_jump {rd : Reader} {r : Step} {c t : Nat} (h : rd.event r = Ev.jump c t) : r = .jump c t := by
  cases r with
  | jump a b =>
      simp only [Reader.event, Ev.jump.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem event_eq_declare {rd : Reader} {r : Step} {c t : Nat} (h : rd.event r = Ev.declare c t) :
    r = .declare c t := by
  cases r with
  | declare a b =>
      simp only [Reader.event, Ev.declare.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | _ => cases h

theorem groups_apply {s : State} {r : Step} : (Step.apply s r).groupMembers = s.groupMembers := by
  cases r <;> rfl

/-- Barrier groups stay as declared, and every barrier event of the run is one of a group of one. -/
def BarrierInv (groups : Nat → List Ctx) : List Ev → Reader → Book → Prop :=
  fun P rd _ => rd.state.groupMembers = groups ∧
    ∀ (j : Nat) (e : Ev), P[j]? = some e →
      (∀ c g kk, e = .barrier c g kk → groups g = [c]) ∧ (∀ c g kk, e = .arrive c g kk → groups g = [c])

theorem barrierInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat}
    {groups : Nat → List Ctx} : Kept d0 m0 d budget (BarrierInv groups) := by
  intro P rd k r _ hi _ _ hadm
  obtain ⟨hgr, hall⟩ := hi
  have hs := adm_step hadm
  refine ⟨?_, ?_⟩
  · show (Step.apply rd.state r).groupMembers = groups
    rw [groups_apply, hgr]
  · intro j e hj
    rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨_, heq⟩
    · exact hall j e hj'
    · subst heq
      refine ⟨?_, ?_⟩
      · intro c g kk he
        have hr := event_eq_barrier he
        subst hr
        rw [← hgr]
        exact holds_of_decide hs
      · intro c g kk he
        have hr := event_eq_arrive he
        subst hr
        rw [← hgr]
        exact holds_of_decide hs

/-- Barriers in the reading of an admitted run are complete. -/
theorem barrierComplete_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : BarrierComplete (readB p run) := by
  obtain ⟨_, _, _, hall⟩ := kept_readB (barrierInv_kept (groups := p.groups)) ⟨rfl, fun j e hj => by cases hj⟩ h
  refine ⟨?_, ?_⟩
  · intro i c g kk hi
    have hg := (hall i _ hi).1 c g kk rfl
    refine ⟨?_, ?_⟩
    · show c ∈ p.groups g
      rw [hg]
      exact List.Mem.head _
    · intro c' hm hne
      have hm' : c' ∈ p.groups g := hm
      rw [hg] at hm'
      exact absurd (List.mem_singleton.mp hm') hne
  · intro i c g kk hi
    have hg := (hall i _ hi).2 c g kk rfl
    show c ∈ p.groups g
    rw [hg]
    exact List.Mem.head _

/-- Every answer in the reading of an admitted run follows an ask of its question. -/
theorem askProvenance_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : AskProvenance (readB p run) := by
  obtain ⟨_, _, hw⟩ := wInv_run run [] (startReader p) Book.empty (wInv_start p (fun _ => p.dom0) p.groups) h
  rw [List.nil_append] at hw
  intro i c m hi
  obtain ⟨a, c', _, ha⟩ := hw.askedEvent m.qid (hw.recvAsked i c m hi)
  exact ⟨a, c', ha, .sw (Or.inr (Or.inr (Or.inr (Or.inr ⟨c', c, m, m.qid, ha, hi, rfl⟩))))⟩

/-- Every declared target is declared by an event of its context, and every jump follows such a
    declaration of its own context. -/
def JumpInv : List Ev → Reader → Book → Prop :=
  fun P _ k => (∀ ct ∈ k.declares, ∃ a, a < P.length ∧ P[a]? = some (Ev.declare ct.1 ct.2)) ∧
    ∀ (j c t : Nat), P[j]? = some (Ev.jump c t) → ∃ a, a < j ∧ P[a]? = some (Ev.declare c t)

theorem declares_update {k : Book} {r : Step} {ct : Ctx × Nat} (h : ct ∈ (k.update r).declares) :
    ct ∈ k.declares ∨ ∃ c t, r = .declare c t ∧ ct = (c, t) := by
  cases r with
  | declare c t =>
      rcases List.mem_cons.mp h with h1 | h1
      · exact Or.inr ⟨c, t, rfl, h1⟩
      · exact Or.inl h1
  | _ => exact Or.inl h

theorem jumpInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget JumpInv := by
  intro P rd k r _ hi _ _ hadm
  obtain ⟨hdec, hjump⟩ := hi
  have hs := adm_step hadm
  refine ⟨?_, ?_⟩
  · intro ct hct
    rcases declares_update hct with hold | ⟨c, t, rfl, rfl⟩
    · obtain ⟨a, ha, hev⟩ := hdec ct hold
      refine ⟨a, ?_, ?_⟩
      · rw [len_append_one]
        exact Nat.lt_succ_of_lt ha
      · rw [get_append_lt ha]
        exact hev
    · refine ⟨P.length, ?_, get_append_len⟩
      rw [len_append_one]
      exact Nat.lt_succ_self _
  · intro j c t hj
    rcases get_append_cases hj with ⟨hjl, hj'⟩ | ⟨rfl, heq⟩
    · obtain ⟨a, ha, hev⟩ := hjump j c t hj'
      exact ⟨a, ha, by rw [get_append_lt (Nat.lt_trans ha hjl)]; exact hev⟩
    · have hr := event_eq_jump heq.symm
      subst hr
      obtain ⟨a, ha, hev⟩ := hdec (c, t) (holds_of_decide hs)
      exact ⟨a, ha, by rw [get_append_lt ha]; exact hev⟩

/-- Every jump in the reading of an admitted run goes to a target its context declared before. -/
theorem jumpDeclared_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : JumpDeclared (readB p run) := by
  obtain ⟨_, _, _, hj⟩ := kept_readB jumpInv_kept ⟨(fun ct hct => by cases hct), (fun j c t hj => by cases hj)⟩ h
  intro i c t hi
  obtain ⟨a, ha, hev⟩ := hj i c t hi
  exact ⟨a, c, hev, hb_po ha hev hi rfl⟩

end Gabbro.Core.Bridge
