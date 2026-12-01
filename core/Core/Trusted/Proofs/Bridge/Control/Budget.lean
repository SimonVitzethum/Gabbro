module

public import Core.Trusted.Proofs.Bridge.Control.Crash2

/-
  Budgets in the reading of every admitted run. The durations of any set of distinct events read so far
  that contexts performed while in domain `d` add up to at most the time `Ref` charged to `d`, and that
  time stays within the declared budget of `d`.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- Distinct events read so far in domain `d` take at most the time charged to `d`, and that time stays
    within the budget. -/
structure BInv (budget : Domain → Option Nat) (dom0 : Nat) (P : List Ev) (rd : Reader) : Prop where
  sum : ∀ (d : Domain) (is : List Nat), is.Nodup → (∀ i, i ∈ is → ∃ e, P[i]? = some e ∧ DA P dom0 e.ctx i d) →
    (is.filterMap fun i => P[i]?.map Ev.duration).sum ≤ rd.state.elapsed d
  bound : ∀ (d : Domain) (b : Nat), budget d = some b → rd.state.elapsed d ≤ b

theorem fm_congr {is : List Nat} {f g : Nat → Option Nat} (h : ∀ i, i ∈ is → f i = g i) :
    is.filterMap f = is.filterMap g := by
  induction is with
  | nil => rfl
  | cons a t ih =>
      rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
        ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem charge_elapsed (s : State) (c : Ctx) (dur : Nat) (d : Domain) :
    (s.charge c dur).elapsed d = s.elapsed d + (if s.dom c = d then dur else 0) := by
  show upd s.elapsed (s.dom c) (s.elapsed (s.dom c) + dur) d = _
  unfold upd
  by_cases h : s.dom c = d
  · subst h
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg (fun h' => h h'.symm), if_neg h, Nat.add_zero]

/-- A step charges its duration to the domain of its context and nothing else. -/
theorem elapsed_apply (s : State) (r : Step) (d : Domain) :
    (Step.apply s r).elapsed d = s.elapsed d + (if s.dom r.ctx = d then r.dur else 0) := by
  cases r <;> first
    | exact charge_elapsed _ _ _ d
    | (show _ = _ + (if _ then 0 else 0)
       rw [ite_self, Nat.add_zero]
       rfl)

theorem ev_dur (rd : Reader) (r : Step) : (rd.event r).duration = r.dur := by
  cases r <;> rfl

theorem ev_ctx {k : Book} {rd : Reader} {r : Step} (hadm : admitted k rd.state r = true) :
    r.dur = 0 ∨ (rd.event r).ctx = r.ctx := by
  cases r with
  | access c via ev ab dur => exact Or.inr (adm_access hadm c via ev ab dur rfl)
  | _ => first
    | exact Or.inl rfl
    | exact Or.inr rfl

theorem bInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d0 : Nat} {budget : Domain → Option Nat}
    {dom0 : Nat} (hbi : BInv budget dom0 P rd) (hdi : DomInv dom0 P rd) (hg : stepGuarantees d0 budget rd.state r)
    (hadm : admitted k rd.state r = true) : BInv budget dom0 (P ++ [rd.event r]) (rd.next P.length r) := by
  have hlast : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  refine ⟨?_, fun d b hb => hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 d b hb⟩
  intro d is hnd hall
  show _ ≤ (Step.apply rd.state r).elapsed d
  rw [elapsed_apply]
  have old : ∀ js : List Nat, js.Nodup → (∀ i, i ∈ js → i ≠ P.length) → (∀ i, i ∈ js → i ∈ is) →
      (js.filterMap fun i => (P ++ [rd.event r])[i]?.map Ev.duration).sum ≤ rd.state.elapsed d := by
    intro js hjd hne hsub
    have hlt : ∀ i, i ∈ js → i < P.length ∧ ∃ e, P[i]? = some e ∧ DA P dom0 e.ctx i d := by
      intro i hi
      obtain ⟨e, he, hda⟩ := hall i (hsub i hi)
      rcases get_append_cases he with ⟨hil, he'⟩ | ⟨heq, _⟩
      · exact ⟨hil, e, he', (da_append (Nat.le_of_lt hil)).mp hda⟩
      · exact absurd heq (hne i hi)
    rw [fm_congr (f := fun i => (P ++ [rd.event r])[i]?.map Ev.duration) (g := fun i => P[i]?.map Ev.duration) (fun i hi => by rw [get_append_lt (hlt i hi).1])]
    exact hbi.sum d js hjd (fun i hi => (hlt i hi).2)
  by_cases hin : P.length ∈ is
  · have hs := ((List.perm_cons_erase hin).filterMap (fun i => (P ++ [rd.event r])[i]?.map Ev.duration)).sum_nat
    rw [hs, List.filterMap_cons_some (b := (rd.event r).duration) (by rw [hlast]; rfl), List.sum_cons]
    have hrest := old (is.erase P.length) (hnd.erase _) (fun i hi => ((hnd.mem_erase_iff).1 hi).1)
      (fun i hi => ((hnd.mem_erase_iff).1 hi).2)
    obtain ⟨e, he, hda⟩ := hall P.length hin
    rw [hlast] at he
    cases he
    have hdom := da_unique ((da_append (Nat.le_refl _)).mp hda) (hdi.dom (rd.event r).ctx)
    rw [ev_dur]
    rcases ev_ctx hadm with h0 | hc
    · rw [h0, ite_self]
      omega
    · rw [hc] at hdom
      rw [if_pos hdom.symm]
      omega
  · have hrest := old is hnd (fun i hi heq => hin (heq ▸ hi)) (fun _ hi => hi)
    exact Nat.le_trans hrest (Nat.le_add_right _ _)

theorem fdbInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} {dom0 : Nat} :
    Kept d0 m0 d budget (fun P rd k => FInv P rd k ∧ DomInv dom0 P rd ∧ BInv budget dom0 P rd) := by
  intro P rd k r hw ⟨hf, hdi, hbi⟩ hb hg hadm
  exact ⟨fInv_kept P rd k r hw hf hb hg hadm, domInv_step hdi hf.1.1.1 hb hg hadm, bInv_step hbi hdi hg hadm⟩

theorem bInv_start (p : Program) (budget : Domain → Option Nat) : BInv budget p.dom0 [] (startReader p) := by
  refine ⟨?_, fun _ _ _ => Nat.zero_le _⟩
  intro d is _ hall
  cases is with
  | nil => exact Nat.zero_le _
  | cons a t =>
      obtain ⟨e, he, _⟩ := hall a List.mem_cons_self
      cases he

/-- Budgets in the reading of every admitted run: distinct events in a domain with a budget take at most
    that budget together. -/
theorem budgetsMet_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : BudgetsMet (readB p run) budget := by
  obtain ⟨_, _, _, _, hbi⟩ := kept_readB (fdbInv_kept (dom0 := p.dom0))
    ⟨⟨⟨memInv_start p, holdInv_start p⟩, hext_start⟩, domInv_start p, bInv_start p budget⟩ h
  intro dd b hb is hnd hall
  refine Nat.le_trans (hbi.sum dd is hnd fun i hi => ?_) (hbi.bound dd b hb)
  obtain ⟨e, he, hdom⟩ := hall i hi
  exact ⟨e, he, domainAt_to_da he rfl hdom⟩

end Gabbro.Core.Bridge
