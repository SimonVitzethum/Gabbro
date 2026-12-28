module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Read
public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Seen
public import Core.Trusted.Runs.Prob

/-
  Whole runs of machine A beside each other: every run is met step by step by one with other secrets
  (`Trace.beside`), and the two show an observer the same.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {f : Msg → Msg} {u u' v : CSys}

/-- Two steps, or two waits, with the states after them that an observer cannot tell apart. -/
def ChoiceBeside (decl : Decl) (Γ : Nat → Bound) (ℓ : Nat) (p p' : Choice) : Prop :=
  (p.1 = none ∧ p'.1 = none ∨ ∃ e e', p.1 = some e ∧ p'.1 = some e' ∧
    e'.hide decl.channelLevel ℓ = e.hide decl.channelLevel ℓ ∧ e.Uncited) ∧ p.2.Beside decl Γ ℓ p'.2

/-- The second of two steps has the answer of the first with the payload `f` gives. -/
def Given (f : Msg → Msg) (p p' : Choice) : Prop :=
  ∀ c m, p.1 = some (.env (.recv c m)) → p'.1 = some (.env (.recv c (f m)))

theorem Step.Uncited.of_hide {chan : Nat → Nat} {r r' : Step} (h : r'.hide chan ℓ = r.hide chan ℓ) (hu : r.Uncited) :
    r'.Uncited := by
  rcases Step.of_hide h with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩
  · exact hu
  · exact hu
  · exact hu

/-- **Every run of A is met by a run beside it.** -/
theorem Trace.beside (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still) (hf : Beside.Choice ℓ f)
    {tr : List Choice} (ht : Trace (CStep code decl hw) u tr) : ∀ {u' : CSys}, u.Beside decl Γ ℓ u' →
    ∃ tr', Trace (CStep code decl hw) u' tr' ∧
      List.Forall₂ (fun p p' => ChoiceBeside decl Γ ℓ p p' ∧ Given f p p') tr tr' := by
  induction ht with
  | nil u => exact fun _ => ⟨[], .nil _, .nil⟩
  | @cons u v e tr h1 _ ih =>
    intro u' hu
    cases e with
    | none => cases h1
    | some e =>
      obtain ⟨e', v', h3, h4, h5⟩ := h1.beside hc hh hS hf hu
      obtain ⟨tr', h6, h7⟩ := ih h5
      exact ⟨_, .cons h3 h6, .cons ⟨⟨.inr ⟨e, e', rfl, rfl, h4.1, h1.uncited hc hS⟩, h5⟩, fun c m h =>
        congrArg some (h4.2 c m (Option.some.inj h))⟩ h7⟩

/-- A longer run is met by a longer one: what is there already stays. -/
theorem Trace.beside_onto (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still) (hf : Beside.Choice ℓ f)
    {tr tr' : List Choice} (h : List.Forall₂ (ChoiceBeside decl Γ ℓ) tr tr') : ∀ {u u' : CSys} {suf : List Choice},
    u.Beside decl Γ ℓ u' → Trace (CStep code decl hw) u (tr ++ suf) → Trace (CStep code decl hw) u' tr' →
    ∃ suf', Trace (CStep code decl hw) u' (tr' ++ suf') ∧
      List.Forall₂ (fun p p' => ChoiceBeside decl Γ ℓ p p' ∧ Given f p p') suf suf' := by
  induction h with
  | nil =>
    intro u u' suf hu ht _
    exact ht.beside hc hh hS hf hu
  | @cons p p' tr tr' h1 _ ih =>
    intro u u' suf _ ht ht'
    obtain ⟨-, h3⟩ := h1
    cases ht with
    | cons h4 h5 =>
      cases ht' with
      | cons h6 h7 =>
        obtain ⟨suf', h8, h9⟩ := ih h3 h5 h7
        exact ⟨suf', .cons h6 h8, h9⟩

/-- The other way round it is the same. -/
theorem ChoiceBeside.symm {p p' : Choice} (h : ChoiceBeside decl Γ ℓ p p') : ChoiceBeside decl Γ ℓ p' p := by
  obtain ⟨⟨h1, h2⟩ | ⟨e, e', h1, h2, h3, h4⟩, h5⟩ := h
  · exact ⟨.inl ⟨h2, h1⟩, h5.symm⟩
  refine ⟨.inr ⟨e', e, h2, h1, h3.symm, ?_⟩, h5.symm⟩
  intro r hr
  cases e' with
  | act c' r' =>
    cases e with
    | act c q =>
      injection h3 with _ h6
      rcases List.mem_append.mp hr with h7 | h7
      · rw [Option.mem_toList] at h7
        subst h7
        obtain ⟨r0, rfl, h8⟩ := Option.map_eq_some_iff.mp h6.symm
        exact (h4 r0 (.head _)).of_hide h8.symm
      · rcases List.mem_cons.mp h7 with rfl | h7
        · exact trivial
        · cases List.mem_singleton.mp h7
          exact trivial
    | _ => cases h3
  | env r' =>
    cases List.mem_singleton.mp hr
    cases e with
    | env q => exact (h4 q (.head _)).of_hide (CEv.env.inj h3)
    | _ => cases h3
  | _ => cases e <;> first | (cases h3; exact h4 r hr) | cases h3

theorem forall₂_flip {α : Type} {R : α → α → Prop} (hR : ∀ {a b}, R a b → R b a) {a b : List α}
    (h : List.Forall₂ R a b) : List.Forall₂ R b a := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (hR h1) ih

theorem forall₂_imp {α β : Type} {R S : α → β → Prop} (hR : ∀ {a b}, R a b → S a b) {a : List α} {b : List β}
    (h : List.Forall₂ R a b) : List.Forall₂ S a b := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (hR h1) ih

theorem forall₂_append {α β : Type} {R : α → β → Prop} {a c : List α} {b d : List β} (h : List.Forall₂ R a b)
    (h' : List.Forall₂ R c d) : List.Forall₂ R (a ++ c) (b ++ d) := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 ih

theorem forall₂_length {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) :
    b.length = a.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem CEv.emit_beside {chan : Nat → Nat} {e e' : CEv} (h : e'.hide chan ℓ = e.hide chan ℓ) (hu : e.Uncited) :
    List.Forall₂ (fun r r' => r'.hide chan ℓ = r.hide chan ℓ ∧ r.Uncited) (CEv.emit (some e)) (CEv.emit (some e')) := by
  have same : ∀ l : List Step, (∀ r ∈ l, r.Uncited) →
      List.Forall₂ (fun r r' => Step.hide chan ℓ r' = r.hide chan ℓ ∧ r.Uncited) l l := by
    intro l
    induction l with
    | nil => exact fun _ => .nil
    | cons r l ih => exact fun h => .cons ⟨rfl, h r (.head _)⟩ (ih fun q hq => h q (.tail _ hq))
  cases e with
  | act c r v d cell w rd =>
    cases e' with
    | act c' r' v' d' cell' w' rd' =>
      injection h with h1 h2 h3 h4 h5 h6 h7
      subst h1; subst h4; subst h5; subst h6; subst h7
      cases r with
      | none =>
        rw [Option.map_eq_none_iff.mp h2] at *
        exact same _ hu
      | some r =>
        obtain ⟨q, rfl, h8⟩ := Option.map_eq_some_iff.mp h2
        exact .cons ⟨h8, hu r (.head _)⟩ (same _ fun q hq => hu q (.tail _ hq))
    | _ => cases h
  | env r =>
    cases e' with
    | env r' => exact .cons ⟨CEv.env.inj h, hu r (.head _)⟩ .nil
    | _ => cases h
  | _ => cases e' <;> first | (cases h; exact same _ hu) | cases h

theorem emitted_beside {tr tr' : List Choice} (h : List.Forall₂ (ChoiceBeside decl Γ ℓ) tr tr') :
    List.Forall₂ (fun r r' => r'.hide decl.channelLevel ℓ = r.hide decl.channelLevel ℓ ∧ r.Uncited)
      (emitted CEv.emit (tr.map Prod.fst)) (emitted CEv.emit (tr'.map Prod.fst)) := by
  induction h with
  | nil => exact .nil
  | @cons p p' tr tr' h1 _ ih =>
    show List.Forall₂ _ (CEv.emit p.1 ++ _) (CEv.emit p'.1 ++ _)
    obtain ⟨⟨h2, h3⟩ | ⟨e, e', h2, h3, h4, h5⟩, -⟩ := h1
    · rw [h2, h3]
      exact ih
    rw [h2, h3]
    exact forall₂_append (CEv.emit_beside h4 h5) ih

theorem CSys.Beside.lastState {tr tr' : List Choice} (h : List.Forall₂ (ChoiceBeside decl Γ ℓ) tr tr')
    (hu : u.Beside decl Γ ℓ u') (j : Nat) :
    (lastState u (tr.take j)).Beside decl Γ ℓ (lastState u' (tr'.take j)) := by
  induction h generalizing u u' j with
  | nil => rw [List.take_nil]; exact hu
  | @cons p p' tr tr' h1 h2 ih =>
    obtain ⟨-, h3⟩ := h1
    cases j with
    | zero => exact hu
    | succ j =>
      have h4 := ih h3 j
      rw [List.take_succ_cons, List.take_succ_cons]
      unfold Ref.lastState at h4 ⊢
      rw [List.getLast?_cons, List.getLast?_cons]
      cases h5 : (tr.take j).getLast? <;> cases h6 : (tr'.take j).getLast? <;> rw [h5, h6] at h4 <;> exact h4

theorem CSys.Beside.enabled (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still) (h : u.Beside decl Γ ℓ u')
    {c : Ctx} : Enabled code decl hw u' c ↔ Enabled code decl hw u c := by
  have key : ∀ {u u' : CSys}, u.Beside decl Γ ℓ u' → Enabled code decl hw u c → Enabled code decl hw u' c := by
    rintro u u' h ⟨r, v, d, cell, w, rd, t, h1⟩
    obtain ⟨e', v', h2, h3, -⟩ := h1.beside hc hh hS (.same ℓ) h
    cases e' with
    | act c' r' v' d' cell' w' rd' =>
      cases (CEv.act.inj h3.1).1
      exact ⟨_, _, _, _, _, _, _, h2⟩
    | _ => cases h3.1
  exact ⟨key h.symm, key h⟩

section Shown

variable {tr tr' : List Choice} (h : List.Forall₂ (ChoiceBeside decl Γ ℓ) tr tr')
include h

theorem noiseOf_beside : noiseOf tr' = noiseOf tr := by
  unfold noiseOf
  induction h with
  | nil => rfl
  | @cons p p' tr tr' h1 _ ih =>
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    obtain ⟨⟨h2, h3⟩ | ⟨e, e', h2, h3, h5, -⟩, -⟩ := h1
    · rw [h2, h3]
    rw [h2, h3]
    cases e <;> cases e' <;> first | (cases h5 <;> rfl) | rfl

theorem sharedSeen_beside : sharedSeen hw tr' = sharedSeen hw tr := by
  unfold sharedSeen
  refine congrArg changesOf ?_
  induction h with
  | nil => rfl
  | @cons p p' tr tr' h1 _ ih =>
    obtain ⟨-, h2⟩ := h1
    rw [List.map_cons, List.map_cons, ih]
    unfold sharedView CSys.wallTimeline
    rw [h2.uarch, h2.timeline]

theorem enabledChanges_beside (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still) (hu : u.Beside decl Γ ℓ u')
    (m : Nat) : enabledChanges code decl hw u' m tr' = enabledChanges code decl hw u m tr := by
  unfold enabledChanges enabledSeen
  rw [forall₂_length h]
  refine congrArg changesOf (List.map_congr_left fun j _ => ?_)
  have h1 := CSys.Beside.lastState h hu j
  refine Prod.ext (funext fun c => propext (h1.enabled hc hh hS)) ?_
  show hw.wall _ = hw.wall _
  unfold CSys.wallTimeline
  rw [h1.timeline]

end Shown

end Gabbro.Core.Ref
