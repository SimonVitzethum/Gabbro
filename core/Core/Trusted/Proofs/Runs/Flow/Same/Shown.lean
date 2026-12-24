module

public import Core.Trusted.Proofs.Runs.Flow.Same.Reads
public import Core.Trusted.Proofs.Runs.Flow.Same.Extend

/-
  What `pickB` shows of an event hides nothing of an event no program context makes, but for the value of a touch and
  for where a transient run and a register fault strike, where answers and outside writes are public (`pickB_shown`);
  and an execution of a program meets what the reading of its last event asks (`ThreadGo.readsReal`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {decl : Decl} {ℓ : Nat}

/-- The event `e` that `x` adds is public at `ℓ`: an answer with a label that flows to `ℓ`, or an outside access of a
    word no cell above `ℓ` holds. -/
def Ev.PublicAt (decl : Decl) (ℓ : Nat) (x : Execution) (e : Ev) : Prop :=
  (∀ c m, e = .recv c m → Flows m.label ℓ) ∧
    ∀ h v a d, e = .access h v a d → decl.outside v.ctx = true → ¬ x.LocAbove x.size v.loc ℓ

theorem progCtx_acts {e : Ev} (ho : decl.outside e.ctx = false) (ha : e.acts = true) : progCtx decl e = some e.ctx := by
  have h : programEv decl e = true := by rw [programEv, ho, ha]; rfl
  exact if_pos h

theorem progCtx_some {e : Ev} {c : Ctx} (h : progCtx decl e = some c) :
    e.ctx = c ∧ decl.outside c = false ∧ e.acts = true := by
  unfold progCtx at h
  split at h
  · rename_i hp
    cases h
    rw [programEv] at hp
    cases ho : decl.outside e.ctx with
    | true => rw [ho] at hp; cases hp
    | false => rw [ho] at hp; exact ⟨rfl, rfl, hp⟩
  · cases h

theorem pickB_acts {e : Ev} (hd : pickB decl ℓ x e = if decl.outside e.ctx = true ∨ e.imposed = true then e
    else .mark e.ctx (e.ctorIdx + 1)) (ha : e.acts = true) (hp : progCtx decl e = none) : pickB decl ℓ x e = e := by
  cases ho : decl.outside e.ctx with
  | true => exact hd.trans (if_pos (Or.inl ho))
  | false => cases (progCtx_acts ho ha).symm.trans hp

/-- The pick of a public event that no program context makes is the event itself, but for a touch, a transient run and a
    register fault. -/
theorem pickB_self {e : Ev} (hp : progCtx decl e = none) (hg : glitchOfB e = none) (hpub : e.PublicAt decl ℓ x) :
    pickB decl ℓ x e = e ∨ (∃ c cell w, e = .touch c cell w ∧ decl.outside c = false) ∨
      ∃ c pc n cell w sc ds, e = .spec c pc n cell w sc ds := by
  cases e with
  | recv c m => exact Or.inl (if_pos (hpub.1 _ _ rfl))
  | access h v a d =>
    cases ho : decl.outside v.ctx with
    | true => exact Or.inl ((if_pos ho).trans (if_pos (hpub.2 _ _ _ _ rfl ho)))
    | false => cases (progCtx_acts (e := .access h v a d) ho rfl).symm.trans hp
  | alloc c b s g o l k p d ly shp =>
    cases ho : decl.outside c with
    | true => exact Or.inl (if_pos ho)
    | false => cases (progCtx_acts (e := .alloc c b s g o l k p d ly shp) ho rfl).symm.trans hp
  | glitch => cases hg
  | glitchPc => cases hg
  | spec c pc n cell w sc ds => exact Or.inr (Or.inr ⟨c, pc, n, cell, w, sc, ds, rfl⟩)
  | touch c cell w =>
    cases ho : decl.outside c with
    | true => exact Or.inl (if_pos (Or.inl ho))
    | false => exact Or.inr (Or.inl ⟨c, cell, w, rfl, ho⟩)
  | _ =>
    first
      | exact Or.inl rfl
      | exact Or.inl (pickB_acts rfl rfl hp)
      | exact Or.inl (if_pos (Or.inr rfl))

/-- Two public events that no program context makes and that look the same are the same, or two touches of one context,
    or two transient runs of one context with one script. -/
theorem pickB_shown {e e' : Ev} (hp : progCtx decl e = none) (hg : glitchOfB e = none) (hpub : e.PublicAt decl ℓ x)
    (hp' : progCtx decl e' = none) (hg' : glitchOfB e' = none) (hpub' : e'.PublicAt decl ℓ y)
    (h : pickB decl ℓ x e = pickB decl ℓ y e') : e = e' ∨
      (∃ c cell w cell' w', e = .touch c cell w ∧ e' = .touch c cell' w') ∨
      ∃ c sc pc n cell w ds pc' n' cell' w' ds', e = .spec c pc n cell w sc ds ∧
        e' = .spec c pc' n' cell' w' sc ds' := by
  have mk : ∀ {z : Execution} {c cell w}, decl.outside c = false →
      pickB decl ℓ z (.touch c cell w) = .mark c ((Ev.touch c cell w).ctorIdx + 1) := by
    intro z c cell w ho
    show (if decl.outside c = true ∨ (Ev.touch c cell w).imposed = true then _ else _) = _
    refine if_neg ?_
    rintro (h | h)
    · rw [ho] at h; cases h
    · cases h
  have nomark : ∀ {e : Ev} {c k}, progCtx decl e = none → decl.outside c = false → e ≠ .mark c k := by
    rintro _ c k hp ho rfl
    cases (progCtx_acts (e := .mark c k) ho rfl).symm.trans hp
  rcases pickB_self hp hg hpub with h1 | ⟨c, cell, w, rfl, ho⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl⟩ <;>
    rcases pickB_self hp' hg' hpub' with h2 | ⟨c', cell', w', rfl, ho'⟩ | ⟨c', pc', n', cell', w', sc', ds', rfl⟩
  · exact Or.inl (h1.symm.trans (h.trans h2))
  · exact (nomark hp ho' (h1.symm.trans (h.trans (mk ho')))).elim
  · have h3 : e = .spec c' 0 0 0 0 sc' 0 := h1.symm.trans h
    exact Or.inr (Or.inr ⟨c', sc', _, _, _, _, _, _, _, _, _, _, h3, rfl⟩)
  · exact (nomark hp' ho (h2.symm.trans (h.symm.trans (mk ho)))).elim
  · have h3 := (mk ho).symm.trans (h.trans (mk ho'))
    cases h3
    exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl⟩)
  · exact nomatch (mk ho).symm.trans h
  · have h3 : e' = .spec c 0 0 0 0 sc 0 := h2.symm.trans h.symm
    exact Or.inr (Or.inr ⟨c, sc, _, _, _, _, _, _, _, _, _, _, rfl, h3⟩)
  · exact nomatch h.trans (mk ho')
  · cases h
    exact Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩)

/-- An answer is picked as an answer of the same context, question and label. -/
theorem pickB_recv {e : Ev} {c : Ctx} {m : Message} {p : Nat} (hp : progCtx decl e = none)
    (h : pickB decl ℓ y e = .recv c { m with payload := p }) :
    ∃ m', e = .recv c m' ∧ ∀ d, { m with payload := d } = { m' with payload := d } := by
  cases e with
  | recv c' m' =>
    have : ∃ p', pickB decl ℓ y (.recv c' m') = .recv c' { m' with payload := p' } := by
      by_cases hf : Flows m'.label ℓ
      · exact ⟨m'.payload, if_pos hf⟩
      · exact ⟨0, if_neg hf⟩
    obtain ⟨p', hp'⟩ := this
    cases m; cases m'
    cases h.symm.trans hp'
    exact ⟨_, rfl, fun _ => rfl⟩
  | access h' v a d =>
    exfalso
    simp only [pickB] at h
    split at h
    · split at h <;> cases h
    · cases h
  | alloc c' b s g o l k q d ly shp =>
    exfalso
    simp only [pickB] at h
    split at h <;> cases h
  | _ =>
    first
      | (cases h; done)
      | (exfalso
         simp only [pickB] at h
         split at h <;> cases h)

/-- Every event a context comes by is one step of it. -/
theorem ThreadSteps.mem {c : Ctx} {s : ThreadStage} {evs : List (Nat × Ev)} (H : ThreadSteps x code hw c s evs) :
    ∀ p ∈ evs, ∃ s₁ s₂, ThreadGo x code hw c p.1 s₁ p.2 s₂ := by
  induction H with
  | done => exact fun p hp => (List.not_mem_nil hp).elim
  | ran _ _ _ _ _ _ ih => exact ih
  | go s s' i e evs h _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨s, s', h⟩
    · exact ih p hp

/-- The update an access reads from updates the word it reads. -/
theorem updates_of_read (hr : ReadsFromReal x)
    (hz : ∀ k c b s g o l kd p d ly shp ct, x.event k ≠ some (.allocFresh c b s g o l kd p d ly shp ct)) {j : Nat}
    {h : Handle} {e : Event} {a : Option Nat} {d w v : Nat} (he : x.event j = some (.access h e a d)) (hw : e.rf =
        some w)
    (hv : x.UpdateValue w e.loc v) : x.Updates w e.loc := by
  rcases hr j h e a d w he hw with ⟨h', e', a', d', h1, h2, h3, -⟩ | ⟨h1, -⟩ | ⟨v', h1, -⟩ |
    ⟨l', w', h', e', h1, h2, -⟩ | ⟨h', e', v', w', h1, h2, h3, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl (Or.inl ⟨h', e', a', d', h1, h2, h3⟩)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v', h1⟩)))
  · subst h2
    rcases hv with ⟨_, _, _, _, h, -⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, _, h⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, h, -⟩, -⟩ | ⟨_, h⟩ |
      ⟨l, w'', hh, e'', h, -, h3⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h1.symm.trans h
    exact Or.inl (Or.inr (Or.inl ⟨_, w'', hh, e'', h1, rfl, h3⟩))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨h', e', v', w', h1, h2, by rw [h2]; exact h3⟩)))
  · exact (hz _ _ _ _ _ _ _ _ _ _ _ _ _ h1).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))

theorem meets_of_read (hr : ReadsFromReal x) {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d w : Nat}
    (he : x.event j = some (.access h e a d)) (hw : e.rf = some w) : x.Meets w e.part := by
  intro _ _ _ _ hev
  rcases hr j h e a d w he hw with ⟨_, _, _, _, h1, -, -, h4, -⟩ |
    ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩, -⟩ | ⟨_, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, -⟩
  · cases h1.symm.trans hev; exact h4
  all_goals cases (Eq.symm h1).trans hev

/-- What a step of a context reads are updates before it that may still hold there. -/
theorem ThreadGo.readsReal {c : Ctx} {i : Nat} (hrt : Runtime x)
    (hz : ∀ k c b s g o l kd p d ly shp ct, x.event k ≠ some (.allocFresh c b s g o l kd p d ly shp ct))
    {s s' : ThreadStage} {e : Ev} (he : x.event i = some e) (H : ThreadGo x code hw c i s e s') : x.ReadsReal i e := by
  have one : ∀ {l : Nat} {rf : Option Nat} {v : Nat}, ReadsAt x i l rf v → ∀ w, rf = some w →
      w < i ∧ x.Updates w l ∧ (({} : Bytes) = {} ∨ x.Meets w {}) ∧ x.Survives w l i := by
    rintro l rf v h w rfl
    exact ⟨h.2.2.1, h.1, .inl rfl, h.2.2.2.2.1⟩
  cases H with
  | emit t _ _ _ _ _ _ h =>
    cases h with
    | load r k off order ty width rf v lb hv hw hc =>
      intro p hp w hw'
      cases List.mem_singleton.mp hp
      cases hw'
      exact ⟨hw w rfl, updates_of_read hrt.readsFrom hz he rfl hv, .inr (meets_of_read hrt.readsFrom he rfl),
        (hrt.coherent _ _ _ _ _ _ he rfl).1⟩
    | rmwFail op r k off v order ty width rf o lb g hv hw hc hf =>
      intro p hp w hw'
      cases List.mem_singleton.mp hp
      cases hw'
      exact ⟨hw w rfl, updates_of_read hrt.readsFrom hz he rfl hv, .inr (meets_of_read hrt.readsFrom he rfl),
        (hrt.coherent _ _ _ _ _ _ he rfl).1⟩
    | rmw op r k off v order ty width rf o lb b new n hv hw hc hi hg hn =>
      intro p hp w hw'
      rcases List.mem_append.mp hp with hp | hp
      · cases List.mem_singleton.mp hp
        cases hw'
        exact ⟨hw w rfl, updates_of_read hrt.readsFrom hz he rfl hv, .inr (meets_of_read hrt.readsFrom he rfl),
          (hrt.coherent _ _ _ _ _ _ he rfl).1⟩
      · by_cases h0 : width.bytes t.reg = {}
        · rw [if_pos (.inr h0)] at hp; cases hp
        · rw [if_neg fun h => h.elim nofun h0] at hp
          cases List.mem_singleton.mp hp
          exact one (hrt.partsInLine.into _ _ _ _ _ he rfl h0).choose_spec.1 w hw'
    | store k off v order ty width auth ai b old ha hi =>
      intro p hp
      rw [Ev.reads, if_pos rfl] at hp
      by_cases h0 : width.bytes t.reg = {}
      · rw [if_pos (.inr h0)] at hp; cases hp
      · rw [if_neg fun h => h.elim nofun h0] at hp
        cases List.mem_singleton.mp hp
        exact one (hrt.partsInLine.into _ _ _ _ _ he rfl h0).choose_spec.1
    | ctEq r a b va vb la lb v fa fb hv ho ha hb hra hrb =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact one hra
      · cases List.mem_singleton.mp hp
        exact one hrb
    | crypto key nonce purpose algo nv ai nf ha hn =>
      intro p hp
      cases nv with
      | none => exact (List.not_mem_nil hp).elim
      | some q =>
        obtain ⟨l, v⟩ := q
        cases List.mem_singleton.mp hp
        cases nonce with
        | none => exact hn.elim
        | some r => exact one hn.2
    | _ => exact fun p hp => (List.not_mem_nil hp).elim
  | _ => exact fun p hp => (List.not_mem_nil hp).elim

end Gabbro.Core.Axiomatic
