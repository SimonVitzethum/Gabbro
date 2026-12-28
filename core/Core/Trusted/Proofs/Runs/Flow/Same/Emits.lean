module

public import Core.Trusted.Proofs.Runs.Flow.Same.Into
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Proofs.Memory.Found

/-
  What an instruction of B with an event does is determined by what lies before the event, by the control it runs from
  and by what the event shows of the environment's choice: whether an allocation or a start is granted, the base it
  gets, the updates it reads from and the result a comparison tells.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {hw : Hw} {c : Ctx} {i : Nat}

/-- The words an event reads for the program and the bytes of them, each with the update it names as the one it reads
    from; a write of a part reads the word it goes into. -/
def Ev.reads : Ev → List ((Nat × Bytes) × Option Nat)
  | .access _ e _ _ => (if e.kind = .write then [] else [((e.loc, e.part), e.rf)]) ++
      if e.kind = .read ∨ e.part = {} then [] else [((e.loc, {}), e.base)]
  | .ctEq _ a b _ fa fb _ => [((a.base, {}), fa), ((b.base, {}), fb)]
  | .crypto _ _ (some (l, _)) _ _ _ nf => [((l, {}), nf)]
  | _ => []

theorem reads_write {h : Handle} {a : Option Nat} {d : Nat} {c' l v lb w ty : Nat} {o : Order} {p : Bytes}
    {b : Option Nat} (hp : p ≠ {}) :
    (Ev.access h
      { ctx := c', kind := .write, loc := l, order := o, value := v, rf := none, width := w, ty := ty,
        label := lb, part := p, base := b } a d).reads[0]? = some ((l, ({} : Bytes)), b) := by
  unfold Ev.reads
  dsimp only
  rw [if_pos rfl, if_neg fun h => h.elim nofun hp]
  rfl

theorem reads_rmw {h : Handle} {a : Option Nat} {d : Nat} {c' l v lb w ty : Nat} {o : Order} {p : Bytes}
    {rf b : Option Nat} {x : Option (Option Bool)} (hp : p ≠ {}) :
    (Ev.access h
      { ctx := c', kind := .rmw, loc := l, order := o, value := v, rf := rf, width := w, ty := ty,
        label := lb, part := p, base := b, exch := x } a d).reads[1]? = some ((l, ({} : Bytes)), b) := by
  unfold Ev.reads
  dsimp only
  rw [if_neg nofun, if_neg fun h => h.elim nofun hp]
  rfl

/-- An instruction with an event does one thing in two executions that are the same below it, where the events show the
    same choice; a lock taken is told from a lock waited for by the record of the waits. -/
theorem Emits.determined (R : Into x y c i) {dur : Instr → Nat} {t t₁ t₂ : TCtl} {ins : Instr} {e₁ e₂ : Ev}
    (he₁ : x.event i = some e₁) (he₂ : y.event i = some e₂)
    (h₁ : Emits x hw dur c i t ins e₁ t₁) (h₂ : Emits y hw dur c i t ins e₂ t₂)
    (hout : ∀ p q, allocOutcomeB e₁ = some p → allocOutcomeB e₂ = some q → p = q)
    (hbase : ∀ p q, allocBaseB e₁ = some p → allocBaseB e₂ = some q → p = q)
    (hs : ∀ (j : Nat) (p q : (Nat × Bytes) × Option Nat), e₁.reads[j]? = some p → e₂.reads[j]? = some q →
      p.1 = q.1 → p.2 = q.2) (ht : ∀ p q, e₁.told = some p → e₂.told = some q → p = q)
    (hl : ∀ l r, e₁ = .lockAcquire c l r → e₂ ≠ .lockWait c l)
    (hl' : ∀ l r, e₂ = .lockAcquire c l r → e₁ ≠ .lockWait c l) : e₁ = e₂ ∧ t₁ = t₂ := by
  have sh := R.shapeAt (Nat.le_refl i)
  have rm := R.roomAt hw (Nat.le_refl i)
  have ce := R.cellsAt (Nat.le_refl i)
  have hd := R.heldList (i := i)
  have cr := fun h => R.createdLabelAt h (Nat.le_refl i)
  have dd := R.domainDet
  have z := fun {k c b s g o l kd p d ly shp ct} => R.sx.zeroed k c b s g o l kd p d ly shp ct
  have z' := fun {k c b s g o l kd p d ly shp ct} => R.sy.zeroed k c b s g o l kd p d ly shp ct
  cases h₁ with
  | alloc _ _ _ _ _ _ _ _ _ _ hw₁ _ _ _ _ _ hg =>
    cases h₂ with
    | alloc _ _ _ _ _ _ _ _ _ _ hw₂ _ _ _ _ _ hg' =>
      cases hbase _ _ rfl rfl
      cases R.domain hw₁ hw₂
      rw [ce] at hg'
      subst hg hg'
      rw [rm]
      exact ⟨rfl, rfl⟩
    | allocFail => cases hout _ _ rfl rfl
    | allocFresh => exact (z' he₂).elim
  | allocS _ _ _ _ _ _ _ _ _ _ _ hw₁ _ _ _ _ _ hg =>
    cases h₂ with
    | allocS _ _ _ _ _ _ _ _ _ _ _ hw₂ _ _ _ _ _ hg' =>
      cases hbase _ _ rfl rfl
      cases R.domain hw₁ hw₂
      rw [ce] at hg'
      subst hg hg'
      rw [rm]
      exact ⟨rfl, rfl⟩
    | allocSFail => cases hout _ _ rfl rfl
    | allocSFresh => exact (z' he₂).elim
  | allocP _ _ _ _ _ _ _ _ hw₁ _ _ _ _ _ hg =>
    cases h₂ with
    | allocP _ _ _ _ _ _ _ _ hw₂ _ _ _ _ _ hg' =>
      cases hbase _ _ rfl rfl
      cases R.domain hw₁ hw₂
      rw [ce] at hg'
      subst hg hg'
      rw [sh]
      exact ⟨rfl, rfl⟩
    | allocPFail => cases hout _ _ rfl rfl
    | allocPFresh => exact (z' he₂).elim
  | allocFail _ _ _ _ _ _ _ _ hw₁ _ =>
    cases h₂ with
    | allocFail _ _ _ _ _ _ _ _ hw₂ _ => cases R.domain hw₁ hw₂; rw [rm]; exact ⟨rfl, rfl⟩
    | alloc => cases hout _ _ rfl rfl
    | allocFresh => cases hout _ _ rfl rfl
  | allocSFail _ _ _ _ _ _ _ _ _ hw₁ _ =>
    cases h₂ with
    | allocSFail _ _ _ _ _ _ _ _ _ hw₂ _ => cases R.domain hw₁ hw₂; rw [rm]; exact ⟨rfl, rfl⟩
    | allocS => cases hout _ _ rfl rfl
    | allocSFresh => cases hout _ _ rfl rfl
  | allocPFail _ _ _ _ _ _ hw₁ =>
    cases h₂ with
    | allocPFail _ _ _ _ _ _ hw₂ => cases R.domain hw₁ hw₂; rw [sh]; exact ⟨rfl, rfl⟩
    | allocP => cases hout _ _ rfl rfl
    | allocPFresh => cases hout _ _ rfl rfl
  | allocFresh => exact (z he₁).elim
  | allocSFresh => exact (z he₁).elim
  | allocPFresh => exact (z he₁).elim
  | free k lb hc =>
    cases h₂ with
    | free _ lb' hc' =>
      cases R.cellLabel hc hc'
      exact ⟨rfl, rfl⟩
  | load r k off order ty width rf v lb hv hw hc =>
    cases h₂ with
    | load _ _ _ _ _ _ rf' v' lb' hv' hw' hc' =>
      have hrf : rf = rf' := hs 0 _ _ rfl rfl rfl
      subst hrf
      cases R.value hw hv hv'
      cases R.cellLabel hc hc'
      rw [R.sx.wordLabel, R.sy.wordLabel]
      exact ⟨rfl, rfl⟩
  | rmw op r k off v order ty width rf o lb b new n hv hw hc hi hg hn =>
    cases h₂ with
    | rmwFail _ _ _ _ _ _ _ _ rf' o' lb' g hv' hw' hc' hf =>
      have hrf : rf = rf' := hs 0 _ _ rfl rfl rfl
      subst hrf
      cases R.value hw hv hv'
      cases hn.symm.trans (RmwOp.fails_same hout hf)
    | rmw _ _ _ _ _ _ _ _ rf' o' lb' b' new' n' hv' hw' hc' hi' hg' hn' =>
      have hrf : rf = rf' := hs 0 _ _ rfl rfl rfl
      subst hrf
      cases R.value hw hv hv'
      cases R.cellLabel hc hc'
      cases hn.symm.trans hn'
      rw [R.sx.wordLabel, R.sy.wordLabel]
      by_cases hp : width.bytes t.reg = {}
      · obtain ⟨rfl, rfl⟩ := Into.intoWhole hp hi hi'
        rw [hp, Bytes.set_whole, Bytes.set_whole]
        exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := R.intoWord hp (hs 1 _ _ (reads_rmw hp) (reads_rmw hp) rfl) hi hi'
        exact ⟨rfl, rfl⟩
  | rmwFail op r k off v order ty width rf o lb g hv hw hc hf =>
    cases h₂ with
    | rmw _ _ _ _ _ _ _ _ rf' o' lb' b' new' n' hv' hw' hc' hi' hg' hn' =>
      have hrf : rf = rf' := hs 0 _ _ rfl rfl rfl
      subst hrf
      cases R.value hw hv hv'
      cases hn'.symm.trans (RmwOp.fails_same (fun p q h h' => (hout q p h' h).symm) hf)
    | rmwFail _ _ _ _ _ _ _ _ rf' o' lb' g' hv' hw' hc' hf' =>
      have hrf : rf = rf' := hs 0 _ _ rfl rfl rfl
      subst hrf
      cases R.value hw hv hv'
      cases R.cellLabel hc hc'
      rw [R.sx.wordLabel, R.sy.wordLabel, RmwOp.exch_same hout]
      exact ⟨rfl, rfl⟩
  | store k off v order ty width auth ai b old ha hi =>
    cases h₂ with
    | store _ _ _ _ _ _ _ _ _ _ ha' hi' =>
      cases R.authIdx ha ha'
      by_cases hp : width.bytes t.reg = {}
      · obtain ⟨rfl, rfl⟩ := Into.intoWhole hp hi hi'
        rw [hp, Bytes.set_whole, Bytes.set_whole]
        exact ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := R.intoWord hp (hs 0 _ _ (reads_write hp) (reads_write hp) rfl) hi hi'
        exact ⟨rfl, rfl⟩
  | send _ _ _ _ _ _ _ ha =>
    cases h₂ with
    | send _ _ _ _ _ _ _ ha' => cases R.authIdx ha ha'; exact ⟨rfl, rfl⟩
  | grant _ _ _ _ ha =>
    cases h₂ with
    | grant _ _ _ _ ha' => cases R.authIdx ha ha'; rw [cr]; exact ⟨rfl, rfl⟩
  | clock r v hv =>
    cases h₂ with
    | clock _ v' hv' =>
      have : v = v' := by
        rw [hv, hv', R.startNo (Nat.le_refl i), R.clockTicks]
      subst this
      rw [dd]
      exact ⟨rfl, rfl⟩
  | crypto key nonce purpose algo nv ai nf ha hn =>
    cases h₂ with
    | crypto _ _ _ _ nv' ai' nf' ha' hn' =>
      cases R.authIdx ha ha'
      have : nv = nv' ∧ nf = nf' := by
        cases nonce with
        | none =>
          cases nv with
          | some _ => exact hn.elim
          | none => cases nv' with
            | some _ => exact hn'.elim
            | none => exact ⟨rfl, Eq.trans hn (Eq.symm hn')⟩
        | some r =>
          cases nv with
          | none => exact hn.elim
          | some p => cases nv' with
            | none => exact hn'.elim
            | some p' =>
              obtain ⟨l, v⟩ := p
              obtain ⟨l', v'⟩ := p'
              obtain ⟨rfl, h1⟩ := hn
              obtain ⟨rfl, h2⟩ := hn'
              have hnf : nf = nf' := hs 0 _ _ rfl rfl rfl
              subst hnf
              exact ⟨by rw [R.readsAt h1 h2], rfl⟩
      obtain ⟨rfl, rfl⟩ := this
      exact ⟨rfl, rfl⟩
  | ctEq r a b va vb la lb v fa fb hv ho ha hb hra hrb =>
    cases h₂ with
    | ctEq _ _ _ va' vb' la' lb' v' fa' fb' hv' ho' ha' hb' hra' hrb' =>
      have hfa : fa = fa' := hs 0 _ _ rfl rfl rfl
      have hfb : fb = fb' := hs 1 _ _ rfl rfl rfl
      subst hfa hfb
      cases R.readsAt hra hra'
      cases R.readsAt hrb hrb'
      cases R.cellLabel ha ha'
      cases R.cellLabel hb hb'
      have : v = v' := by
        by_cases h0 : hw.reveals c = 0
        · exact (ho (Or.inr h0)).trans (ho' (Or.inr h0)).symm
        · exact ht _ _ (if_neg h0) (if_neg h0)
      subst this
      refine ⟨rfl, ?_⟩
      simp only [R.sx.wordLabel, R.sy.wordLabel]
  | lock l rank =>
    cases h₂ with
    | lock => exact ⟨rfl, rfl⟩
    | lockWait => exact (hl _ _ rfl rfl).elim
  | lockWait l rank =>
    cases h₂ with
    | lock => exact (hl' _ _ rfl rfl).elim
    | lockWait => exact ⟨rfl, rfl⟩
  | spawn =>
    cases h₂ with
    | spawn => rw [sh]; exact ⟨rfl, rfl⟩
    | spawnFail => cases hout _ _ rfl rfl
  | spawnFail =>
    cases h₂ with
    | spawn => cases hout _ _ rfl rfl
    | spawnFail => rw [sh]; exact ⟨rfl, rfl⟩
  | _ =>
    cases h₂
    refine ⟨?_, ?_⟩ <;> first
      | rfl
      | simp only [sh, cr, dd, hd _ (Nat.le_refl i)]

end Gabbro.Core.Axiomatic
