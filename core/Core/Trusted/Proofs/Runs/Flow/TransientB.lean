module

public import Core.Trusted.Proofs.Runs.Flow.Same.Emits

/-
  A transient run of B is determined by its script, by where it starts, by what lies before its event and by the
  registers it samples of other contexts, which the execution records (`Execution.free`): no choice of it is left out.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {code : Code} {hw : Hw} {c : Ctx} {i : Nat}

/-- The entries of the bypass name updates among the events read so far. -/
theorem Execution.bypassAt_lt (x : Execution) (n : Nat) : ∀ p ∈ x.bypassAt n, p.2.2.1 < n := by
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    have old : ∀ p ∈ x.bypassAt n, p.2.2.1 < n + 1 := fun p hp => Nat.lt_succ_of_lt (ih p hp)
    have new : ∀ (q : Ctx × Nat × Nat × Bool), q.2.2.1 = n → ∀ p ∈ q :: x.bypassAt n, p.2.2.1 < n + 1 := by
      intro q hq p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hq]; exact Nat.lt_succ_self n
      · exact old p hp
    have many : ∀ (m : Nat) (g : Nat → Ctx × Nat × Nat × Bool), (∀ k, (g k).2.2.1 = n) →
        ∀ p ∈ (List.range m).map g ++ x.bypassAt n, p.2.2.1 < n + 1 := by
      intro m g hg p hp
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨k, -, rfl⟩ := List.mem_map.mp hp
        rw [hg]; exact Nat.lt_succ_self n
      · exact old p hp
    rw [Execution.bypassAt, Execution.bypassStep]
    split
    · split
      · exact new _ rfl
      · exact old
    · split
      · exact old
      · exact many _ _ fun _ => rfl
    · split
      · exact old
      · exact many _ _ fun _ => rfl
    · exact many _ _ fun _ => rfl
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split
      · exact old q hq
      · exact old q hq
    · cases (List.find? _ _ : Option Nat) with
      | none => exact old
      | some u =>
        dsimp only [Option.elim]
        split
        · exact new _ rfl
        · exact old
    · exact new _ rfl
    · exact old

/-- The update a transient read sees lies before the index. -/
theorem Execution.visibleUpdate_lt {x : Execution} {j l w : Nat} (h : visibleUpdate x.durRegion (x.upTo j) l = some w) :
    w < j := by
  have h1 := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some h))
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range))

namespace Into

variable (R : Into x y c i)
  include R

theorem viewData {t u : TCtl} (h : t.SameData u) (ins : Instr) : u.view y i ins = t.view x i ins :=
  (R.view u (Nat.le_refl i) ins).trans (h.view ins).symm

theorem touchData {t u t' u' : TCtl} (h : t.SameData u) (h' : t'.SameData u') (ins : Instr) :
    u.touchOf y i u' ins = t.touchOf x i t' ins :=
  (R.touchOf u u' (Nat.le_refl i) ins).trans (h.touch h' ins).symm

theorem fits {t : TCtl} {fw : List (Nat × Nat)} {ch : TChoice} (h : ch.FitsB x code hw c i fw t) :
    ch.FitsB y code hw c i fw t := by
  cases ch with
  | stale idx =>
    obtain ⟨r, k, off, order, ty, width, c', l', j, f, h1, h2, h3⟩ := h
    exact ⟨r, k, off, order, ty, width, c', l', j, f, h1, by rw [R.bypassAt (Nat.le_refl i)]; exact h2, h3⟩
  | _ => exact h

theorem visible {a v v' : Nat} {j : Nat} (hj : j ≤ i) (h : ReadValue x a (visibleUpdate x.durRegion (x.upTo j) a) v)
    (h' : ReadValue y a (visibleUpdate y.durRegion (y.upTo j) a) v') : v = v' := by
  rw [R.visibleUpdate hj] at h'
  exact R.value (fun _ hw => Nat.lt_of_lt_of_le (Execution.visibleUpdate_lt hw) hj) h h'

end Into

/-- Two writes of the same bytes into the word the newest update shows leave one word. -/
theorem storesSame (R : Into x y c i) {p : Bytes} {l old old' v : Nat} {b b' u : Option Nat} (h : p ≠ {} → b = u)
    (h' : p ≠ {} → b' = u) (hi : x.IntoWord i l p b old) (hi' : y.IntoWord i l p b' old') :
    [(l, p.set old v)] = [(l, p.set old' v)] := by
  by_cases hp : p = {}
  · rw [hp, Bytes.set_whole, Bytes.set_whole]
  · rw [(R.intoWord hp ((h hp).trans (h' hp).symm) hi hi').2]

/-- An instruction of a transient run does the same from two controls that differ in labels only, in two executions that
    are the same below it, and forwards the same stores. -/
theorem Emits.sameData (R : Into x y c i) {dur dur' : Instr → Nat} {t u t' u' : TCtl} {ins : Instr} {e₁ e₂ : Ev}
    {b f : Bool} (hs : t.SameData u) (hi : ins.transient b f = true) (hp : ins.passable = false)
    (hcl : ∀ cr, ins ≠ .clock cr) (hf₁ : e₁.refused = false) (hf₂ : e₂.refused = false)
    (h₁ : Emits x { hw with freeTold := false } dur c i t ins e₁ t')
    (h₂ : Emits y { hw with freeTold := false } dur' c i u ins e₂ u') {dr : Option (Nat × Nat)} {pre : List Ev}
    (hv₁ : e₁.RfVisible dr pre) (hv₂ : e₂.RfVisible dr pre) : t'.SameData u' ∧ e₁.stores = e₂.stores := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := hs
  cases h1; cases h2; cases h3; cases h4
  cases h₁ with
  | load r k off order ty width rf v lb hv hw hc =>
    cases h₂ with
    | load _ _ _ _ _ _ rf' v' lb' hv' hw' hc' =>
      have hr : rf = rf' := (hv₁.1 (fun h => nomatch h)).trans (hv₂.1 (fun h => nomatch h)).symm
      subst hr
      cases R.value hw hv hv'
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | rmw op r k off v order ty width rf o lb b new n hv hw hc hin hg ho =>
    cases h₂ with
    | rmw _ _ _ _ _ _ _ _ rf' o' lb' b' new' n' hv' hw' hc' hin' hg' ho' =>
      have hr : rf = rf' := (hv₁.1 (fun h => nomatch h)).trans (hv₂.1 (fun h => nomatch h)).symm
      subst hr
      cases R.value hw hv hv'
      cases ho.symm.trans ho'
      exact ⟨TCtl.SameData.found (by exact ⟨rfl, rfl, rfl, rfl⟩), storesSame R (hv₁.2 rfl) (hv₂.2 rfl) hin hin'⟩
    | rmwFail _ _ _ _ _ _ _ _ rf' o' lb' g' hv' hw' hc' ho' =>
      have hr : rf = rf' := (hv₁.1 (fun h => nomatch h)).trans (hv₂.1 (fun h => nomatch h)).symm
      subst hr
      cases R.value hw hv hv'
      cases ho.symm.trans (RmwOp.fails hf₂ ho')
  | rmwFail op r k off v order ty width rf o lb g hv hw hc ho =>
    cases h₂ with
    | rmw _ _ _ _ _ _ _ _ rf' o' lb' b' new' n' hv' hw' hc' hin' hg' ho' =>
      have hr : rf = rf' := (hv₁.1 (fun h => nomatch h)).trans (hv₂.1 (fun h => nomatch h)).symm
      subst hr
      cases R.value hw hv hv'
      cases ho'.symm.trans (RmwOp.fails hf₁ ho)
    | rmwFail _ _ _ _ _ _ _ _ rf' o' lb' g' hv' hw' hc' ho' =>
      have hr : rf = rf' := (hv₁.1 (fun h => nomatch h)).trans (hv₂.1 (fun h => nomatch h)).symm
      subst hr
      cases R.value hw hv hv'
      exact ⟨TCtl.SameData.found (by exact ⟨rfl, rfl, rfl, rfl⟩), rfl⟩
  | store k off v order ty width auth ai b old ha hin =>
    cases h₂ with
    | store _ _ _ _ _ _ _ ai' b' old' ha' hin' =>
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, storesSame R (hv₁.2 rfl) (hv₂.2 rfl) hin hin'⟩
  | ctEq r a b va vb la lb v fa fb hv ho ha hb hra hrb =>
    cases h₂ with
    | ctEq _ _ _ va' vb' la' lb' v' fa' fb' hv' ho' ha' hb' hra' hrb' =>
      have hr : fa = fa' := hv₁.1.trans hv₂.1.symm
      have hr' : fb = fb' := hv₁.2.trans hv₂.2.symm
      subst hr hr'
      cases R.readsAt hra hra'
      cases R.readsAt hrb hrb'
      cases (ho (Or.inl rfl)).trans (ho' (Or.inl rfl)).symm
      exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | clock r v hv => exact (hcl _ rfl).elim
  | spawnFail => cases hf₁
  | _ =>
    cases h₂ <;> first
      | exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      | (cases hi; done)
      | (cases hp; done)
      | (cases hf₂; done)

theorem TCtl.SameData.granted {t u : TCtl} (h : t.SameData u) (k st base : Nat) :
    TCtl.SameData
      ({ t with cap := fun r => if r = k then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }.put st 1 0)
      ({ u with cap := fun r => if r = k then ⟨base, 0, true⟩ else u.cap r, pc := u.pc + 1 }.put st 1 0) := by
  obtain ⟨pc, reg, cap, msg, _, _, _, _, _, _⟩ := t
  obtain ⟨pc', reg', cap', msg', _, _, _, _, _, _⟩ := u
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases h1; cases h2; cases h3; cases h4
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A transient run is determined by its script and by where it starts, labels aside, in two executions that are the
    same
    below its event and record there what the environment decides. -/
theorem TransientB.determined (R : Into x y c i) (hfr : (x.free i).isSome = true)
    {done : List (Ctx × Nat)} {fw : List (Nat × Nat)} {n w w₁ ds₁ : Nat} {t : TCtl} {sc : List TChoice}
    (h : TransientB x code hw c i done fw n t w w₁ ds₁ sc) :
    ∀ {u : TCtl} {k w₂ ds₂ : Nat}, t.SameData u → TransientB y code hw c i done fw k u w w₂ ds₂ sc →
      n = k ∧ w₁ = w₂ ∧ ds₁ = ds₂ := by
  obtain ⟨fr, hfr⟩ := Option.isSome_iff_exists.mp hfr
  have hfr' : y.free i = some fr := (R.free i (Nat.le_refl i)).trans hfr
  have hj : ∀ {t u : TCtl} {a b : Instr}, t.SameData u → code.instr t.pc = some a → code.instr u.pc = some b → a = b :=
    fun hs ha hb => Option.some.inj (ha.symm.trans ((congrArg code.instr hs.1).trans hb))
  induction h with
  | done =>
    intro u k w₂ ds₂ hs h₂
    cases h₂
    exact ⟨rfl, rfl, rfl⟩
  | squash hn =>
    intro u k w₂ ds₂ hs h₂
    have hn' := fun hf => hn (R.symm.fits (hs.symm.fits hf))
    cases h₂ with
    | squash => exact ⟨rfl, rfl, rfl⟩
    | silent _ hi ht hp => exact (hn' ⟨_, hi, ht, hp⟩).elim
    | emit _ hi ht hp => exact (hn' ⟨_, hi, ht, hp⟩).elim
    | clock _ hi ht hp => exact (hn' ⟨_, hi, ht, hp⟩).elim
    | stale idx hi hg hb => exact (hn' ⟨_, _, _, _, _, _, _, _, _, _, hi, hb, hg⟩).elim
    | redirect pc' hr => exact (hn' hr).elim
    | forward idx hi hf hg => exact (hn' ⟨_, _, _, _, _, _, _, _, hi, hf, hg⟩).elim
    | pass hi hp => exact (hn' ⟨_, hi, hp⟩).elim
    | alloc base hi => exact (hn' (Or.inl ⟨_, _, _, _, _, _, _, hi⟩)).elim
    | allocS base hi => exact (hn' (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hi⟩))).elim
    | allocP base hi => exact (hn' (Or.inr (Or.inr ⟨_, _, _, _, _, hi⟩))).elim
    | current a hi hg => exact (hn' ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩).elim
    | regSample c' rr hi hg => exact (hn' ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩).elim
    | divStale c' rr hi ho hg =>
      refine (hn' ⟨?_, hg⟩).elim
      rcases ho with rfl | rfl
      · exact ⟨_, _, _, Or.inl hi⟩
      · exact ⟨_, _, _, Or.inr hi⟩
  | @silent done fw n t t' ins w w' ds sc lab hi ht hp he _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, hi, ht, hp⟩)).elim
    | clock _ hi' => cases hj hs hi hi'; cases he
    | emit _ hi' _ _ _ _ he' => cases hj hs hi hi'; cases he <;> cases he'
    | silent lab' hi' _ _ he' h₂ =>
      cases hj hs hi hi'
      have hd' := Silent.sameData R.sx.irr hs he (R.symm.silent he' he.atTick)
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @emit done fw n t t' ins e w w' ds sc lab hi ht hp hc hsf he hr hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, hi, ht, hp⟩)).elim
    | clock _ hi' => exact (hc _ (hj hs hi hi')).elim
    | silent _ hi' _ _ he' => cases hj hs hi hi'; cases he' <;> cases he
    | emit lab' hi' _ _ _ hsf' he' _ hv' h₂ =>
      cases hj hs hi hi'
      rw [R.durRegion, R.upTo (Nat.le_refl i)] at hv'
      obtain ⟨hd', hst⟩ := Emits.sameData R hs ht hp hc hsf hsf' he he' hv hv'
      rw [R.viewData hs, R.touchData hs hd', ← hst] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @clock done fw n t w w' ds cr v sc lab hi ht hp hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, hi, ht, hp⟩)).elim
    | silent _ hi' _ _ he' => cases hj hs hi hi'; cases he'
    | emit _ hi' _ _ hc' => exact (hc' _ (hj hs hi hi').symm).elim
    | @clock _ _ _ _ _ _ _ cr' v' _ lab' hi' _ _ hv' h₂ =>
      cases hj hs hi hi'
      have : v = v' := by
        rw [hv, hv', R.startNo (Nat.le_refl i), R.clockTicks]
      subst this
      have hd' := hs.put cr v 0 0
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @stale done fw n t w w' ds r k₀ off order ty v lb j width f c' l' sc idx hi hg hb hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, _, _, _, _, _, _, _, _, _, hi, hb, hg⟩)).elim
    | stale _ hi' _ hb' hv' h₂ =>
      cases hj hs hi hi'
      rw [R.bypassAt (Nat.le_refl i)] at hb'
      cases Option.some.inj (hb.symm.trans hb')
      cases R.visible (Nat.le_of_lt (x.bypassAt_lt i _ (List.mem_of_getElem? hb))) hv hv'
      have hreg : width.bytes u.reg = width.bytes t.reg := by rw [hs.2.1]
      have hd' := hs.put r ((width.bytes t.reg).get v) lb ‹_›
      rw [hreg, R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | redirect pc' hr _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits hr)).elim
    | redirect _ _ h₂ => exact ih (u := { u with pc := pc' }) ⟨rfl, hs.2⟩ h₂
  | @forward done fw n t w w' ds r k₀ off order ty v lb a' width sc idx hi hf hg _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, _, _, _, _, _, _, _, hi, hf, hg⟩)).elim
    | forward _ hi' hf' _ h₂ =>
      cases hj hs hi hi'
      cases Option.some.inj (hf.symm.trans hf')
      have hreg : width.bytes u.reg = width.bytes t.reg := by rw [hs.2.1]
      have hd' := hs.put r ((width.bytes t.reg).get v) lb ‹_›
      rw [hreg, R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @pass done fw n t w w' ds ins sc hi hp _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨_, hi, hp⟩)).elim
    | pass hi' _ h₂ =>
      cases hj hs hi hi'
      have hd' : t.next.SameData u.next := ⟨congrArg (· + 1) hs.1, hs.2⟩
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @alloc done fw n t w w' ds k₀ size label kind purpose layout exec sc base hi _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits (Or.inl ⟨_, _, _, _, _, _, _, hi⟩))).elim
    | allocS _ hi' => cases hj hs hi hi'
    | allocP _ hi' => cases hj hs hi hi'
    | alloc _ hi' h₂ =>
      cases hj hs hi hi'
      have hd' : TCtl.SameData
          { t with cap := fun r => if r = k₀ then ⟨base, 0, true⟩ else t.cap r, pc := t.pc + 1 }
          { u with cap := fun r => if r = k₀ then ⟨base, 0, true⟩ else u.cap r, pc := u.pc + 1 } :=
        ⟨congrArg (· + 1) hs.1, hs.2.1, by rw [hs.2.2.1], hs.2.2.2⟩
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @allocS done fw n t w w' ds k₀ st size label kind purpose layout exec sc base hi _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, hi⟩)))).elim
    | alloc _ hi' => cases hj hs hi hi'
    | allocP _ hi' => cases hj hs hi hi'
    | allocS _ hi' h₂ =>
      cases hj hs hi hi'
      have hd' := hs.granted k₀ st base
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @allocP done fw n t w w' ds k₀ st pages label purpose sc base hi _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits (Or.inr (Or.inr ⟨_, _, _, _, _, hi⟩)))).elim
    | alloc _ hi' => cases hj hs hi hi'
    | allocS _ hi' => cases hj hs hi hi'
    | allocP _ hi' h₂ =>
      cases hj hs hi hi'
      have hd' := hs.granted k₀ st base
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @current done fw n t w w' ds r k₀ off order ty v lb width sc a hi hg hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩)).elim
    | current _ hi' _ hv' h₂ =>
      cases hj hs hi hi'
      cases R.visible (Nat.le_refl i) hv hv'
      have hreg : width.bytes u.reg = width.bytes t.reg := by rw [hs.2.1]
      have hd' := hs.put r ((width.bytes t.reg).get v) lb ‹_›
      rw [hreg, R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @regSample done fw n t w w' ds r k₀ off order ty v lb width sc c' rr hi hg hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn => exact (hn (R.fits <| hs.fits ⟨⟨_, _, _, _, _, _, hi⟩, hg⟩)).elim
    | @regSample _ _ _ _ _ _ _ _ _ _ _ _ v' lb' _ _ _ _ hi' _ hv' h₂ =>
      cases hj hs hi hi'
      have : v = v' := by
        obtain ⟨_, t₁, _, _, _, h1, h2, _⟩ := hv
        obtain ⟨_, t₂, _, _, _, h1', h2', _⟩ := hv'
        rw [h2, h2', h1 _ hfr, h1' _ hfr']
      subst this
      have hd' := hs.put r v lb lb'
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩
  | @divStale done fw n t w w' ds o r a b v lb sc c' rr hi ho hg hv _ ih =>
    intro u k w₂ ds₂ hs h₂
    cases h₂ with
    | squash hn =>
      refine (hn (R.fits <| hs.fits ⟨?_, hg⟩)).elim
      rcases ho with rfl | rfl
      · exact ⟨_, _, _, Or.inl hi⟩
      · exact ⟨_, _, _, Or.inr hi⟩
    | @divStale _ _ _ _ _ _ _ _ _ _ _ v' lb' _ _ _ hi' _ _ hv' h₂ =>
      cases hj hs hi hi'
      have : v = v' := by
        rcases hv with ⟨k, _, t₁, _, hk, _, _, h1, h2, _⟩ | ⟨hk, h2, _⟩ <;>
          rcases hv' with ⟨k', _, t₂, _, hk', _, _, h1', h2', _⟩ | ⟨hk', h2', _⟩ <;>
          cases hk.symm.trans hk'
        · rw [h2, h2', h1 _ hfr, h1' _ hfr']
        · rw [h2, h2']
      subst this
      have hd' := hs.put r v lb lb'
      rw [R.viewData hs, R.touchData hs hd'] at h₂
      obtain ⟨rfl, rfl, rfl⟩ := ih (by exact hd') h₂
      exact ⟨rfl, rfl, by rw [R.viewData hs]⟩

end Gabbro.Core.Axiomatic
