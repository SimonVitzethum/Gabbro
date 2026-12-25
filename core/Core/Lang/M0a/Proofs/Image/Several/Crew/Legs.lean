module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Maps
public import Core.Lang.M0a.Proofs.Image.Several.Legs

/-
  A run of a text whose places all satisfy `Case` supplies the books (`crew_books`), so it has no race, a lock has one
  holder, and the discipline of the locks holds, for any number of threads and locks (`crew_legs`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {D : Nat → Deal}
  {k n : Nat} {s s' : SState} {t : Thread} {e : SEv} {P P₀ : Nat → Sight → Prop}
  {T : How → Nat → Sight → Prop} {Q : Nat → Sight → How → Nat → Sight → Prop} {w : How} {σ : Sight}

/-- The places of the threads after thread `k`, which came from a place in the way `w`, stepped: its own and that of
    a thread it started are of `T`, and the others stay at `P₀`. -/
def After (P₀ : Nat → Sight → Prop) (T : How → Nat → Sight → Prop) (s : SState) (k : Nat) (w : How) (j : Nat)
    (τ : Sight) : Prop :=
  (j = k ∧ T w k τ) ∨ (j ≠ k ∧ s.threads j = none ∧ T .on j τ) ∨ (j ≠ k ∧ s.threads j ≠ none ∧ P₀ j τ)

theorem After.others (j : Nat) (τ : Sight) (h : j ≠ k) (h1 : s.threads j ≠ none) (h2 : P₀ j τ) :
    After P₀ T s k w j τ := .inr (.inr ⟨h, h1, h2⟩)

/-- How thread `k` goes on at the event `e`. -/
def howOf (os : Os) : SEv → Option (Nat × How)
  | .exec k _ => some (k, .on)
  | .call k nn _ _ _ => some (k, if os.exits nn then .gone else .on)
  | .miss k => some (k, .miss)
  | .intr k => some (k, .intr)
  | _ => none

/-- The step of a thread at a place of the text. -/
theorem Case.goes (h : Case img os hw W T k σ) (hI : Crew tr img os W P₀ D n B s) (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os)
    (hs' : Sees tr img W n B s k t σ) (hd : σ.deal = D k)
    (ht : s.threads k = some t) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (he : (∃ rip, e = .exec k rip) ∨ ∃ nn args r, e = .call k nn args r []) :
    ∃ B' D' w, howOf os e = some (k, w) ∧ (w = .gone → T .gone k σ) ∧
      Act tr img os W n B s e s' B' ∧ Crew tr img os W (After P₀ T s k w) D' (n + 1) B' s' := by
  have hrip : σ.t.rip = t.rip := by rw [hs'.self]; rfl
  have hreg : σ.t.reg = t.reg := by rw [hs'.self]; rfl
  have hargs : σ.t.args = t.args := by rw [Thread.args, Thread.args, hreg]
  rcases he with ⟨rip, rfl⟩ | ⟨nn, args, r, rfl⟩
  · obtain ⟨_, _, _, a1, _, rfl, a3, a4, _⟩ := step_exec hs
    cases ht.symm.trans a1
    have hno : img.code σ.t.rip ≠ some .syscall := fun h1 => by
      rw [hrip] at h1
      cases a3.symm.trans h1
      cases a4
    have same : (∀ c, img.ann σ.t.rip ≠ some (.join c)) →
        Went tr img os W (fun k τ => T .on k τ ∧ τ.deal = σ.deal) n B s (.exec k t.rip) s' k →
        ∃ B' D' w, howOf os (.exec k t.rip) = some (k, w) ∧ (w = .gone → T .gone k σ) ∧
          Act tr img os W n B s (.exec k t.rip) s' B' ∧ Crew tr img os W (After P₀ T s k w) D' (n + 1) B' s' :=
        fun h1 h2 =>
      let ⟨B', D', h3, h4⟩ := hI.same After.others hw' ho hn hs trivial nofun (alone_else rfl) (no_join (hrip ▸ h1)
          (mark_exec hn ht)) no_call
        (fun j h => Classical.byContradiction fun h9 => by
          obtain ⟨_, _, _, _, _, c1, _⟩ := calm_none hs trivial h h9
          cases c1) hd hun (h2.mono fun _ h3 => ⟨.inl ⟨rfl, h3.1⟩, h3.2⟩)
      ⟨B', D', .on, rfl, nofun, h3, h4⟩
    cases h with
    | step h1 h2 _ h3 h4 h5 =>
      exact same h4.no_join (went_step hs' ht hn hs h1 h2 h3 h4 fun _ _ _ h => ⟨h5 _ _ _ h, rfl⟩)
    | look h1 h2 h3 h4 h0 h5 h6 h7 h8 =>
      exact same (fun c h => by cases h6.symm.trans h)
        (went_look hw' ho hs' ht hn hs h1 h2 h3 h4 h0 h5 h6 ⟨h7, rfl⟩ fun v c1 c2 => ⟨h8 v c1 c2, rfl⟩)
    | enter h1 h2 h3 h5 h9 h10 =>
      exact same (fun c h => by cases h9.symm.trans h)
        (went_enter hw' ho hI.few hs' ht hn hs h1 h2 h3 h5 h9 fun v fl c1 => ⟨h10 v fl c1, rfl⟩)
    | take h1 h2 _ h3 h4 h5 h6 h7 =>
      exact same (fun c h => by cases h4.symm.trans h)
        (went_take ho hs' ht hn hs h1 h2 h3 h4 h5 h6 fun a b c d c1 c2 => ⟨h7 a b c d c1 c2, rfl⟩)
    | leave h1 h2 h3 h4 h5 h0 h6 =>
      exact same (fun c h => by cases h4.symm.trans h)
        (went_leave ho hs' ht hn hs h1 h2 h3 h4 h5 h0 fun v fl c1 => ⟨h6 v fl c1, rfl⟩)
    | call h1 | exit h1 | spawn _ _ h1 | join h1 | map h1 | unmap h1 => exact absurd h1 hno
  · have hyes : ∀ i, img.code σ.t.rip = some i → i = .syscall := fun i h1 => by
      obtain ⟨_, a1, a2, _⟩ := step_code hs
      cases ht.symm.trans a1
      rw [hrip] at h1
      cases h1.symm.trans a2
      rfl
    obtain ⟨_, a1, _, a3, a4, _⟩ := step_call hs
    cases ht.symm.trans a1
    have stays : os.exits (σ.t.reg .rax) = false → howOf os (.call k nn args r []) = some (k, .on) := fun h1 => by
      show some (k, if os.exits nn then How.gone else .on) = _
      rw [a3, ← hreg, h1]
      rfl
    have same : Quiet (img.ann σ.t.rip) → os.exits (σ.t.reg .rax) = false →
        os.spawn s.hist (σ.t.reg .rax) σ.t.args = none →
        Went tr img os W (fun k τ => T .on k τ ∧ τ.deal = σ.deal) n B s (.call k nn args r []) s' k →
        ∃ B' D' w, howOf os (.call k nn args r []) = some (k, w) ∧ (w = .gone → T .gone k σ) ∧
          Act tr img os W n B s (.call k nn args r []) s' B' ∧ Crew tr img os W (After P₀ T s k w) D' (n + 1) B' s' :=
              by
      intro h5 h1 h2 h3
      obtain ⟨B', D', h6, h7⟩ := hI.same (After.others (T := T) (w := .on)) hw' ho hn hs rfl nofun (alone_else rfl)
        (no_join (hrip ▸ h5.no_join) (mark_call hn ht))
        (fun _ _ _ _ _ h => by cases h; rw [a3, ← hreg]; exact h1)
        (fun j h => Classical.byContradiction fun h9 => by
          obtain ⟨_, _, _, _, _, c1, c2⟩ := calm_none hs rfl h h9
          cases c1
          rw [a3, a4, ← hreg, ← hargs, h2] at c2
          cases c2) hd hun (h3.mono fun _ h4 => ⟨.inl ⟨rfl, h4.1⟩, h4.2⟩)
      exact ⟨B', D', .on, stays h1, nofun, h6, h7⟩
    cases h with
    | step h1 h2 => exact absurd (hyes _ h1) h2.2.1
    | take h1 h2 => exact absurd (hyes _ h1) h2.2.1
    | look h1 | enter h1 | leave h1 => cases hyes _ h1
    | call _ h1 h2 h3 h0 h4 h5 h6 =>
      exact same h5 h1 (h2 _) (went_call hs' ht hn hs h1 (h2 _) (h3 r) (.inl h0) h4 h5 fun hr => ⟨h6 r hr, rfl⟩)
    | exit _ h1 h2 h3 h0 h4 h5 h6 h7 h8 h9 =>
      obtain ⟨B', D', c1, c2⟩ := goes_exit hI After.others hw' ho hs' hd ht hn hs h1 h2 h3 h0.back hun h4 h5 h6 h7 h8
      refine ⟨B', D', .gone, ?_, fun _ => h9, c1, c2⟩
      show some (k, if os.exits nn then How.gone else .on) = _
      rw [a3, ← hreg, h1]
      rfl
    | spawn Q R _ h1 h3 h0 h4 h5 h6 h7 h8 h9 =>
      cases h2 : os.spawn s.hist (σ.t.reg .rax) σ.t.args with
      | none =>
        obtain ⟨v, c1⟩ := step_answer hs
        rw [a3, a4, ← hreg, ← hargs] at c1
        exact same h5 h1 h2 (went_call hs' ht hn hs h1 h2 (h3 r) (.inl h0.back) h4 h5 fun _ => ⟨h7 r _ _ _ c1 h2, rfl⟩)
      | some q =>
        obtain ⟨B', D', c1, c2⟩ := goes_spawn (P₁ := T .on) hI (After.others (w := .on)) (fun _ c => .inl ⟨rfl, c⟩)
          (fun _ _ c1 c2 c3 => .inr (.inl ⟨c1, c2, c3⟩)) hw' ho hs' hd ht hn hs h1 (by rw [h2]; rfl) h3 h0.back hun h4
              h5
          h6 h8 h9
        exact ⟨B', D', .on, stays h1, nofun, c1, c2⟩
    | join _ h1 h2 h3 h0 h4 h5 h6 h7 h8 h9 =>
      obtain ⟨B', D', c1, c2⟩ := goes_join hI (After.others (T := T) (w := .on)) hw' ho hs' hd ht hn hs h1 h2 h3 h0.back
        hun h4 h5 h6 h7 h8 fun r own val c1 c2 c3 c4 => .inl ⟨rfl, h9 r own val c1 c2 c3 c4⟩
      exact ⟨B', D', .on, stays h1, nofun, c1, c2⟩
    | map _ h1 h2 h3 h0 h4 h5 hq h6 h7 =>
      refine same h5 h1 (h2 _) ?_
      cases h8 : os.maps (σ.t.reg .rax) σ.t.args r with
      | none => exact went_call hs' ht hn hs h1 (h2 _) h8 (.inl h0.back) h4 h5 fun hr => ⟨h7 r hr h8, rfl⟩
      | some q =>
        exact went_map (hI.land _ hn) hs' ht hn hs hmap hdis h1 (h2 _) h8 h3 (hq _ _ h8) h4 h5 fun val c1 c2 c3 c4 c5 =>
          ⟨h6 r q.1 q.2 val c1 h8 c2 c3 c4 c5, rfl⟩
    | @unmap a len _ h1 h2 h3 h0 h4 _ _ h5 h6 h7 h8 h9 =>
      refine same h6 h1 (h2 _) ?_
      by_cases h10 : Keeps os (σ.t.reg .rax) σ.t.args r
      · exact went_call hs' ht hn hs h1 (h2 _) (h3 r) h10 h5 h6 fun hr => ⟨h8 r hr, rfl⟩
      · by_cases h11 : r = 0
        · subst h11
          exact went_unmap hs' ht hn hs h1 (h2 _) (h3 0) h0 h4 h5 h6 h7 ⟨h9, rfl⟩
        · exact absurd (.inr (.inl h11)) h10

/-- Nothing is touched by a step that is none of a thread's own instructions, calls and arrivals. -/
theorem Tame.idle (h : Tame e) (hn : tr[n]? = some (s, e)) (h1 : ∀ k rip, e ≠ .exec k rip)
    (h2 : ∀ k nn args r ps, e ≠ .call k nn args r ps) (h3 : ∀ k p, e ≠ .drain k p) (h5 : ∀ k, e ≠ .miss k)
    (h6 : ∀ k, e ≠ .intr k) :
    Free img os s e ∧ Plain tr img B n ∧ NoLock tr img n := by
  have h7 : tr.op img n = none := by
    rw [STrace.op, hn]
    cases e <;> first
      | rfl
      | exact h.elim
      | exact absurd rfl (h1 _ _)
      | exact absurd rfl (h2 _ _ _ _ _)
      | exact absurd rfl (h5 _)
      | exact absurd rfl (h6 _)
  refine ⟨?_, fun y hy => ?_, fun l => ⟨fun r h8 => (by cases h7.symm.trans h8), fun h8 => by cases h7.symm.trans h8⟩⟩
  · cases e <;> first | trivial | exact absurd rfl (h1 _ _) | exact absurd rfl (h2 _ _ _ _ _)
  · rw [STrace.touches, hn] at hy
    have h6 : y ∈ (tr.access img n).toList.map fun a =>
        (⟨a.thread, false, a.addr, 8, a.writes && !tr.failed img n, a.atomic⟩ : STouch) := by
      cases e <;> first
        | exact hy
        | exact h.elim
        | exact absurd rfl (h2 _ _ _ _ _)
        | exact absurd rfl (h3 _ _)
    have h7 : tr.access img n = none := by
      rw [STrace.access, hn]
      cases e <;> first | rfl | exact absurd rfl (h1 _ _) | exact h.elim
    rw [h7] at h6
    cases h6

theorem idle_thread (hs : SStep img.code os hw s e s') (hc : Tame e) (h1 : ∀ k rip, e ≠ .exec k rip)
    (h2 : ∀ k nn args r ps, e ≠ .call k nn args r ps) (h3 : ∀ k p, e ≠ .drain k p) (h4 : ∀ k a, e ≠ .flush k a)
    (h5 : ∀ k, e ≠ .miss k) (h6 : ∀ k, e ≠ .intr k) :
    s'.mem = s.mem ∧ ∀ k t', s'.threads k = some t' →
      ∃ t, s.threads k = some t ∧ norm t' = norm t ∧ t'.buf = t.buf := by
  cases hs with
  | exec => exact absurd rfl (h1 _ _)
  | call => exact absurd rfl (h2 _ _ _ _ _)
  | drain => exact absurd rfl (h3 _ _)
  | flush => exact absurd rfl (h4 _ _)
  | miss => exact absurd rfl (h5 _)
  | intr => exact absurd rfl (h6 _)
  | @wait j u a1 =>
    refine ⟨rfl, fun k t' h7 => ?_⟩
    change (if k = j then _ else _) = _ at h7
    split at h7
    · rename_i h8
      cases h7
      exact ⟨u, h8 ▸ a1, rfl, rfl⟩
    · exact ⟨t', h7, rfl, rfl⟩
  | _ => first | exact hc.elim | exact ⟨rfl, fun k t' h5 => ⟨t', h5, rfl, rfl⟩⟩

theorem drain_self {p : Pending} (ht : s.threads k = some t) (hs : SStep img.code os hw s (.drain k p) s') :
    ∃ t', s'.threads k = some t' ∧ t'.done = t.done := by
  cases hs with
  | drain h1 =>
    cases ht.symm.trans h1
    exact ⟨_, if_pos rfl, rfl⟩

theorem plain_none (h : tr.touches img n = []) : Plain tr img B n := fun y hy => by rw [h] at hy; cases hy

/-- The threads the thread that sees `σ` started are there, each with the entry it was given. -/
def Kin (s : SState) (σ : Sight) : Prop :=
  ∀ j K, σ.deal.kids j = some K → ∃ u, s.threads j = some u ∧ u.entry = K.entry

theorem Bound.kin (h : Bound D B s) (ht : s.threads k = some t) (hd : t.done = false) (h1 : σ.deal = D k) : Kin s σ :=
  fun j K h2 => let ⟨u, h3, h4, _⟩ := h.kids k t ht hd j K (h1 ▸ h2); ⟨u, h3, h4⟩

/-- What the event `e` does to the places `P`: those of the thread that steps are given by its own place `σ`, and
    an event of no thread changes none. -/
inductive Comes (tr : STrace) (img : SImage) (os : Os) (W : Sites) (P : Nat → Sight → Prop)
    (Q : Nat → Sight → How → Nat → Sight → Prop) (n : Nat) (B : Book) (s : SState) (e : SEv) :
    (Nat → Sight → Prop) → Prop where
  | idle : howOf os e = none → (∀ k a, e ≠ .flush k a) → Comes tr img os W P Q n B s e P
  | step {k : Nat} {t : Thread} {σ : Sight} {w : How} : howOf os e = some (k, w) → s.threads k = some t →
      t.done = false → Sees tr img W n B s k t σ → Kin s σ → P k σ → (w = .gone → Q k σ .gone k σ) →
      Comes tr img os W P Q n B s e (After P (Q k σ) s k w)

/-- The event of a thread at a call that is no answer to it. -/
theorem Crew.away (hI : Crew tr img os W P D n B s)
    (hcase : ∀ k σ, P k σ → σ.t.done = false → Case img os hw W (Q k σ) k σ) (hw₀ : howOf os e = some (k, w))
    (hw₁ : w ≠ .gone)
    (hw' : World tr img W n B s) (ho : Ordered tr img W n B)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (hc : Calm e) (hcr : e ≠ .crash) (hdr : ∀ k p, e ≠ .drain k p)
    (hf : Free img os s e) (hq : NoEnd os e) (h0 : ∀ j, s.threads j = none → s'.threads j = none)
    {u : Thread} (a1 : s.threads k = some t) (a2 : t.done = false) (a3 : evOf e = some k)
    (a4 : tr.op img n = (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t)
    (a5 : Plain tr img B n) (a6 : s'.mem = s.mem) (a7 : s'.threads k = some u) (a8 : u.buf = t.buf)
    (a9 : ∀ σ, σ.t = norm t → Case img os hw W (Q k σ) k σ →
      Quiet (img.ann σ.t.rip) ∧ Q k σ w k { σ with t := norm u }) :
    ∃ B' D' P', Act tr img os W n B s e s' B' ∧ Crew tr img os W P' D' (n + 1) B' s' ∧
      Comes tr img os W P Q n B s e P' := by
  obtain ⟨σ, h7, h8, h9⟩ := hI.each k t a1 a2
  obtain ⟨b1, b2⟩ := a9 σ h7.self (hcase k σ h8 (by rw [h7.self]; exact a2))
  rw [show σ.t.rip = t.rip by rw [h7.self]; rfl] at b1
  have b3 : ∀ v, tr.op img n = some v → ∃ o u, img.ann t.rip = some o ∧ v = o.read u := fun v h => by
    rw [a4, a1] at h
    obtain ⟨o, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact ⟨o, t, h1, h2.symm⟩
  have b4 : NoLock tr img n := fun l => by
    refine ⟨fun r h => ?_, fun h => ?_⟩
    · obtain ⟨o, u, h1, h2⟩ := b3 _ h
      exact (b1 o h1).2.1 l r (read_acquire h2.symm)
    · obtain ⟨o, u, h1, h2⟩ := b3 _ h
      exact (b1 o h1).2.2.1 l (read_release h2.symm)
  obtain ⟨B', D', c1, c2⟩ := hI.same (After.others (T := Q k σ) (w := w)) hw' ho hn hs hc hcr (alone_else a3)
    (no_join b1.no_join b3) hq h0 h9 hun (went_away h7 hc hdr hf a5 b4 a6 a7 a8 ⟨.inl ⟨rfl, b2⟩, rfl⟩)
  exact ⟨B', D', _, c1, c2, .step hw₀ a1 a2 h7 (hI.bound.kin a1 a2 h9) h8 fun h => absurd h hw₁⟩

theorem Crew.goes (hI : Crew tr img os W P D n B s)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os)
    (hcase : ∀ k σ, P k σ → σ.t.done = false → Case img os hw W (Q k σ) k σ)
    (hw' : World tr img W n B s) (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') (he : Tame e) :
    ∃ B' D' P', Act tr img os W n B s e s' B' ∧ Crew tr img os W P' D' (n + 1) B' s' ∧
      Comes tr img os W P Q n B s e P' := by
  have hcr : e ≠ .crash := fun h => by subst h; exact he
  have hs2 := hs
  have case : ∀ k, (∃ t, s.threads k = some t ∧ t.done = false) →
      ((∃ rip, e = .exec k rip) ∨ ∃ nn args r, e = .call k nn args r []) →
      ∃ B' D' P', Act tr img os W n B s e s' B' ∧ Crew tr img os W P' D' (n + 1) B' s' ∧
      Comes tr img os W P Q n B s e P' := by
    rintro k ⟨t, h1, h2⟩ h4
    obtain ⟨σ, h5, h6, h7⟩ := hI.each k t h1 h2
    obtain ⟨B', D', w, c1, c2, c3, c4⟩ :=
      (hcase k σ h6 (by rw [h5.self]; exact h2)).goes hI hw' ho hmap hun hdis h5 h7 h1 hn hs h4
    exact ⟨B', D', _, c3, c4, .step c1 h1 h2 h5 (hI.bound.kin h1 h2 h7) h6 c2⟩
  by_cases h1 : ∃ k rip, e = .exec k rip
  · obtain ⟨k, rip, rfl⟩ := h1
    obtain ⟨t, _, _, a1, a2, _⟩ := step_exec hs
    exact case k ⟨t, a1, a2⟩ (.inl ⟨rip, rfl⟩)
  by_cases h2 : ∃ k nn args r ps, e = .call k nn args r ps
  · obtain ⟨k, nn, args, r, ps, rfl⟩ := h2
    cases (show ps = [] from he)
    obtain ⟨t, a1, a2, _⟩ := step_call hs
    exact case k ⟨t, a1, a2⟩ (.inr ⟨nn, args, r, rfl⟩)
  have n1 : ∀ k rip, e ≠ .exec k rip := fun k rip h => h1 ⟨k, rip, h⟩
  have n2 : ∀ k nn args r ps, e ≠ .call k nn args r ps := fun k nn args r ps h => h2 ⟨k, nn, args, r, ps, h⟩
  have hq : NoEnd os e := fun _ _ _ _ _ h => absurd h (n2 _ _ _ _ _)
  have h0 : ∀ j, s.threads j = none → s'.threads j = none := fun j h => Classical.byContradiction fun h9 => by
    obtain ⟨_, _, _, _, _, c1, _⟩ := calm_none hs he.calm h h9
    exact n2 _ _ _ _ _ c1
  by_cases h5 : ∃ k, e = .miss k
  · obtain ⟨k, rfl⟩ := h5
    cases hs with
    | miss a1 a2 a3 a4 =>
      exact hI.away hcase rfl nofun hw' ho hun hn hs2 trivial nofun nofun trivial hq h0 a1 a2 rfl (by rw [STrace.op,
          hn])
        (plain_none (by
          have h7 : tr.access img n = none := by rw [STrace.access, hn]
          rw [STrace.touches, hn]
          show (tr.access img n).toList.map _ = _
          rw [h7]
          rfl)) rfl (if_pos rfl) rfl fun σ b1 b2 => by
          obtain ⟨u, own, val, st, cl, al, de⟩ := σ
          cases b1
          exact b2.missed a3 a4
  by_cases h6 : ∃ k, e = .intr k
  · obtain ⟨k, rfl⟩ := h6
    cases hs with
    | intr a1 a2 a3 a4 a5 a6 =>
      exact hI.away hcase rfl nofun hw' ho hun hn hs2 trivial nofun nofun trivial hq h0 a1 a2 rfl (by rw [STrace.op,
          hn])
        (plain_none (by
          have h7 : tr.access img n = none := by rw [STrace.access, hn]
          rw [STrace.touches, hn]
          show (tr.access img n).toList.map _ = _
          rw [h7]
          rfl)) rfl (if_pos rfl) rfl fun σ b1 b2 => by
          obtain ⟨u, own, val, st, cl, al, de⟩ := σ
          cases b1
          exact b2.woken a4 a5 a6
  have n5 : ∀ k, e ≠ .miss k := fun k h => h5 ⟨k, h⟩
  have n6 : ∀ k, e ≠ .intr k := fun k h => h6 ⟨k, h⟩
  have hop : NoJoin tr img n := fun c h => by
    rw [STrace.op, hn] at h
    cases e <;> first
      | exact he.elim
      | exact absurd rfl (n1 _ _)
      | exact absurd rfl (n2 _ _ _ _ _)
      | exact absurd rfl (n5 _)
      | exact absurd rfl (n6 _)
      | cases h
  have none : howOf os e = none := by
    cases e <;> first
      | rfl
      | exact absurd rfl (n1 _ _)
      | exact absurd rfl (n2 _ _ _ _ _)
      | exact absurd rfl (n5 _)
      | exact absurd rfl (n6 _)
  by_cases h3 : ∃ k p, e = .drain k p
  · obtain ⟨k, p, rfl⟩ := h3
    refine ⟨_, D, P, .drain rfl, hI.on (k := k) (fun _ _ _ _ h => h) (.drain rfl) hw' ho hn hs trivial nofun
        (alone_else rfl)
      (fun _ _ _ => rfl) (fun j u h4 h5 => by cases (h0 j h4).symm.trans h5) (fun t' h4 h5 => ?_)
      (hI.bound.same (.drain rfl) hw' ho hn hs trivial nofun hop hq h0) hun, .idle rfl nofun⟩
    obtain ⟨t, a1⟩ : ∃ t, s.threads k = some t := by
      cases hs with
      | drain a1 => exact ⟨_, a1⟩
    obtain ⟨t₁, a2, a3⟩ := drain_self (t := t) a1 hs
    cases a2.symm.trans h4
    obtain ⟨σ, h7, h8⟩ := hI.each k t a1 (a3.symm.trans h5)
    obtain ⟨t₂, b1, _, b3⟩ := h7.drained a1 hs (pend := pendAfter tr img n B)
    cases a2.symm.trans b1
    exact ⟨σ, b3, h8⟩
  by_cases h4 : ∃ k a, e = .flush k a
  · obtain ⟨k, a, rfl⟩ := h4
    cases hs with
    | @flush _ t o a1 a2 a3 a4 =>
      obtain ⟨σ, h7, h8, _⟩ := hI.each k t a1 a2
      have hrip : σ.t.rip = t.rip := by rw [h7.self]; rfl
      rw [← hrip] at a4
      have h9 := hcase k σ h8 (by rw [h7.self]; exact a2)
      cases h9 with
      | step b1 b2 | take b1 b2 =>
        cases a4.symm.trans b1
        exact absurd rfl (b2.2.2 o)
      | look b1 | enter b1 | leave b1 | call b1 | exit b1 | spawn _ _ b1 | join b1 | map b1 | unmap b1 =>
        cases a4.symm.trans b1
  have n3 : ∀ k p, e ≠ .drain k p := fun k p h => h3 ⟨k, p, h⟩
  have n4 : ∀ k a, e ≠ .flush k a := fun k a h => h4 ⟨k, a, h⟩
  obtain ⟨b1, b2, b3⟩ := he.idle (tr := tr) (img := img) (os := os) (B := B) hn n1 n2 n3 n5 n6
  have ha : Act tr img os W n B s e s' _ := .run he.calm n3 b1 b2 b3
  refine ⟨_, D, P, ha, ⟨hI.few.goes hs he.calm, fun k t' h5 h6 => ?_,
    hI.bound.same ha hw' ho hn hs he.calm hcr hop hq h0, fun _ => hI.lands ha hw' ho hun hn hs hcr⟩, .idle none n4⟩
  obtain ⟨c1, c2⟩ := idle_thread hs he n1 n2 n3 n4 n5 n6
  obtain ⟨t, d1, d2, d3⟩ := c2 k t' h5
  obtain ⟨σ, h7, h8⟩ := hI.each k t d1 ((congrArg Thread.done d2).symm.trans h6)
  refine ⟨σ, ⟨h7.self.trans d2.symm, h7.own, ?_, fun l => (h7.stand l).mono, fun h => d3.trans (h7.clean h), h7.alone⟩,
    h8⟩
  rw [Thread.view, c1, d3]
  exact h7.val

end Gabbro.Core.S.Ledger
