module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Links

/-
  The step of a thread at a place of the text: the books allow it, and all threads together go on (`Case.goes`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B : Book} {D : Nat → Deal}
  {k n nn r : Nat} {args : List Nat} {s s' : SState} {t : Thread} {e : SEv} {P P₀ : Nat → Sight → Prop} {σ : Sight}

/-- The mark of a call or an instruction that waits for no thread. -/
theorem no_join {q : Option SOp} (h : ∀ c, q ≠ some (.join c)) (h1 : ∀ v, tr.op img n = some v →
    ∃ o u, q = some o ∧ v = o.read u) : NoJoin tr img n := fun c h2 => by
  obtain ⟨o, u, h3, h4⟩ := h1 _ h2
  cases o <;> first | (cases h4; exact h _ h3) | cases h4

theorem mark_exec {rip : Nat} (hn : tr[n]? = some (s, .exec k rip)) (ht : s.threads k = some t) :
    ∀ v, tr.op img n = some v → ∃ o u, img.ann rip = some o ∧ v = o.read u := by
  intro v h
  rw [op_exec hn ht] at h
  cases h1 : img.ann rip with
  | none =>
    rw [h1] at h
    cases h
  | some o =>
    rw [h1] at h
    cases h
    exact ⟨o, t, rfl, rfl⟩

theorem mark_call (hn : tr[n]? = some (s, .call k nn args r [])) (ht : s.threads k = some t) :
    ∀ v, tr.op img n = some v → ∃ o u, img.ann t.rip = some o ∧ v = o.read u := by
  intro v h
  rw [STrace.op, hn] at h
  change (s.threads k).bind _ = _ at h
  rw [ht] at h
  obtain ⟨o, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨o, t, h1, h2.symm⟩

theorem Quiet.no_join {q : Option SOp} (h : Quiet q) (c : GReg) : q ≠ some (.join c) := fun h1 => (h _ h1).2.2.2 c rfl

theorem no_call : NoEnd os (.exec k r) := nofun

/-- A thread at a place whose step neither starts, ends nor waits for a thread. -/
theorem Crew.same (hI : Crew tr img os W P₀ D n B s)
    (hP : ∀ j τ, j ≠ k → s.threads j ≠ none → P₀ j τ → P j τ) (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hc : Calm e) (hcr : e ≠ .crash) (h1 : ∀ j, j ≠ k → Else e j) (hj : NoJoin tr img n)
    (hq : NoEnd os e) (h0 : ∀ j, s.threads j = none → s'.threads j = none) (hd : σ.deal = D k)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (h : Went tr img os W (fun k τ => P k τ ∧ τ.deal = σ.deal) n B s e s' k) :
    ∃ B' D', Act tr img os W n B s e s' B' ∧ Crew tr img os W P D' (n + 1) B' s' := by
  obtain ⟨B', ha, h2⟩ := h
  refine ⟨B', D, ha, hI.on hP ha hw' ho hn hs hc hcr h1 (fun _ _ _ => rfl)
    (fun j u h3 h4 => by cases (h0 j h3).symm.trans h4) (fun t' h3 h4 => ?_)
    (hI.bound.same ha hw' ho hn hs hc hcr hj hq h0) hun⟩
  obtain ⟨τ, h5, h6, h7⟩ := h2 t' h3 h4
  exact ⟨τ, h5, h6, h7.trans hd⟩

theorem alone_else (hc : evOf e = some k) : ∀ j, j ≠ k → Else e j :=
  fun _ hj h => hj (Option.some.inj (h.symm.trans hc))

/-- The end of a thread at a place of the text. -/
theorem goes_exit (hI : Crew tr img os W P₀ D n B s)
    (hP : ∀ j τ, j ≠ k → s.threads j ≠ none → P₀ j τ → P j τ) (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hs' : Sees tr img W n B s k t σ) (hd : σ.deal = D k)
    (ht : s.threads k = some t) (hn : tr[n]? = some (s, .call k nn args r []))
    (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = true) (h2 : ∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : Quiet (img.ann σ.t.rip)) (h6 : σ.clean)
    (h7 : ∀ l, σ.stand l = .out) (h8 : σ.deal.due σ.own σ.val) :
    ∃ B' D', Act tr img os W n B s (.call k nn args r []) s' B' ∧ Crew tr img os W P D' (n + 1) B' s' := by
  obtain ⟨B', ha, _⟩ := went_exit (P := P) hs' ht hn hs h1 h2 h3 h0 h4 h5 h6 h7
  have hreg : σ.t.reg = t.reg := by rw [hs'.self]; rfl
  have hargs : σ.t.args = t.args := by rw [Thread.args, Thread.args, hreg]
  have hrip : σ.t.rip = t.rip := by rw [hs'.self]; rfl
  obtain ⟨_, a1, a2, a3, a4, a5, _⟩ := step_call hs
  cases ht.symm.trans a1
  have b1 : os.exits nn = true := by rw [a3, ← hreg]; exact h1
  have b2 : ∀ h, os.spawn h nn args = none := by rw [a3, a4, ← hreg, ← hargs]; exact h2
  have b3 : os.maps nn args r = none := by rw [a3, a4, ← hreg, ← hargs]; exact h3 r
  have hj : NoJoin tr img n := no_join (hrip ▸ h5.no_join) (mark_call hn ht)
  have hc : Calm (.call k nn args r []) := rfl
  have he := alone_else (e := .call k nn args r []) (k := k) rfl
  have hnew : ∀ j, s.threads j = none → s'.threads j = none := fun j h => Classical.byContradiction fun h9 => by
    obtain ⟨_, _, _, _, _, c1, c2⟩ := calm_none hs hc h h9
    cases c1
    rw [b2] at c2
    cases c2
  obtain ⟨t₁, c1, c2, _, c4, c5⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) (r := r)
    (by rw [← hreg, ← hargs]; exact h3 r)
  rw [← a5] at c1 c5
  have hdone : t₁.done = true := c2.trans (by rw [← hreg]; exact h1)
  have hown : B'.own = B.own ∧ B'.done k = some n := by
    cases ha with
    | finish d1 => cases d1; exact ⟨rfl, if_pos rfl⟩
    | run _ _ d1 => cases d1.1.symm.trans b1
    | drain d1 | enter d1 | leave d1 | look d1 | crash d1 => cases d1
    | take _ _ d1 => cases d1.1.symm.trans b1
    | start _ d1 d2 | gain d1 d2 => cases d1; cases d2.symm.trans b1
    | join _ _ d1 => cases d1.1.symm.trans b1
    | lose d1 d2 =>
      injection d1 with _ d3
      subst d3
      cases d2.symm.trans b1
  have own_eq : (fun b => B'.own b = some k) = σ.own := funext fun b => propext (by
    rw [hown.1]
    exact (hs'.own b).symm)
  have hdue : (D k).due (fun b => B'.own b = some k) (mask (fun b => B'.own b = some k) s'.mem) := by
    rw [← hd, own_eq]
    rwa [mask_congr (mem' := t.view s.mem) fun b _ => ?_, ← hs'.val]
    rw [← c5 b, view_empty (c4 (hs'.clean h6))]
  refine ⟨B', D, ha, hI.on hP ha hw' ho hn hs hc nofun he (fun _ _ _ => rfl)
    (fun j u h9 h10 => by cases (hnew j h9).symm.trans h10) (fun t' h9 h10 => ?_) ⟨fun k' t' h9 h10 j K h11 => ?_,
      fun k₁ k₂ t₁ t₂ j h9 h10 h11 h12 => ?_⟩ hun⟩
  · cases c1.symm.trans h9
    cases hdone.symm.trans h10
  · obtain ⟨u, h12, h13⟩ := ran_before hs hc (fun h12 => by cases (hnew _ h12).symm.trans h9) h9 h10
    refine (hI.bound.kids k' u h12 h13 j K h11).goes ha hw' ho hn hs hc nofun rfl
      (fun i h6 => ha.owns ho hw' hn nofun (.inr ⟨⟨i, h6⟩, hj⟩) (hw'.quiet ho hn hs hc h6)) fun _ _ _ _ h6 _ => ?_
    cases h6
    exact ⟨⟨n, hown.2⟩, hdue⟩
  · obtain ⟨_, h5, h6⟩ := ran_before hs hc (fun h12 => by cases (hnew _ h12).symm.trans h9) h9 h10
    obtain ⟨_, h7, h8⟩ := ran_before hs hc (fun h12 => by cases (hnew _ h12).symm.trans h11) h11 h12
    exact hI.bound.once k₁ k₂ _ _ j h5 h6 h7 h8

end Gabbro.Core.S.Ledger
