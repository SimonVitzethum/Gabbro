module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Turns

/-
  The steps that start a thread and wait for one, and with them every step of a thread at a place of the text
  (`Case.goes`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B : Book} {D : Nat → Deal}
  {j k n nn r c : Nat} {args : List Nat} {s s' : SState} {t : Thread} {e : SEv} {P P₀ P₁ : Nat → Sight → Prop} {σ
      : Sight}
  {Q : Nat → Prop} {R : (Nat → Prop) → Bytes → Prop} {K : Kid}

/-- A call that waits for a thread returns when that one has ended. -/
theorem step_await (hs : SStep img.code os hw s (.call k nn args r []) s') (h : os.awaits nn args = some j)
    {u : Thread} (hu : s.threads j = some u) : u.done = true := by
  cases hs with
  | call _ _ _ _ _ _ _ _ _ _ _ h1 =>
    have h2 := h1 j h
    rwa [hu] at h2

/-- The start of a thread at a place of the text. -/
theorem goes_spawn (hI : Crew tr img os W P₀ D n B s)
    (hP : ∀ j τ, j ≠ k → s.threads j ≠ none → P₀ j τ → P j τ) (hk : ∀ τ, P₁ k τ → P k τ)
    (hk' : ∀ j τ, j ≠ k → s.threads j = none → P₁ j τ → P j τ) (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hs' : Sees tr img W n B s k t σ) (hd : σ.deal = D k)
    (ht : s.threads k = some t) (hn : tr[n]? = some (s, .call k nn args r []))
    (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : (os.spawn s.hist (σ.t.reg .rax) σ.t.args).isSome = true)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own)
    (h5 : Quiet (img.ann σ.t.rip)) (h6 : ∀ b, Q b → σ.own b)
    (h8 : ∀ r h entry sp, r < 2 ^ 64 - 1 → σ.deal.kids r = none →
      os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
      P₁ k ⟨called os hw σ.t r, fun b => ¬ Q b ∧ σ.own b, mask (fun b => ¬ Q b ∧ σ.own b) σ.val,
        σ.stand, True, False, σ.deal.started r ⟨(entry, σ.t.args.getD 2 0), R⟩⟩)
    (h9 : ∀ j h entry sp, j ≠ k → os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
      P₁ j ⟨⟨entry, fun q => if q = .rsp then word sp
          else word (os.spawnRegs (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags q),
        os.spawnFlags (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags, [], false,
          (entry, σ.t.args.getD 2 0), false⟩,
        Q, mask Q σ.val, fun _ => .out, True, False, ⟨R, fun _ => none⟩⟩) :
    ∃ B' D', Act tr img os W n B s (.call k nn args r []) s' B' ∧ Crew tr img os W P D' (n + 1) B' s' := by
  obtain ⟨_, a1, a2, a3, a4, _⟩ := step_call hs
  cases ht.symm.trans a1
  have there : ∀ {k' t' j K}, s.threads k' = some t' → t'.done = false → (D k').kids j = some K →
      s.threads j ≠ none := fun c1 c2 c3 => by
    obtain ⟨u, c4, _⟩ := hI.bound.kids _ _ c1 c2 _ _ c3
    rw [c4]
    exact nofun
  obtain ⟨B', entry, sp, ha, d1, d2, d3, d4, d5⟩ := went_spawn (P := P₁) (Q := Q) (R := R) hw' ho hI.few hs' ht hn hs
    h1 h2 h3 h0 h4 h5 h6 (fun j c1 => by
      rw [hd]
      cases c2 : (D k).kids j with
      | none => rfl
      | some K => exact absurd c1 (there ht a2 c2)) h8 h9
  have hreg : σ.t.reg = t.reg := by rw [hs'.self]; rfl
  have hargs : σ.t.args = t.args := by rw [Thread.args, Thread.args, hreg]
  have hrip : σ.t.rip = t.rip := by rw [hs'.self]; rfl
  have b1 : os.exits nn = false := by rw [a3, ← hreg]; exact h1
  have hj : NoJoin tr img n := no_join (hrip ▸ h5.no_join) (mark_call hn ht)
  have hc : Calm (.call k nn args r []) := rfl
  have hkr : k ≠ r := fun h => by
    subst h
    cases ht.symm.trans d1
  let D' : Nat → Deal :=
    Function.update (Function.update D k ((D k).started r ⟨(entry, σ.t.args.getD 2 0), R⟩)) r ⟨R, fun _ => none⟩
  have e1 : D' r = ⟨R, fun _ => none⟩ := Function.update_self ..
  have e2 : D' k = (D k).started r ⟨(entry, σ.t.args.getD 2 0), R⟩ :=
    (Function.update_of_ne hkr ..).trans (Function.update_self ..)
  have e3 : ∀ j, j ≠ r → j ≠ k → D' j = D j := fun j c1 c2 =>
    (Function.update_of_ne c1 ..).trans (Function.update_of_ne c2 ..)
  have ran : ∀ {k' t'}, k' ≠ r → s'.threads k' = some t' → t'.done = false →
      ∃ t, s.threads k' = some t ∧ t.done = false := fun c1 c2 c3 =>
    ran_before hs hc (fun c4 => c1 (d3 _ c4 (by rw [c2]; exact nofun))) c2 c3
  have kid : ∀ {k' j K}, k' ≠ r → (D' k').kids j = some K → k' = k ∧ j = r ∧ K = ⟨(entry, σ.t.args.getD 2 0), R⟩ ∨
      j ≠ r ∧ (D k').kids j = some K ∨ (D k').kids j = some K := by
    intro k' j K c1 c2
    by_cases c3 : k' = k
    · subst c3
      rw [e2] at c2
      change Function.update _ _ _ _ = _ at c2
      by_cases c4 : j = r
      · subst c4
        rw [Function.update_self] at c2
        cases c2
        exact .inl ⟨rfl, rfl, rfl⟩
      · rw [Function.update_of_ne c4] at c2
        exact .inr (.inl ⟨c4, c2⟩)
    · rw [e3 k' c1 c3] at c2
      exact .inr (.inr c2)
  have old : ∀ {k' t' j K}, s.threads k' = some t' → t'.done = false → (D k').kids j = some K →
      Linked D' B' s' j K := by
    intro k' t' j K c1 c2 c3
    have c4 : j ≠ r := fun c4 => there c1 c2 c3 (c4 ▸ d1)
    refine (hI.bound.kids k' t' c1 c2 j K c3).goes ha hw' ho hn hs hc nofun ?_
      (fun i h6 => ha.owns ho hw' hn nofun (.inr ⟨⟨i, h6⟩, hj⟩) (hw'.quiet ho hn hs hc h6)) fun _ _ _ _ h6 h7 => ?_
    · by_cases c5 : j = k
      · rw [c5, e2]
        rfl
      · rw [e3 j c4 c5]
    · cases h6
      cases b1.symm.trans h7
  refine ⟨B', D', ha, hI.on (k := k) hP ha hw' ho hn hs hc nofun (alone_else rfl) (fun j c1 c2 => ?_)
    (fun j u c1 c2 => ?_) (fun t' c1 _ => ?_) ⟨fun k' t' c1 c2 j K c3 => ?_, fun k₁ k₂ t₁ t₂ j c1 c2 c3 c4 c5 c6 => ?_⟩
        hun⟩
  · exact e3 j (fun c3 => c2 (c3 ▸ d1)) c1
  · have c3 := d3 j c1 (by rw [c2]; exact nofun)
    subst c3
    cases d2.symm.trans c2
    obtain ⟨τ, c4, c5, c6⟩ := d4
    exact ⟨τ, c4, hk' _ τ (Ne.symm hkr) d1 c5, c6.trans e1.symm⟩
  · obtain ⟨τ, c4, c5, c6⟩ := d5 t' c1
    exact ⟨τ, c4, hk τ c5, c6.trans (by rw [e2, hd])⟩
  · by_cases c4 : k' = r
    · subst c4
      rw [e1] at c3
      cases c3
    obtain ⟨t₀, c5, c6⟩ := ran c4 c1 c2
    rcases kid c4 c3 with ⟨rfl, rfl, rfl⟩ | ⟨_, c7⟩ | c7
    · exact ⟨_, d2, congrArg (fun a => (entry, a.getD 2 0)) hargs.symm, .inl ⟨rfl, by rw [e1]⟩⟩
    · exact old c5 c6 c7
    · exact old c5 c6 c7
  · have mine : ∀ {k' t'}, s'.threads k' = some t' → t'.done = false → (D' k').kids j ≠ none →
        k' = k ∧ j = r ∨ j ≠ r ∧ ∃ t, s.threads k' = some t ∧ t.done = false ∧ (D k').kids j ≠ none := by
      intro k' t' f1 f2 f3
      have f4 : k' ≠ r := fun f4 => by
        subst f4
        rw [e1] at f3
        exact f3 rfl
      obtain ⟨t₀, f5, f6⟩ := ran f4 f1 f2
      obtain ⟨K, f7⟩ := Option.ne_none_iff_exists'.mp f3
      have f9 : (D k').kids j = some K → j ≠ r ∧ ∃ t, s.threads k' = some t ∧ t.done = false ∧ (D k').kids j ≠ none :=
        fun f8 => ⟨fun f9 => there f5 f6 f8 (f9 ▸ d1), t₀, f5, f6, by rw [f8]; exact nofun⟩
      rcases kid f4 f7 with ⟨f8, f8', _⟩ | ⟨_, f8⟩ | f8
      · exact .inl ⟨f8, f8'⟩
      · exact .inr (f9 f8)
      · exact .inr (f9 f8)
    rcases mine c1 c2 c5 with ⟨f1, f2⟩ | ⟨f1, _, f2, f3, f4⟩ <;>
      rcases mine c3 c4 c6 with ⟨g1, g2⟩ | ⟨g1, _, g2, g3, g4⟩
    · exact f1.trans g1.symm
    · exact absurd f2 g1
    · exact absurd g2 f1
    · exact hI.bound.once k₁ k₂ _ _ j f2 f3 g2 g3 f4 g4

/-- The wait for a thread at a place of the text. -/
theorem goes_join (hI : Crew tr img os W P₀ D n B s)
    (hP : ∀ j τ, j ≠ k → s.threads j ≠ none → P₀ j τ → P j τ) (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hs' : Sees tr img W n B s k t σ) (hd : σ.deal = D k)
    (ht : s.threads k = some t) (hn : tr[n]? = some (s, .call k nn args r []))
    (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : ∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own)
    (h5 : img.ann σ.t.rip = some (.join g) ∧ σ.t.reg g = c) (h6 : os.awaits (σ.t.reg .rax) σ.t.args = some j)
    (h7 : σ.deal.kids j = some K) (h8 : img.decl.ctxOf K.entry = some c)
    (h9 : ∀ r own val, r < 2 ^ 64 → (∀ b, σ.own b → val b = σ.val b) → (∀ b, own b → ¬ σ.own b) →
      K.brings own (mask own val) →
      P k ⟨called os hw σ.t r, fun b => own b ∨ σ.own b, mask (fun b => own b ∨ σ.own b) val, σ.stand, σ.clean,
        σ.alone, σ.deal.joined j⟩) :
    ∃ B' D', Act tr img os W n B s (.call k nn args r []) s' B' ∧ Crew tr img os W P D' (n + 1) B' s' := by
  obtain ⟨_, a1, a2, a3, a4, _⟩ := step_call hs
  cases ht.symm.trans a1
  have hreg : σ.t.reg = t.reg := by rw [hs'.self]; rfl
  have hargs : σ.t.args = t.args := by rw [Thread.args, Thread.args, hreg]
  have b1 : os.exits nn = false := by rw [a3, ← hreg]; exact h1
  have b2 : ∀ h, os.spawn h nn args = none := by rw [a3, a4, ← hreg, ← hargs]; exact h2
  have b4 : os.awaits nn args = some j := by rw [a3, a4, ← hreg, ← hargs]; exact h6
  have hc : Calm (.call k nn args r []) := rfl
  rw [hd] at h7
  obtain ⟨u, u1, u2, u3⟩ := hI.bound.kids k t ht a2 j K h7
  obtain ⟨⟨i, u4⟩, u5⟩ : (∃ i, B.done j = some i) ∧ _ := u3.resolve_left fun u3 => by
    cases u3.1.symm.trans (step_await hs b4 u1)
  have live : B.live k := live_of hw' ht a2
  have over : ∀ {j i}, B.done j = some i → k ≠ j := fun h h' => (hw'.over h).2 (h' ▸ live)
  obtain ⟨ha, hg⟩ := went_join (P := P) hw' ho hs' ht hn hs h1 h2 h3 h0 h4 h5 u4 u1 (by rw [u2]; exact h8) (over u4) u5
    h9
  have e1 : Function.update D k ((D k).joined j) k = (D k).joined j := Function.update_self ..
  have e2 : ∀ {j'}, j' ≠ k → Function.update D k ((D k).joined j) j' = D j' := fun h => Function.update_of_ne h ..
  have hnew : ∀ j, s.threads j = none → s'.threads j = none := fun j h => Classical.byContradiction fun h9 => by
    obtain ⟨_, _, _, _, _, c1, c2⟩ := calm_none hs hc h h9
    cases c1
    rw [b2] at c2
    cases c2
  have old : ∀ {k' t'}, s'.threads k' = some t' → t'.done = false → ∃ t, s.threads k' = some t ∧ t.done = false :=
    fun c1 c2 => ran_before hs hc (fun c3 => by cases (hnew _ c3).symm.trans c1) c1 c2
  have kid : ∀ {k' t' j' K'}, s.threads k' = some t' → t'.done = false →
      (Function.update D k ((D k).joined j) k').kids j' = some K' →
      j' = j ∧ k' = k ∧ K' = K.spent ∨ j' ≠ j ∧ (D k').kids j' = some K' := by
    intro k' t' j' K' c1 c2 c3
    by_cases c4 : k' = k
    · subst c4
      rw [e1] at c3
      change Function.update _ _ _ _ = _ at c3
      by_cases c5 : j' = j
      · rw [c5, Function.update_self, h7] at c3
        cases c3
        exact .inl ⟨c5, rfl, rfl⟩
      · rw [Function.update_of_ne c5] at c3
        exact .inr ⟨c5, c3⟩
    · rw [e2 c4] at c3
      refine .inr ⟨fun c5 => c4 (hI.bound.once k' k _ _ j c1 c2 ht a2 ?_ ?_), c3⟩
      · rw [← c5, c3]
        exact nofun
      · rw [h7]
        exact nofun
  refine ⟨_, _, ha, hI.on (k := k) hP ha hw' ho hn hs hc nofun (alone_else rfl) (fun j' c1 _ => e2 c1)
    (fun j' u c1 c2 => by cases (hnew j' c1).symm.trans c2) (fun t' c1 _ => ?_)
    ⟨fun k' t' c1 c2 j' K' c3 => ?_, fun k₁ k₂ t₁ t₂ j' c1 c2 c3 c4 c5 c6 => ?_⟩ hun⟩
  · obtain ⟨τ, c4, c5, c6⟩ := hg t' c1
    exact ⟨τ, c4, c5, c6.trans (by rw [e1, hd])⟩
  · obtain ⟨t₀, c4, c5⟩ := old c1 c2
    rcases kid c4 c5 c3 with ⟨rfl, rfl, rfl⟩ | ⟨c6, c7⟩
    · obtain ⟨u', c6, c7, _⟩ := calm_thread hs hc u1
      refine ⟨u', c6, c7.trans u2, .inr ⟨⟨i, u4⟩, fun b c8 => ?_⟩⟩
      have c9 := (handed_other (Q := fun b => B.own b = some j') (over u4)).mp c8
      exact c9.1 c9.2
    refine (hI.bound.kids k' t₀ c4 c5 j' K' c7).goes ha hw' ho hn hs hc nofun ?_ (fun i c8 b => ?_)
      fun _ _ _ _ c8 c9 => ?_
    · by_cases c8 : j' = k
      · rw [c8, e1]
        rfl
      · rw [e2 c8]
    · refine (handed_other (Q := fun b => B.own b = some j) (over c8)).trans ⟨And.right, fun c9 => ⟨fun c10 => ?_, c9⟩⟩
      exact c6 (Option.some.inj (c9.symm.trans c10))
    · cases c8
      cases b1.symm.trans c9
  · obtain ⟨_, f1, f2⟩ := old c1 c2
    obtain ⟨_, g1, g2⟩ := old c3 c4
    obtain ⟨K₁, f3⟩ := Option.ne_none_iff_exists'.mp c5
    obtain ⟨K₂, g3⟩ := Option.ne_none_iff_exists'.mp c6
    have was : ∀ {k' t' K'}, s.threads k' = some t' → t'.done = false →
        (Function.update D k ((D k).joined j) k').kids j' = some K' → (D k').kids j' ≠ none := fun e3 e4 e5 => by
      rcases kid e3 e4 e5 with ⟨rfl, rfl, _⟩ | ⟨_, e6⟩
      · rw [h7]
        exact nofun
      · rw [e6]
        exact nofun
    exact hI.bound.once k₁ k₂ _ _ j' f1 f2 g1 g2 (was f1 f2 f3) (was g1 g2 g3)

end Gabbro.Core.S.Ledger
