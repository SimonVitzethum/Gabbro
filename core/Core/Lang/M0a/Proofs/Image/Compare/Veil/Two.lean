module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Call
public import Core.Trusted.Proofs.Platform.S.SameChoice

/-
  Two steps that an observer at `ℓ` sees alike, from two states that differ in secrets alone, lead to two states that
  differ in secrets alone, whatever secrets they bring and whatever they find in the bits an instruction leaves
  undefined.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}

theorem viewS_plain {e : SEv} (h : e.Plain img ℓ) : viewS img ℓ (some e) = some (openS img e) := by
  cases e with
  | call | spec | sampled | undRegRead | undFlagsRead => exact h.elim
  | outside p a v => exact if_pos h
  | _ => rfl

/-- What an observer sees of a call: the question of an input, and the answer where it is within `ℓ`. -/
theorem viewS_call (k n : Nat) (args : List Nat) (r : Nat) (ps : List Pending) : ∃ x y,
    viewS img ℓ (some (.call k n args r ps)) = some (.call k 0 (img.io.input n args).toList x y) ∧
      ((∀ q, img.io.input n args = some q → Into (img.decl.qlabel q) ℓ) → x = r) := by
  cases h : img.io.input n args with
  | none => exact ⟨r, ps, by simp only [viewS, h, Option.isNone_none, if_true, Option.toList_none], fun _ => rfl⟩
  | some q =>
    by_cases h1 : img.decl.qlabel q &&& ℓ = img.decl.qlabel q
    · exact ⟨r, ps, by simp only [viewS, h, Option.isNone_some, Bool.false_eq_true, if_false, h1, decide_true, if_true],
        fun _ => rfl⟩
    · exact ⟨0, ps.map fun p => ⟨p.addr, []⟩, by
        simp only [viewS, h, Option.isNone_some, Bool.false_eq_true, if_false, h1, decide_false],
        fun h2 => (h1 (h2 q rfl)).elim⟩

/-- An event seen as one that is the same beside shows the same choice. -/
theorem open_of_view {e e' : SEv} (hp : e.Plain img ℓ) (h : viewS img ℓ (some e) = viewS img ℓ (some e')) :
    openS img e = openS img e' := by
  rw [viewS_plain hp] at h
  cases e' with
  | call k n args r ps =>
    obtain ⟨x, y, h1, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
    rw [h1] at h
    cases e <;> first | exact hp.elim | (cases h; done)
  | outside p a v =>
    by_cases h1 : Into (img.decl.partyLabel p) ℓ
    · rw [viewS_plain (e := .outside p a v) h1] at h
      exact Option.some.inj h
    · have h2 : viewS img ℓ (some (.outside p a v)) = some (.outside p a 0) := if_neg h1
      rw [h2] at h
      cases e <;> first | exact hp.elim | (cases h; done) | (cases h; exact (h1 hp).elim)
  | _ => exact Option.some.inj h

/-- A host starts the same thread after two histories that are the same to it wherever the call starts one. -/
theorem OsOk.spawn_same (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io) (hs : c.spawnCall = 3)
    {n : Nat} {args : List Nat} {h h' : HostHist} (hsp : img.io.spawns n = true → HistBlindEq c h h') :
    os.spawn h' n args = os.spawn h n args := by
  cases h13 : img.io.spawns n with
  | true => exact (ho.blindSpawns _ _ _ _ (hsp h13) (by rw [hc, hio]; rfl)).symm
  | false =>
    have none' : ∀ hist, os.spawn hist n args = none := by
      intro hist
      cases h14 : os.spawn hist n args with
      | none => rfl
      | some x =>
        rw [hio, (ho.spawns _ _ _ x.1 x.2 h14).1.trans hs] at h13
        cases h13
    rw [none', none']

/-- Two calls that an observer sees alike. -/
theorem Mirror.two_calls (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) {s s' u u' : SState} (h : Mirror img ℓ hid Γ s s') (hkn : Known Γ s) {k n r : Nat}
    {args : List Nat} {ps : List Pending} {e' : SEv} (hv : VeiledAt img ℓ hid Γ s (.call k n args r ps))
    (hsp : img.io.spawns n = true → HistBlindEq c s.hist s'.hist)
    (hx : SStep img.code os hw s (.call k n args r ps) u) (hx' : SStep img.code os hw s' e' u')
    (hview : viewS img ℓ (some (.call k n args r ps)) = viewS img ℓ (some e')) :
    Beside img ℓ False hid (.call k n args r ps) e' ∧ Mirror img ℓ hid Γ u u' := by
  have io : c.io = blindContract.io := hc.trans hio
  have he : ∀ {h n a v m r ps}, os.answer h n a v m r ps → ps = [] := fun {_ n a _ _ _ ps} hx =>
    List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      obtain ⟨_, _, _, _, h4, _⟩ := ho.stores _ _ _ _ _ _ _ hx p hp
      rw [io] at h4
      cases h4
  obtain ⟨x, y, v1, v2⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
  rw [v1] at hview
  cases e' with
  | outside p a v =>
    change _ = if _ then _ else _ at hview
    split at hview <;> cases hview
  | call k' n' args' r' ps' =>
    obtain ⟨x', y', v3, v4⟩ := viewS_call (img := img) (ℓ := ℓ) k' n' args' r' ps'
    rw [v3] at hview
    injection hview with hview
    injection hview with e1 _ e2 e3 _
    subst e1
    have hin : img.io.input n args = img.io.input n' args' := by
      revert e2
      cases img.io.input n args <;> cases img.io.input n' args' <;> intro e2 <;> first | rfl | (cases e2; done) |
        exact congrArg some (List.cons.inj e2).1
    have hr : (∀ q, img.io.input n args = some q → Into (img.decl.qlabel q) ℓ) → r' = r := fun a =>
      (v4 (hin ▸ a)).symm.trans (e3.symm.trans (v2 a))
    cases hx with
    | @call _ _ t _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
      cases hx' with
      | call g1' _ _ _ _ _ _ _ _ g10 =>
        cases Option.some.inj (g1.symm.trans g1')
        obtain rfl := he h10
        obtain rfl := he g10
        have hk := hkn _ _ h1 h2
        obtain ⟨e0, g⟩ := Twin.args V g4 hk h3
        have a2 : Calls img ℓ False (t.reg .rax) t.args r t'.args r' := by
          rcases g with g | ⟨g5, g6, g7, g8⟩
          · by_cases hl : ∀ q, img.io.input (t.reg .rax) t.args = some q → Into (img.decl.qlabel q) ℓ
            · exact .inl ⟨g, hr hl, hl⟩
            · obtain ⟨q, hl⟩ := Classical.not_forall.mp hl
              obtain ⟨hq, hl⟩ := Classical.not_imp.mp hl
              exact .inr (.inl ⟨g, False.elim, q, hq, hl⟩)
          · have hn : img.io.input (t.reg .rax) t.args = none := by rw [hio, g5]; rfl
            refine .inr (.inr ⟨g5, hr fun q a => (nomatch hn.symm.trans a), g7, g8, fun hl => ?_⟩)
            have h5 := hv.sends k (t.reg .rax) r (t.args.getD 0 0) (t.args.getD 1 0) (t.args.getD 2 0) t.args [] t rfl
              h1 (by rw [hio, g5]; rfl) hl
            exact Bool.false_ne_true (g6.symm.trans h5)
        have a4 : (Γ (t.rip + 1)).pub .rax = true → r' = r := fun a =>
          hr fun q b => hv.answers _ _ _ _ _ _ _ rfl h1 b a
        have hS := ho.starts_same hs a2.asks (sp := os.spawn) (h := s.hist) (h' := s'.hist)
          (fun a x b => (ho.spawns _ _ _ x.1 x.2 b).1.trans hs) (ho.spawn_same hio hc hs hsp)
        refine ⟨?_, h.called V ho hio hc hs g2 g4 hk h3 hv a2 a4 (ans := os.answer) hS⟩
        rw [← e0]
        exact .call k a2
  | _ => cases hview

/-- Two transient runs that an observer sees alike. -/
theorem Mirror.two_specs (V : Veil img hid Γ) (hq : Quiet hw) {s s' u u' : SState} (h : Mirror img ℓ hid Γ s s')
    {k : Nat} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} {e' : SEv} (hb : NoBadAccess img s')
    (hx : SStep img.code os hw s (.spec k sc obs) u) (hx' : SStep img.code os hw s' e' u')
    (hview : viewS img ℓ (some (.spec k sc obs)) = viewS img ℓ (some e')) :
    Beside img ℓ False hid (.spec k sc obs) e' ∧ Mirror img ℓ hid Γ u u' := by
  cases e' with
  | spec k' sc' obs' =>
    injection hview with hview
    injection hview with e1 e2 _
    subst e1
    have hm : sc'.map SpecStep.mask = sc.map SpecStep.mask := by
      have e3 := congrArg (List.map SpecStep.mask) e2
      rw [List.map_map, List.map_map] at e3
      refine (List.map_congr_left fun a _ => ?_).trans (e3.symm.trans (List.map_congr_left fun a _ => ?_)) <;>
        cases a <;> rfl
    obtain ⟨obs'', v, g1, g2, g3⟩ := h.spec (Z := False) V hq False.elim hm hx
    obtain ⟨g4, rfl⟩ := g1.determined hq.stable hq.onward hb hx' (by unfold openS; rfl)
      ⟨fun _ _ _ a => (nomatch a), fun _ _ _ _ _ _ a b => by cases a; cases b; rfl⟩ fun _ _ _ _ _ _ _ a => (nomatch a)
    exact ⟨g4 ▸ g2, g3⟩
  | outside p a v =>
    change _ = if _ then _ else _ at hview
    split at hview <;> cases hview
  | call k n args r ps =>
    obtain ⟨x, y, h1, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
    rw [h1] at hview
    cases hview
  | _ => cases hview

theorem outside_byte {s u : SState} {p a v : Nat} (h : SStep img.code os hw s (.outside p a v) u) : v < 2 ^ 8 := by
  cases h with
  | outside h => exact h

/-- What a step chooses: the bits its instruction leaves undefined, and the byte a party writes. -/
theorem chosen {s u : SState} {e : SEv} (h : SStep img.code os hw s e u) :
    ∃ (w : Nat × Nat × Flags) (z : Nat), z < 2 ^ 8 ∧
      (∀ k rip t, e = .exec k rip → u.threads k = some t → t.free = w) ∧ ∀ p a x, e = .outside p a x → x = z := by
  by_cases h1 : ∃ k rip t, e = .exec k rip ∧ u.threads k = some t
  · obtain ⟨k, rip, t, rfl, h1⟩ := h1
    exact ⟨t.free, 0, Nat.two_pow_pos 8, fun _ _ _ a b => by cases a; cases h1.symm.trans b; rfl,
      fun _ _ _ a => (nomatch a)⟩
  by_cases h2 : ∃ p a v, e = .outside p a v
  · obtain ⟨p, a, v, rfl⟩ := h2
    exact ⟨(0, 0, cmpFlags 0 0), v, outside_byte h, fun _ _ _ a => (nomatch a), fun _ _ _ a => by cases a; rfl⟩
  · exact ⟨(0, 0, cmpFlags 0 0), 0, Nat.two_pow_pos 8, fun k rip t a b => (h1 ⟨k, rip, t, a, b⟩).elim,
      fun p a x b => (h2 ⟨p, a, x, b⟩).elim⟩

/-- The step beside shows what the second step shows, where it makes the same choices. -/
theorem Beside.opens {Z : Prop} {e e₁ e' : SEv} (g2 : Beside img ℓ Z hid e e₁) {z : Nat}
    (g5 : ∀ p a x, e₁ = .outside p a x → ¬ Into (img.decl.partyLabel p) ℓ → x = z)
    (hz' : ∀ p a x, e' = .outside p a x → x = z) (hc1 : ∀ k n a r ps, e ≠ .call k n a r ps)
    (hc2 : ∀ k sc obs, e ≠ .spec k sc obs) (hview : viewS img ℓ (some e) = viewS img ℓ (some e')) :
    openS img e₁ = openS img e' := by
  by_cases ho : ∃ p a x, e = .outside p a x ∧ ¬ Into (img.decl.partyLabel p) ℓ
  · obtain ⟨p, a, x, rfl, h1⟩ := ho
    have h2 : viewS img ℓ (some (.outside p a x)) = some (.outside p a 0) := if_neg h1
    rw [h2] at hview
    cases e' with
    | outside p' a' x' =>
      have h3 : p = p' ∧ a = a' := by
        change _ = if _ then _ else _ at hview
        split at hview <;> cases hview <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := h3
      cases g2 with
      | same _ b => exact (h1 b).elim
      | outside => rw [g5 _ _ _ rfl h1, hz' _ _ _ rfl]
    | call k n args r ps =>
      obtain ⟨x, y, h1, -⟩ := viewS_call (img := img) (ℓ := ℓ) k n args r ps
      rw [h1] at hview
      cases hview
    | _ => cases hview
  · have hp : e.Plain img ℓ ∧ openS img e₁ = openS img e := by
      cases g2 with
      | same _ b => exact ⟨b, rfl⟩
      | drain => exact ⟨trivial, rfl⟩
      | spec => exact (hc2 _ _ _ rfl).elim
      | call => exact (hc1 _ _ _ _ _ rfl).elim
      | outside _ _ _ b => exact (ho ⟨_, _, _, rfl, b⟩).elim
    exact hp.2.trans (open_of_view hp.1 hview)

/-- An instruction runs at the line its thread stands at. -/
theorem exec_line {s u : SState} {k rip : Nat} (h : SStep img.code os hw s (.exec k rip) u) :
    ∃ t t' i, s.threads k = some t ∧ rip = t.rip ∧ img.code rip = some i ∧ u.threads k = some t' := by
  cases h with
  | exec a1 _ _ a4 => exact ⟨_, _, _, a1, rfl, a4, if_pos rfl⟩

/-- Two instructions from the same state with the same choice of the bits they leave undefined. -/
theorem same_undef {s v u' : SState} {e₁ e' : SEv} {w : Nat × Nat × Flags} (g1 : SStep img.code os hw s e₁ v)
    (hx' : SStep img.code os hw s e' u') (same : openS img e₁ = openS img e')
    (g4 : ∀ k rip i t, e₁ = .exec k rip → img.code rip = some i → v.threads k = some t → i.undef t.free = i.undef w)
    (hw' : ∀ k rip t, e' = .exec k rip → u'.threads k = some t → t.free = w) (hs : ∀ k sc obs, e₁ ≠ .spec k sc obs) :
    SameUndef img (some e₁, v) (some e', u') := by
  refine ⟨fun i p q h1 h2 => ?_, fun k k' sc sc' o o' h1 _ => (hs _ _ _ (Option.some.inj h1)).elim⟩
  cases e₁ with
  | exec k rip =>
    cases e' with
    | exec k' rip' =>
      cases same
      obtain ⟨t, t₁, j, a1, a2, a3, a4⟩ := exec_line g1
      obtain ⟨t', t₂, j', b1, b2, b3, b4⟩ := exec_line hx'
      cases Option.some.inj (a1.symm.trans b1)
      cases a2.trans b2.symm
      cases Option.some.inj (a3.symm.trans b3)
      have c1 := g4 k _ _ _ rfl a3 a4
      have c2 := hw' k _ _ rfl b4
      unfold undefS at h1 h2
      dsimp only at h1 h2
      rw [a3, Option.bind_some, a4, Option.map_some, Option.getD_some, c1] at h1
      rw [a3, Option.bind_some, b4, Option.map_some, Option.getD_some, c2] at h2
      exact Option.some.inj (Option.some.inj (h1.symm.trans h2))
    | _ => cases h2
  | _ => cases h1

/-- **Two steps an observer sees alike keep two states that differ in secrets alone.** -/
theorem Mirror.two (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {s s' u u' : SState} (h : Mirror img ℓ hid Γ s s') (hkn : Known Γ s)
    {e e' : SEv} (hv : VeiledAt img ℓ hid Γ s e) (hb : NoBadAccess img s')
    (hsp : ∀ k n args r ps, e = .call k n args r ps → img.io.spawns n = true → HistBlindEq c s.hist s'.hist)
    (hx : SStep img.code os hw s e u) (hx' : SStep img.code os hw s' e' u')
    (hview : viewS img ℓ (some e) = viewS img ℓ (some e')) :
    Beside img ℓ False hid e e' ∧ Mirror img ℓ hid Γ u u' := by
  by_cases hcall : ∃ k n args r ps, e = .call k n args r ps
  · obtain ⟨k, n, args, r, ps, rfl⟩ := hcall
    exact h.two_calls V ho hio hc hs hkn hv (hsp _ _ _ _ _ rfl) hx hx' hview
  by_cases hspec : ∃ k sc obs, e = .spec k sc obs
  · obtain ⟨k, sc, obs, rfl⟩ := hspec
    exact h.two_specs V hq hb hx hx' hview
  have hc1 : ∀ k n a r ps, e ≠ .call k n a r ps := fun k n a r ps b => hcall ⟨k, n, a, r, ps, b⟩
  have hc2 : ∀ k sc obs, e ≠ .spec k sc obs := fun k sc obs b => hspec ⟨k, sc, obs, b⟩
  obtain ⟨w, z, hz, hw', hz'⟩ := chosen hx'
  obtain ⟨e₁, v, g1, g2, g3, g4, g5⟩ := h.other (Z := False) V ho hio hc hq hkn hv hx hc1 hc2 os.answer os.spawn w hz
    False.elim
  have same := g2.opens g5 hz' hc1 hc2 hview
  have hu := same_undef g1 hx' same g4 hw' fun k sc obs a => by
    subst a
    cases g2 with
    | same _ b => exact b.elim
    | spec => exact hc2 _ _ _ rfl
  obtain ⟨rfl, rfl⟩ := g1.determined hq.stable hq.onward hb hx' same hu fun _ _ _ _ _ _ _ _ _ _ _ _ h1 => by
    rw [hq.fixed] at h1
    cases h1
  exact ⟨g2, g3⟩

end Gabbro.Core.S
