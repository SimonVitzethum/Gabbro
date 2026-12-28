module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Call
public import Core.Lang.M0a.Proofs.Image.Compare.Called
public import Core.Trusted.Proofs.Platform.S.Whole.Buffered

/-
  The whole run beside, and that the outside keeps to its windows in it.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr tr' : STrace} {Z : Prop}

/-- Two runs side by side: at each step two states that differ in secrets alone, and the same event but for them. -/
def Paired (img : SImage) (ℓ : Nat) (Z : Prop) (hid : Nat → Bool) (Γ : Nat → Level) (tr tr' : STrace) : Prop :=
  List.Forall₂ (fun p p' => Mirror img ℓ hid Γ p.1 p'.1 ∧ Beside img ℓ Z hid p.2 p'.2) tr tr'

/-- What the host has told only grows along a run. -/
theorem SRun.grows (hn : hw.noRestore = true) {u f : SState} (hr : SRun img os hw u tr f) :
    ∀ p ∈ tr, u.hist <+: p.1.hist ∧ p.1.hist <+: tr.getLast?.elim [] (·.1.hist) := by
  induction hr with
  | nil => exact nofun
  | @cons s s' s'' e rest h1 h2 ih =>
    have h3 : s.hist <+: s'.hist := by
      rcases step_told hn h1 with h3 | h3 | ⟨_, _, _, _, _, _, h3⟩ <;> rw [h3]
      · exact List.prefix_rfl
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
    intro p hp
    cases rest with
    | nil =>
      rw [List.mem_singleton.mp hp]
      exact ⟨List.prefix_rfl, List.prefix_rfl⟩
    | cons q rest =>
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨List.prefix_rfl, h3.trans ?_⟩
        have h4 := ih q (.head _)
        exact h4.1.trans h4.2
      · exact ⟨h3.trans (ih p hp).1, (ih p hp).2⟩

/-- **A run has a run beside it.** -/
theorem run_beside (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {first : HostHist} {u f : SState} (hr : SRun img os hw u tr f)
    (hv : ∀ p ∈ tr, VeiledAt img ℓ hid Γ p.1 p.2) (hp : ∀ p ∈ tr, p.1.hist <+: first) :
    ∀ {u' : SState}, Mirror img ℓ hid Γ u u' → Known Γ u →
      ∃ tr' f', SRun img (holding img os ℓ first) hw u' tr' f' ∧ Paired img ℓ Z hid Γ tr tr' := by
  induction hr with
  | nil s => exact fun {u'} _ _ => ⟨[], u', .nil _, .nil⟩
  | @cons s s' s'' e rest h1 h2 ih =>
    intro u' hm hk
    have hv1 := hv _ (.head _)
    have h3 : ∃ e' v, SStep img.code (holding img os ℓ first) hw u' e' v ∧ Beside img ℓ Z hid e e' ∧
        Mirror img ℓ hid Γ s' v := by
      cases e with
      | call => exact hm.call V ho hio hc hs hk (hp _ (.head _)) hv1 h1
      | spec =>
        obtain ⟨_, v, h3⟩ := hm.spec V hq (fun _ => rfl) rfl h1
        exact ⟨_, v, h3⟩
      | _ =>
        obtain ⟨e', v, h3, h4, h5, -⟩ := hm.other V ho hio hc hq hk hv1 h1 (fun _ _ _ _ _ => nofun) (fun _ _ _ => nofun)
          (holding img os ℓ first).answer (holding img os ℓ first).spawn (0, 0, cmpFlags 0 0) (Nat.two_pow_pos 8)
          fun _ => rfl
        exact ⟨e', v, h3, h4, h5⟩
    obtain ⟨e', v, h4, h5, h6⟩ := h3
    have h7 : Starts img Γ e := fun k n args r ps a b q => ((hv1.starts k n r args ps a b).2 q).1
    obtain ⟨tr', f', h8, h9⟩ := ih (fun p a => hv p (.tail _ a)) (fun p a => hp p (.tail _ a)) h6
      (hk.step V ho hio hc hs hq h7 h1)
    exact ⟨_, f', .cons h4 h8, .cons ⟨hm, h5⟩ h9⟩

theorem mirror_start (V : Veil img hid Γ) (first : HostHist) :
    Mirror img ℓ hid Γ (SState.start os) (SState.start (holding img os ℓ first)) := by
  refine ⟨fun j => ?_, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, .nil, rfl, rfl⟩
  show Option.Rel _ (if j = 0 then _ else _) (if j = 0 then _ else _)
  split
  · exact .some ⟨rfl, rfl, rfl, rfl, .nil, fun _ => ⟨rfl, fun _ _ => rfl, fun _ => rfl,
      fun r v hv => (nomatch (V.start r).symm.trans hv), .nil⟩⟩
  · exact .none

theorem Paired.at_ (h : Paired img ℓ Z hid Γ tr tr') (i : Nat) : (tr[i]? = none ∧ tr'[i]? = none) ∨
    ∃ s e s' e', tr[i]? = some (s, e) ∧ tr'[i]? = some (s', e') ∧ Mirror img ℓ hid Γ s s' ∧
      Beside img ℓ Z hid e e' := by
  induction h generalizing i with
  | nil => exact .inl ⟨rfl, rfl⟩
  | cons h1 _ ih =>
    cases i with
    | zero => exact .inr ⟨_, _, _, _, rfl, rfl, h1.1, h1.2⟩
    | succ i => exact ih i

theorem Paired.of_left (h : Paired img ℓ Z hid Γ tr tr') {i : Nat} {s : SState} {e : SEv} (hi : tr[i]? = some (s, e)) :
    ∃ s' e', tr'[i]? = some (s', e') ∧ Mirror img ℓ hid Γ s s' ∧ Beside img ℓ Z hid e e' := by
  rcases h.at_ i with ⟨h1, -⟩ | ⟨_, _, s', e', h1, h2, h3, h4⟩
  · cases h1.symm.trans hi
  · cases h1.symm.trans hi; exact ⟨s', e', h2, h3, h4⟩

theorem Paired.of_right (h : Paired img ℓ Z hid Γ tr tr') {i : Nat} {s' : SState} {e' : SEv}
    (hi : tr'[i]? = some (s', e')) : ∃ s e, tr[i]? = some (s, e) ∧ Mirror img ℓ hid Γ s s' ∧
      Beside img ℓ Z hid e e' := by
  rcases h.at_ i with ⟨-, h1⟩ | ⟨s, e, _, _, h2, h1, h3, h4⟩
  · cases h1.symm.trans hi
  · cases h1.symm.trans hi; exact ⟨s, e, h2, h3, h4⟩

/-- The contract sees the same grant, the same closing and the same reads in a call and the one beside it. -/
theorem Calls.io {n r r' : Nat} {args args' : List Nat} (h : Calls img ℓ Z n args r args' r')
    (hio : img.io = blindContract.io) : img.io.grants n args' = img.io.grants n args ∧
      img.io.revokes n args' = img.io.revokes n args ∧ img.io.reads n args' = img.io.reads n args ∧
      img.io.input n args' = img.io.input n args := by
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -, h2, h3, -⟩
  · rw [h1]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h1]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [hio, h1]
    refine ⟨rfl, rfl, ?_, rfl⟩
    show some (args'.getD 3 0, args'.getD 4 0) = some (args.getD 3 0, args.getD 4 0)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, h3 3 nofun, h3 4 nofun, ← List.getD_eq_getElem?_getD,
      ← List.getD_eq_getElem?_getD]

theorem Paired.crash (h : Paired img ℓ Z hid Γ tr tr') {a b : Nat} (hc : ¬ CrashBetween tr a b) :
    ¬ CrashBetween tr' a b := by
  rintro ⟨k, s, h1, h2, h3⟩
  obtain ⟨s', e, h4, -, h5⟩ := h.of_right h3
  cases h5
  exact hc ⟨k, s', h1, h2, h4⟩

theorem Paired.closes (h : Paired img ℓ Z hid Γ tr tr') (hio : img.io = blindContract.io) {g i party base : Nat}
    (hc : ∀ j s k n args r ps, g < j → j ≤ i → tr[j]? = some (s, SEv.call k n args r ps) →
      img.io.revokes n args ≠ some (party, base)) :
    ∀ j s k n args r ps, g < j → j ≤ i → tr'[j]? = some (s, SEv.call k n args r ps) →
      img.io.revokes n args ≠ some (party, base) := by
  intro j s k n args r ps h1 h2 h3
  obtain ⟨s', e, h4, -, h5⟩ := h.of_right h3
  cases h5 with
  | same _ a => exact a.elim
  | call _ a =>
    rw [(a.io hio).2.1]
    exact hc _ _ _ _ _ _ _ h1 h2 h4

/-- A window open in a run is open beside. -/
theorem Paired.window (h : Paired img ℓ Z hid Γ tr tr') (hio : img.io = blindContract.io) {p a i : Nat} {w : Bool}
    (hw' : WindowOpen tr img hw p a i w) : WindowOpen tr' img hw p a i w := by
  induction hw' with
  | program h1 h2 h3 h4 h5 h6 h7 h8 =>
    obtain ⟨s', e, g1, -, g2⟩ := h.of_left h2
    cases g2 with
    | same _ a => exact a.elim
    | call _ a =>
      exact .program h1 g1 ((a.io hio).1.trans h3) h4 h5 h6 (h.crash h7) (h.closes hio h8)
  | transfer h0 h1 h2 h3 h4 h5 _ h7 h8 ih =>
    obtain ⟨s', e, g1, -, g2⟩ := h.of_left h2
    cases g2
    exact .transfer h0 h1 g1 h3 h4 h5 ih (h.crash h7) (h.closes hio h8)

/-- The outside keeps to its windows beside. -/
theorem Paired.keeps (h : Paired img ℓ Z hid Γ tr tr') (hio : img.io = blindContract.io) {conf : Nat → Bool}
    (hk : OutsideKeeps tr img hw conf) : OutsideKeeps tr' img hw conf := by
  constructor
  · intro i s p a v h1
    obtain ⟨s', e, h2, -, h3⟩ := h.of_right h1
    cases h3 with
    | same => exact ⟨(hk.1 _ _ _ _ _ h2).1, fun b => h.window hio ((hk.1 _ _ _ _ _ h2).2 b)⟩
    | outside => exact ⟨(hk.1 _ _ _ _ _ h2).1, fun b => h.window hio ((hk.1 _ _ _ _ _ h2).2 b)⟩
  · intro i s p a h1
    obtain ⟨s', e, h2, -, h3⟩ := h.of_right h1
    cases h3
    exact ⟨(hk.2 _ _ _ _ h2).1, fun b => h.window hio ((hk.2 _ _ _ _ h2).2 b)⟩

end Gabbro.Core.S
