module

public import Core.Trusted.Proofs.Platform.S.Determined
public import Core.Trusted.Proofs.Runs.Flow.SamePicks

/-
  A step of S is determined by the state, by what the pick shows (`viewS`, `SameUndef`) and by the result a comparison
  tells: two valid adversaries that pick alike over a program all of whose data is public take the same step.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {ℓ : Nat}

/-- The premise is satisfiable: every label is zero, and no instruction works on a key. -/
theorem allPublicS_erfuellbar (ℓ : Nat) (hq : ∀ q, img.decl.qlabel q = 0) (hp : ∀ p, img.decl.partyLabel p = 0)
    (hd : ∀ d, img.decl.level d = 0) (hr : ∀ a b s l k p, img.ann a = some (.alloc b s l k p) → l = 0)
    (hk : ¬ img.keyed) : AllPublicS img ℓ :=
  ⟨fun q => by rw [hq, Nat.zero_and], fun p => by rw [hp, Nat.zero_and], fun d => by rw [hd, Nat.zero_and],
    fun a b s l k p h => by rw [hr a b s l k p h, Nat.zero_and], hk⟩

/-- No running thread stands at an instruction that reaches an address that is not mapped: such an access runs or
    traps as the hardware decides, and `MemSafe` refuses it. -/
def NoBadAccess (img : SImage) (s : SState) : Prop :=
  ∀ k t o, s.threads k = some t → t.done = false → ((∃ d, img.code t.rip = some (.load d o)) ∨
    (∃ r, img.code t.rip = some (.store o r)) ∨
    (∃ r, img.code t.rip = some (.xchg o r)) ∨ (∃ r, img.code t.rip = some (.cmpxchg o r)) ∨
    img.code t.rip = some (.clflush o)) → ¬ badAddr s (t.addr o)

/-- What a pick shows where everything is public. -/
def openS (img : SImage) : SEv → SEv
  | .exec k _ => .exec k 0
  | .call k n args r ps => .call k 0 (img.io.input n args).toList r ps
  | .trap k => .exec k 0
  | .drain k _ => .drain k ⟨0, []⟩
  | .flush k _ => .flush k 0
  | .spec k sc _ => .spec k (sc.map fun | .exec _ => .exec | e => e) []
  | .sampled src _ => .sampled src 0
  | e => e

theorem viewS_open (hp : AllPublicS img ℓ) (e : SEv) : viewS img ℓ (some e) = some (openS img e) := by
  cases e with
  | call k n args r ps =>
    show (if (img.io.input n args).isNone then _ else _) = _
    cases hi : img.io.input n args with
    | none => simp only [openS, hi, Option.isNone_none, if_true, Option.toList]
    | some q =>
      simp only [openS, hi, Option.isNone_some, Bool.false_eq_true, if_false, Option.toList]
      rw [if_pos (decide_eq_true (hp.question q))]
  | outside p a v => exact if_pos (hp.party p)
  | _ => rfl

theorem undef_agree {i : SInstr} {w u : Nat × Nat × Flags}
    (h : ∀ (j p q : Nat), (i.undef w)[j]? = some (some p) → (i.undef u)[j]? = some (some q) → p = q) :
    i.undef w = i.undef u := by
  have hp : (i.undef w).map Option.isSome = (i.undef u).map Option.isSome := by
    cases i with
    | alu o => cases o <;> rfl
    | hash d => simp only [SInstr.undef, SInstr.undef.flagBits, List.map_cons]; split <;> split <;> rfl
    | mac d => simp only [SInstr.undef, SInstr.undef.flagBits, List.map_cons]; split <;> split <;> rfl
    | _ => rfl
  refine List.ext_getElem? fun j => ?_
  have hj := congrArg (·[j]?) hp
  simp only [List.getElem?_map] at hj
  cases h1 : (i.undef w)[j]? with
  | none => cases h2 : (i.undef u)[j]? with
    | none => rfl
    | some b => rw [h1, h2] at hj; cases hj
  | some a => cases h2 : (i.undef u)[j]? with
    | none => rw [h1, h2] at hj; cases hj
    | some b =>
      rw [h1, h2] at hj
      cases a with
      | none => cases b with
        | none => rfl
        | some q => cases hj
      | some p => cases b with
        | none => cases hj
        | some q => rw [h j p q h1 h2]

theorem exec_not_trap {s s₁ s₂ : SState} {k r : Nat} (hb : NoBadAccess img s)
    (h₁ : SStep img.code os hw s (.exec k r) s₁) (h₂ : SStep img.code os hw s (.trap k) s₂) : False := by
  cases h₁ with
  | @exec _ t t' i m' ht hd₀ _ hi he hx _ _ hsp _ =>
    have key : ∀ {t₀ : Thread}, s.threads k = some t₀ → t = t₀ := fun h => Option.some.inj (ht.symm.trans h)
    cases h₂ with
    | trap ht' _ _ hc hn _ =>
      cases key ht'
      cases Option.some.inj (hi.symm.trans hc)
      cases hx with
      | div _ _ h1 h2 => exact hn ⟨h1, h2⟩
    | splitTrap ht' _ _ _ hd hc h56 _ =>
      cases key ht'
      have h : i = .xchg _ _ ∨ i = .cmpxchg _ _ :=
        hc.imp (fun h => Option.some.inj (hi.symm.trans h)) fun h => Option.some.inj (hi.symm.trans h)
      rcases hsp _ _ h with h | h
      · cases h.symm.trans hd
      · exact absurd h (Nat.not_le.2 h56)
    | udTrap ht' _ _ hc _ =>
      cases key ht'
      rcases hc with hc | ⟨j, hc, hj⟩
      · cases hi.symm.trans hc
      · cases Option.some.inj (hi.symm.trans hc)
        cases he.symm.trans hj
    | memTrap ht' _ _ _ hc hba _ =>
      cases key ht'
      exact hb k t _ ht hd₀ hc hba

/-- A trap leaves one state, whatever trapped. -/
theorem trap_state {s s' : SState} {k : Nat} (h : SStep img.code os hw s (.trap k) s') :
    ∃ t, s.threads k = some t ∧ s' = (let dm := drainAll k t.buf s.mem s.stale
      ⟨fun j => (s.threads j).map fun u => { u with
        done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
        dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩) := by
  cases h with
  | trap ht => exact ⟨_, ht, rfl⟩
  | splitTrap ht => exact ⟨_, ht, rfl⟩
  | udTrap ht => exact ⟨_, ht, rfl⟩
  | memTrap ht => exact ⟨_, ht, rfl⟩

/-- A step is determined by what the pick shows, the bits an instruction leaves undefined and the result a comparison
    tells, on hardware that is stable and restores no snapshot, where no access is unmapped. -/
theorem SStep.determined (hst : hw.stableHw = true) (hnr : hw.noRestore = true) {s s₁ s₂ : SState} {e₁ e₂ : SEv}
    (hb : NoBadAccess img s) (h₁ : SStep img.code os hw s e₁ s₁) (h₂ : SStep img.code os hw s e₂ s₂)
    (hv : openS img e₁ = openS img e₂) (hu : SameUndef img (some e₁, s₁) (some e₂, s₂))
    (ht : ∀ k rip t t₁ t₂ d cc, e₁ = .exec k rip → e₂ = .exec k rip → s.threads k = some t → rip = t.rip →
      img.code rip = some (.setcc d cc) → hw.freeTold t.rip t.entry = true →
      s₁.threads k = some t₁ → s₂.threads k = some t₂ → t₁.reg d % 256 = t₂.reg d % 256) :
    e₁ = e₂ ∧ s₁ = s₂ := by
  have one : ∀ {k : Nat} {t t' : Thread}, s.threads k = some t → s.threads k = some t' → t = t' :=
    fun h h' => Option.some.inj (h.symm.trans h')
  have hfree : ∀ {i : SInstr} {k rip : Nat} {t₁ t₂ : Thread}, img.code rip = some i → s₁.threads k = some t₁ →
      s₂.threads k = some t₂ → e₁ = .exec k rip → e₂ = .exec k rip → i.undef t₁.free = i.undef t₂.free := by
    rintro i k rip t₁ t₂ hi h1 h2 rfl rfl
    refine undef_agree fun j p q hp hq => hu.1 j p q ?_ ?_
    · show (((img.code rip).bind fun i => (s₁.threads k).map fun t => i.undef t.free).getD [])[j]? = _
      rw [hi, h1]
      exact hp
    · show (((img.code rip).bind fun i => (s₂.threads k).map fun t => i.undef t.free).getD [])[j]? = _
      rw [hi, h2]
      exact hq
  have trapped : ∀ {k : Nat}, e₁ = .trap k → e₁ = e₂ ∧ s₁ = s₂ := by
    rintro k rfl
    cases e₂ <;> first | (cases hv; done) | skip
    case exec k' r => cases hv; exact (exec_not_trap hb h₂ h₁).elim
    case trap k' =>
      cases hv
      obtain ⟨t, h1, rfl⟩ := trap_state h₁
      obtain ⟨t', h1', rfl⟩ := trap_state h₂
      cases one h1 h1'
      exact ⟨rfl, rfl⟩
  cases h₁ with
  | @exec k t t' i m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    cases e₂ <;> first | (cases hv; done) | skip
    case exec k' r =>
      cases hv
      cases h₂ with
      | @exec _ u u' i' m'' h1' _ _ h4' _ h6' =>
        cases one h1 h1'
        cases Option.some.inj (h4.symm.trans h4')
        have hk : ∀ {f : Nat → Option Thread} {x : Thread}, (fun j => if j = k then some x else f j) k = some x :=
          if_pos rfl
        obtain ⟨rfl, rfl⟩ := h6.determined h6' (hfree h4 hk hk rfl rfl) fun d cc hi hf =>
          ht k t.rip t t' u' d cc rfl rfl h1 rfl (hi ▸ h4) hf hk hk
        exact ⟨rfl, rfl⟩
    case trap k' => cases hv; exact (exec_not_trap hb (.exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10) h₂).elim
  | trap => exact trapped rfl
  | splitTrap => exact trapped rfl
  | udTrap => exact trapped rfl
  | memTrap => exact trapped rfl
  | restore h => cases hnr.symm.trans h
  | drain h1 h2 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | drain h1' h2' =>
      cases one h1 h1'
      cases h2.symm.trans h2'
      exact ⟨rfl, rfl⟩
  | call h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases h₂ with
    | call h1' =>
      injection hv with hk _ _ hr hp
      subst hk hr hp
      cases one h1 h1'
      exact ⟨rfl, rfl⟩
  | flush h1 _ _ h4 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | flush h1' _ _ h4' =>
      cases one h1 h1'
      cases Option.some.inj (h4.symm.trans h4')
      exact ⟨rfl, rfl⟩
  | spec h1 _ _ h4 =>
    cases e₂ <;> first | (cases hv; done) | skip
    injection hv with hk _
    subst hk
    cases hu.2 _ _ _ _ _ _ rfl rfl
    cases h₂ with
    | spec h1' _ _ h4' =>
      cases one h1 h1'
      rcases h4 with h4 | ⟨h4, -⟩
      · rcases h4' with h4' | ⟨h4', -⟩
        · cases h4.determined h4'
          exact ⟨rfl, rfl⟩
        · cases hst.symm.trans h4'
      · cases hst.symm.trans h4
  | sampled _ _ _ h4 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | sampled _ _ _ h4' =>
      cases h4.symm.trans h4'
      exact ⟨rfl, rfl⟩
  | glitch _ _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | glitch _ _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | wait h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | wait h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | outsideOffer h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases h₂ with
    | outsideOffer h1' =>
      injection hv with hk
      subst hk
      cases one h1 h1'
      exact ⟨rfl, rfl⟩
  | stopNow h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | stopNow h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | resetDev _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | resetDev _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | undSet _ _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | undSet _ _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | undRip _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | undRip _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | undFlagsSet _ _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | undFlagsSet _ _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | intr h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | intr h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | miss h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | miss h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | glitchPc _ _ _ h1 =>
    cases e₂ <;> first | (cases hv; done) | skip
    cases hv
    cases h₂ with
    | glitchPc _ _ _ h1' => cases one h1 h1'; exact ⟨rfl, rfl⟩
  | _ =>
    cases e₂ <;> first | (cases hv; done) | (cases hv; cases h₂; exact ⟨rfl, rfl⟩)

/-- The premises of the leg on the runs of an image: every answer and outside write is public, the hardware is stable
    and restores nothing, and no valid adversary brings a thread to an access that is not mapped. -/
structure OpenRuns (img : SImage) (os : Os) (hw : SHw) (ℓ : Nat) : Prop where
  data : AllPublicS img ℓ
  stable : hw.stableHw = true
  noRestore : hw.noRestore = true
  mapped : ∀ A h, ValidSF img os hw A → ReachedSF img os hw A h → NoBadAccess img (lastS os h)

/-- The premises are satisfiable: labels zero, and an image without code. -/
theorem openRuns_erfuellbar (os : Os) (hst : hw.stableHw = true) (hnr : hw.noRestore = true)
    (hq : ∀ q, img.decl.qlabel q = 0) (hp : ∀ p, img.decl.partyLabel p = 0) (hd : ∀ d, img.decl.level d = 0)
    (hr : ∀ a b s l k p, img.ann a = some (.alloc b s l k p) → l = 0) (hc : ∀ a, img.code a = none) :
    OpenRuns img os hw ℓ :=
  ⟨allPublicS_erfuellbar ℓ hq hp hd hr fun ⟨a, _, _, _, h⟩ => (by rw [hc a] at h; cases h), hst, hnr,
    fun _ _ _ _ _ _ _ _ _ h _ => by
    rw [hc] at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h <;> cases h⟩

theorem drawS_open {ch ch' : SChoice} (h : ch.1.map (openS img) = ch'.1.map (openS img)) :
    drawS img ch = drawS img ch' := by
  have key : ∀ c : SChoice, drawS img c = (c.1.map (openS img)).bind fun e => match e with
      | .call _ _ (q :: _) _ _ => if img.decl.random q = [] then none else some (img.decl.random q)
      | _ => none := by
    rintro ⟨e, s⟩
    cases e with
    | none => rfl
    | some e =>
      cases e with
      | call k n args r ps =>
        show (match img.io.input n args with | some q => _ | none => none) =
          (match SEv.call k 0 (img.io.input n args).toList r ps with | .call _ _ (q :: _) _ _ => _ | _ => none)
        cases img.io.input n args <;> rfl
      | _ => rfl
  rw [key, key, h]

theorem fillS_eq (A : SAdversary) (h : List SChoice) (d : Nat) {ws : List Nat} (hA : drawS img (A h) = some ws) :
    ∃ k n args r ps, (A h).1 = some (.call k n args r ps) ∧ (fillS os hw h (A h) d).1 = some (.call k n args d ps) := by
  generalize A h = c at hA
  obtain ⟨e, s⟩ := c
  cases e with
  | none => cases hA
  | some e =>
    cases e with
    | call k n args r ps =>
      refine ⟨k, n, args, r, ps, rfl, ?_⟩
      show (match (lastS os h).threads k with | some t => _ | none => _ : SChoice).1 = _
      cases (lastS os h).threads k <;> rfl
    | _ => cases hA

/-- A step that runs a revealed comparison tells its result. -/
theorem told_mem {h : List SChoice} {k rip : Nat} {s : SState} {t t' : Thread} {d : GReg} {cc : Cond}
    (h1 : (lastS os h).threads k = some t) (hc : img.code rip = some (.setcc d cc))
    (hr : img.reveals rip t.entry = true) (h2 : s.threads k = some t') :
    (k, some (t'.reg d % 256)) ∈ toldS img os h (some (.exec k rip), s) := by
  refine List.mem_filterMap.2 ⟨0, List.mem_range.2 (Nat.succ_pos 1), ?_⟩
  have hx : ∃ c, img.decl.ctxOf t.entry = some c := by
    unfold SImage.reveals at hr
    split at hr
    · cases h3 : img.decl.ctxOf t.entry with
      | none => rw [h3] at hr; cases hr
      | some c => exact ⟨c, rfl⟩
    · cases hr
  obtain ⟨c, hx⟩ := hx
  have h3 : STrace.reveals [(lastS os h, .exec k rip), (s, SEv.crash)] img 0 = some (c, k, d) := by
    show (match (lastS os h).threads k, img.code rip with
      | some t, some (.setcc d _) =>
        if img.reveals rip t.entry then (img.decl.ctxOf t.entry).map fun c => (c, k, d) else none
      | _, _ => none) = _
    rw [h1, hc]
    show (if img.reveals rip t.entry then (img.decl.ctxOf t.entry).map fun c => (c, k, d) else none) = _
    rw [if_pos hr, hx]
    rfl
  show (STrace.reveals [(lastS os h, .exec k rip), (s, SEv.crash)] img 0).map _ = _
  rw [h3]
  show some (k, (s.threads k).map (·.reg d % 256)) = _
  rw [h2]
  rfl

/-- Two valid adversaries that pick alike at `ℓ` on a run of an image all of whose data is public take the same
    step. -/
theorem SAdversary.sameStep {A A' : SAdversary} (ho : OpenRuns img os hw ℓ) (hA : ValidSF img os hw A)
    (hA' : ValidSF img os hw A') {h : List SChoice} (hr : ReachedSF img os hw A h) (hr' : ReachedSF img os hw A' h)
    (hv : viewS img ℓ (A h).1 = viewS img ℓ (A' h).1) (hu : SameUndef img (A h) (A' h))
    (hf : ∀ r e, hw.freeTold r e = img.reveals r e)
    (ht : ∀ x ∈ toldS img os h (A h), ∀ y ∈ toldS img os h (A' h), x = y) :
    Ref.SameStepG (fun _ ch => drawSF img os ch) (fillSF os hw) A A' h := by
  have hvo : (A h).1.map (openS img) = (A' h).1.map (openS img) := by
    have hm : ∀ e, viewS img ℓ e = e.map (openS img) := by
      intro e
      cases e with
      | none => rfl
      | some e => exact viewS_open ho.data e
    rw [← hm, ← hm, hv]
  have hd : drawSF img os (A h) = drawSF img os (A' h) := by
    unfold drawSF
    rw [drawS_open hvo]
  refine ⟨hd, fun hn => ?_, fun d hdr hs => ?_⟩
  · replace hn : drawSF img os (A h) = none := hn
    have h1 := hA.2 h 0 hr (by rw [hn]; intro _ h; cases h)
    have h2 := hA'.2 h 0 hr' (by rw [← hd, hn]; intro _ h; cases h)
    have hp : ∀ B : SAdversary, drawSF img os (B h) = none → pickSF img os hw B h 0 = B h := by
      intro B hB
      unfold pickSF
      rw [hB]
    rw [hp A hn] at h1
    rw [hp A' (hd.symm.trans hn)] at h2
    have hb := ho.mapped A h hA hr
    revert hvo hu ht h1 h2
    generalize A h = a
    generalize A' h = b
    intro hu ht hvo h1 h2
    obtain ⟨e, s⟩ := a
    obtain ⟨e', s'⟩ := b
    rcases h1 with ⟨h1, h1'⟩ | ⟨e₁, h1, h1'⟩
    · cases h1
      rcases h2 with ⟨h2, h2'⟩ | ⟨e₂, h2, -⟩
      · cases h2
        exact Prod.ext rfl (h1'.trans h2'.symm)
      · cases h2; cases hvo
    · cases h1
      rcases h2 with ⟨h2, -⟩ | ⟨e₂, h2, h2'⟩
      · cases h2; cases hvo
      · cases h2
        obtain ⟨rfl, rfl⟩ := h1'.determined ho.stable ho.noRestore hb h2' (Option.some.inj hvo) hu
          fun k rip t t₁ t₂ d cc he he' h3 h4 h5 h6 h7 h8 => by
            subst he he' h4
            rw [hf] at h6
            exact Option.some.inj (Prod.mk.inj (ht _ (told_mem h3 h5 h6 h7) _ (told_mem h3 h5 h6 h8))).2
        rfl
  · replace hs : drawSF img os (A h) ≠ none := hs
    replace hdr : Ref.Drawable (drawSF img os (A h)) d := hdr
    have hfr : os.freshRandom = true := by
      cases hfr : os.freshRandom with
      | true => rfl
      | false => exact (hs (by unfold drawSF; rw [hfr])).elim
    have hpk : ∀ (B : SAdversary) ws, drawSF img os (B h) = some ws → pickSF img os hw B h d = fillS os hw h (B h) d ∧
        drawS img (B h) = some ws := by
      intro B ws hB
      unfold pickSF
      rw [hB]
      unfold drawSF at hB
      rw [hfr] at hB
      show fillSF os hw h (B h) d = _ ∧ _
      unfold fillSF
      rw [hfr]
      exact ⟨rfl, hB⟩
    cases hw₀ : drawSF img os (A h) with
    | none => exact (hs hw₀).elim
    | some ws =>
      obtain ⟨p1, q1⟩ := hpk A ws hw₀
      obtain ⟨p2, q2⟩ := hpk A' ws (hd.symm.trans hw₀)
      have h1 := hA.2 h d hr hdr
      have h2 := hA'.2 h d hr' (hd ▸ hdr)
      rw [p1] at h1
      rw [p2] at h2
      obtain ⟨k, n, args, r, ps, h3, h4⟩ := fillS_eq (os := os) (hw := hw) A h d q1
      obtain ⟨k', n', args', r', ps', h3', h4'⟩ := fillS_eq (os := os) (hw := hw) A' h d q2
      rw [h3, h3'] at hvo
      injection Option.some.inj hvo with hk _ hq _ hp
      subst hk hp
      show fillSF os hw h (A h) d = fillSF os hw h (A' h) d
      unfold fillSF
      rw [hfr]
      show fillS os hw h (A h) d = fillS os hw h (A' h) d
      revert h1 h2 h4 h4'
      generalize fillS os hw h (A h) d = a
      generalize fillS os hw h (A' h) d = b
      intro h1 h2 h4 h4'
      obtain ⟨e, s⟩ := a
      obtain ⟨e', s'⟩ := b
      cases h4; cases h4'
      rcases h1 with ⟨h1, -⟩ | ⟨e₁, h1, h1'⟩
      · cases h1
      · rcases h2 with ⟨h2, -⟩ | ⟨e₂, h2, h2'⟩
        · cases h2
        · cases h1; cases h2
          obtain ⟨h5, rfl⟩ := h1'.determined ho.stable ho.noRestore (ho.mapped A h hA hr) h2'
            (by show SEv.call k 0 _ d ps = SEv.call k 0 _ d ps; rw [hq])
            ⟨(fun j p q hj => by cases hj), fun _ _ _ _ _ _ hj => by cases hj⟩
            fun k rip t t₁ t₂ d cc he => by cases he
          rw [h5]

end Gabbro.Core.S
