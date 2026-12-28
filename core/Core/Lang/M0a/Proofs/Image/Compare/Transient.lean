module

public import Core.Lang.M0a.Proofs.Image.Compare.Levels

/-
  Transient runs of code with levels: two threads that are alike run alike along every script, and show the same.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {A B : Level} {t t' : Thread} {m m' : Bytes} {code : Nat → Option SInstr}
  {Γ : Nat → Level} {hw hw' : SHw} {samp samp' : Option Nat → Src → Option Nat} {start : Nat}

/-- The code keeps its levels: each instruction finds what it needs and leaves what the next one relies on, also where a
    jump is passed straight on, and behind a load from a place the text does not know stands a barrier. -/
structure Levelled (hid : Nat → Bool) (code : Nat → Option SInstr) (Γ : Nat → Level) : Prop where
  fit : ∀ a i, code a = some i → (Γ a).Fit hid i
  next : ∀ a i, code a = some i → (Γ a).wild i = false → ((Γ a).after hid i).Le (Γ (a + 1))
  jump : ∀ a k, code a = some (.jmp k) → (Γ a).Le (Γ k)
  branch : ∀ a cc k, code a = some (.jcc cc k) → (Γ a).Le (Γ k)
  barrier : ∀ a i, code a = some i → (Γ a).wild i = true → code (a + 1) = some .lfence

/-- What the rows on speculation say of the hardware (10, 12). -/
structure Tame (hw : SHw) : Prop where
  barrier : hw.specBarrier = true
  follows : hw.specFollowsCode = true
  returns : hw.rsbSafe = true
  history : hw.bhiSafe = true
  bypass : hw.storeBypass = false

/-- What the core may still hold is the same for both, but for hidden words. -/
structure SameSource (hid : Nat → Bool) (samp samp' : Option Nat → Src → Option Nat) : Prop where
  load : ∀ a src v, samp (some a) src = some v → v < 2 ^ 64 → ∃ v', samp' (some a) src = some v' ∧ v' < 2 ^ 64 ∧
    (a % 8 = 0 → Open8 hid a → v = v')
  none : ∀ src, samp none src = samp' none src

/-- Where a barrier stands a transient run ends, whatever its script says. -/
theorem barrier_fits (T : Tame hw) (h : code t.rip = some .lfence) (ch : SpecStep) :
    ¬ ch.Fits code hw samp start t m := by
  intro hf
  cases ch with
  | exec u =>
    obtain ⟨i, _, _, h1, _, h2, _⟩ := hf
    cases h.symm.trans h1
    rw [T.barrier] at h2
    exact Bool.false_ne_true (h2 rfl).symm
  | redirect =>
    rcases hf with h | h | h
    · exact Bool.false_ne_true (h.symm.trans T.follows)
    · exact Bool.false_ne_true (h.symm.trans T.returns)
    · exact Bool.false_ne_true (h.symm.trans T.history)
  | sls => obtain ⟨_, h1⟩ := hf; exact nomatch h.symm.trans h1
  | branch => obtain ⟨_, _, h1, _⟩ := hf; exact nomatch h.symm.trans h1
  | bypass => exact Bool.false_ne_true (T.bypass.symm.trans hf.1)
  | skip => exact nomatch h.symm.trans (show code t.rip = some _ from hf)
  | sample =>
    rcases hf with ⟨_, _, _, h1, _⟩ | ⟨_, _, _, _, h1, _⟩ <;> exact nomatch h.symm.trans h1
  | locked => obtain ⟨_, _, _, h1, _⟩ := hf; exact nomatch h.symm.trans h1
  | clflush => obtain ⟨_, h1, _⟩ := hf; exact nomatch h.symm.trans h1
  | divFault => obtain ⟨_, _, _, h1, _⟩ := hf; exact nomatch h.symm.trans h1
  | pastCall => exact nomatch h.symm.trans (show code t.rip = some _ from hf)

theorem barrier_stops (T : Tame hw) (h : code t.rip = some .lfence) (sc : List SpecStep) :
    Transient code hw samp start t m sc [] := by
  cases sc with
  | nil => exact .stop t m
  | cons ch sc => exact .squash (barrier_fits T h ch)

theorem barrier_silent (T : Tame hw) (h : code t.rip = some .lfence) {sc : List SpecStep}
    {obs : List (Nat × Nat × Nat)} (hr : Transient code hw samp start t m sc obs) : obs = [] := by
  cases hr with
  | stop | squash => rfl
  | exec h1 _ h2 =>
    cases h.symm.trans h1
    rw [T.barrier] at h2
    exact (Bool.false_ne_true (h2 rfl).symm).elim
  | redirect h =>
    rcases h with h | h | h
    · exact (Bool.false_ne_true (h.symm.trans T.follows)).elim
    · exact (Bool.false_ne_true (h.symm.trans T.returns)).elim
    · exact (Bool.false_ne_true (h.symm.trans T.history)).elim
  | bypass _ h => exact (Bool.false_ne_true (T.bypass.symm.trans h)).elim
  | sls h1 | branch h1 | skip h1 | sample _ _ _ h1 | lockedBuf h1 | clflush h1 | divFault _ _ _ _ h1 | pastCall h1
  | lockedSample _ _ h1 => exact nomatch h.symm.trans h1

/-- An instruction runs also where the results of revealed comparisons are fixed. -/
theorem Exec.fixed {i : SInstr} {u : Thread} {n : Bytes} (h : Exec hw start m t i u n) :
    ∃ u', Exec { hw with freeTold := fun _ _ => false } start m t i u' n := by
  cases h with
  | setcc d cc v h1 h2 =>
    exact ⟨_, .setcc d cc (if cc.holds t.flags then 1 else 0) (by split <;> decide) fun _ => rfl⟩
  | movRI d imm => exact ⟨_, .movRI d imm⟩
  | movRR d s => exact ⟨_, .movRR d s⟩
  | load d o => exact ⟨_, .load d o⟩
  | store o s => exact ⟨_, .store o s⟩
  | alu o d s f => exact ⟨_, .alu o d s f⟩
  | div s f h1 h2 => exact ⟨_, .div s f h1 h2⟩
  | cmp a b => exact ⟨_, .cmp a b⟩
  | jmp k => exact ⟨_, .jmp k⟩
  | jccTaken cc k h1 => exact ⟨_, .jccTaken cc k h1⟩
  | jccNext cc k h1 => exact ⟨_, .jccNext cc k h1⟩
  | locked l o r f h1 => exact ⟨_, .locked l o r f h1⟩
  | mfence h1 => exact ⟨_, .mfence h1⟩
  | hash d a b u => exact ⟨_, .hash d a b u⟩
  | mac d k a u => exact ⟨_, .mac d k a u⟩
  | lfence => exact ⟨_, .lfence⟩

/-- What runs with fixed results runs with free ones. -/
theorem Exec.loosened {i : SInstr} {u : Thread} {n : Bytes}
    (h : Exec { hw with freeTold := fun _ _ => false } start m t i u n) : Exec hw start m t i u n := by
  cases h with
  | setcc d cc v h1 h2 => exact .setcc d cc v h1 fun _ => h2 rfl
  | movRI d imm => exact .movRI d imm
  | movRR d s => exact .movRR d s
  | load d o => exact .load d o
  | store o s => exact .store o s
  | alu o d s f => exact .alu o d s f
  | div s f h1 h2 => exact .div s f h1 h2
  | cmp a b => exact .cmp a b
  | jmp k => exact .jmp k
  | jccTaken cc k h1 => exact .jccTaken cc k h1
  | jccNext cc k h1 => exact .jccNext cc k h1
  | locked l o r f h1 => exact .locked l o r f h1
  | mfence h1 => exact .mfence h1
  | hash d a b u => exact .hash d a b u
  | mac d k a u => exact .mac d k a u
  | lfence => exact .lfence

/-- What two threads that are alike can do on hardware that differs in the results of revealed comparisons only. -/
theorem Alike.can (h : Alike hid A t t') (hm : SameMem hid m m')
    (hh : ({ hw with freeTold := fun _ _ => false } : SHw) = { hw' with freeTold := fun _ _ => false }) {i : SInstr}
    {u : Thread} {n : Bytes} (w : Nat × Nat × Flags) (hf : A.Fit hid i) (hx : Exec hw start m t i u n) :
    ∃ u' n', Exec hw' start m' t' i u' n' ∧ i.undef u'.free = i.undef w := by
  cases hw₀ : A.wild i with
  | true =>
    cases i with
    | load d o => cases hx; exact ⟨_, _, .load d o, by simp only [SInstr.undef]⟩
    | _ => cases hw₀
  | false =>
    obtain ⟨v, h1⟩ := hx.fixed
    obtain ⟨u', n', h3, -, -, h4⟩ := h.exec hm w hf (fun h => (Bool.false_ne_true (hw₀.symm.trans h)).elim) rfl h1
    rw [hh] at h3
    exact ⟨u', n', h3.loosened, h4⟩

/-- A choice of a transient run without the bits an instruction leaves undefined, as an observer sees it. -/
def SpecStep.mask : SpecStep → SpecStep
  | .exec _ => .exec
  | .locked _ => .locked
  | .sample s _ => .sample s
  | e => e

theorem mask_cons {c : SpecStep} {sc sc' : List SpecStep} (h : sc'.map SpecStep.mask = (c :: sc).map SpecStep.mask) :
    ∃ c' r, sc' = c' :: r ∧ c'.mask = c.mask ∧ r.map SpecStep.mask = sc.map SpecStep.mask := by
  cases sc' with
  | nil => cases h
  | cons c' r => exact ⟨c', r, rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩

/-- What is shown of two parts is shown of the whole. -/
theorem told2_app {a b c d : List (Nat × Nat × Nat)} (h1 : a.filter told2 = b.filter told2)
    (h2 : c.filter told2 = d.filter told2) : (a ++ c).filter told2 = (b ++ d).filter told2 := by
  rw [List.filter_append, List.filter_append, h1, h2]

/-- What a sampled load shows does not depend on the word it got. -/
theorem told2_sample (a v v' : Nat) {l l' r r' : List (Nat × Nat × Nat)} (h1 : l'.filter told2 = l.filter told2)
    (h2 : r'.filter told2 = r.filter told2) :
    ((0, a, 0) :: (3, v', 0) :: (l' ++ r')).filter told2 = ((0, a, 0) :: (3, v, 0) :: (l ++ r)).filter told2 :=
  told2_app (a := [_, _]) (b := [_, _]) rfl (told2_app h1 h2)

/-- Alike threads that sampled words from alike sources are alike. -/
theorem Alike.sampled (ha : Alike hid A t t') {d : GReg} {o : Mem} {v v' : Nat} (hf : A.Fit hid (.load d o))
    (hw₀ : A.wild (.load d o) = false) (g : t.addr o % 8 = 0 → Open8 hid (t.addr o) → v = v') :
    Alike hid (A.after hid (.load d o)) (t.set d (word v)).next (t'.set d (word v')).next := by
  refine (ha.put (v := none) (fun hb => ?_) nofun).next
  cases h6 : A.place o with
  | none =>
    change (A.place o).isNone = false at hw₀
    rw [h6] at hw₀
    cases hw₀
  | some a =>
    rw [h6] at hb
    have e := (ha.place h6).1
    exact congrArg word (g (by rw [e]; exact hf.2 a h6) (by rw [e]; exact .of_all hb))

/-- **Alike threads run transiently alike and show the same**, but for operands and the words that memory moves,
    whatever each finds in the bits an instruction leaves undefined. -/
theorem Levelled.transient (L : Levelled hid code Γ) (T : Tame hw) (T' : Tame hw')
    (hh : ({ hw with freeTold := fun _ _ => false } : SHw) = { hw' with freeTold := fun _ _ => false })
    (S : SameSource hid samp samp') (S' : SameSource hid samp' samp) {sc : List SpecStep}
    {obs : List (Nat × Nat × Nat)} (h : Transient code hw samp start t m sc obs) :
    ∀ {t' : Thread} {m' : Bytes} {sc' : List SpecStep}, Alike hid (Γ t.rip) t t' → SameMem hid m m' →
      sc'.map SpecStep.mask = sc.map SpecStep.mask →
      ∃ obs', Transient code hw' samp' start t' m' sc' obs' ∧ obs'.filter told2 = obs.filter told2 := by
  induction h with
  | stop =>
    intro t' m' sc' _ _ hs
    cases List.map_eq_nil_iff.mp hs
    exact ⟨[], .stop _ _, rfl⟩
  | @exec t u m n i sc rest w h1 h2 h3 h4 h5 h6 h7 ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    rename_i x'
    have hf := L.fit _ _ h1
    have h1' : code t'.rip = some i := ha.rip ▸ h1
    have h3' : i = .lfence → hw'.specBarrier = false := fun h => by
      have := h3 h
      rw [T.barrier] at this
      cases this
    cases hw₀ : (Γ t.rip).wild i with
    | true =>
      have hb := L.barrier _ _ h1 hw₀
      cases i with
      | load d o =>
        cases h5
        cases barrier_silent T hb h7
        exact ⟨_, .exec h1' h2 h3' h4 (.load d o) (by simp only [SInstr.undef])
          (barrier_stops T' (show code (t'.rip + 1) = _ by rw [← ha.rip]; exact hb) r'),
          told2_app (ha.micro hf).symm rfl⟩
      | _ => cases hw₀
    | false =>
      obtain ⟨u', n', g1, g2, g3, g4⟩ := ha.exec hm x' hf (fun h => (Bool.false_ne_true (hw₀.symm.trans h)).elim) rfl h5
      have key : (Γ t.rip |>.after hid i).Le (Γ u.rip) := by
        have hn := L.next _ _ h1 hw₀
        cases h5 with
        | jmp k => exact L.jump _ _ h1
        | jccTaken cc k => exact L.branch _ _ _ h1
        | locked => exact hf.elim
        | _ => exact hn
      obtain ⟨obs', g5, g6⟩ := ih (g2.weaken key) g3 hr'
      rw [hh] at g1
      exact ⟨_, .exec h1' h2 h3' h4 g1 g4 g5, told2_app (ha.micro hf).symm g6⟩
  | redirect h1 =>
    rcases h1 with h | h | h
    · exact (Bool.false_ne_true (h.symm.trans T.follows)).elim
    · exact (Bool.false_ne_true (h.symm.trans T.returns)).elim
    · exact (Bool.false_ne_true (h.symm.trans T.history)).elim
  | sls h1 _ ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    cases hc
    obtain ⟨obs', g1, g2⟩ := ih (ha.next.weaken (L.next _ _ h1 rfl)) hm hr'
    exact ⟨obs', .sls (ha.rip ▸ h1) g1, g2⟩
  | @branch t m cc k target sc rest h1 h2 _ ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    cases hc
    have hl : (Γ t.rip).Le (Γ target) := by
      rcases h2 with rfl | rfl
      · exact L.branch _ _ _ h1
      · exact L.next _ _ h1 rfl
    obtain ⟨obs', g1, g2⟩ := ih ((ha.goto target).weaken hl) hm hr'
    refine ⟨_, .branch (ha.rip ▸ h1) (ha.rip ▸ h2) g1, ?_⟩
    rw [← ha.rip, ← ha.flags (L.fit _ _ h1)]
    exact told2_app (a := [_]) (b := [_]) rfl g2
  | bypass _ h => exact (Bool.false_ne_true (T.bypass.symm.trans h)).elim
  | skip h1 _ ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    cases hc
    obtain ⟨obs', g1, g2⟩ := ih (ha.next.weaken (L.next _ _ h1 rfl)) hm hr'
    exact ⟨obs', .skip (ha.rip ▸ h1) g1, g2⟩
  | @sample t m d o sc rest src free v h1 h2 h3 h4 h5 ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    rename_i src' free'
    cases hc
    have hf := L.fit _ _ h1
    have hs' := ha.addr hf.1
    obtain ⟨v', g1, g2, g3⟩ := S.load _ _ _ h4 h3
    rw [hs'] at g1
    have e := (told2_lines (t'.view m') (t'.addr o)).trans (told2_lines (t.view m) (t'.addr o)).symm
    rw [hs']
    cases hw₀ : (Γ t.rip).wild (.load d o) with
    | true =>
      have hb := L.barrier _ _ h1 hw₀
      cases barrier_silent T hb h5
      exact ⟨_, .sample src free' v' (ha.rip ▸ h1) h2 g2 g1
        (barrier_stops T' (show code (t'.rip + 1) = _ by rw [← ha.rip]; exact hb) r'), told2_sample _ _ _ e rfl⟩
    | false =>
      have hp := ha.sampled hf hw₀ g3
      obtain ⟨obs', g4, g5⟩ := ih (hp.weaken (L.next _ _ h1 hw₀)) hm hr'
      exact ⟨_, .sample src free' v' (ha.rip ▸ h1) h2 g2 g1 g4, told2_sample _ _ _ e g5⟩
  | lockedBuf h1 | clflush h1 | lockedSample _ _ h1 => exact (L.fit _ _ h1).elim
  | @divFault t m r sc rest qs vs q v h1 h2 h3 h4 h5 h6 _ ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    cases hc
    have hf := L.fit _ _ h1
    have hp := (((ha.put (d := .rax) (b := true) (v := none) (x := q) (fun _ => rfl) nofun).put (d := .rdx) (b := true)
      (v := none) (x := v) (fun _ => rfl) nofun).next)
    have hp : Alike hid ((Γ t.rip).after hid (.div r)) _ _ := hp.weaken ⟨fun _ h => h, nofun, fun _ _ h => h⟩
    obtain ⟨obs', g1, g2⟩ := ih (hp.weaken (L.next _ _ h1 rfl)) hm hr'
    exact ⟨_, .divFault qs vs q v (ha.rip ▸ h1)
      (by rw [← ha.reg _ hf.1, ← ha.reg _ hf.2.1, ← ha.reg _ hf.2.2]; exact h2) h3 h4 (S.none qs ▸ h5)
      (S.none vs ▸ h6) g1,
      told2_app (ha.micro hf).symm g2⟩
  | pastCall h1 _ ih =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    cases c' <;> first | (cases hc; done) | skip
    cases hc
    obtain ⟨obs', g1, g2⟩ := ih (ha.next.weaken (L.next _ _ h1 rfl)) hm hr'
    exact ⟨obs', .pastCall (ha.rip ▸ h1) g1, g2⟩
  | @squash t m ch sc h1 =>
    intro t' m' sc' ha hm hs
    obtain ⟨c', r', rfl, hc, hr'⟩ := mask_cons hs
    refine ⟨[], .squash fun h2 => h1 ?_, rfl⟩
    have hb := ha.symm
    have hr := hb.rip
    cases ch with
    | exec u =>
      cases c' <;> first | (cases hc; done) | skip
      obtain ⟨i, w, n, g1, g2, g3, g4, g5, g6⟩ := h2
      rw [hr] at g1
      obtain ⟨w', n', g7, g8⟩ := hb.can hm.symm hh.symm u (L.fit _ _ g1) g5
      refine ⟨i, w', n', g1, g2, fun h => ?_, g4, g7, g8⟩
      have := g3 h
      rw [T'.barrier] at this
      cases this
    | redirect =>
      cases c' <;> first | (cases hc; done) | skip
      rcases h2 with h | h | h
      · exact (Bool.false_ne_true (h.symm.trans T'.follows)).elim
      · exact (Bool.false_ne_true (h.symm.trans T'.returns)).elim
      · exact (Bool.false_ne_true (h.symm.trans T'.history)).elim
    | bypass =>
      cases c' <;> first | (cases hc; done) | skip
      exact (Bool.false_ne_true (T'.bypass.symm.trans h2.1)).elim
    | sls | branch | skip | pastCall =>
      cases c' <;> first | (cases hc; done) | skip
      cases hc
      simp only [SpecStep.Fits] at h2 ⊢
      rw [← hr]
      exact h2
    | locked =>
      cases c' <;> first | (cases hc; done) | skip
      obtain ⟨_, _, _, g1, _⟩ := h2
      rw [hr] at g1
      exact False.elim (L.fit _ _ g1)
    | clflush =>
      cases c' <;> first | (cases hc; done) | skip
      obtain ⟨_, g1, _⟩ := h2
      rw [hr] at g1
      exact False.elim (L.fit _ _ g1)
    | sample src =>
      cases c' <;> first | (cases hc; done) | skip
      cases hc
      rcases h2 with ⟨d, o, v, g1, g2, g3, g4⟩ | ⟨_, _, _, _, g1, _⟩
      · rw [hr] at g1
        rw [hb.addr (L.fit _ _ g1).1] at g4
        obtain ⟨v', g5, g6, -⟩ := S'.load _ _ _ g4 g3
        exact .inl ⟨d, o, v', g1, g2, g6, g5⟩
      · rw [hr] at g1
        exact False.elim (L.fit _ _ g1)
    | divFault qs vs =>
      cases c' <;> first | (cases hc; done) | skip
      cases hc
      obtain ⟨r, q, v, g1, g2, g3, g4, g5, g6⟩ := h2
      rw [hr] at g1
      have hf := L.fit _ _ g1
      rw [hb.reg _ hf.1, hb.reg _ hf.2.1, hb.reg _ hf.2.2] at g2
      exact ⟨r, q, v, g1, g2, g3, g4, S.none qs ▸ g5, S.none vs ▸ g6⟩

end Gabbro.Core.S
