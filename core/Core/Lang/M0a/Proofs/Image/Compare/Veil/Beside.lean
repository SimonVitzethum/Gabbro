module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Mirror

/-
  The steps the run beside takes: whatever a state does but a system call and a transient run, its mirror does.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

/-- What a call and the call beside it have in common: all, or all but the secret it brings (zero beside, where `Z`
    asks for it), or all but the word it sends to a channel above `ℓ`. -/
def Calls (img : SImage) (ℓ : Nat) (Z : Prop) (n : Nat) (args : List Nat) (r : Nat) (args' : List Nat)
    (r' : Nat) : Prop :=
  (args' = args ∧ r' = r ∧ ∀ q, img.io.input n args = some q → Into (img.decl.qlabel q) ℓ) ∨
  (args' = args ∧ (Z → r' = 0) ∧ ∃ q, img.io.input n args = some q ∧ ¬ Into (img.decl.qlabel q) ℓ) ∨
  (n = 1 ∧ r' = r ∧ args'.length = args.length ∧ (∀ j, j ≠ 2 → args'[j]? = args[j]?) ∧
    ¬ Into (img.decl.channelLevel (args.getD 0 0)) ℓ)

/-- An event that is the same beside: no call, and no write of a party above `ℓ`. -/
def SEv.Plain (img : SImage) (ℓ : Nat) : SEv → Prop
  | .call .. | .spec .. | .sampled .. | .undRegRead .. | .undFlagsRead .. => False
  | .outside p _ _ => Into (img.decl.partyLabel p) ℓ
  | _ => True

/-- An event that is the same beside and leaves the hardware no choice: no instruction either. -/
def SEv.Still (img : SImage) (ℓ : Nat) : SEv → Prop
  | .exec .. => False
  | e => e.Plain img ℓ

/-- An event of a run and the one beside it; where `Z` asks for it, the secrets are zero beside. -/
inductive Beside (img : SImage) (ℓ : Nat) (Z : Prop) (hid : Nat → Bool) : SEv → SEv → Prop
  | same (e : SEv) : e.Plain img ℓ → Beside img ℓ Z hid e e
  | drain (k : Nat) {p p' : Pending} : SamePending hid p p' → Beside img ℓ Z hid (.drain k p) (.drain k p')
  | spec (k : Nat) {sc sc' : List SpecStep} {obs obs' : List (Nat × Nat × Nat)} :
      (Z → sc' = sc) → sc'.map SpecStep.mask = sc.map SpecStep.mask → obs'.filter told2 = obs.filter told2 →
      Beside img ℓ Z hid (.spec k sc obs) (.spec k sc' obs')
  | outside {p a : Nat} (v v' : Nat) : (Z → v' = 0) → ¬ Into (img.decl.partyLabel p) ℓ → hid a = true →
      Beside img ℓ Z hid (.outside p a v) (.outside p a v')
  | call (k : Nat) {n r r' : Nat} {args args' : List Nat} : Calls img ℓ Z n args r args' r' →
      Beside img ℓ Z hid (.call k n args r []) (.call k n args' r' [])

/-- The choices the step beside makes: the bits its instruction leaves undefined are those of `w`, and a party above `ℓ`
    writes `z`. -/
abbrev Wants (img : SImage) (ℓ : Nat) (w : Nat × Nat × Flags) (z : Nat) (e : SEv) (v : SState) : Prop :=
  (∀ k rip i t, e = .exec k rip → img.code rip = some i → v.threads k = some t → i.undef t.free = i.undef w) ∧
    ∀ p a x, e = .outside p a x → ¬ Into (img.decl.partyLabel p) ℓ → x = z

/-- What `Veiled` says of one event in the state it happens in, for the step beside it. -/
structure VeiledAt (img : SImage) (ℓ : Nat) (hid : Nat → Bool) (Γ : Nat → Level) (s : SState) (e : SEv) : Prop where
  loads : ∀ k rip t d o, e = .exec k rip → s.threads k = some t → img.code rip = some (.load d o) →
    (Γ rip).place o = none → Open8 hid (t.addr o)
  answers : ∀ k n r q args ps t, e = .call k n args r ps → s.threads k = some t → img.io.input n args = some q →
    (Γ (t.rip + 1)).pub .rax = true → Into (img.decl.qlabel q) ℓ
  sends : ∀ k n r ch q v args ps t, e = .call k n args r ps → s.threads k = some t →
    img.io.output n args = some (ch, q, v) → Into (img.decl.channelLevel ch) ℓ → (Γ t.rip).pub .rdx = true
  reads : ∀ k n r a len args ps, e = .call k n args r ps → img.io.reads n args = some (a, len) →
    ∀ x, a ≤ x → x < a + len → hid x = false
  starts : ∀ k n r args ps, e = .call k n args r ps → img.io.spawns n = true →
    (Γ (args.getD 0 0)).flags = false ∧ ∀ q, (Γ (args.getD 0 0)).val q = none ∧
      ((Γ (args.getD 0 0)).pub q = true → q = .rsp)
  writes : ∀ p a v, e = .outside p a v → ¬ Into (img.decl.partyLabel p) ℓ → hid a = true

theorem Veiled.at_ {tr : STrace} (h : Veiled img ℓ hid Γ tr) {i : Nat} {s : SState} {e : SEv}
    (hi : tr[i]? = some (s, e)) : VeiledAt img ℓ hid Γ s e where
  loads k rip t d o he h1 h2 h3 := h.loads i s k rip t d o (he ▸ hi) h1 h2 (.inl h3)
  answers k n r q args ps t he h1 h2 h3 := h.answers i s k n r q args ps t (he ▸ hi) h1 h2 h3
  sends k n r ch q v args ps t he h1 h2 h3 := h.sends i s k n r ch q v args ps t (he ▸ hi) h1 h2 h3
  reads k n r a len args ps he h1 := h.reads i s k n r a len args ps (he ▸ hi) h1
  starts k n r args ps he h1 := h.starts i s k n r args ps (he ▸ hi) h1
  writes p a v he h1 := h.writes i s p a v (he ▸ hi) h1

/-- What a thread that may take a step is beside. -/
theorem Mirror.runs {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat} {t : Thread} (h1 : s.threads k = some t)
    (h2 : t.done = false) : ∃ t', s'.threads k = some t' ∧ Twin hid Γ t t' ∧ t'.done = false ∧
      Alike hid (Γ t.rip) t t' := by
  obtain ⟨t', h3, h4⟩ := h.threads.at_ h1
  exact ⟨t', h3, h4, h4.done ▸ h2, h4.alive h2⟩

/-- The program stops beside, where it stops. -/
theorem Mirror.ends {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat} {t t' : Thread} (ht : Twin hid Γ t t') :
    Mirror img ℓ hid Γ
      (let dm := drainAll k t.buf s.mem s.stale
       ⟨fun j => (s.threads j).map fun u => { u with
          done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
         dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩)
      (let dm := drainAll k t'.buf s'.mem s'.stale
       ⟨fun j => (s'.threads j).map fun u => { u with
          done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1,
         s'.durable, dm.2, s'.starts, (0, 0), s'.flushing, s'.mapped, [], s'.hist, [], []⟩) :=
  ⟨h.threads.ended k, SamePending.applyAll ht.buf h.mem _ _ _ _, h.durable, h.starts, rfl, h.flushing, h.mapped, rfl,
    h.hist, rfl, rfl⟩

/-- An instruction runs beside, whatever is to be found in the bits it leaves undefined. -/
theorem Mirror.exec (V : Veil img hid Γ) (hq : Quiet hw) {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k : Nat}
    {t u : Thread} {i : SInstr} {n : Bytes} {st : List (Option Nat × Nat × Nat × List Nat)} {os' : Os}
    (w : Nat × Nat × Flags) (z : Nat) (h1 : s.threads k = some t) (h2 : t.done = false) (h3 : t.blocked = false)
    (h4 : img.code t.rip = some i) (h5 : i.encodable = true) (h6 : Exec hw s.starts s.mem t i u n)
    (h7 : ∀ n, hw.bufLimit = some n → u.buf.length ≤ n + 1) (h8 : i = .mfence → ∀ a, (k, a) ∉ s.flushing)
    (h9 : ∀ l o r, i = .locked l o r → hw.splitDetect = false ∨ t.addr o % 64 ≤ 56) (h10 : k ∉ s.stopping.map Prod.fst)
    (hv : ∀ d o, i = .load d o → (Γ t.rip).place o = none → Open8 hid (t.addr o)) {q : Nat × Nat}
    (hd : ∀ r, i = .div r →
      q = ((t.reg .rdx * wordMod + t.reg .rax) / t.reg r, (t.reg .rdx * wordMod + t.reg .rax) % t.reg r))
    (hn : (∀ r, i ≠ .div r) → q = s.quot) :
    ∃ e' v, SStep img.code os' hw s' e' v ∧ Beside img ℓ Z hid (.exec k t.rip) e' ∧
      Mirror img ℓ hid Γ ⟨fun j => if j = k then some u else s.threads j, n, s.durable, st, s.starts, q,
        s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩ v ∧ Wants img ℓ w z e' v := by
  obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
  have hf := V.levels.fit _ _ h4
  obtain ⟨u', n', x1, x2, x3, x4⟩ := g4.exec h.mem w hf (fun a d o b => by
    subst b
    exact hv d o rfl (Option.isNone_iff_eq_none.mp a)) hq.fixed h6
  rw [h.starts] at x1
  have hl : u'.buf.length = u.buf.length := x2.buf.length_eq.symm
  have hg : SStep img.code os' hw s' (.exec k t'.rip) _ := .exec g1 g3 (g2.blocked ▸ h3) (g2.rip ▸ h4) h5 x1
    (fun n a => hl ▸ h7 n a) (h.flushing ▸ h8) (fun l o r a => by subst a; exact hf.elim) (h.stopping ▸ h10)
  rw [← g2.rip] at hg
  refine ⟨_, _, hg, .same _ trivial, ⟨h.threads.put ⟨x2.rip, ?_, ?_, ?_, x2.buf, fun _ =>
    x2.weaken (V.onward h4 h6)⟩, x3, h.durable, h.starts, ?_, h.flushing, h.mapped, h.offer, h.hist,
    h.stopping, h.aliases⟩, fun k' rip' j t'' a b d => ?_, fun _ _ _ h => (nomatch h)⟩
  · rw [h6.stays.1, x1.stays.1, g2.done]
  · rw [h6.stays.2.1, x1.stays.2.1, g2.blocked]
  · rw [h6.stays.2.2, x1.stays.2.2, g2.entry]
  · cases i with
    | div r =>
      obtain ⟨a1, a2, a3⟩ := hf
      refine (hd r rfl).trans ?_
      dsimp only
      rw [g4.reg _ a1, g4.reg _ a2, g4.reg _ a3]
    | _ => exact (hn fun _ => nofun).trans h.quot
  · cases a
    cases h4.symm.trans b
    cases (if_pos rfl).symm.trans d
    exact x4

end Gabbro.Core.S
