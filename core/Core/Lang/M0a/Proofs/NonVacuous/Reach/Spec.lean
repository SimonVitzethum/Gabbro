module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Base

/-
  What an accepted text does transiently: each choice of a transient run but the flush of a line stands at an
  instruction of an accepted text that a run reaches, and a division by zero runs transiently though no run divides by
  zero.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The choice begins a transient run of a thread of an accepted text, where it fits. -/
def SpecSeen (ch : S.SpecStep) : Prop :=
  ∃ p os hw, ∃ tr : S.STrace, ∃ (i k : Nat) (st : S.SState) (t : S.Thread) (ch' : S.SpecStep)
    (sc : List S.SpecStep) (obs : List (Nat × Nat × Nat)), stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, .spec k (ch' :: sc) obs) ∧
    st.threads k = some t ∧ ch'.Fits (stage.simage p).code hw (st.sampleOf hw k) st.starts t st.mem ∧
    ch'.ctorIdx = ch.ctorIdx

/-- The choice at the instruction the walk leads to. -/
theorem Leads.spec {k : KCode} {p : String} (L : Leads k p) (ha : stage.accepts p) {n a : Nat}
    (h : Sees k n (fun u _ => u.rip) a) {i : S.SInstr} {o : Option S.SOp}
    (hi : (KCode.whole.image k)[a]? = some (i, o)) {ch : S.SpecStep}
    (hP : ∀ (code : Nat → Option S.SInstr) (samp : Option Nat → S.Src → Option Nat) (e : Nat) (u : S.Thread)
      (m : S.Bytes),
      code u.rip = some i → (∀ x, samp x .zero = some 0) →
      (∃ obs, S.Transient code (openHw p) samp e u m [ch] obs) ∧ ch.Fits code (openHw p) samp e u m) : SpecSeen ch := by
  obtain ⟨p, tr, i, s, e, h1, h2, h3, t, obs, rfl, h4, h5⟩ := L.reached ha h
    (P := fun p tr i s e => ∃ t obs, e = .spec 0 [ch] obs ∧ s.threads 0 = some t ∧
      ch.Fits (stage.simage p).code (openHw p) (s.sampleOf (openHw p) 0) s.starts t s.mem)
    fun tr s u m x M H hr => by
      obtain ⟨⟨obs, h1⟩, h2⟩ := hP (stage.simage p).code (s.sampleOf (openHw p) 0) s.starts u s.mem
        (by rw [show u.rip = a from hr]; exact (L _ _ _ hi).1) (fun _ => rfl)
      exact ⟨_, _, rfl, .spec H.first H.runs H.awake (.inl h1) H.on.calm, u, obs, rfl, H.first, h2⟩
  exact ⟨p, _, _, tr, i, 0, s, t, ch, [], obs, h1, open_ok h1, host_ok stage p, h2, h3, h4, h5, rfl⟩

theorem seen_exec : SpecSeen .exec := by
  refine asker_leads.spec Prog.asker_ok.accepts (n := 0) (a := 0) rfl (i := .movRI .rax 0) (o := none) rfl
    fun code samp e u m hc _ => ⟨⟨_, .exec hc rfl nofun nofun (.movRI _ _) rfl (.stop _ _)⟩, ?_⟩
  exact ⟨_, _, _, hc, rfl, nofun, nofun, .movRI _ _, rfl⟩

theorem seen_redirect : SpecSeen (.redirect 0) :=
  asker_leads.spec Prog.asker_ok.accepts (n := 0) (a := 0) rfl (i := .movRI .rax 0) (o := none) rfl
    fun _ _ _ _ _ _ _ => ⟨⟨_, .redirect (.inl rfl) (.stop _ _)⟩, .inl rfl⟩

theorem seen_sls : SpecSeen .sls :=
  chooser_leads.spec chooser_ok.accepts (n := 31) (a := 31) rfl (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .sls hc (.stop _ _)⟩, _, hc⟩

theorem seen_branch : SpecSeen (.branch 32) :=
  chooser_leads.spec chooser_ok.accepts (n := 28) (a := 28) rfl (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .branch hc (.inl rfl) (.stop _ _)⟩, _, _, hc, .inl rfl⟩

theorem seen_bypass : SpecSeen (.bypass 0) :=
  asker_leads.spec Prog.asker_ok.accepts (n := 59) (a := 59) rfl (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .bypass 0 rfl hc rfl (.stop _ _)⟩, rfl, _, _, hc, rfl⟩

theorem seen_sample : SpecSeen (.sample .zero) :=
  asker_leads.spec Prog.asker_ok.accepts (n := 59) (a := 59) rfl (o := none) rfl
    fun _ _ _ _ _ hc hz => ⟨⟨_, .sample .zero _ 0 hc rfl (Nat.two_pow_pos 64) (hz _) (.stop _ _)⟩,
      .inl ⟨_, _, 0, hc, rfl, Nat.two_pow_pos 64, hz _⟩⟩

theorem seen_skip : SpecSeen .skip :=
  mother_leads.spec mother_ok.accepts (n := 23) (a := 23) rfl (i := .mfence) (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .skip hc (.stop _ _)⟩, hc⟩

theorem seen_locked : SpecSeen .locked :=
  locker_leads.spec Prog.locker_ok.accepts (n := 20) (a := 20) rfl (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .lockedBuf hc rfl (.stop _ _)⟩, _, _, _, hc, rfl⟩

theorem seen_pastCall : SpecSeen .pastCall :=
  asker_leads.spec Prog.asker_ok.accepts (n := 26) (a := 26) rfl (i := .syscall) (o := none) rfl
    fun _ _ _ _ _ hc _ => ⟨⟨_, .pastCall hc (.stop _ _)⟩, hc⟩

/-- Sends a quotient. -/
def Prog.divider : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'], .send ['c'] (.bin .div (.lit 7) (.lit 2)) .done, []⟩

theorem divider_ok : Prog.divider.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

def dividerTree : KCode :=
  .set 0 (.bin .div (.lit 7) (.lit 2)) <| .set 1 (.lit 1) <| .atom (.send 1 0 1) .done

theorem divider_leads : Leads dividerTree Prog.divider.text := lone_leads divider_ok rfl

/-- A division by zero runs transiently in an accepted text, and shows its divisor. -/
theorem zero_divided : ∃ p os hw, ∃ tr : S.STrace, ∃ (i k a : Nat) (st : S.SState) (sc : List S.SpecStep)
    (obs : List (Nat × Nat × Nat)), stage.accepts p ∧ stage.hwOkS p hw ∧ S.OsOk (stage.scontract p) os ∧
    S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, .spec k sc obs) ∧ (1, a, 0) ∈ obs := by
  have hc : (stage.simage Prog.divider.text).code 21 = some (.div .rcx) := (divider_leads 21 _ none rfl).1
  have h0 : ¬ ((begun.reg .rcx) ≠ 0 ∧ (begun.reg .rdx * S.wordMod + begun.reg .rax) / begun.reg .rcx < S.wordMod) :=
    fun h => h.1 rfl
  have hs : S.Transient (stage.simage Prog.divider.text).code (openHw Prog.divider.text)
      ((S.SState.start (textHost Prog.divider.text)).sampleOf (openHw Prog.divider.text) 0)
      (S.SState.start (textHost Prog.divider.text)).starts begun (S.SState.start (textHost Prog.divider.text)).mem
      [.redirect 21, .divFault .zero .zero] _ :=
    .redirect (.inl rfl) (.divFault (t := { begun with rip := 21 }) .zero .zero 0 0 hc h0 (Nat.two_pow_pos 64)
      (Nat.two_pow_pos 64) rfl rfl (.stop _ _))
  exact ⟨_, _, _, [(_, .spec 0 _ _)], 0, 0, _, _, _, _, divider_ok.accepts, open_ok divider_ok.accepts,
    host_ok stage _, ⟨⟨_, .cons (.spec rfl rfl rfl (.inl hs) (on_start _).calm) (.nil _)⟩, inner_keeps rfl⟩, rfl,
    .head _⟩

end Gabbro.Core.Lang.M0a
