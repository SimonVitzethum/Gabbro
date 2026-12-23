module

public import Core.Trusted.Proofs.AB.Agree.Ask
public import Core.Trusted.Proofs.AB.Run.Point

/-
  A and B agree that no effect rests on an answer a newer answer has replaced: the answer an effect of A cites
  is the newest its context received to its question since the last crash; the reading cites that very
  receipt, and no later receipt of the question by the context, and no crash, lies before the effect.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The receipt the reading cites for an answer A finds newest at `i` is current at the event `i` of its
    context. -/
theorem cite_current {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} (hi : i < run.length) {c : Ctx} {msg : Msg} {e : Ev}
    (he : (readX dom dR ua run).event i = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hnew : NewestAnswer ((State.empty dom dR).after (run.take i)) c msg) {a : Nat}
    (ha : answerIndex (readRun (State.empty dom dR) [] (run.take i)) c msg = some a) :
    (readX dom dR ua run).Current a i := by
  have hnr : newestReceived ((State.empty dom dR).after (run.take i)) c msg.qid = some msg := hnew
  have hrf : RecvFacts run i c msg.qid (some msg) := by
    rw [← hnr]
    exact recv_facts (dR := dR) dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hi) c msg.qid
  obtain ⟨_, j, hj, hrj, hnoj, hmax⟩ := hrf
  have hjp : (readRun (State.empty dom dR) [] (run.take i))[j]? = some (.recv c (toMessage msg)) := by
    rw [← reading_get_prefix _ run hj (Nat.le_of_lt hi)]
    exact reading_at_step hrj
  obtain ⟨hal, hae⟩ : a < (readRun (State.empty dom dR) [] (run.take i)).length ∧
      (readRun (State.empty dom dR) [] (run.take i))[a]? = some (.recv c (toMessage msg)) := by
    rcases answerIndex_spec ha with hsp | ⟨-, ha2⟩
    · exact hsp
    · exfalso
      obtain ⟨k, hk, hkr, -⟩ := answerIndex_some hjp
      rw [ha] at hk
      injection hk with hk'
      subst hk'
      have hkl := (List.getElem?_eq_some_iff.mp hkr).1
      omega
  rw [readRun_take_length _ run (Nat.le_of_lt hi)] at hal
  have hae' : (readX dom dR ua run).event a = some (.recv c (toMessage msg)) := by
    show (readRun (State.empty dom dR) [] run)[a]? = _
    rw [reading_get_prefix _ run hal (Nat.le_of_lt hi)]
    exact hae
  obtain ⟨k, hk, _, hjk⟩ := answerIndex_some hjp
  rw [ha] at hk
  cases hk
  obtain ⟨hal', hra⟩ := reading_at (hae' : (readRun (State.empty dom dR) [] run)[a]? = _)
  obtain ⟨m'', hr'', hmsg⟩ := readStep_recv_inv hra.symm
  have hnoa : NoCrashIn' run a i := fun k h1 h2 => hnoj k (by omega) h2
  have haj : a ≤ j := hmax a m'' hal (by rw [List.getElem?_eq_getElem hal', hr''])
    (congrArg Message.qid hmsg).symm hnoa
  have heq : a = j := by omega
  subst heq
  refine ⟨c, toMessage msg, hae', Hb.po ⟨hal, _, _, hae', he, hctx.symm, rfl, hhw⟩, ?_, ?_⟩
  · rintro ⟨k, hk, h1, h2⟩
    rcases hk with hk | hk
    · exact (hnoj k (hR.hb a k h1) (hR.hb k i h2)).1 (crash_reading.mpr hk)
    · exact (hnoj k (hR.hb a k h1) (hR.hb k i h2)).2 (crashWarm_reading.mpr hk)
  · rintro b m' hb hq hne ⟨h1, h2⟩
    have hab := hR.hb a b h1
    have hbi := hR.hb b i h2
    obtain ⟨hbl, hrb⟩ := reading_at (hb : (readRun (State.empty dom dR) [] run)[b]? = _)
    obtain ⟨m3, hr3, hm3⟩ := readStep_recv_inv hrb.symm
    have hle := hmax b m3 hbi (by rw [List.getElem?_eq_getElem hbl, hr3])
      ((congrArg Message.qid hm3).symm.trans hq)
      (fun k h1' h2' => hnoj k (by omega) h2')
    omega

/-- No effect of the reading of a run of A rests on an answer a newer answer to its context has replaced. -/
theorem agree_current {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Current (readX dom dR ua run) := by
  refine ⟨fun i h ev a d he => ?_, fun i c m ch r a he => ?_, fun i c d h a shp he => ?_⟩
  all_goals
    obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    have ht := allSteps_at hR.guar.toctouFree hk
    have hf := allSteps_at (hR.guar.faithful hR.coh) hk
    generalize run[i] = r at hstep ht hf
    cases r with
    | access c' via ev' auth d' =>
      dsimp only [readStep] at hstep
      cases auth with
      | none => first | (injection hstep with _ _ h3 _; cases h3) | injection hstep
      | some msg =>
        first
        | (injection hstep with h1 h2 h3 h4
           exact cite_current hR hk he (by rw [h2]; exact hf.1) rfl ht.1 h3.symm)
        | injection hstep
    | send c' m' ch' rel auth =>
      dsimp only [readStep] at hstep
      cases auth with
      | none => first | (injection hstep with _ _ _ _ h5; cases h5) | injection hstep
      | some msg =>
        first
        | (injection hstep with h1 h2 h3 h4 h5
           exact cite_current hR hk he h1 rfl ht.1 h5.symm)
        | injection hstep
    | grant c' d' cap auth =>
      dsimp only [readStep] at hstep
      cases auth with
      | none => first | (injection hstep with _ _ _ h4 _; cases h4) | injection hstep
      | some msg =>
        first
        | (injection hstep with h1 h2 h3 h4 h5
           exact cite_current hR hk he h1 rfl ht.1 h4.symm)
        | injection hstep
    | _ => cases hstep

/-- Every answer an event of the reading of a run of A cites was received by the event's own context to a
    question that context asked before it arrived, with no crash between the asking, the answer and the
    event. -/
theorem agree_askProvenance {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) : Gabbro.Core.Axiomatic.AskProvenance (readX dom dR ua run) := by
  intro i e a c m he hcite hrecv
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have h' := allSteps_at hR.guar.askProvenance hk
  have hc' := allSteps_at hR.guar.cryptoHygienic.1 hk
  have hf := allSteps_at (hR.guar.faithful hR.coh) hk
  have hce : e.ctx = run[i].ctx := by rw [hstep]; exact readStep_ctx hf
  generalize run[i] = r at hstep h' hc' hf hce
  subst hstep
  have key : ∀ (c₀ : Ctx) (msg : Msg), (c₀, msg) ∈ ((State.empty dom dR).after (run.take i)).prompted →
      answerIndex (readRun (State.empty dom dR) [] (run.take i)) c₀ msg = some a →
      c₀ = c ∧ a < i ∧ ∃ q, (readX dom dR ua run).event q = some (.ask c m.qid) ∧ Hb (readX dom dR ua run) q a ∧
        ¬ (readX dom dR ua run).CrashBetween q a ∧ ¬ (readX dom dR ua run).CrashBetween a i := by
    intro c₀ msg hp ha
    obtain ⟨q, hq, hb, hae, hqa, hai, hnc⟩ := cite_asked hk (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hp ha
    rw [hrecv] at hae
    cases hae
    refine ⟨rfl, hai, q, hq, hb, ?_, ?_⟩
    · rintro ⟨k, hkc, h1, h2⟩
      have := hR.hb _ _ h1
      have := hR.hb _ _ h2
      rcases hkc with hkc | hkc
      · exact (hnc k (by omega) (by omega)).1 (crash_reading.mpr hkc)
      · exact (hnc k (by omega) (by omega)).2 (crashWarm_reading.mpr hkc)
    · rintro ⟨k, hkc, h1, h2⟩
      have := hR.hb _ _ h1
      have := hR.hb _ _ h2
      rcases hkc with hkc | hkc
      · exact (hnc k (by omega) (by omega)).1 (crash_reading.mpr hkc)
      · exact (hnc k (by omega) (by omega)).2 (crashWarm_reading.mpr hkc)
  cases r with
  | access c₀ via ev auth d =>
    cases auth with
    | none => cases hcite
    | some msg =>
      obtain ⟨h1, hlt, hrest⟩ := key c₀ msg h' hcite
      exact ⟨hce.trans h1, Hb.po ⟨hlt, _, _, hrecv, he, (hce.trans h1).symm, rfl, rfl⟩, hrest⟩
  | send c₀ m₀ ch rel auth =>
    cases auth with
    | none => cases hcite
    | some msg =>
      obtain ⟨h1, hlt, hrest⟩ := key c₀ msg h' hcite
      exact ⟨hce.trans h1, Hb.po ⟨hlt, _, _, hrecv, he, (hce.trans h1).symm, rfl, rfl⟩, hrest⟩
  | grant c₀ d₀ cap auth =>
    cases auth with
    | none => cases hcite
    | some msg =>
      obtain ⟨h1, hlt, hrest⟩ := key c₀ msg h' hcite
      exact ⟨hce.trans h1, Hb.po ⟨hlt, _, _, hrecv, he, (hce.trans h1).symm, rfl, rfl⟩, hrest⟩
  | crypto c₀ key₀ nonce purpose algo d =>
    obtain ⟨_, halgo, _⟩ := hc'
    subst halgo
    cases hcite
  | _ => cases hcite

end Gabbro.Core.AB
