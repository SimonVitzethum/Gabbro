module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Source
public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Calls

/-
  Steps of S that occur in runs of accepted texts.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- A step of the kind of `e` occurs in a run of an accepted text. -/
def EventSeen (e : S.SEv) : Prop :=
  ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState) (e' : S.SEv), stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧ tr[i]? = some (st, e') ∧
    e'.ctorIdx = e.ctorIdx

/-- A step the start allows. -/
theorem event_start {e : S.SEv} {s : S.SState} (hi : innerEv e = true)
    (h : S.SStep (stage.simage Prog.asker.text).code (textHost Prog.asker.text) (openHw Prog.asker.text)
      (S.SState.start (textHost Prog.asker.text)) e s) : EventSeen e :=
  ⟨_, _, _, _, 0, _, e, Prog.asker_ok.accepts, open_ok Prog.asker_ok.accepts, host_ok stage _, runs_one h hi, rfl, rfl⟩

/-- A step of the walk through `Prog.asker`. -/
theorem event_walk {e : S.SEv} (i : Nat) (h : Sees askerTree 42 (fun _ ms => (ms[i]?).map fun f => f.1.ctorIdx)
    (some e.ctorIdx)) : EventSeen e := by
  obtain ⟨tr, s, u, m, x, M, H, h1⟩ := asker_leads.sees h
  obtain ⟨⟨e', o⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨s', t, h4, -⟩ := M.at h2
  exact ⟨_, _, _, tr, i, s', e', Prog.asker_ok.accepts, open_ok Prog.asker_ok.accepts, host_ok stage _,
    ⟨⟨s, run_open H.run M.plain⟩, inner_keeps M.inner⟩, h4, h3⟩

theorem seen_miss : EventSeen (.miss 0) := by
  obtain ⟨p, tr, i, s, e, h1, h2, h3, rfl⟩ := asker_leads.reached Prog.asker_ok.accepts (n := 40)
    (F := fun u _ => (u.rip, u.reg .rax, u.args.getD 2 0)) (y := (40, 9, 1)) rfl
    (P := fun _ _ _ _ e => e = .miss 0) fun tr s u m x M H h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h2, h3⟩ := Prod.mk.inj h2
      refine ⟨_, _, rfl, .miss H.first H.runs (by rw [h1]; exact (asker_leads 40 _ none rfl).1) ?_ H.on.calm, rfl⟩
      rw [h2]
      show decide (9 = 9 ∧ u.args.getD 2 0 ≠ 0) = true
      rw [h3]
      rfl
  exact ⟨p, _, _, tr, i, s, _, h1, open_ok h1, host_ok stage p, h2, h3, rfl⟩

/-- The kinds of steps that need a form of the text: the flush of a line and a stop, a wait and its end, a fault of
    memory, and the accesses of a party outside. -/
def laterEv : S.SEv → Bool
  | .flush .. | .flushDone .. | .flushTorn .. | .stopNow .. | .wait .. | .offer .. | .intr .. | .fault .. | .outside ..
  | .outsideRead .. => true
  | _ => false

/-- **Every other step an accepted text may meet occurs in a run of one.** -/
theorem events_seen (e : S.SEv) (hl : laterEv e = false) (h1 : ∀ k r v, e ≠ .glitch k r v) (h2 : ∀ k, e ≠ .trap k)
    (h3 : ∀ party a v, e ≠ .undWrite party a v) (h4 : ∀ party a, e ≠ .undRead party a)
    (h5 : ∀ k r v, e ≠ .undSet k r v) (h6 : ∀ k npc, e ≠ .undRip k npc) (h7 : ∀ k r v, e ≠ .undRegRead k r v)
    (h8 : ∀ k v, e ≠ .undFlagsRead k v) (h9 : ∀ k v, e ≠ .undFlagsSet k v) (h10 : ∀ vp ps sz, e ≠ .aliasPage vp ps sz)
    (h11 : ∀ k rip nxt, e ≠ .physObsCF k rip nxt) (h12 : ∀ a v, e ≠ .copyOut a v) (h13 : ∀ a v, e ≠ .physObs a v)
    (h14 : e ≠ .restore) (h15 : e ≠ .crashWarm) (h16 : ∀ v, e ≠ .clockJump v) (h17 : ∀ k, e ≠ .resetDev k)
    (h18 : ∀ k v, e ≠ .hwFlip k v) (h19 : e ≠ .fork) (h20 : ∀ k r v npc fl, e ≠ .glitchPc k r v npc fl) :
    EventSeen e := by
  have own : ∀ {e' : S.SEv}, EventSeen e' → e'.ctorIdx = e.ctorIdx → EventSeen e := fun h he => by
    rw [EventSeen, ← he]
    exact h
  cases e with
  | exec => exact own (event_walk (e := .exec 0 0) 0 rfl) rfl
  | drain => exact own (event_walk (e := .drain 0 ⟨0, []⟩) 42 rfl) rfl
  | call => exact own (event_walk (e := .call 0 0 [] 0 []) 26 rfl) rfl
  | evict => exact own (event_start (e := .evict 0) rfl .evict) rfl
  | evictTorn => exact own (event_start (e := .evictTorn 0 0) rfl (.evictTorn rfl)) rfl
  | giveWin => exact own (event_start (e := .giveWin 0 0 0 0 false) rfl .giveWin) rfl
  | crash => exact own (event_start (e := .crash) rfl (.crash rfl)) rfl
  | miss => exact own seen_miss rfl
  | spec =>
    obtain ⟨p, os, hw, tr, i, k, st, t, ch, sc, obs, a1, a2, a3, a4, a5, -⟩ := seen_exec
    exact own ⟨p, os, hw, tr, i, st, _, a1, a2, a3, a4, a5, rfl⟩ rfl
  | sampled =>
    exact own (event_start (e := .sampled .zero 0) rfl
      (.sampled (.inl rfl) ⟨nofun, nofun⟩ (Nat.two_pow_pos 64) rfl)) rfl
  | flush | flushDone | flushTorn | stopNow | wait | offer | intr | fault | outside | outsideRead => cases hl
  | glitch => exact (h1 _ _ _ rfl).elim
  | trap => exact (h2 _ rfl).elim
  | undWrite => exact (h3 _ _ _ rfl).elim
  | undRead => exact (h4 _ _ rfl).elim
  | undSet => exact (h5 _ _ _ rfl).elim
  | undRip => exact (h6 _ _ rfl).elim
  | undRegRead => exact (h7 _ _ _ rfl).elim
  | undFlagsRead => exact (h8 _ _ rfl).elim
  | undFlagsSet => exact (h9 _ _ rfl).elim
  | aliasPage => exact (h10 _ _ _ rfl).elim
  | physObsCF => exact (h11 _ _ _ rfl).elim
  | copyOut => exact (h12 _ _ rfl).elim
  | physObs => exact (h13 _ _ rfl).elim
  | restore => exact (h14 rfl).elim
  | crashWarm => exact (h15 rfl).elim
  | clockJump => exact (h16 _ rfl).elim
  | resetDev => exact (h17 _ rfl).elim
  | hwFlip => exact (h18 _ _ rfl).elim
  | fork => exact (h19 rfl).elim
  | glitchPc => exact (h20 _ _ _ _ _ rfl).elim

theorem asker_sends : Sees askerTree 27 (fun _ ms => (ms[26]?).map Prod.fst)
    (some (S.SEv.call 0 1 [1, 1, 1, 0, 0, 0] 2 [])) := rfl

/-- An accepted text sends. -/
theorem output_seen : ∃ p os hw, ∃ tr : S.STrace, ∃ i k ch q v, stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧ tr.output (stage.simage p) i k ch q v := by
  obtain ⟨tr, s, u, m, x, M, H, h1⟩ := asker_leads.sees asker_sends
  obtain ⟨⟨e, o⟩, h2, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨s', t, h4, -⟩ := M.at h2
  exact ⟨_, _, _, tr, 26, 0, 1, 1, 1, Prog.asker_ok.accepts, open_ok Prog.asker_ok.accepts, host_ok stage _,
    ⟨⟨s, run_open H.run M.plain⟩, inner_keeps M.inner⟩, s', _, _, _, [], h4, (image_says _ _ _).trans rfl⟩

/-- **Every choice of a transient run but the flush of a line begins one in an accepted text.** -/
theorem specs_seen (ch : S.SpecStep) (h1 : ∀ q v, ch ≠ .divFault q v) (h2 : ch ≠ .clflush) : SpecSeen ch := by
  have own : ∀ {ch' : S.SpecStep}, SpecSeen ch' → ch'.ctorIdx = ch.ctorIdx → SpecSeen ch := fun h he => by
    rw [SpecSeen, ← he]
    exact h
  cases ch with
  | exec => exact own seen_exec rfl
  | redirect => exact own seen_redirect rfl
  | sls => exact own seen_sls rfl
  | branch => exact own seen_branch rfl
  | bypass => exact own seen_bypass rfl
  | skip => exact own seen_skip rfl
  | sample => exact own seen_sample rfl
  | locked => exact own seen_locked rfl
  | clflush => exact (h2 rfl).elim
  | divFault => exact (h1 _ _ rfl).elim
  | pastCall => exact own seen_pastCall rfl

end Gabbro.Core.Lang.M0a
