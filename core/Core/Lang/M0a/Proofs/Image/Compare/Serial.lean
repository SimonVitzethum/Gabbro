module

public import Core.Lang.M0a.Proofs.Image.Compare.Instr
public import Core.Lang.M0a.Proofs.Image.Compare.Call

/-
  Sequential consistency and portability of an image. Every run whose steps keep clear of what other threads have under
  way has a twin on any processor with the same crashes: its stores reach memory at once, and it shows the same.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some bufOf_upd)

variable {Fit : Nat → Know → Prop} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {e : S.SEv}
  {tr : S.STrace}

/-- A machine at the start of a run is its own twin. -/
theorem twins_fresh (F : Knows img Fit) {r : S.GReg → Nat} {f : S.Flags} (h : s.threads = fun j =>
    if j = 0 then some (S.Thread.start r f) else none) (h' : s'.threads = s.threads) (hm : s'.mem = s.mem)
    (hl : Level s s') : Twins Fit s s' := by
  refine ⟨fun j => ?_, ?_, hl⟩
  · rw [h', h]
    by_cases hj : j = 0
    · exact .inr ⟨_, _, .start, if_pos hj, if_pos hj, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩, F.start, rfl⟩
    · exact .inl ⟨if_neg hj, if_neg hj⟩
  · rw [hm]
    refine .empty fun j => ?_
    rw [bufOf, h]
    dsimp only
    split <;> rfl

/-- One step on twins. -/
theorem Twins.step (F : Knows img Fit) (H : Hosted img os hw) (hcr : hw'.crashes = hw.crashes) (h : Twins Fit s s')
    (hs : S.SStep img.code os hw s e s₁) (S₀ : Suits img os Fit s e) :
    ∃ tr' s₁', Twins Fit s₁ s₁' ∧ Follows img os hw' s' tr' s₁' [(s, e)] := by
  have quiet := S₀.quiet
  cases hs with
  | exec hk hd hw₁ hi hen he =>
    exact h.instr F H.told S₀ hk hd hw₁ hi hen he rfl rfl fun l => ⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7⟩
  | @drain k t p rest hk hb =>
    obtain ⟨t', K, hk', P⟩ := h.at hk
    refine ⟨_, _, ⟨h.slots (t₁ := { t with buf := rest }) rfl (by
      funext j
      by_cases hj : j = k
      · rw [if_pos hj, hj, hk']
      · rw [if_neg hj]) ⟨P.mate.buffer rest t'.buf, P.fit, P.buf⟩, ?_,
      ⟨h.level.starts, h.level.mapped, h.level.offer, h.level.hist, h.level.still, h.level.still', h.level.flushing⟩⟩,
      .skip rfl fun _ => rfl⟩
    exact h.reads.drain (by rw [bufOf_some hk, hb]) (bufOf_upd rfl) fun j hj => bufOf_upd_ne rfl hj
  | call hk hd hi hstop hsp hlim hbl hlt hps hans hst haw =>
    cases (show _ = [] from quiet.elim nofun id)
    exact h.call F H S₀ hk hd hi hsp hbl hlt hans haw
  | miss hk hd hi hl => exact h.miss F hk hd hi hl rfl rfl fun l => ⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7⟩
  | intr hk hd hb hi hl hg => exact h.intr F hk hd hi hb hl hg rfl rfl fun l => ⟨l.1, l.2, l.3, l.4, l.5, l.6, l.7⟩
  | flush hk _ _ hi =>
    obtain ⟨_, _, _, P⟩ := h.at hk
    exact nomatch (F.has P.fit hi).dry
  | @wait k t hk hd hi hb hbl =>
    obtain ⟨t', K, hk', P⟩ := h.at hk
    obtain ⟨ex, ea⟩ := P.mate.call_args (F.has P.fit hi).uses
    have step := S.SStep.wait (code := img.code) (os := os) (hw := hw') hk' (P.mate.done.trans hd)
      (by rw [P.mate.rip]; exact hi) (by rw [ex, ea]; exact hb) (P.mate.blocked.trans hbl) h.awake
    refine ⟨_, _, ?_, .same step nofun (.inr trivial) nofun (h.acts rfl)⟩
    refine ⟨h.slots (t₁ := { t with blocked := true }) (t₁' := { t' with blocked := true }) rfl rfl
      ⟨⟨P.mate.rip, P.mate.done, rfl, P.mate.entry, P.mate.flags, P.mate.regs⟩, P.fit, P.buf⟩, ?_,
      ⟨h.level.starts, h.level.mapped, h.level.offer, h.level.hist, h.level.still, h.level.still', h.level.flushing⟩⟩
    exact h.reads.same (bufOf_kept hk rfl rfl)
  | @outsideOffer k t hk hd hi hb =>
    obtain ⟨t', K, hk', P⟩ := h.at hk
    obtain ⟨ex, ea⟩ := P.mate.call_args (F.has P.fit hi).uses
    have step := S.SStep.outsideOffer (code := img.code) (os := os) (hw := hw') hk' (P.mate.done.trans hd)
      (by rw [P.mate.rip]; exact hi) (by rw [ex, ea]; exact hb) h.awake
    rw [ex] at step
    refine ⟨_, _, ?_, .same step nofun (.inr trivial) nofun (h.acts rfl)⟩
    exact ⟨h.slot, h.reads, ⟨h.level.starts, h.level.mapped, congrArg (List.cons _) h.level.offer, h.level.hist,
      h.level.still, h.level.still', h.level.flushing⟩⟩
  | crash hg =>
    have step := S.SStep.crash (code := img.code) (os := os) (hw := hw') (s := s') (hcr.trans hg)
    refine ⟨_, _, ?_, .same step nofun (.inl rfl) nofun (h.acts rfl)⟩
    refine twins_fresh F rfl ?_ ?_ ⟨congrArg (· + 1) h.level.starts, rfl, rfl,
      congrArg (· ++ [S.restartMark]) h.level.hist, rfl, rfl, rfl⟩
    · rw [h.level.starts]
    · funext x
      show (if os.persistent x then _ else 0) = if os.persistent x then _ else 0
      rw [H.persistent]
      rfl
  | giveWin => exact ⟨_, _, h, .same .giveWin nofun (.inr trivial) nofun (h.acts rfl)⟩
  | evict | spec | sampled | flushDone | evictTorn | flushTorn | clockJump =>
    exact ⟨_, _, h.idle rfl rfl ⟨h.level.starts, h.level.mapped, h.level.offer, h.level.hist, h.level.still,
      h.level.still', h.level.flushing⟩, .skip rfl fun _ => rfl⟩
  | _ => exact (quiet.elim nofun id).elim

/-- Every run has a twin. -/
theorem Twins.run (F : Knows img Fit) (H : Hosted img os hw) (hcr : hw'.crashes = hw.crashes)
    (hr : S.SRun img os hw s tr s₁) : ∀ {s'}, Twins Fit s s' → (∀ q ∈ tr, Suits img os Fit q.1 q.2) →
      ∃ tr' s₁', Follows img os hw' s' tr' s₁' tr := by
  induction hr with
  | nil => exact fun _ _ => ⟨_, _, .none⟩
  | cons hs _ ih =>
    intro s' h h1
    obtain ⟨tr₁, s₂, h3, h4⟩ := h.step F H hcr hs (h1 _ List.mem_cons_self)
    obtain ⟨tr₂, s₃, h5⟩ := ih h3 fun q hq => h1 q (List.mem_cons_of_mem _ hq)
    exact ⟨_, _, h4.append h5⟩

/-- **Every such run has a serial run on every processor with the same crashes, which shows the same.** -/
theorem serial_run (F : Knows img Fit) (H : Hosted img os hw) (hcr : hw'.crashes = hw.crashes)
    (hrun : S.SRun img os hw (S.SState.start os) tr s) (h : ∀ q ∈ tr, Suits img os Fit q.1 q.2) :
    ∃ tr', S.Runs img os hw' tr' ∧ S.SCRun img tr' ∧ S.envSeq tr' = S.envSeq tr ∧
      ∀ c, S.behaviour img tr' c = S.behaviour img tr c := by
  obtain ⟨tr', s', h1⟩ := Twins.run F H hcr hrun (twins_fresh F rfl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) h
  refine ⟨tr', ⟨⟨s', h1.run⟩, fun i s q a v hq => ?_, fun i s q a hq => ?_⟩, h1.paired.serial h1.stores, h1.env,
    fun c => by rw [behaviour_eq, behaviour_eq, h1.act]⟩
  · exact ((h1.own _ (List.mem_of_getElem? hq)).elim nofun id).elim
  · exact ((h1.own _ (List.mem_of_getElem? hq)).elim nofun id).elim

end Gabbro.Core.Lang.M0a.OnS
