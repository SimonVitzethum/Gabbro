module

public import Core.Lang.M0a.Proofs.Image.Compare.Instr
public import Core.Lang.M0a.Proofs.Image.Compare.Call

/-
  Sequential consistency and portability of an image. Every run has a twin on any processor with the same crashes: its
  stores reach memory at once, and it shows the same.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {k : KCode} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {t t' : S.Thread} {b : Bool}
  {e : S.SEv} {tr : S.STrace}

/-- One step on twins. -/
theorem Twin.step (H : Host (treeImg k) img os hw) (hcr : hw'.crashes = hw.crashes)
    (hc : ∀ a i, img.code a = some i → tame i = true) (ha : ∀ a, Marking (img.ann a))
    (h : Twin k.fullImage s s' t t' b) (hs : S.SStep img.code os hw s e s₁) (ho : Own e)
    (hq : ∀ k n args r ps, e = .call k n args r ps → Asked n args) :
    ∃ tr' s₁' t₁ t₁' b₁, Twin k.fullImage s₁ s₁' t₁ t₁' b₁ ∧ Follows img os hw' s' tr' s₁' [(s, e)] := by
  cases hs with
  | exec hk hd hw₁ hi hen he =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    exact h.instr H hc ha hd hw₁ hi hen he rfl rfl rfl rfl rfl rfl rfl
  | @drain _ t₂ p rest hk hb =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    refine ⟨_, _, { t₂ with buf := rest }, t', b, ⟨only_set h.only _, h.only', h.mate.buffer rest t'.buf, h.small,
      h.small', h.scans, h.buf, ?_, h.starts, h.mapped, h.offer, h.hist, h.still, h.still', h.flushing⟩,
      .skip rfl fun _ => rfl⟩
    rw [h.mem, S.Thread.view, hb]
    rfl
  | call hk hd hi hstop hsp hlim hbl hlt hps hans hst haw =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    obtain rfl := H.stores hans
    exact h.call H ha (hq _ _ _ _ _ rfl) hd hi hstop hbl hlt hans haw
  | miss hk hd hi hl =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    exact h.miss H ha hd hi hl rfl rfl rfl rfl rfl rfl rfl
  | intr hk hd hb hi hl hg =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    exact h.intr H ha hd hi hb hl hg rfl rfl rfl rfl rfl rfl rfl
  | @wait _ t₂ hk hd hi hb hbl =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    have step := S.SStep.wait (code := img.code) (os := os) (hw := hw') h.first' (h.mate.done.trans hd)
      (by rw [h.mate.rip]; exact hi) (by rw [h.mate.rax, h.mate.args]; exact hb) (h.mate.blocked.trans hbl) h.free'
    refine ⟨_, _, { t₂ with blocked := true }, { t' with blocked := true }, b, ?_,
      .same step nofun rfl nofun (h.acts rfl)⟩
    exact ⟨only_set h.only _, only_set h.only' _, ⟨h.mate.rip, h.mate.flags, h.mate.done, rfl, h.mate.entry,
      h.mate.regs⟩, h.small, h.small', h.scans, h.buf, h.mem, h.starts, h.mapped, h.offer, h.hist, h.still, h.still',
      h.flushing⟩
  | @outsideOffer _ t₂ hk hd hi hb =>
    obtain ⟨rfl, rfl⟩ := h.at hk
    have step := S.SStep.outsideOffer (code := img.code) (os := os) (hw := hw') h.first' (h.mate.done.trans hd)
      (by rw [h.mate.rip]; exact hi) (by rw [h.mate.rax, h.mate.args]; exact hb) h.free'
    rw [h.mate.rax] at step
    refine ⟨_, _, t₂, t', b, ?_, .same step nofun trivial nofun (h.acts rfl)⟩
    exact ⟨h.only, h.only', h.mate, h.small, h.small', h.scans, h.buf, h.mem, h.starts, h.mapped,
      congrArg (List.cons _) h.offer, h.hist, h.still, h.still', h.flushing⟩
  | crash hg =>
    have step := S.SStep.crash (code := img.code) (os := os) (hw := hw') (s := s') (hcr.trans hg)
    refine ⟨_, _, S.Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)),
      S.Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)), false, ?_,
      .same step nofun trivial nofun (h.acts rfl)⟩
    refine ⟨rfl, by rw [h.starts], ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩, fun _ => word_lt _,
      fun _ => word_lt _, (scan_full k).1, rfl, ?_, congrArg (· + 1) h.starts, rfl, rfl,
      congrArg (· ++ [S.restartMark]) h.hist, rfl, rfl, rfl⟩
    funext x
    show (if os.persistent x then _ else 0) = if os.persistent x then _ else 0
    rw [H.persistent]
    rfl
  | giveWin => exact ⟨_, _, t, t', b, h, .same .giveWin nofun trivial nofun (h.acts rfl)⟩
  | evict | spec | sampled | flushDone | evictTorn | flushTorn | clockJump =>
    exact ⟨_, _, t, t', b, h.idle rfl rfl rfl rfl rfl rfl rfl, .skip rfl fun _ => rfl⟩
  | _ => exact ho.elim

/-- Every run has a twin. -/
theorem Twin.run (H : Host (treeImg k) img os hw) (hcr : hw'.crashes = hw.crashes)
    (hc : ∀ a i, img.code a = some i → tame i = true) (ha : ∀ a, Marking (img.ann a))
    (hr : S.SRun img os hw s tr s₁) : ∀ {s' t t' b}, Twin k.fullImage s s' t t' b → (∀ q ∈ tr, Own q.2) →
      (∀ q ∈ tr, ∀ k n args r ps, q.2 = .call k n args r ps → Asked n args) →
      ∃ tr' s₁', Follows img os hw' s' tr' s₁' tr := by
  induction hr with
  | nil => exact fun _ _ _ => ⟨_, _, .none⟩
  | cons hs _ ih =>
    intro s' t t' b h h1 h2
    obtain ⟨tr₁, s₂, _, _, _, h3, h4⟩ := h.step H hcr hc ha hs (h1 _ List.mem_cons_self) (h2 _ List.mem_cons_self)
    obtain ⟨tr₂, s₃, h5⟩ := ih h3 (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) fun q hq =>
      h2 q (List.mem_cons_of_mem _ hq)
    exact ⟨_, _, h4.append h5⟩

/-- The machine at its start is its own twin. -/
theorem twin_start (k : KCode) (os : S.Os) : ∃ t, Twin k.fullImage (S.SState.start os) (S.SState.start os) t t false :=
  ⟨S.Thread.start os.startRegs os.startFlags, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩,
    fun _ => word_lt _, fun _ => word_lt _, (scan_full k).1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every run of an image has a serial run on every processor with the same crashes, which shows the same. -/
theorem serial_run (H : Host (treeImg k) img os hw) (hcr : hw'.crashes = hw.crashes)
    (hseen : ∀ {tr s}, S.SRun img os hw (S.SState.start os) tr s → S.OutsideKeeps tr img hw hw.confined → Seen img tr s)
    (hr : S.Runs img os hw tr) : ∃ tr', S.Runs img os hw' tr' ∧ S.SCRun img tr' ∧ S.envSeq tr' = S.envSeq tr ∧
      ∀ c, S.behaviour img tr' c = S.behaviour img tr c := by
  obtain ⟨⟨s, hrun⟩, hout⟩ := hr
  have h := hseen hrun hout
  obtain ⟨t, ht⟩ := twin_start k os
  obtain ⟨tr', s', h1⟩ := Twin.run H hcr h.code h.ann hrun ht h.own h.calls
  refine ⟨tr', ⟨⟨s', h1.run⟩, fun i s q a v hq => ?_, fun i s q a hq => ?_⟩, h1.paired.serial h1.stores, h1.env,
    fun c => by rw [behaviour_eq, behaviour_eq, h1.act]⟩
  · exact (h1.own _ (List.mem_of_getElem? hq)).elim
  · exact (h1.own _ (List.mem_of_getElem? hq)).elim

end Gabbro.Core.Lang.M0a.OnS
