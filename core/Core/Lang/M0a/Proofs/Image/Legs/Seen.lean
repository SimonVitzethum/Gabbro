module

public import Core.Lang.M0a.Proofs.Image.Legs.Marks
public import Core.Lang.M0a.Proofs.Image.Run.Program

/-
  What a run of the image of a program consists of: one thread, of context `0`, the calls the image makes, the marks of
  an image and only clauses that hold, and no step of a party, of the processor's failures or of another thread.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

/-- The steps of a run of an image. -/
def Own : S.SEv → Prop
  | .exec k _ | .drain k _ | .call k _ _ _ _ | .wait k | .miss k => k = 0
  | .crash | .evict _ | .spec .. | .sampled .. | .flushDone .. | .offer .. | .evictTorn .. | .flushTorn ..
  | .giveWin .. | .clockJump _ => True
  | _ => False

/-- One thread runs, or has ended, and it began at address `0`. -/
def Alone (s : S.SState) : Prop :=
  ∃ t : S.Thread, s.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0 ∧ s.stopping = []

structure Seen (img : S.SImage) (tr : S.STrace) (s : S.SState) : Prop where
  alone : ∀ q ∈ tr, Alone q.1
  last : Alone s
  own : ∀ q ∈ tr, Own q.2
  calls : ∀ q ∈ tr, ∀ k n args r ps, q.2 = .call k n args r ps → Asked n args
  marks : ∀ x ∈ sMarksOf img tr 0, ∃ d, Deed.mark d = some x
  ctx : img.decl.ctxOf 0 = some 0
  io : img.io = S.genericContract.io
  code : ∀ a i, img.code a = some i → tame i = true
  ann : ∀ a, Marking (img.ann a)

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace}

theorem Alive.alone (h : Alive I T u d t s) : Alone s := ⟨t, h.only, h.entry, h.still⟩

theorem Alive.own (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s)
    (hs : S.SStep img.code os hw s e s') (hc : ∀ a i, img.code a = some i → tame i = true) (h1 : ∀ k, e ≠ .trap k)
    (h2 : ∀ q a v, e ≠ .outside q a v) (h3 : ∀ q a, e ≠ .outsideRead q a) : Own e := by
  have no {p : Prop} {b : Bool} (h1 : b = true) (h2 : b = false) : p := by rw [h1] at h2; cases h2
  cases hs with
  | exec hk | drain hk | call hk | wait hk | miss hk => exact (h.unique hk).1
  | flush _ _ _ hc' => exact no (hc _ _ hc') rfl
  | intr hk _ hb =>
    obtain ⟨rfl, rfl⟩ := h.unique hk
    exact no hb h.awake
  | crashWarm hg => exact no H.noPartialReset hg.2
  | fault hg => exact hg.elim (fun h => no h H.faults) (no H.stableHw)
  | glitch hg | glitchPc hg => exact hg.elim (fun h => no h H.cpuFaults) (no H.stableHw)
  | outside => exact absurd rfl (h2 _ _ _)
  | outsideRead => exact absurd rfl (h3 _ _)
  | trap | splitTrap | udTrap | memTrap => exact absurd rfl (h1 _)
  | stopNow _ _ hm =>
    rw [h.still] at hm
    cases hm
  | resetDev hg => exact no H.noPartialReset hg
  | undWrite hg | undRead hg | undSet hg | undRip hg | undRegRead hg | undFlagsRead hg | undFlagsSet hg =>
    exact no H.noUndeclaredAccess hg
  | copyOut hg | aliasPage hg => exact no H.residentPrivate hg
  | physObs hg | physObsCF hg => exact no H.noPhysicalObservation hg
  | restore hg | fork hg => exact no H.noRestore hg
  | hwFlip hg => exact hg.elim (no H.stableHw) fun h => no H.imageIntact h.2
  | crash | evict | spec | sampled | flushDone | evictTorn | flushTorn | outsideOffer | clockJump | giveWin =>
    exact True.intro

/-- The step of a run at a place. -/
theorem step_at (h : S.SRun img os hw s tr s') : ∀ a q b, tr = a ++ q :: b →
    ∃ s₁, S.SStep img.code os hw q.1 q.2 s₁ := by
  induction h with
  | nil => exact fun a q b he => absurd he.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | cons hs _ ih =>
    intro a q b he
    cases a with
    | nil => cases he; exact ⟨_, hs⟩
    | cons x a => cases he; exact ih a q b rfl

theorem split_at {α : Type} {l : List α} {i : Nat} {q : α} (h : l[i]? = some q) :
    l = l.take i ++ q :: l.drop (i + 1) := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp h
  rw [← h2, List.getElem_cons_drop, List.take_append_drop]

/-- No party reads the memory of the program. -/
theorem no_read (H : Host I img os hw) (ho : S.OutsideKeeps tr img hw hw.confined)
    (hq : ∀ q ∈ tr, ∀ k n args r ps, q.2 = .call k n args r ps → Asked n args) :
    ∀ q ∈ tr, ∀ c a, q.2 ≠ .outsideRead c a := by
  intro q hq' c a he
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq'
  obtain ⟨s, e⟩ := q
  have h1 := ho.2 i s c a (by rw [hi]; exact congrArg (fun e => some (s, e)) he)
  obtain ⟨g, s₁, k, n, args, r, ps, _, h3, h4⟩ := window_call (h1.2 (H.parties c h1.1))
  rw [asked_grants H (hq _ (List.mem_of_getElem? h3) k n args r ps rfl)] at h4
  cases h4

theorem Told.marks {X : List Shown} {N : List (Nat × Nat)} (h : Told o X N u) : ∀ x ∈ N, ∃ d, Deed.mark d = some x := by
  obtain ⟨l, _, _, rfl⟩ := h
  exact fun x hx => let ⟨d, _, h⟩ := List.mem_filterMap.mp hx; ⟨d, h⟩

variable {p : Prog}

/-- **What a run of the image of a program consists of.** -/
theorem prog_seen (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) (hp : p.Ok)
    (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : Seen (M.simage p.text) tr s := by
  obtain ⟨T, R, h⟩ := prog_tells M hr ho hp
  obtain ⟨h1, h2⟩ := h hos hh hrun hout
  have H := prog_host M hr ho hp hos hh
  have hcode : ∀ a i, (M.simage p.text).code a = some i → tame i = true := fun a i h => by
    rw [H.code] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact (marked_full p.code x (List.mem_of_getElem? hx)).1
  have hann : ∀ a, Marking ((M.simage p.text).ann a) := fun a => by
    rw [H.ann]
    cases hx : (treeImg p.code).code a with
    | none => exact .inl rfl
    | some x => exact (marked_full p.code x (List.mem_of_getElem? hx)).2
  have cut : ∀ q ∈ tr, ∃ u d t, Alive (treeImg p.code) T u d t q.1 := fun q hq => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨u, d, t, h3, _⟩ := (h2 _ q _ (split_at hi)).on
    exact ⟨u, d, t, h3⟩
  have hread := no_read H hout h1.calls
  obtain ⟨u, d, t, h4, w, ⟨l, h5, h7, h8⟩, _⟩ := h1.on
  refine ⟨fun q hq => let ⟨u, d, t, h⟩ := cut q hq; h.alone, h4.alone, fun q hq => ?_, h1.calls,
    Told.marks ⟨l, h5, h7, h8⟩, H.ctx, H.io,
    hcode, hann⟩
  obtain ⟨u, d, t, h6⟩ := cut q hq
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
  obtain ⟨s₁, h7⟩ := step_at hrun _ q _ (split_at hi)
  exact h6.own R H h7 hcode (h1.whole q hq) (h1.quiet q hq) (hread q hq)

end Gabbro.Core.Lang.M0a.OnS
