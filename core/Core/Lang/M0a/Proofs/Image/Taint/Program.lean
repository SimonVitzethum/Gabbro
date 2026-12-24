module

public import Core.Lang.M0a.Proofs.Image.Taint.Current
public import Core.Lang.M0a.Proofs.Image.Regions.Program

/-
  The legs on S that read the labels and answers of a run, for every run of the image of an accepted text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

section traced

variable {I : Img} {T : Mid → Due → Pt → Prop} {o : Mid} {d₀ : Due} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {tr : S.STrace} {fin : S.SState} {f : Nat → Place} (K : Traced I T o d₀ img os hw tr fin f)
  (h0 : Wiping I S.Taint.start 0) (hl : ∀ q, img.decl.qlabel q = 0) (hD : ∀ x, S.Taint.inDurable img x = false)

theorem flows_zero {a b : Nat} (h : a = 0) : S.LFlows a b := by rw [h]; exact Nat.zero_and b

include K h0 hl hD

/-- No downward flow. -/
theorem Traced.noDownFlow : S.NoDownFlow tr img := by
  have shown : ∀ {i k n r : Nat} {args : List Nat} {ps : List S.Pending} {s : S.SState},
      tr[i]? = some (s, .call k n args r ps) → tr.outLabel img i k = 0 ∧ tr.releaseLabel img i k = 0 :=
    fun {i k n r args ps s} hq => by
      obtain ⟨rfl, _, h⟩ := K.blank_call h0 hl hD hq
      rw [S.STrace.outLabel, S.STrace.releaseLabel, hq]
      dsimp only
      rw [(K.at_ hq).1.zero]
      constructor
      · refine or_zero h.args ?_
        split
        · exact h.range _ _
        · rfl
      · refine or_zero (h.argsBut _) ?_
        split
        · exact h.range _ _
        · rfl
  refine ⟨⟨fun i k ch q v ⟨s, n, args, r, ps, hq, _⟩ => ?_, fun i s k n args r ps hq _ => ?_,
    fun i s k rip m r hq hc => ?_⟩, fun i k t ht => ?_,
    fun rip d k a hc => ?_⟩
  · obtain ⟨h1, h2⟩ := shown hq
    exact ⟨fun _ => flows_zero h1, flows_zero h2⟩
  · obtain ⟨rfl, _, h⟩ := K.blank_call h0 hl hD hq
    exact flows_zero h.args
  · obtain ⟨_, _, hd⟩ := K.at_ hq
    rcases hd.kind with (he | he) | ⟨j, _, he, hj, hs⟩ | ⟨⟨_, he⟩ | he | ⟨he, _⟩, _⟩
    · exact he.elim
    · cases he
    · cases he
      rw [K.host.code, hj] at hc
      cases hc
      cases hs
    all_goals cases he
  · cases hq : tr[i]? with
    | none =>
      rw [S.STrace.threadAt, hq] at ht
      cases ht
    | some x =>
      obtain ⟨s, e⟩ := x
      rw [S.STrace.threadAt, hq] at ht
      obtain ⟨rfl, rfl⟩ := (K.at_ hq).1.unique ht
      exact (K.walk.wiping K.host h0 hl hD i (Nat.le_of_lt (place_inside hq))).wipes.clears K.host.code
  · cases K.seen.code _ _ hc

/-- What is stored stays within the label of its region. -/
theorem Traced.storesWithinLabel : S.StoresWithinLabel tr img := by
  refine ⟨fun i _ _ _ _ _ _ _ _ _ _ _ => flows_zero (K.writeLabel h0 hl hD i), fun i s k n args r ps p hq hp => ?_⟩
  obtain ⟨_, rfl, _⟩ := K.blank_call h0 hl hD hq
  cases hp

end traced

/-- What the labels and answers of a run of an image keep. -/
structure TaintKept (tr : S.STrace) (img : S.SImage) : Prop where
  noDownFlow : S.NoDownFlow tr img
  storesWithinLabel : S.StoresWithinLabel tr img
  answersCurrent : S.AnswersCurrent tr img

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

/-- **Every run of the image of an accepted text** shows no label below its own, stores within the labels of its regions
    and acts on current answers only. -/
theorem image_taint {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage t) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage t) hw hw.confined) : TaintKept tr (M.simage t) := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨T, f, K⟩ := prog_traced M hr ho hp hos hh hrun hout
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hl : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  have h0 := start_wiping p.code
  exact ⟨K.noDownFlow h0 hl b.persistent, K.storesWithinLabel h0 hl b.persistent,
    K.answersCurrent hp b.durable (prog_awake hp.lockless)⟩

end Gabbro.Core.Lang.M0a.OnS
