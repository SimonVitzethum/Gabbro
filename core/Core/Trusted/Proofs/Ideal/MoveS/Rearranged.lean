module

public import Core.Trusted.Proofs.Ideal.MoveS.Outside
public import Core.Trusted.Proofs.Ideal.WholeRuns
public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.S.Whole.Regions

/-
  The rearranged ideal run over S: a run whose units are whole, its units taken in one piece, is a run of S again
  (`SRun.rearranged`). For the image of an accepted text its units are whole (`refinesS_accepted`) and it can be
  rearranged (`rearrangedS_accepted`), out of the legs that give the guarantees over S and the rows it selects.
-/

@[expose] public section

namespace Gabbro.Core.S

open IdealRun

variable {img : SImage} {os : Os} {hw : SHw}

/-- The steps of a trace as the refinement reads them. -/
def STrace.placed (tr : STrace) (img : SImage) (os : Os) : List Placed :=
  tr.map fun p => (p.1, some (p.2, touchedWords img os p.1 p.2))

theorem SRun.path {s t : SState} {tr : STrace} (h : SRun img os hw s tr t) :
    Path (implS img os hw) s (tr.placed img os) t := by
  induction h with
  | nil => exact .nil _
  | cons h1 _ ih => exact .cons ⟨_, rfl, h1⟩ ih

theorem run_of_path {s t : (implS img os hw).State}
    {L : List ((implS img os hw).State × Option (implS img os hw).Label)}
    (h : Path (implS img os hw) s L t) : ∃ tr, L = STrace.placed tr img os ∧ SRun img os hw s tr t := by
  induction h with
  | nil => exact ⟨[], rfl, .nil _⟩
  | cons h1 _ ih =>
      obtain ⟨e, rfl, h2⟩ := h1
      obtain ⟨tr, rfl, h3⟩ := ih
      exact ⟨_ :: tr, rfl, .cons h2 h3⟩

/-- Every pending write-back is one of a thread of the start. -/
theorem SRun.flushing_runs {tr : STrace} {t : SState} (h : SRun img os hw (SState.start os) tr t)
    (hr : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)) :
    ∀ (n : Nat) {s : SState} {e : SEv}, tr[n]? = some (s, e) → ∀ {k a : Nat}, (k, a) ∈ s.flushing →
      (s.threads k).isSome = true := by
  intro n
  induction n with
  | zero =>
      intro s e h0 k a h1
      rw [h.head h0] at h1
      cases h1
  | succ n ih =>
      intro s e h0 k a h1
      have h3 : n < tr.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp h0).1
      obtain ⟨⟨u, e'⟩, h4⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem h3⟩
      obtain ⟨v, h5, h6⟩ := h.at_ h4
      cases h6 _ _ h0
      have h7 : e' ≠ .restore := fun h => hr n u (h ▸ h4)
      refine h5.persist (Or.inl ⟨a, h1⟩) h7 ?_
      rcases h5.flushes h7 h1 with h8 | ⟨b, w, rfl, -, -⟩
      · exact ih h4 h8
      · cases h5 with
        | flush h8 => rw [h8]; rfl

/-- A step is one of a thread that runs. -/
theorem SStep.owned {u v : SState} {e : SEv} (h : SStep img.code os hw u e v)
    (hf : ∀ {k a : Nat}, (k, a) ∈ u.flushing → (u.threads k).isSome = true) {k : Nat} (ho : e.owner = some k) :
    (u.threads k).isSome = true := by
  have some_ : ∀ {j : Nat} {t : Thread}, u.threads j = some t → some j = some k → (u.threads k).isSome = true :=
    fun h1 h2 => by rw [← Option.some.inj h2, h1]; rfl
  cases h with
  | exec h1 => exact some_ h1 ho
  | drain h1 => exact some_ h1 ho
  | call h1 => exact some_ h1 ho
  | flush h1 => exact some_ h1 ho
  | trap h1 => exact some_ h1 ho
  | splitTrap h1 => exact some_ h1 ho
  | udTrap h1 => exact some_ h1 ho
  | memTrap h1 => exact some_ h1 ho
  | wait h1 => exact some_ h1 ho
  | intr h1 => exact some_ h1 ho
  | miss h1 => exact some_ h1 ho
  | stopNow h1 => exact some_ h1 ho
  | flushDone h1 => rw [← Option.some.inj ho]; exact hf h1
  | flushTorn _ h1 => rw [← Option.some.inj ho]; exact hf h1
  | _ => cases ho

/-- A memory-safe run on hardware that keeps its rows takes no step the refinement leaves out. -/
theorem SRun.okS {tr : STrace} {t : SState} (hr : SRun img os hw (SState.start os) tr t) (hm : MemSafe tr img)
    (hres : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)) (h7 : hw.cpuFaults = false)
    (h29 : hw.stableHw = true) (h30 : hw.noPartialReset = true)
    (hf : ∀ (i : Nat) (s : SState) (a v : Nat), tr[i]? ≠ some (s, SEv.fault a v)) :
    ∀ x ∈ tr.placed img os, OkS x := by
  intro x hx e ws he
  obtain ⟨⟨s, e'⟩, h1, rfl⟩ := List.mem_map.mp hx
  cases he
  obtain ⟨i, h2⟩ := List.getElem?_of_mem h1
  obtain ⟨v, h3, -⟩ := hr.at_ h2
  have bad : ¬ (hw.cpuFaults = true ∨ hw.stableHw = false) := fun h => by
    rcases h with h | h
    · rw [h7] at h; cases h
    · rw [h29] at h; cases h
  obtain ⟨m1, -, m2, m3, m4, m5, m6, m7⟩ := hm.untouched
  refine ⟨?_, fun k hk => h3.owned (hr.flushing_runs hres i h2) hk⟩
  cases h3 with
  | fault => exact hf _ _ _ _ h2
  | glitch h => exact bad h
  | glitchPc h => exact bad h
  | undWrite => exact m1 _ _ _ _ _ h2
  | undSet => exact m2 _ _ _ _ _ h2
  | undRip => exact m3 _ _ _ _ h2
  | undRegRead => exact m4 _ _ _ _ _ h2
  | undFlagsRead => exact m5 _ _ _ _ h2
  | undFlagsSet => exact m6 _ _ _ _ h2
  | physObsCF => exact m7 _ _ _ _ _ h2
  | resetDev h => rw [h30] at h; cases h
  | restore => exact hres _ _ h2
  | _ => exact True.intro

/-- **The rearranged ideal run over S.** A memory-safe run from the start whose accesses to words others reach are
    marked, without a fault of memory or a stop taking effect and on hardware that keeps its rows, has a run of S from
    the same start in which every unit stands in one piece, to a state alike in all the program can read, with the same
    visible steps in the same order and the same steps of every thread in the same order. -/
theorem SRun.rearranged {tr : STrace} {t : SState} (hr : SRun img os hw (SState.start os) tr t) (hm : MemSafe tr img)
    (hd : Disjoint tr img) (hs : SharedMarked tr img hw)
    (hres : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore))
    (hstop : tr.Unstopped) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hload : os.loaded = img.loaded)
    (hfill : ∀ hist n args view mapped r ps, os.answer hist n args view mapped r ps → ∀ p ∈ ps, ∃ a len,
      img.io.fills n args = some (a, len) ∧ a ≤ p.addr ∧ p.addr + p.bytes.length ≤ a + len)
    (h7 : hw.cpuFaults = false)
    (h29 : hw.stableHw = true) (h30 : hw.noPartialReset = true)
    (hf : ∀ (i : Nat) (s : SState) (a v : Nat), tr[i]? ≠ some (s, SEv.fault a v)) :
    ∃ (tr' : STrace) (t' : SState), SRun img os hw (SState.start os) tr' t' ∧ LikeS t t' ∧
      (∀ conf, OutsideKeeps tr img hw conf → OutsideKeeps tr' img hw conf) ∧
      Contiguous (implS img os hw) (tr'.placed img os).reverse ∧
      List.Forall₂ (SameS img os hw) ((tr.placed img os).filter fun x => (implS img os hw).visible x.2)
        ((tr'.placed img os).filter fun x => (implS img os hw).visible x.2) ∧
      ∀ c, List.Forall₂ (SameS img os hw) ((tr.placed img os).filter fun x => (implS img os hw).actor x.2 == some c)
        ((tr'.placed img os).filter fun x => (implS img os hw).actor x.2 == some c) := by
  obtain ⟨L, t', h1, h2, h3, h4, h5⟩ := whole_run (implS_movable h29) (implS_tame img os hw) hr.path
    (hr.whole hm hd hs hres hstop hmap hun hload hfill h30) (hr.okS hm hres h7 h29 h30 hf)
  obtain ⟨tr', rfl, h6⟩ := run_of_path h1
  obtain ⟨f, f', A⟩ := aligned_of_same h4
  exact ⟨tr', t', h6, h2, fun conf => A.outsideKeeps, h3, h4, h5⟩

end Gabbro.Core.S

namespace Gabbro.Core.Goal

open Gabbro.Core.S Gabbro.Core.IdealRun

/-- The guarantees over S of every run of an accepted text within its declared envelope, as the goal states them. -/
def CodeModel.SGuarantees (M : CodeModel) : Prop :=
  ∀ p hw os, M.accepts p → M.hwOkS p hw → OsOk (M.scontract p) os → ∀ tr s,
    SRun (M.simage p) os hw (SState.start os) tr s → OutsideKeeps tr (M.simage p) hw hw.confined →
      InEnvelope (M.simage p) tr → Guarantees tr (M.simage p) hw s ∧ Guarantees2 tr (M.simage p) hw

/-- The images of the model make no stop, so none takes effect in their runs. -/
def CodeModel.Unstopped (M : CodeModel) : Prop :=
  ∀ p os hw tr s, M.accepts p → OsOk (M.scontract p) os → SRun (M.simage p) os hw (SState.start os) tr s →
    STrace.Unstopped tr

/-- The leg of the goal that machine S refines the ideal run, out of the legs that give the guarantees over S and
    row 30, which every accepted text selects, for a model whose images make no stop. -/
theorem refinesS_accepted {M : CodeModel} (h30 : ∀ p, M.accepts p → ∃ i ∈ M.rowsOfS p, i % 32 = 30)
    (hstop : M.Unstopped) (hg : M.SGuarantees) : ∀ p hw os, M.accepts p → M.hwOkS p hw → OsOk (M.scontract p) os →
      RefinesIdealS (M.simage p) os hw := by
  intro p hw os ha hh ho tr hr
  obtain ⟨⟨⟨s, h1⟩, h2⟩, h3⟩ := hr
  obtain ⟨g1, g2⟩ := hg p hw os ha hh ho tr s h1 h2 h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k30, -⟩ := hh
  exact ⟨h1.whole g1.memSafe g1.disjoint g2.sharedMarked g2.cryptoHygiene.2.2.2.2.2.2.2.2.2.2.2.1
    (hstop p os hw tr s ha ho h1) ho.mapsAgree ho.unmapsAgree ho.loads
    (fun hist n args view mapped r ps h p hp => (ho.stores hist n args view mapped r ps h p hp).2.2)
    (k30 (h30 p ha)), h1.regionsWhole g1.memSafe g1.disjoint g2.sharedMarked⟩

/-- **The rearranged ideal run of an accepted text over S**, without a fault of memory, for a model whose images make no
    stop. -/
theorem rearrangedS_accepted {M : CodeModel} (h7 : ∀ p, M.accepts p → ∃ i ∈ M.rowsOfS p, i % 32 = 7)
    (h29 : ∀ p, M.accepts p → ∃ i ∈ M.rowsOfS p, i % 32 = 29)
    (h30 : ∀ p, M.accepts p → ∃ i ∈ M.rowsOfS p, i % 32 = 30) (hstop : M.Unstopped) (hg : M.SGuarantees) :
    ∀ p hw os, M.accepts p → M.hwOkS p hw → OsOk (M.scontract p) os → ∀ (tr : STrace) (t : SState),
      SRun (M.simage p) os hw (SState.start os) tr t → OutsideKeeps tr (M.simage p) hw hw.confined →
      InEnvelope (M.simage p) tr → (∀ (i : Nat) (s : SState) (a v : Nat), tr[i]? ≠ some (s, SEv.fault a v)) →
      ∃ (tr' : STrace) (t' : SState), SRun (M.simage p) os hw (SState.start os) tr' t' ∧ LikeS t t' ∧
        OutsideKeeps tr' (M.simage p) hw hw.confined ∧
        Contiguous (implS (M.simage p) os hw) (tr'.placed (M.simage p) os).reverse ∧
        List.Forall₂ (SameS (M.simage p) os hw)
          ((tr.placed (M.simage p) os).filter fun x => (implS (M.simage p) os hw).visible x.2)
          ((tr'.placed (M.simage p) os).filter fun x => (implS (M.simage p) os hw).visible x.2) ∧
        ∀ c, List.Forall₂ (SameS (M.simage p) os hw)
          ((tr.placed (M.simage p) os).filter fun x => (implS (M.simage p) os hw).actor x.2 == some c)
          ((tr'.placed (M.simage p) os).filter fun x => (implS (M.simage p) os hw).actor x.2 == some c) := by
  intro p hw os ha hh ho tr t h1 h2 h3 hf
  obtain ⟨g1, g2⟩ := hg p hw os ha hh ho tr t h1 h2 h3
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, k7, -, -, k29, k30, -⟩ := hh
  obtain ⟨tr', t', j1, j2, j3, j4⟩ := h1.rearranged g1.memSafe g1.disjoint g2.sharedMarked
      g2.cryptoHygiene.2.2.2.2.2.2.2.2.2.2.2.1 (hstop p os hw tr t ha ho h1) ho.mapsAgree ho.unmapsAgree ho.loads
    (fun hist n args view mapped r ps h p hp => (ho.stores hist n args view mapped r ps h p hp).2.2)
    (k7 (h7 p ha)) (k29 (h29 p ha)) (k30 (h30 p ha)) hf
  exact ⟨tr', t', j1, j2, j3 _ h2, j4⟩

end Gabbro.Core.Goal
