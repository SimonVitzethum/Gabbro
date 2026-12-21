module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremCache
public import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremUnd
public import Core.Trusted.Proofs.AB.Run.Theorem.TheoremA

/- The reading facts of the remaining step kinds and forced exits (`reading_faults` on), split out of
   `AB.Run.TheoremUnd` so the three files stay below the size guard; `TheoremBounds` and `TheoremUnd`
   are imported here, so every name of the former `Theorem` stands behind this module. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A write-back of the cache in the reading comes from hardware that may crash. -/
theorem reading_writeBack {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.writeBack l) → hw.crashes = true ∨ hw.stableHw = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | writeBack l' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device drain in the reading comes from incoherent DMA hardware and takes the newest queued
    device write at its word, as A's queue gate requires. -/
theorem reading_drainDev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ i l, (readX dom dR run).event i = some (.drainDev l) → hw.dmaCoherent = false ∧
      ∃ w h e, newestDevWriteAt (readX dom dR run).event l w i h e := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at hR.origin hk
  have hms := allSteps_at hR.guar.memorySafe hk
  cases hr : run[i] with
  | drainDev l' =>
    rw [hr] at ho hms he
    simp only [readStep, Option.some.injEq, Ev.drainDev.injEq] at he
    obtain ⟨c, v0, E, hmem, hlocE, _⟩ := hms
    obtain ⟨w, h, e, hev, -, hwr, hloc2, -, hlt2, hmax2, hnd2, hnc2, hnreset2⟩ :=
      pending_find_reading hR i hk.le l' c v0 E hmem hlocE
    rw [he]
    refine ⟨?_, w, h, e, hev, hwr, hloc2, hlt2,
      fun w' h' e' hw1 hw2 hev2 hww hl => hmax2 w' h' e' hw1 hw2 hev2 hl hww, hnd2, hnc2, hnreset2.1,
      hnreset2.2⟩
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- A device write in the reading comes from incoherent DMA hardware. -/
theorem reading_devWrite {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i h e, (readX dom dR run).event i = some (.devWrite h e) → hw.dmaCoherent = false := by
  intro i h e hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | devWrite c via ev =>
    rw [hr] at ho he
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hT, _⟩
    · exact hp.elim
    · exact ho.2.1
    · cases hT
  | _ => rw [hr] at he; cases he

/-- The reading of a run of A is an execution of B, given that B finds every grant and share of the reading on
    a held handle of a live cell (`Agree.Temporal` proves both). -/
theorem revoked_apply (s : State) (r : Step) {p : Loc × Nat} (h : p ∈ s.revoked)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    p ∈ (Step.apply s r).revoked := by
  cases r with
  | restore snap => exact absurd rfl (hres snap)
  | revoke c via => exact List.mem_cons_of_mem _ h
  | _ => exact h

/-- A cell revoked before step `n` stays among the revoked cells. -/
theorem revoked_kept (s₀ : State) (run : Run) (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ r c cap shp, r < n → run[r]? = some (.revoke c cap shp) →
      (cap.loc, cap.gen) ∈ (s₀.after (run.take n)).revoked := by
  intro n
  induction n with
  | zero => intro _ r c cap hr; omega
  | succ n ih =>
    intro hn r c cap shp hr hrr
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    rcases Nat.lt_or_ge r n with h | h
    · exact revoked_apply _ run[n] (ih (by omega) r c cap shp h hrr)
        (fun snap heq => hres snap (List.mem_of_getElem? (by
          rw [List.getElem?_eq_getElem (show n < run.length by omega), heq])))
    · have hrn : r = n := by omega
      subst hrn
      rw [List.getElem?_eq_getElem hnl] at hrr
      rw [Option.some.inj hrr]
      exact List.mem_cons_self ..

theorem revoked_mem_of_reading {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) {p r : Nat} {c : Ctx} {cap : Cap} {shp : Label}
    (hp : p ≤ run.length) (hrp : r < p) (hr : run[r] = .revoke c cap shp) :
    (cap.loc, cap.gen) ∈ ((State.empty dom dR).after (run.take p)).revoked :=
  revoked_kept _ _ hres p hp r c cap shp hrp
    (by rw [List.getElem?_eq_getElem (by omega), hr])

/-- A context forced out stays forced out until a crash. -/
theorem forced_stays (dom : Ctx → Domain) (run : Run) (c : Ctx) {a : Nat}
    (h : c ∈ ((State.empty dom dR).after (run.take a)).forced)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, a + d ≤ run.length → (∀ m, a ≤ m → m < a + d → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
      c ∈ ((State.empty dom dR).after (run.take (a + d))).forced := by
  intro d
  induction d with
  | zero => exact fun _ _ => h
  | succ d ih =>
    intro hd hnc
    have hk : a + d < run.length := by omega
    have hp := ih (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, after_succ _ run hk]
    have hnr : run[a + d]? ≠ some .crash ∧ run[a + d]? ≠ some .crashWarm := hnc (a + d) (by omega) (by omega)
    generalize hrgen : run[a + d] = r at hnr
    cases r with
    | preempt c₀ c' => exact List.mem_cons_of_mem _ hp
    | crash => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.1
    | crashWarm => exact absurd (by rw [List.getElem?_eq_getElem hk, hrgen]) hnr.2
    | restore snap =>
      exact (hres snap (List.mem_of_getElem? (by
        rw [List.getElem?_eq_getElem hk, hrgen]))).elim
    | _ => exact hp


/-- After a forced exit of a context of the program, the reading has nothing of that context before the next
    crash but answers: A forces it out by ending it, and an ended context does not act, and a context forced
    out has no tick, touch or transient run either. -/
theorem reading_preempted {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = false) :
    ∀ j c₀ hs shp, (readX dom dR run).event j = some (.preempt c₀ c hs shp) →
      ∀ p ∈ evsFrom (readX dom dR run) c 0, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨
        (∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
          (readX dom dR run).event k = some .crashWarm)) ∨
        (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c := by
  intro j c₀ hs shp hj p hp hjp
  have hdom := hR.wf.domain
  obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
  rcases mine_iff.mp hpm with hpc | hpcr
  rotate_left
  · rcases hpcr with hpcr | hpcr
    · exact Or.inr (Or.inl hpcr)
    · exact Or.inr (Or.inr (Or.inl hpcr))
  by_cases hcr : ∃ k, j < k ∧ k < p.1 ∧ ((readX dom dR run).event k = some .crash ∨
      (readX dom dR run).event k = some .crashWarm)
  · exact Or.inr (Or.inr (Or.inr (Or.inl hcr)))
  obtain ⟨hjl, hjs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .preempt c₀ c shp := by
    revert hjs
    generalize run[j] = r
    intro hjs
    cases r <;> cases hjs
    rfl
  have hin : ((State.empty dom dR).after (run.take (j + 1))).ended c = true := by
    rw [after_succ _ run hjl, hrj]
    show (upd _ c true) c = true
    unfold upd
    rw [if_pos rfl]
  have hinF : c ∈ ((State.empty dom dR).after (run.take (j + 1))).forced := by
    rw [after_succ _ run hjl, hrj]
    exact List.mem_cons_self ..
  obtain ⟨hpl, hep⟩ := reading_at hpe
  have hctx : run[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc.1
  have hstay : ((State.empty dom dR).after (run.take p.1)).ended c = true := by
    cases he : ((State.empty dom dR).after (run.take p.1)).ended c with
    | true => rfl
    | false =>
      obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hin (p.1 - (j + 1)) (by omega)
        (by rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega]; exact he)
      rcases h3 with h3 | h3
      · exact (hcr ⟨k, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
      · exact (hcr ⟨k, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp h3)⟩).elim
  have hstayF : c ∈ ((State.empty dom dR).after (run.take p.1)).forced := by
    have := forced_stays dom run c hinF (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      (p.1 - (j + 1)) (by omega) (fun m h1 h2 => ⟨fun hm => hcr ⟨m, by omega, by omega, Or.inl ((crash_reading (dR := dR) (dom := dom)).mp hm)⟩,
        fun hm => hcr ⟨m, by omega, by omega, Or.inr ((crashWarm_reading (dR := dR) (dom := dom)).mp hm)⟩⟩)
    rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega] at this
    exact this
  have ho := allSteps_at hR.origin hpl
  rcases ho with ⟨c', _, hne, _, hc', _⟩ | ho | ⟨hTk, _, hTf, _⟩
  · rw [hctx] at hc'
    rw [← hc', hstay] at hne
    cases hne
  · cases hr : run[p.1] with
    | recv c'' m =>
      rw [hr] at hctx hep
      have hcc : c'' = c := hctx
      subst hcc
      exact Or.inl ⟨toMessage m, hep⟩
    | access o cap ev a dur =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | alloc o base size label kind purpose dur layout exec shp =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | allocFresh o base size label kind purpose dur layout exec shp content =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | grant o d cap a =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | share o d cap =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | crash =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | fault l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | writeBack l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | preempt o c' =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | devWrite o via ev =>
      rw [hr] at ho hctx
      have h1 := ho.1
      rw [show o = c from hctx, hc] at h1
      cases h1
    | drainDev l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | drainDevTo o via ev v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | flushDev o loc gen =>
      rw [hr] at ho hctx
      have h1 : decl.outside o = true := ho
      rw [show o = c from hctx, hc] at h1
      cases h1
    | resetDev d =>
      rw [hr] at ho hctx
      have hd : d = c := hctx
      subst hd
      rw [hr] at hep
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hep))))
    | crashWarm =>
      exact Or.inr (Or.inr (Or.inl (by rw [hr] at hep; exact hep)))
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))
    | undRead l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undWrite l v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undReg c' pc' rg v cap npc =>
      rw [hr] at ho
      exact (ho : False).elim
    | copyOut l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | physObs l =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | undRegRead o r' v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | aliasPage virt phys size =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | physObsCF o pc nxt =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | restore snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | hwFlip k v =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | fork snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | _ =>
      rw [hr] at ho
      exact (ho : False).elim
  · cases hr : run[p.1] with
    | tick c' d =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | touch c' cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | spec c' pc n cl w =>
      exfalso
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | noise cl w =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | clockJump c' d =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', d, by rw [hr] at hep; exact hep⟩))))
    | _ =>
      rw [hr] at hTk
      cases hTk

/-- An undeclared register read in the reading: hardware without the row, and the value read
below `2 ^ 64` by the step's own bound. -/
theorem reading_undRegRead {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i c r v, (readX dom dR (emitted CEv.emit es)).event i = some (.undRegRead c r v) →
      hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 := by
  intro i c r v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | undRegRead c' r' v' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb c r v rfl
  | _ => rw [hr] at he; cases he

/-- A host page aliasing in the reading: hardware without the residency row, with the
mapping's extent and bounds from the step itself. -/
theorem reading_aliasPage {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i virt phys size, (readX dom dR (emitted CEv.emit es)).event i = some (.aliasPage virt phys size) →
      hw.residentPrivate = false ∧ virt ≠ phys ∧ 0 < size ∧ virt + size ≤ 2 ^ 64 ∧
        phys + size ≤ 2 ^ 64 := by
  intro i virt phys size hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | aliasPage virt' phys' size' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb virt phys size rfl
  | _ => rw [hr] at he; cases he

/-- A physical control-flow trace in the reading: hardware without the row, and the next
address below `2 ^ 64` by the step's own bound. -/
theorem reading_physObsCF {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i c pc nxt, (readX dom dR (emitted CEv.emit es)).event i = some (.physObsCF c pc nxt) →
      hw.noPhysicalObservation = false ∧ nxt < 2 ^ 64 := by
  intro i c pc nxt hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | physObsCF c' pc' nxt' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb c pc nxt rfl
  | _ => rw [hr] at he; cases he

theorem reading_fork {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i, (readX dom dR (emitted CEv.emit es)).event i = some .fork → hw.noRestore = false := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.2.2
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | fork snap =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb snap rfl
  | _ => rw [hr] at he; cases he

theorem reading_hwFlip {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys}
    (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u) :
    ∀ i k v, (readX dom dR (emitted CEv.emit es)).event i = some (.hwFlip k v) →
      hw.stableHw = false := by
  intro i k v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[i]? = _)
  have hb := (emitted_und_bounds hreach i _ (List.getElem?_eq_getElem hk)).2.2.2.2.2.2.2.2.2.1
  cases hr : ((emitted CEv.emit es)[i] : Step) with
  | hwFlip k' v' =>
    rw [hr] at he hb
    simp only [readStep] at he
    cases he
    exact hb k v rfl
  | _ => rw [hr] at he; cases he

end Gabbro.Core.AB
