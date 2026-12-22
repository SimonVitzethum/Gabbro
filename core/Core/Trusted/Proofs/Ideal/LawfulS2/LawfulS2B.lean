module

public import Core.Trusted.Proofs.Ideal.LawfulS2.LawfulS2A

/- Transport of one S step across `equivS`: the same step rebuilt from the equivalent state
   (congruence lemmas of `LawfulS`), successors related componentwise. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.S


/-- Transport of the `trap` step across `equivS` (the `trap` case of `sstep_transport`). -/
theorem sstep_transport_trap {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {r : GReg}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (hcode : img.code t.rip = some (.div r))
    (hnotdiv : ¬ (t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod))
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.trap k) ∧ SStep img.code os hw b e' u ∧ equivS u (let dm := drainAll k t.buf a.mem a.stale
         ⟨fun j => (a.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, a.durable,
           dm.2, a.starts, (0, 0), a.flushing, a.mapped, [], a.hist, [], []⟩) := by
      refine ⟨_, _, rfl, SStep.trap (by rw [← congrFun hthr _]; exact hk) hdone hblocked hcode hnotdiv
        (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _

/-- Transport of the `udTrap` step across `equivS` (the `udTrap` case of `sstep_transport`). -/
theorem sstep_transport_udTrap {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (hfetch : img.code t.rip = none ∨ ∃ i, img.code t.rip = some i ∧ i.encodable = false)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.trap k) ∧ SStep img.code os hw b e' u ∧ equivS u (let dm := drainAll k t.buf a.mem a.stale
         ⟨fun j => (a.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, a.durable,
           dm.2, a.starts, (0, 0), a.flushing, a.mapped, [], a.hist, [], []⟩) := by
      refine ⟨_, _, rfl, SStep.udTrap (by rw [← congrFun hthr _]; exact hk) hdone hblocked hfetch
        (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _

/-- Transport of the `flushDone` step across `equivS` (the `flushDone` case of `sstep_transport`). -/
theorem sstep_transport_flushDone {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k loc : Nat}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hmem2 : (k, loc) ∈ a.flushing)
    : ∃ e' u, e' = transportSEvS a b (.flushDone k loc) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨a.threads, a.mem, fun x => if loc ≤ x ∧ x < loc + 8 ∧ os.persistent x = true then a.mem x
          else a.durable x, a.stale, a.starts, a.quot, a.flushing.erase (k, loc), a.mapped, a.offer,
          a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.flushDone (by rwa [hflush] at hmem2), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _

/-- Transport of the `wait` step across `equivS` (the `wait` case of `sstep_transport`). -/
theorem sstep_transport_wait {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hcode : img.code t.rip = some .syscall)
    (hblocks : os.blocks (t.reg .rax) t.args = true)
    (hblocked : t.blocked = false)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.wait k) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = k then some { t with blocked := true } else a.threads j, a.mem, a.durable,
          a.stale, a.starts, a.quot, a.flushing, a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.wait (by rw [← congrFun hthr _]; exact hk) hdone hcode hblocks hblocked
        (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _


/-- Transport of the `splitTrap` step across `equivS` (the `splitTrap` case of `sstep_transport`). -/
theorem sstep_transport_splitTrap {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {o : Mem} {r : GReg}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (henc : o.encodable = true)
    (hdet : hw.splitDetect = true)
    (hcodeor : img.code t.rip = some (.xchg o r) ∨ img.code t.rip = some (.cmpxchg o r))
    (hgt : 56 < t.addr o % 64)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.trap k) ∧ SStep img.code os hw b e' u ∧ equivS u (let dm := drainAll k t.buf a.mem a.stale
         ⟨fun j => (a.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, a.durable,
           dm.2, a.starts, (0, 0), a.flushing, a.mapped, [], a.hist, [], []⟩) := by
      refine ⟨_, _, rfl, SStep.splitTrap (by rw [← congrFun hthr _]; exact hk) hdone hblocked henc
        hdet hcodeor hgt (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _

/-- A step from `a` has a transported step from any equivalent `b`: the event is the renumbered
    `transportSEvS a b e`, and the successors are equivalent. -/
theorem sstep_transport {img : SImage} {os : Os} {hw : SHw} {a b : SState} (h : equivS a b)
    {e : SEv} {u : SState} (hs : SStep img.code os hw a e u) :
    ∃ e' v, e' = transportSEvS a b e ∧ SStep img.code os hw b e' v ∧ equivS v u := by
  have hthr := h.1
  have hmem := h.2.1
  have hdur := h.2.2.1
  have hstart := h.2.2.2.1
  have hquot := h.2.2.2.2.1
  have hflush := h.2.2.2.2.2.1
  have hmapped := h.2.2.2.2.2.2.1
  have hoffer := h.2.2.2.2.2.2.2.1
  have hhist := h.2.2.2.2.2.2.2.2.1
  have hstopping := h.2.2.2.2.2.2.2.2.2.1
  have haliases := h.2.2.2.2.2.2.2.2.2.2.1
  have hstale := h.2.2.2.2.2.2.2.2.2.2.2
  cases hs with
  | exec hk hdone hblocked hcode henc hexec hbuflim hflcond hsplitcond hstopn =>
      rename_i k t t' i m'
      refine ⟨_, _, rfl, SStep.exec (by rw [← congrFun hthr _]; exact hk) hdone hblocked hcode henc
        (by rwa [hstart, hmem] at hexec) hbuflim
        (fun hcond aa haa => hflcond hcond aa (by rwa [← hflush] at haa)) hsplitcond
        (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · funext j; rw [hthr]
        · rfl
        · exact hdur.symm
        · exact hstart.symm
        · cases i <;> first | rfl | exact hquot.symm
        · exact hflush.symm
        · exact hmapped.symm
        · exact hoffer.symm
        · exact hhist.symm
        · exact hstopping.symm
        · exact haliases.symm
        · cases i <;> simp only [hmem] <;> first
            | exact hstale.symm | exact hstale.symm.map _
            | exact List.Perm.append (List.Perm.refl _) hstale.symm
  | drain hk hbuf =>
      exact sstep_transport_drain hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hk hbuf
  | call hk hdone hcode hstops hspawn hbuflim hblocks hrbound hbytes hanswer hstopn =>
      refine ⟨_, _, rfl, SStep.call (by rw [← congrFun hthr _]; exact hk) hdone hcode hstops
        (fun hs => have hs' := hspawn (by rw [hhist]; exact hs)
          ⟨hs'.1, fun j hj1 hj2 => hs'.2 j
          (by rwa [← congrFun hthr j] at hj1)
          (fun j' hjlt => by have h2 := hj2 j' hjlt; rwa [← congrFun hthr j'] at h2)⟩)
        hbuflim (fun hb => ⟨(hblocks hb).1, by have h2 := (hblocks hb).2; rwa [hoffer] at h2⟩) hrbound hbytes
        (by rw [hmapped, hhist] at hanswer; rwa [hmem] at hanswer)
        (by rwa [hstopping] at hstopn), equivS_symm (callState_equiv h)⟩
  | flush hk hdone hblocked hcode henc hstopn =>
      exact sstep_transport_flush hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked hcode henc hstopn
  | evict =>
      exact sstep_transport_evict hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
  | evictTorn hgate =>
      refine ⟨_, _, rfl, SStep.evictTorn hgate, hthr.symm, hmem.symm, ?_, hstart.symm, hquot.symm,
        hflush.symm, hmapped.symm, hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
      funext x
      dsimp only []
      split
      · exact congrFun hmem.symm x
      · exact congrFun hdur.symm x
  | crash hcrashes =>
      exact sstep_transport_crash hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hcrashes
  | crashWarm hprem =>
      exact sstep_transport_crashWarm hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hprem
  | fault hfaults hv =>
      exact sstep_transport_fault hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hfaults hv
  | glitch hgl hv hk hdone hblocked hstopn =>
      exact sstep_transport_glitch hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hgl hv hk hdone hblocked hstopn
  | glitchPc hgl hv hn hk hdone hblocked hstopn =>
      exact sstep_transport_glitchPc hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hgl hv hn hk hdone hblocked hstopn
  | hwFlip hg =>
      refine ⟨_, _, rfl, SStep.hwFlip hg, equivS_symm h⟩
  | fork hg =>
      refine ⟨_, _, rfl, SStep.fork hg, equivS_symm h⟩
  | spec hk hdone hblocked htrans hstopn =>
      exact sstep_transport_spec h hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked htrans hstopn
  | outside hv =>
      exact sstep_transport_outside hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hv
  | outsideRead =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.outsideRead
  | sampled hcond1 hcond2 hvb hsamp =>
      rename_i src v
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      · simp only [transportSEvS]
        refine SStep.sampled ?_ ?_ hvb ?_
        · rcases hcond1 with h1 | h1 | ⟨h2, h3⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
          · refine Or.inr (Or.inr ⟨h2, ?_⟩)
            rcases h3 with ⟨aa, heq⟩ | ⟨j, r, heq⟩ | ⟨j, heq⟩
            · exact Or.inl ⟨aa, by rw [heq]; simp only [renumberSrcS]⟩
            · exact Or.inr (Or.inl ⟨j, r, by rw [heq]; simp only [renumberSrcS]⟩)
            · exact Or.inr (Or.inr ⟨j, by rw [heq]; simp only [renumberSrcS]⟩)
        · refine ⟨?_, ?_⟩
          · intro j r hj
            have hr : src = .reg j r := by
              cases src with
              | stale i' => simp only [renumberSrcS] at hj; cases hj
              | buf j' p' o' => simp only [renumberSrcS] at hj; cases hj
              | reg j' r' => simp only [renumberSrcS] at hj; injection hj with h1 h2; subst h1; subst h2; rfl
              | key aa st => simp only [renumberSrcS] at hj; cases hj
              | zero => simp only [renumberSrcS] at hj; cases hj
              | env v => simp only [renumberSrcS] at hj; cases hj
              | quot => simp only [renumberSrcS] at hj; cases hj
              | rem => simp only [renumberSrcS] at hj; cases hj
              | mem aa => simp only [renumberSrcS] at hj; cases hj
              | flags j' => simp only [renumberSrcS] at hj; cases hj
            obtain ⟨t, ht, hd⟩ := hcond2.1 j r hr
            exact ⟨t, by rw [← congrFun hthr j]; exact ht, hd⟩
          · intro j hj
            have hf : src = .flags j := by
              cases src with
              | stale i' => simp only [renumberSrcS] at hj; cases hj
              | buf j' p' o' => simp only [renumberSrcS] at hj; cases hj
              | reg j' r' => simp only [renumberSrcS] at hj; cases hj
              | key aa st => simp only [renumberSrcS] at hj; cases hj
              | zero => simp only [renumberSrcS] at hj; cases hj
              | env v => simp only [renumberSrcS] at hj; cases hj
              | quot => simp only [renumberSrcS] at hj; cases hj
              | rem => simp only [renumberSrcS] at hj; cases hj
              | mem aa => simp only [renumberSrcS] at hj; cases hj
              | flags j' => simp only [renumberSrcS] at hj; injection hj with h1; subst h1; rfl
            obtain ⟨t, ht, hd⟩ := hcond2.2 j hf
            exact ⟨t, by rw [← congrFun hthr j]; exact ht, hd⟩
        · rw [sampleOf_congr h]; exact hsamp
  | trap hk hdone hblocked hcode hnotdiv hstopn =>
      exact sstep_transport_trap hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked hcode hnotdiv hstopn
  | udTrap hk hdone hblocked hfetch hstopn =>
      exact sstep_transport_udTrap hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked hfetch hstopn
  | flushDone hmem2 =>
      exact sstep_transport_flushDone hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale hmem2
  | flushTorn hgate hmem2 =>
      refine ⟨_, _, rfl, SStep.flushTorn hgate (by rwa [hflush] at hmem2), hthr.symm, hmem.symm, ?_,
        hstart.symm, hquot.symm, ?_, hmapped.symm, hoffer.symm, hhist.symm, hstopping.symm, haliases.symm,
        hstale.symm⟩
      · funext x
        dsimp only []
        split
        · exact congrFun hmem.symm x
        · exact congrFun hdur.symm x
      · rw [← hflush]
  | wait hk hdone hcode hblocks hblocked hstopn =>
      exact sstep_transport_wait hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hcode hblocks hblocked hstopn
  | splitTrap hk hdone hblocked henc hdet hcodeor hgt hstopn =>
      exact sstep_transport_splitTrap hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked henc hdet hcodeor hgt hstopn
  | memTrap hk hdone hblocked henc hcodeor hbad hstopn =>
      exact sstep_transport_memTrap hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked henc hcodeor hbad hstopn
  | intr hk hdone hblocked hcode hblocks hsignals hstopn =>
      exact sstep_transport_intr hthr hmem hdur hstart hquot hflush hmapped hoffer hhist hstopping haliases hstale
        hk hdone hblocked hcode hblocks hsignals hstopn
  | outsideOffer hk hdone hcode hblocks hstopn =>
      refine ⟨_, _, rfl, SStep.outsideOffer (by rw [← congrFun hthr _]; exact hk) hdone hcode hblocks
        (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x | exact congrFun hdur.symm x)
          | (rw [hmem] <;> rfl)
          | (rw [hstart] <;> rfl)
          | (rw [hflush] <;> rfl)
          | (rw [hdur] <;> rfl)
          | (dsimp only [] <;> split <;> dsimp only [] <;> simp only [hmem] <;> first
              | rfl | exact hquot.symm | exact hstale.symm | exact hstale.symm.map _
              | exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | (simp only [hmem]; exact List.Perm.cons _ hstale.symm)
          | (simp only [hmem]; exact List.Perm.append (List.Perm.refl _) hstale.symm)
          | exact (drainAll_congr _ hmem.symm hstale.symm).1 | exact (drainAll_congr _ hmem.symm hstale.symm).2
          | (cases hq : lastQuot _ <;> simp only [Option.getD] <;> first | rfl | exact hquot.symm)
          | exact hstale.symm.map _
          | (rw [hoffer])
  | stopNow hk hdone hstopin hjk =>
      refine ⟨_, _, rfl, SStep.stopNow (by rw [← congrFun hthr _]; exact hk) hdone
        (by rwa [hstopping] at hstopin) hjk, ?_⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm | exact hmem.symm | exact hdur.symm | exact hstart.symm
          | exact hquot.symm | exact hflush.symm | exact hmapped.symm | exact hoffer.symm
          | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (rw [hstopping])
  | undWrite hno hv =>
      refine ⟨_, _, rfl, SStep.undWrite hno hv, ?_⟩
      refine ⟨hthr.symm, ?_, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm,
        hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, ?_⟩
      · rw [hmem]
      · rw [hmem]
        exact List.Perm.cons _ hstale.symm
  | undRead hno =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.undRead hno
  | undSet hno hv hk hdone hstop =>
      rename_i k t r v
      refine ⟨_, _, rfl, SStep.undSet hno hv (by rw [← congrFun hthr _]; exact hk) hdone
        (by rwa [hstopping] at hstop), ?_⟩
      refine ⟨?_, hmem.symm, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm,
        hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
      funext j
      dsimp only []
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hj, if_neg hj]
        exact congrFun hthr.symm j
  | undRip hno hk hdone hstop =>
      rename_i k t npc
      refine ⟨_, _, rfl, SStep.undRip hno (by rw [← congrFun hthr _]; exact hk) hdone
        (by rwa [hstopping] at hstop), ?_⟩
      refine ⟨?_, hmem.symm, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm,
        hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
      funext j
      dsimp only []
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hj, if_neg hj]
        exact congrFun hthr.symm j
  | copyOut hres hv =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.copyOut hres (by rw [← hmem]; exact hv)
  | physObs hno hv =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.physObs hno (by rw [← hmem]; exact hv)
  | restore hno =>
      refine ⟨_, u, rfl, SStep.restore hno, ?_⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩
  | clockJump hmono =>
      refine ⟨_, _, rfl, SStep.clockJump hmono, ?_⟩
      exact ⟨hthr.symm, hmem.symm, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm, hoffer.symm,
        hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
  | resetDev hnr ht =>
      refine ⟨_, _, rfl, SStep.resetDev hnr (by rw [← congrFun hthr _]; exact ht), ?_⟩
      refine ⟨?_, hmem.symm, hdur.symm, hstart.symm, hquot.symm, ?_, hmapped.symm, hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
      · funext j; dsimp only []; split <;> first | rfl | exact congrFun hthr.symm j
      · rw [hflush]
  | undRegRead hno hv hk hvreg =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.undRegRead hno hv (by rw [← congrFun hthr _]; exact hk) hvreg
  | undFlagsRead hno hv hk hvflags =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.undFlagsRead hno hv (by rw [← congrFun hthr _]; exact hk) hvflags
  | undFlagsSet hno hv hk =>
      rename_i k t v
      refine ⟨_, _, rfl, SStep.undFlagsSet hno hv (by rw [← congrFun hthr _]; exact hk), ?_⟩
      refine ⟨?_, hmem.symm, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm,
        hoffer.symm, hhist.symm, hstopping.symm, haliases.symm, hstale.symm⟩
      funext j
      dsimp only []
      by_cases hj : j = k
      · subst hj
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg hj, if_neg hj]
        exact congrFun hthr.symm j
  | aliasPage hres hne hsz hvirt hphys =>
      refine ⟨_, _, rfl, SStep.aliasPage hres hne hsz hvirt hphys, ?_⟩
      exact ⟨hthr.symm, hmem.symm, hdur.symm, hstart.symm, hquot.symm, hflush.symm, hmapped.symm,
        hoffer.symm, hhist.symm, hstopping.symm, List.Perm.cons _ haliases.symm, hstale.symm⟩
  | physObsCF hno hk hrip =>
      refine ⟨_, _, rfl, ?_, equivS_symm h⟩
      simp only [transportSEvS]
      exact SStep.physObsCF hno (by rw [← congrFun hthr _]; exact hk) hrip
  | giveWin => refine ⟨_, _, rfl, ?_, equivS_symm h⟩; simp only [transportSEvS]; exact SStep.giveWin

end Gabbro.Core.IdealRun
