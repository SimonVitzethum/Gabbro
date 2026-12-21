module

public import Core.Trusted.Proofs.Ideal.LawfulS2.LawfulS

/- Transport of one S step across `equivS`: the same step rebuilt from the equivalent state
   (congruence lemmas of `LawfulS`), successors related componentwise. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.S


/-- Transport of the `drain` step across `equivS` (the `drain` case of `sstep_transport`). -/
theorem sstep_transport_drain {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {p : Pending} {rest : List Pending}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hbuf : t.buf = p :: rest)
    : ∃ e' u, e' = transportSEvS a b (.drain k p) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = k then some { t with buf := rest } else a.threads j, p.apply a.mem, a.durable,
          staleOf k p a.mem ++ a.stale, a.starts, a.quot, a.flushing, a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.drain (by rw [← congrFun hthr _]; exact hk) hbuf, ?_⟩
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

/-- Transport of the `flush` step across `equivS` (the `flush` case of `sstep_transport`). -/
theorem sstep_transport_flush {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {o : Mem}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (hcode : img.code t.rip = some (.clflush o))
    (henc : o.encodable = true)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.flush k (t.addr o)) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = k then some t.next else a.threads j, a.mem, a.durable, a.stale, a.starts, a.quot,
          a.flushing ++ (List.range 8).map (fun w => (k, t.addr o / 64 * 64 + 8 * w)), a.mapped,
          a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.flush (by rw [← congrFun hthr _]; exact hk) hdone hblocked hcode henc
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

/-- Transport of the `evict` step across `equivS` (the `evict` case of `sstep_transport`). -/
theorem sstep_transport_evict {img : SImage} {os : Os} {hw : SHw} {a b : SState} {w : Nat}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    : ∃ e' u, e' = transportSEvS a b (.evict w) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨a.threads, a.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then a.mem x
          else a.durable x, a.stale, a.starts, a.quot, a.flushing, a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.evict, ?_⟩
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

/-- Transport of the `crash` step across `equivS` (the `crash` case of `sstep_transport`). -/
theorem sstep_transport_crash {img : SImage} {os : Os} {hw : SHw} {a b : SState}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hcrashes : hw.crashes = true)
    : ∃ e' u, e' = transportSEvS a b .crash ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (a.starts + 1)) (os.restartFlags (a.starts + 1)))
          else none, fun x => if os.persistent x then a.durable x else 0,
          a.durable, a.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), a.starts + 1, a.quot, [], [], [], a.hist, [], []⟩ := by
      refine ⟨_, _, rfl, SStep.crash hcrashes, ?_⟩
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

/-- Transport of the `crashWarm` step across `equivS` (the `crashWarm` case of `sstep_transport`). -/
theorem sstep_transport_crashWarm {img : SImage} {os : Os} {hw : SHw} {a b : SState}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hprem : (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false)
    : ∃ e' u, e' = transportSEvS a b .crashWarm ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (a.starts + 1)) (os.restartFlags (a.starts + 1)))
          else none, fun x => if os.persistent x then a.durable x else 0,
          a.durable, a.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), a.starts + 1, a.quot, [], a.mapped, [], a.hist, [], []⟩ := by
      refine ⟨_, _, rfl, SStep.crashWarm hprem, ?_⟩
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

/-- Transport of the `fault` step across `equivS` (the `fault` case of `sstep_transport`). -/
theorem sstep_transport_fault {img : SImage} {os : Os} {hw : SHw} {a b : SState} {loc v : Nat}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hfaults : hw.faults = true ∨ hw.stableHw = false)
    (hv : v < 256)
    : ∃ e' u, e' = transportSEvS a b (.fault loc v) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨a.threads, setByte a.mem loc v, if os.persistent loc then setByte a.durable loc v else a.durable,
          (none, loc / 8 * 8, read64 a.mem (loc / 8 * 8), []) :: a.stale, a.starts, a.quot, a.flushing,
          a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.fault hfaults hv, ?_⟩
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

/-- Transport of the `glitch` step across `equivS` (the `glitch` case of `sstep_transport`). -/
theorem sstep_transport_glitch {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hgl : hw.cpuFaults = true ∨ hw.stableHw = false)
    (hv : v < 2 ^ 64)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.glitch k r v) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = k then some (t.set r v) else a.threads j, a.mem, a.durable,
        a.stale, a.starts, a.quot, a.flushing, a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.glitch hgl hv (by rw [← congrFun hthr _]; exact hk) hdone hblocked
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

theorem sstep_transport_glitchPc {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {r : GReg} {v npc : Nat} {fl : Flags}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hgl : hw.cpuFaults = true ∨ hw.stableHw = false)
    (hv : v < 2 ^ 64)
    (hn : npc < 2 ^ 64)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.glitchPc k r v npc fl) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨fun j => if j = k then some ({ (t.set r v) with rip := npc, flags := fl }) else a.threads j, a.mem, a.durable,
        a.stale, a.starts, a.quot, a.flushing, a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.glitchPc hgl hv hn (by rw [← congrFun hthr _]; exact hk) hdone hblocked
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

/-- Transport of the `spec` step across `equivS` (the `spec` case of `sstep_transport`). -/
theorem sstep_transport_spec {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)}
    (h : equivS a b)
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (htrans : Transient img.code hw (a.sampleOf hw k) a.starts t a.mem sc obs ∨
          (hw.stableHw = false ∧ Transient img.code
            { hw with sampling := true, specBarrier := false, specFollowsCode := false,
                      doit := false, storeBypass := true }
            (a.sampleOf { hw with sampling := true, specBarrier := false, specFollowsCode := false,
                                   doit := false, storeBypass := true } k)
            a.starts t a.mem sc obs))
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.spec k sc obs) ∧ SStep img.code os hw b e' u ∧ equivS u { a with quot := (lastQuot obs).getD a.quot } := by
      refine ⟨_, _, rfl, SStep.spec (by rw [← congrFun hthr _]; exact hk) hdone hblocked
        (match htrans with
          | Or.inl htransL => Or.inl (transient_transportS h (hmem ▸ htransL))
          | Or.inr ⟨hs1, htransp⟩ => Or.inr ⟨hs1,
              transient_transportS (hw := { hw with sampling := true, specBarrier := false,
                                                    specFollowsCode := false, doit := false,
                                                    storeBypass := true }) h (hmem ▸ htransp)⟩)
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

/-- Transport of the `outside` step across `equivS` (the `outside` case of `sstep_transport`). -/
theorem sstep_transport_outside {img : SImage} {os : Os} {hw : SHw} {a b : SState} {party loc v : Nat}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hv : v < 256)
    : ∃ e' u, e' = transportSEvS a b (.outside party loc v) ∧ SStep img.code os hw b e' u ∧ equivS u ⟨a.threads, setByte a.mem loc v, a.durable,
        (none, loc / 8 * 8, read64 a.mem (loc / 8 * 8), []) :: a.stale, a.starts, a.quot, a.flushing,
        a.mapped, a.offer, a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.outside hv, ?_⟩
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
/-- Transport of the `memTrap` step across `equivS` (the `memTrap` case of `sstep_transport`). -/
theorem sstep_transport_memTrap {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread} {o : Mem}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = false)
    (henc : o.encodable = true)
    (hcodeor : (∃ d, img.code t.rip = some (.load d o)) ∨ (∃ r, img.code t.rip = some (.store o r)) ∨
      (∃ r, img.code t.rip = some (.xchg o r)) ∨ (∃ r, img.code t.rip = some (.cmpxchg o r)) ∨
      img.code t.rip = some (.clflush o))
    (hbad : badAddr a (t.addr o))
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.trap k) ∧ SStep img.code os hw b e' u ∧
        equivS u (let dm := drainAll k t.buf a.mem a.stale
         ⟨fun j => (a.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, a.durable,
           dm.2, a.starts, (0, 0), a.flushing, a.mapped, [], a.hist, [], []⟩) := by
      refine ⟨_, _, rfl, SStep.memTrap (by rw [← congrFun hthr _]; exact hk) hdone hblocked henc
        hcodeor (by simpa only [badAddr, hmapped] using hbad) (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x |
              exact congrFun hdur.symm x)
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
          | (rw [← hoffer])



/-- Transport of the `intr` step across `equivS` (the `intr` case of `sstep_transport`). -/
theorem sstep_transport_intr {img : SImage} {os : Os} {hw : SHw} {a b : SState} {k : Nat} {t : Thread}
    (hthr : a.threads = b.threads) (hmem : a.mem = b.mem) (hdur : a.durable = b.durable)
    (hstart : a.starts = b.starts) (hquot : a.quot = b.quot) (hflush : a.flushing = b.flushing)
    (hmapped : a.mapped = b.mapped) (hoffer : a.offer = b.offer) (hhist : a.hist = b.hist)
    (hstopping : a.stopping = b.stopping) (haliases : a.aliases.Perm b.aliases) (hstale : a.stale.Perm b.stale)
    (hk : a.threads k = some t)
    (hdone : t.done = false)
    (hblocked : t.blocked = true)
    (hcode : img.code t.rip = some .syscall)
    (hblocks : os.blocks (t.reg .rax) t.args = true)
    (hsignals : os.signals = true)
    (hstopn : k ∉ a.stopping.map Prod.fst)
    : ∃ e' u, e' = transportSEvS a b (.intr k) ∧ SStep img.code os hw b e' u ∧ equivS u
        ⟨fun j => if j = k then some
          { (((t.set .rax (wordMod - 4)).set .rcx (hw.retAddr (t.rip + 1))).set .r11
              (hw.rflags t.flags)).next with blocked := false } else a.threads j,
          a.mem, a.durable, a.stale, a.starts, a.quot, a.flushing, a.mapped,
          a.offer.erase (k, t.reg .rax), a.hist, a.stopping, a.aliases⟩ := by
      refine ⟨_, _, rfl, SStep.intr (by rw [← congrFun hthr _]; exact hk) hdone hblocked hcode hblocks
        hsignals (by rwa [hstopping] at hstopn), ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first
          | rfl | exact List.Perm.refl _ | exact haliases.symm | exact hthr.symm
          | exact hmem.symm | exact hdur.symm
          | exact hstart.symm | exact hquot.symm
          | exact hflush.symm | exact hmapped.symm
          | exact hoffer.symm | exact hhist.symm | exact hstopping.symm | exact hstale.symm
          | (funext j; rw [hthr] <;> rfl)
          | (funext x; dsimp only [] <;> split <;> first | rfl | exact congrFun hmem.symm x |
              exact congrFun hdur.symm x)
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
          | (rw [← hoffer])



end Gabbro.Core.IdealRun
