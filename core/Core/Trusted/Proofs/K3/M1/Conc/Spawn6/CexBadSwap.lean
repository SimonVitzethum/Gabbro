module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn6.CexBadLeg

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The general adjacent-swap claim for machine B is false (assignment K3-W6b
  r3): swapping the touches of two contexts at one shared timing cell does
  not preserve `execsB`, and the two prefixes are not related by
  `ContinuesUntimed`, hence not by `implB`'s `equiv`. Under hardware whose
  touch at timing state `w` is `w + 1` with timing cell constantly `0`, the
  execution `xSjBad` has context `1`'s touch (value `3`) before context `0`'s
  (value `4`); in any continuation of the swapped prefix the timing state at
  context `1`'s touch is `4`, so its value would be `5`, not `3`. A swap
  lemma over B must therefore preserve the order of cell-setting events at
  each timing cell (in particular it may move ticks, whose durations
  `Ev.untimed` drops, but not two touches at one cell past each other).
-/

/-- The prefix obtained from `evsSjBad` by swapping its last two touches. -/
def evsSjBadSwap : List Ev :=
  [.tick 0 1 false, .touch 0 0 1, .send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 2 false,
   .touch 0 0 2, .spawn 0 1 0, .endCtx 1 shp, .tick 1 3 false, .tick 0 3 false,
   .touch 0 0 4, .touch 1 0 3]

/-- The touch of a context-`1`-shaped thread takes the successor of the timing
    state at its index: the only touch such a thread produces is the touch its
    `stop` owes (`StopTail`), and under the stated hardware its value is the
    timing state plus one at the constant cell `0`. -/
theorem sj_thread1_touch_eq {C : Code} (hInstr : SjInstrTable C) (hentry : C.entry 1 = 11)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (htouch : ∀ w ins t, hw.touch w ins t = w + 1) (tcell : ∀ d, hw.timingCell d = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw 1 t evs → SjBInv1 t →
      ∀ {p : Nat × Ev} {cell w : Nat}, p ∈ evs → p.2 = .touch 1 cell w →
        cell = 0 ∧ w = x.uarchAt p.1 cell + 1 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ p _ _ hp _
    cases hp
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht p cell w hp hpeq
    obtain ⟨-, -, -, -, -, -, -, -, hpc8, -⟩ := ht
    have hstop : ins = .stop := by
      rcases hInstr t.pc ins hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
        first | exact h2 | (rw [hpc8] at h; cases h)
    rw [hstop] at hs
    cases hs
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht p cell w hp hpeq
    obtain ⟨-, -, -, -, -, -, -, -, hpc8, -⟩ := ht
    have hstop : ins = .stop := by
      rcases hInstr t.pc ins hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
        first | exact h2 | (rw [hpc8] at h; cases h)
    rw [hstop] at hem
    cases hem
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht p cell w hp hpeq
    obtain ⟨-, -, -, -, -, -, -, -, -, hownNone⟩ := ht
    rw [hownNone] at hown
    cases hown
  | @touch t pd i evs hown htk _ ih =>
    intro ht p cell w hp hpeq
    obtain ⟨-, -, -, -, -, -, -, -, -, hownNone⟩ := ht
    rw [hownNone] at hown
    cases hown
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht p cell wv hp hpeq
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpeq
    · exact ih ht hp hpeq
  | @stop t i evs dm hown hins hdom htail =>
    intro _ p cell w hp hpeq
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpeq
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm
      · rw [hm] at hpeq
        cases hpeq
      · rw [hm] at hpeq
        cases hpeq
      · have heq := hm.symm.trans hpeq
        cases heq
        exact ⟨tcell dm, by rw [htouch]⟩
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ p cell w hp hpeq
    simp only [List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | rfl | hp
    · cases hpeq
    · rcases htail.1 p hp with ⟨m, hm⟩ | hm | hm
      · rw [hm] at hpeq
        cases hpeq
      · rw [hm] at hpeq
        cases hpeq
      · have heq := hm.symm.trans hpeq
        cases heq
        exact ⟨tcell dm, by rw [htouch]⟩
    · cases hpeq
    · exact ih (sjBInv1_init_gen hentry) hp hpeq
  | @answer t i m evs _ ih =>
    intro ht p cell w hp hpeq
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpeq
    · exact ih ht hp hpeq
  | @crash t i evs _ ih =>
    intro _ p cell w hp hpeq
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases hpeq
    · exact ih (sjBInv1_init_gen hentry) hp hpeq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ p cell w _ _
    rw [hc] at hg
    cases hg

/-- The touch-order prefix and the prefix with its last two touches swapped are
    not related by `ContinuesUntimed` at `p_spawnjoin` under hardware whose
    touch at state `w` is `w + 1`: the swapped prefix has no continuation at
    all, because context `1`'s touch there would have to leave value `5`. -/
theorem sjBad_not_continuesUntimed_touchSwap {M : CodeModel}
    (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = w + 1)
    (htouch : ∀ w ins t, hw.touch w ins t = w + 1) (tcell : ∀ d, hw.timingCell d = 0)
    (hmca : hw.mca = false) (hcpu : hw.cpuFaults = false) :
    ¬ ContinuesUntimed (fun x => ∃ w, M.execsB p_spawnjoin
      { hw with isolated := fun _ => false, wall := w } x) (fun _ => false) none
      evsSjBad evsSjBadSwap := by
  intro hcont
  have hout : ∀ c, (M.decl p_spawnjoin).outside c = false := fun c => pSpawnJoin_declAt.1 c
  have hexec : M.execsB p_spawnjoin { hw with isolated := fun _ => false, wall := hw.wall }
      xSjBad := by
    refine sjBad_execsB hE (fun ins wv v => ?_) (fun wv ins t => ?_) tcell hmca hout
    · show hw.dur ins wv v = wv + 1
      exact hdur ins wv v
    · show hw.touch wv ins t = wv + 1
      exact htouch wv ins t
  obtain ⟨y, hyE, hyStart, -, -⟩ := hcont xSjBad ⟨hw.wall, hexec⟩ (by
    intro i hi
    have hi11 : i < 11 := hi
    interval_cases i <;> rfl)
  obtain ⟨w, hy⟩ := hyE
  have h10 : (y.event 10).map Ev.untimed = some (.touch 1 0 3) :=
    hyStart 10 (by show (10 : Nat) < 11; omega)
  have hyEv10 : y.event 10 = some (.touch 1 0 3) := by
    cases h10ev : y.event 10 with
    | none =>
      rw [h10ev] at h10
      simp only [Option.map_none] at h10
      cases h10
    | some e =>
      rw [h10ev] at h10
      simp only [Option.map_some, Option.some.injEq] at h10
      exact congrArg Option.some (swap_untimed_touch h10)
  have hagree : ∀ i, i < evsSjBadSwap.length →
      ((y.event i).bind Ev.setsCell) = ((evsSjBadSwap[i]?).bind Ev.setsCell) := by
    intro i hi
    have hi11 : i < 11 := hi
    have hs := hyStart i hi
    interval_cases i
    · have hs0 : (y.event 0).map Ev.untimed = some (.tick 0 0 false) := hs
      exact (swap_bind_setsCell_tick hs0).trans rfl
    · have hs1 : (y.event 1).map Ev.untimed = some (.touch 0 0 1) := hs
      exact (swap_bind_setsCell_touch hs1).trans rfl
    · have hs2 : (y.event 2).map Ev.untimed = some (.send 0 ⟨1, 0, 1⟩ 0 false none) := hs
      exact (swap_bind_setsCell_send hs2).trans rfl
    · have hs3 : (y.event 3).map Ev.untimed = some (.tick 0 0 false) := hs
      exact (swap_bind_setsCell_tick hs3).trans rfl
    · have hs4 : (y.event 4).map Ev.untimed = some (.touch 0 0 2) := hs
      exact (swap_bind_setsCell_touch hs4).trans rfl
    · have hs5 : (y.event 5).map Ev.untimed = some (.spawn 0 1 0) := hs
      exact (swap_bind_setsCell_spawn hs5).trans rfl
    · have hs6 : (y.event 6).map Ev.untimed = some (.endCtx 1 shp) := hs
      exact (swap_bind_setsCell_endCtx hs6).trans rfl
    · have hs7 : (y.event 7).map Ev.untimed = some (.tick 1 0 false) := hs
      exact (swap_bind_setsCell_tick hs7).trans rfl
    · have hs8 : (y.event 8).map Ev.untimed = some (.tick 0 0 false) := hs
      exact (swap_bind_setsCell_tick hs8).trans rfl
    · have hs9 : (y.event 9).map Ev.untimed = some (.touch 0 0 4) := hs
      exact (swap_bind_setsCell_touch hs9).trans rfl
    · have hs10 : (y.event 10).map Ev.untimed = some (.touch 1 0 3) := hs
      exact (swap_bind_setsCell_touch hs10).trans rfl
  have huarch10 : y.uarchAt 10 0 = 4 :=
    (swap_uarchAt_eq_take_fold hagree 10 (by show (10 : Nat) ≤ 11; omega)).trans rfl
  obtain ⟨hexecY, -, -, -, -, -⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexecY
  obtain ⟨evs1, hevOf, hcInfo⟩ := hctxs 1
  have hmem : (10, .touch 1 0 3) ∈ evs1 :=
    hevOf.1 10 (.touch 1 0 3) hyEv10 (Or.inl ⟨rfl, rfl⟩)
  have hth1 : Thread y (M.code p_spawnjoin)
      { hw with isolated := fun _ => false, wall := w } 1
      (TCtl.init (M.code p_spawnjoin) 1) evs1 := (hcInfo.1 (hout 1)).1
  have hcpuY : ({ hw with isolated := fun _ => false, wall := w } : Hw).cpuFaults = false :=
    hcpu
  have htouchY : ∀ w' ins t,
      ({ hw with isolated := fun _ => false, wall := w } : Hw).touch w' ins t = w' + 1 :=
    htouch
  have tcellY : ∀ d, ({ hw with isolated := fun _ => false, wall := w } : Hw).timingCell d = 0 :=
    tcell
  obtain ⟨-, hw_eq⟩ := sj_thread1_touch_eq (sjInstrTable_spawnjoin hE) (sjEntry_spawnjoin hE).2
    hcpuY htouchY tcellY hth1 (sjBInv1_init_gen (sjEntry_spawnjoin hE).2) hmem rfl
  rw [huarch10] at hw_eq
  omega

/-- The literal touch-swapped execution is not an execution of B either: at
    its last event the timing state is `4`, so context `1`'s touch there
    would have to leave `5`, not the `3` the swapped list carries. -/
theorem sjBadSwap_not_execsB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (htouch : ∀ w ins t, hw.touch w ins t = w + 1)
    (tcell : ∀ d, hw.timingCell d = 0) (hcpu : hw.cpuFaults = false) :
    ¬ M.execsB p_spawnjoin hw (Execution.ofList evsSjBadSwap (domainsOfText p_spawnjoin)
      (durableOfText p_spawnjoin)) := by
  intro hy
  obtain ⟨hexecY, -, -, -, -, -⟩ := hy
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexecY
  obtain ⟨evs1, hevOf, hcInfo⟩ := hctxs 1
  have hout : ∀ c, (M.decl p_spawnjoin).outside c = false := fun c => pSpawnJoin_declAt.1 c
  have hyEv10 : (Execution.ofList evsSjBadSwap (domainsOfText p_spawnjoin)
      (durableOfText p_spawnjoin)).event 10 = some (.touch 1 0 3) := rfl
  have hmem : (10, .touch 1 0 3) ∈ evs1 :=
    hevOf.1 10 (.touch 1 0 3) hyEv10 (Or.inl ⟨rfl, rfl⟩)
  have hth1 : Thread (Execution.ofList evsSjBadSwap (domainsOfText p_spawnjoin)
        (durableOfText p_spawnjoin)) (M.code p_spawnjoin) hw 1
      (TCtl.init (M.code p_spawnjoin) 1) evs1 := (hcInfo.1 (hout 1)).1
  obtain ⟨-, hw_eq⟩ := sj_thread1_touch_eq (sjInstrTable_spawnjoin hE) (sjEntry_spawnjoin hE).2
    hcpu htouch tcell hth1 (sjBInv1_init_gen (sjEntry_spawnjoin hE).2) hmem rfl
  have huarch10 : (Execution.ofList evsSjBadSwap (domainsOfText p_spawnjoin)
      (durableOfText p_spawnjoin)).uarchAt 10 0 = 4 :=
    (swap_uarchAt_eq_take_fold (cell := 0) (l := evsSjBadSwap) (fun i _ => rfl) 10
      (by show (10 : Nat) ≤ 11; omega)).trans rfl
  rw [huarch10] at hw_eq
  omega

/-- Hence the touch-order prefix and its touch-swapped prefix are not
    equivalent states of `implB` at `p_spawnjoin`: the `ContinuesUntimed`
    component of `equiv` fails. -/
theorem sjBad_not_equiv_touchSwap {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = w + 1)
    (htouch : ∀ w ins t, hw.touch w ins t = w + 1) (tcell : ∀ d, hw.timingCell d = 0)
    (hmca : hw.mca = false) (hcpu : hw.cpuFaults = false) :
    ¬ (implB (M.code p_spawnjoin) (fun x => ∃ w, M.execsB p_spawnjoin
        { hw with isolated := fun _ => false, wall := w } x)
      (M.decl p_spawnjoin).outside (durableOfText p_spawnjoin)).equiv
      evsSjBad evsSjBadSwap := by
  intro heq
  obtain ⟨-, -, hcont, -⟩ := heq
  have hout : (M.decl p_spawnjoin).outside = fun _ => false :=
    funext fun c => pSpawnJoin_declAt.1 c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdurable⟩ :=
    pSpawnJoin_declAt
  rw [hout, hdurable] at hcont
  exact sjBad_not_continuesUntimed_touchSwap hE hdur htouch tcell hmca hcpu hcont

end Gabbro.Core.Goal.M1
