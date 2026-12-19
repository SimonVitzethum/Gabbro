module

public import Core.Trusted.Proofs.AB.Runtime.Mca
public import Core.Trusted.Proofs.AB.Run.Between

/-
  Every run of A that keeps A's guarantees, crashes included, read as events, is an execution of B of the same
  code under the same hardware choice: the reading is well formed (`reading_wf`), satisfies B's runtime
  (`reading_runtime`), every context of the program follows its code from its entry and again from its entry
  after every crash (`sim_run`) and acts only after its spawn, and every outside party only receives answers and
  writes as B allows.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- An outside party never ends: only a context of the program stops. -/
theorem outside_not_ended {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = true) (n : Nat) (hn : n ≤ run.length) :
    ((State.empty dom dR).after (run.take n)).ended c = false := by
  cases he : ((State.empty dom dR).after (run.take n)).ended c with
  | false => rfl
  | true =>
    obtain ⟨k, hk, hrk, _⟩ :=
      ended_origin dom run c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) n hn he
    have hkl : k < run.length := by omega
    rcases hrk with hrk | ⟨c₀, hrk⟩
    · have ho := allSteps_at hR.origin hkl
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at ho
      rcases ho with ⟨c', _, _, hout, hctx, _⟩ | ho | ⟨hTk, _⟩
      · have hcc : c = c' := hctx
        rw [← hcc, hc] at hout
        cases hout
      · exact (ho : False).elim
      · cases hTk
    · have hcf := allSteps_at hR.guar.confinement hkl
      rw [List.getElem?_eq_getElem hkl] at hrk
      rw [Option.some.inj hrk] at hcf
      change ((State.empty dom dR).after (run.take k)).spawner c = some c₀ at hcf
      obtain ⟨s, d, hsk, hrs, _⟩ := spawner_origin dom run c₀ c (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) k (Nat.le_of_lt hkl) hcf
      have hsl : s < run.length := by omega
      have hoc := allSteps_at hR.guar.outsideCleared hsl
      rw [List.getElem?_eq_getElem hsl] at hrs
      rw [Option.some.inj hrs] at hoc
      have hoc' : decl.outside c = false := hoc
      rw [hc] at hoc'
      cases hoc'

/-- The step at an index of an event of the reading has the context of the event. -/
theorem reading_step_ctx {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {e : Ev} (hk : k < run.length)
    (he : e = readStep ((State.empty dom dR).after (run.take k)) (readRun (State.empty dom dR) [] (run.take k)) run[k]) :
    run[k].ctx = e.ctx := by
  rw [he, readStep_ctx (allSteps_at hR.guar.faithful hk)]

/-- Two events a context follows, in index order, are ordered by happens-before. -/
theorem hb_of_mine {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} {p q : Nat × Ev} (hpq : p.1 < q.1)
    (hp : (readX dom dR run).event p.1 = some p.2) (hpm : Mine c p.2)
    (hq : (readX dom dR run).event q.1 = some q.2) (hqm : Mine c q.2) : Hb (readX dom dR run) p.1 q.1 := by
  have hp' : (readRun (State.empty dom dR) [] run)[p.1]? = some p.2 := hp
  have hq' : (readRun (State.empty dom dR) [] run)[q.1]? = some q.2 := hq
  rcases mine_iff.mp hqm with hqc | hqc
  · rcases mine_iff.mp hpm with hpc | hpc
    · exact hb_to_mine hpq hp' hpc hq' hqm
    · rw [hpc] at hp'
      exact hb_from_crash hpq hp' (by rw [hq']; rfl)
  · rw [hqc] at hq'
    exact hb_to_crash hpq (by rw [hp']; rfl) hq'

/-- A function update at a point takes the new value there and the old value elsewhere. -/
theorem upd_cases {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) (x : α) :
    upd f a b x = b ∨ upd f a b x = f x := by
  unfold upd
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An instruction step from a control whose registers are below `2 ^ 64` reaches such a control:
every register write masks to 64 bits. -/
theorem exec_reg_lt {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {ins : Instr} {r : Option Step} {l' : Ctl} (hx : Exec hw s c l d tl ins r l')
    (h : ∀ q, l.reg q < 2 ^ 64) (hword : ∀ x, s.word x < 2 ^ 64) : ∀ q, l'.reg q < 2 ^ 64 := by
  cases hx <;> intro q <;> have hq := h q <;>
    (try simp only [Ctl.set, Ctl.setRel, Ctl.next, Ctl.branched, Ctl.withCap, Ctl.withCapLab,
      Ctl.cleared, upd]) <;> (try split) <;> first | omega | exact hword _

/-- An instruction step from a state whose words and durable contents are below `2 ^ 64`, with
registers below `2 ^ 64`, writes no word or durable word at or above `2 ^ 64`: the only word
write takes a register value, and the only durable write copies a word. -/
theorem exec_state_lt {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {ins : Instr} {r : Option Step} {l' : Ctl} (hx : Exec hw s c l d tl ins r l')
    (hword : ∀ x, s.word x < 2 ^ 64) (hdurable : ∀ x, s.durable x < 2 ^ 64)
    (hreg : ∀ q, l.reg q < 2 ^ 64) :
    (∀ x, (applyOpt s r).word x < 2 ^ 64) ∧ ∀ x, (applyOpt s r).durable x < 2 ^ 64 := by
  cases hx <;> constructor <;> intro x <;> have hw1 := hword x <;> have hd1 := hdurable x <;>
    (try simp only [applyOpt, Step.apply]) <;> (try split) <;>
    first | exact hw1 | exact hd1 | exact hword _ | exact hdurable _ | exact hreg _ | omega |
      (rcases upd_cases _ _ _ x with h | h <;> rw [h] <;>
        first | exact hw1 | exact hd1 | exact hword _ | exact hdurable _ | exact hreg _ | omega)

/-- One code step keeps registers, words, durable contents and queued device values below
`2 ^ 64`, unless it emits a restore or an undeclared write (both excluded): register writes mask
to 64 bits, word writes take a register value, a device value the outside step bounds, a queued
device value, or the durable contents on a crash, and the other steps leave them alone. -/
theorem cstep_bounds {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv}
    (hst : CStep code decl hw u e t)
    (hreg : ∀ c r, (u.ctl c).reg r < 2 ^ 64) (hword : ∀ l, u.ref.word l < 2 ^ 64)
    (hdurable : ∀ l, u.ref.durable l < 2 ^ 64)
    (hpend : ∀ p ∈ u.ref.devPending, p.2.value < 2 ^ 64)
    (hres : ∀ snap : Snap, .restore snap ∉ CEv.emit e)
    (huw : ∀ l v, .undWrite l v ∉ CEv.emit e) :
    (∀ c r, (t.ctl c).reg r < 2 ^ 64) ∧ (∀ l, t.ref.word l < 2 ^ 64) ∧
      (∀ l, t.ref.durable l < 2 ^ 64) ∧ ∀ p ∈ t.ref.devPending, p.2.value < 2 ^ 64 := by
  cases hst with
  | @act c ins ro l _ _ _ _ _ hx =>
    refine ⟨fun c' q => ?_, (exec_state_lt hx hword hdurable (fun q => hreg c q)).1,
      (exec_state_lt hx hword hdurable (fun q => hreg c q)).2, fun p hp => ?_⟩
    · by_cases hcc : c' = c
      · simp only [upd, if_pos hcc]
        exact exec_reg_lt hx (fun q => hreg c q) hword q
      · simp only [upd, if_neg hcc]
        exact hreg c' q
    · cases hx <;> simp only [applyOpt, Step.apply] at hp <;> exact hpend p hp
  | spec => exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | noise => exact ⟨hreg, fun x => hword x, fun x => hdurable x, hpend⟩
  | @env r' ho =>
    cases r' with
    | undWrite l v =>
      exact absurd (by simp [CEv.emit]) (huw l v)
    | devWrite c0 via ev =>
      refine ⟨hreg, fun x => hword x, fun x => hdurable x, fun p hp => ?_⟩
      simp only [Step.apply, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ho.2.2.2.2.2.2.2.2
      · exact hpend p hp
    | crash =>
      refine ⟨fun c r => by show (0 : Nat) < 2 ^ 64; omega, fun x => hdurable x,
        fun x => hdurable x, fun p hp => by simp [Step.apply] at hp⟩
    | fault l v =>
      refine ⟨hreg, fun x => ?_, fun x => ?_, hpend⟩
      · by_cases hxx : x = l
        · subst hxx
          simp only [Step.apply, upd, if_pos rfl]
          exact ho.2
        · simp only [Step.apply, upd, if_neg hxx]
          exact hword x
      · by_cases hxx : x = l
        · subst hxx
          simp only [Step.apply, upd, if_pos rfl]
          exact ho.2
        · simp only [Step.apply, upd, if_neg hxx]
          exact hdurable x
    | drainDev ll =>
      refine ⟨hreg, fun x => ?_, fun x => hdurable x, fun p hp => ?_⟩
      · by_cases hxx : x = ll
        · simp only [Step.apply, if_pos hxx]
          cases hfind : u.ref.devPending.find? (fun p => p.2.loc = ll) with
          | none => exact hword x
          | some p =>
            exact hpend p (by
              have hgen : ∀ (l : List (Ctx × Event)),
                  (l.find? (fun p => p.2.loc = ll)) = some p → p ∈ l := by
                intro l
                induction l with
                | nil =>
                  intro h
                  simp at h
                | cons a l ih =>
                  intro h
                  simp only [List.find?_cons] at h
                  split at h
                  · next hpa =>
                    have hpa2 : p = a := Option.some.inj h.symm
                    subst hpa2
                    exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih h)
              exact hgen _ hfind)
        · simp only [Step.apply, if_neg hxx]
          exact hword x
      · simp only [Step.apply, List.mem_filter] at hp
        exact hpend p hp.1
    | restore snap =>
      exact absurd (by simp [CEv.emit]) (hres snap)
    | access c0 via ev a dur =>
      refine ⟨hreg, fun x => ?_, fun x => hdurable x, hpend⟩
      by_cases hw : ev.kind.writes = true
      · by_cases hxx : x = ev.loc
        · subst hxx
          simp only [Step.apply, hw, ↓reduceIte]
          have hupd : upd u.ref.word ev.loc ev.value ev.loc = ev.value := by
            unfold upd
            rw [if_pos rfl]
          rw [hupd]
          exact ho.2.2.2.2.2.2.2.2.2.2.1
        · simp only [Step.apply, hw, ↓reduceIte]
          have hupd : upd u.ref.word ev.loc ev.value x = u.ref.word x := by
            unfold upd
            rw [if_neg hxx]
          rw [hupd]
          exact hword x
      · simp only [Step.apply, hw, ↓reduceIte]
        exact hword x
    | _ => exact ⟨by
        intro c r
        exact hreg c r, fun x => by
        have hx2 := hword x
        have hx3 := hdurable x
        simp only [Step.apply]
        (try unfold upd)
        (try split) <;> first | exact hx2 | exact hx3 | exact hword _ | exact hdurable _ | omega,
        fun x => by
        have hx2 := hword x
        have hx3 := hdurable x
        simp only [Step.apply]
        (try unfold upd)
        (try split) <;> first | exact hx2 | exact hx3 | exact hword _ | exact hdurable _ | omega,
        fun p hp => by
        simp only [Step.apply] at hp
        exact hpend p hp⟩
  | glitch hfin hcpu hout hstart hend =>
    rename_i c0 r0 v0 cap0
    refine ⟨fun c' q => by
      have hq := hreg c' q
      have hq0 := hreg c0 q
      by_cases hcc : c' = c0
      · simp only [upd, if_pos hcc]
        show upd (u.ctl c0).reg r0 (v0 % 2 ^ 64) q < 2 ^ 64
        rcases upd_cases _ _ _ q with h | h <;> rw [h] <;> omega
      · unfold upd
        simp only []
        rw [if_neg hcc]
        exact hq, fun x => hword x, fun x => hdurable x, hpend⟩
  | undSet hfin hno hout hstart hend hv hn hreg' =>
    rename_i c0 r0 v0 cap0 npc0
    refine ⟨fun c' q => by
      have hq := hreg c' q
      have hq0 := hreg c0 q
      by_cases hcc : c' = c0
      · simp only [upd, if_pos hcc]
        show upd (u.ctl c0).reg r0 (v0 % 2 ^ 64) q < 2 ^ 64
        rcases upd_cases _ _ _ q with h | h <;> rw [h] <;> omega
      · unfold upd
        simp only []
        rw [if_neg hcc]
        exact hq, fun x => hword x, fun x => hdurable x, hpend⟩
  | restore =>
    rename_i hno0 snap0
    exact absurd (List.mem_singleton.mpr rfl) (hres snap0)

/-- A fault in the reading comes from a fault of the memory, which only hardware with faults makes. -/
theorem reading_faults {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l v, (readX dom dR run).event i = some (.fault l v) → hw.faults = true := by
  intro i l v hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | fault l' v' =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, _, hnf⟩ | ho | ⟨hTk, _⟩
    · exact absurd rfl (hnf l' v')
    · exact ho.1
    · cases hTk
  | _ => rw [hr] at he; cases he

/-- A crash in the reading comes from a crash of the machine, which only hardware or a host that may stop
    it makes. -/
theorem reading_crashes {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i, (readX dom dR run).event i = some .crash → hw.crashes = true := by
  intro i hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | crash =>
    rw [hr] at ho
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨hTk, _⟩
    · exact hp.elim
    · exact ho
    · cases hTk
  | _ => rw [hr] at he; cases he

/-- A touch of the outside in the reading touches a timing cell the outside shares. -/
theorem reading_noise {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i cell w, (readX dom dR run).event i = some (.noise cell w) → hw.outsideTouches cell = true := by
  intro i cell w hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | noise cell' w' =>
    rw [hr] at ho he
    have hc : cell' = cell := by cases he; rfl
    subst hc
    rcases ho with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨_, _, hn⟩
    · exact hp.elim
    · exact ho.elim
    · exact hn.2 cell' w' rfl
  | _ => rw [hr] at he; cases he

/-- A write-back of the cache in the reading comes from hardware that may crash. -/
theorem reading_writeBack {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.writeBack l) → hw.crashes = true := by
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

/-- A device drain in the reading comes from incoherent DMA hardware. -/
theorem reading_drainDev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (horig : AllSteps (State.empty dom dR) run (Origin decl hw)) :
    ∀ i l, (readX dom dR run).event i = some (.drainDev l) → hw.dmaCoherent = false := by
  intro i l hi
  obtain ⟨hk, he⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  have ho := allSteps_at horig hk
  cases hr : run[i] with
  | drainDev l' =>
    rw [hr] at ho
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
    ∀ n, n ≤ run.length → ∀ r c cap, r < n → run[r]? = some (.revoke c cap) →
      (cap.loc, cap.gen) ∈ (s₀.after (run.take n)).revoked := by
  intro n
  induction n with
  | zero => intro _ r c cap hr; omega
  | succ n ih =>
    intro hn r c cap hr hrr
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl]
    rcases Nat.lt_or_ge r n with h | h
    · exact revoked_apply _ run[n] (ih (by omega) r c cap h hrr)
        (fun snap heq => hres snap (List.mem_of_getElem? (by
          rw [List.getElem?_eq_getElem (show n < run.length by omega), heq])))
    · have hrn : r = n := by omega
      subst hrn
      rw [List.getElem?_eq_getElem hnl] at hrr
      rw [Option.some.inj hrr]
      exact List.mem_cons_self ..

/-- A context forced out stays forced out until a crash. -/
theorem forced_stays (dom : Ctx → Domain) (run : Run) (c : Ctx) {a : Nat}
    (h : c ∈ ((State.empty dom dR).after (run.take a)).forced)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ d, a + d ≤ run.length → (∀ m, a ≤ m → m < a + d → run[m]? ≠ some .crash) →
      c ∈ ((State.empty dom dR).after (run.take (a + d))).forced := by
  intro d
  induction d with
  | zero => exact fun _ _ => h
  | succ d ih =>
    intro hd hnc
    have hk : a + d < run.length := by omega
    have hp := ih (by omega) (fun m h1 h2 => hnc m h1 (by omega))
    rw [show a + (d + 1) = a + d + 1 by omega, after_succ _ run hk]
    have hnr : run[a + d] ≠ .crash := fun he => hnc (a + d) (by omega) (by omega)
      (by rw [List.getElem?_eq_getElem hk, he])
    generalize hrgen : run[a + d] = r at hnr
    cases r with
    | preempt c₀ c' => exact List.mem_cons_of_mem _ hp
    | crash => exact absurd rfl hnr
    | restore snap =>
      exact (hres snap (List.mem_of_getElem? (by
        rw [List.getElem?_eq_getElem hk, hrgen]))).elim
    | _ => exact hp

/-- After a forced exit of a context of the program, the reading has nothing of that context before the next
    crash but answers: A forces it out by ending it, and an ended context does not act, and a context forced
    out has no tick, touch or transient run either. -/
theorem reading_preempted {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {c : Ctx} (hc : decl.outside c = false) :
    ∀ j c₀ hs, (readX dom dR run).event j = some (.preempt c₀ c hs) →
      ∀ p ∈ evsFrom (readX dom dR run) c 0, j < p.1 →
        (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧ (readX dom dR run).event k = some .crash := by
  intro j c₀ hs hj p hp hjp
  have hdom := hR.wf.domain
  obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
  rcases mine_iff.mp hpm with hpc | hpcr
  rotate_left
  · exact Or.inr (Or.inl hpcr)
  by_cases hcr : ∃ k, j < k ∧ k < p.1 ∧ (readX dom dR run).event k = some .crash
  · exact Or.inr (Or.inr hcr)
  obtain ⟨hjl, hjs⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hrj : run[j] = .preempt c₀ c := by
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
      exact (hcr ⟨k, by omega, by omega, (crash_reading (dR := dR) (dom := dom)).mp h3⟩).elim
  have hstayF : c ∈ ((State.empty dom dR).after (run.take p.1)).forced := by
    have := forced_stays dom run c hinF (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)
      (p.1 - (j + 1)) (by omega) (fun m h1 h2 hm =>
      hcr ⟨m, by omega, by omega, (crash_reading (dR := dR) (dom := dom)).mp hm⟩)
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
    | flushDev o loc gen =>
      rw [hr] at ho hctx
      have h1 : decl.outside o = true := ho
      rw [show o = c from hctx, hc] at h1
      cases h1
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
    | restore snap =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | _ =>
      rw [hr] at ho
      exact (ho : False).elim
  · exfalso
    cases hr : run[p.1] with
    | tick c' d =>
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | touch c' cl w =>
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | spec c' pc n cl w =>
      rw [hr] at hctx hTf
      exact hTf c' rfl (by rw [show c' = c from hctx]; exact hstayF)
    | noise cl w =>
      rw [hr] at hep
      have h2 := hpc.2
      rw [hep] at h2
      cases h2
    | _ =>
      rw [hr] at hTk
      cases hTk

/-- A device translation cache entry still present after the first `n` steps was seeded by the
revocation at its index (whose cell it names), and no flush of its window came since. -/
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ (l : Loc) (g sz : Nat),
      (l, g, sz) ∈ ((State.empty dom dR).after (run.take n)).devCache →
      ∃ (r : Nat) (hrlen : r < run.length) (c' : Ctx) (via' : Cap) (cell : Cell), r < n ∧ run[r] = .revoke c' via' ∧ via'.loc = l ∧
        via'.gen = g ∧
        (((State.empty dom dR).after (run.take r)).cells l) = some cell ∧ cell.gen = g ∧
        cell.size = sz ∧
        ∀ f cf, r < f → f < n → ∀ (hf : f < run.length), run[f] ≠ .flushDev cf l g := by
  intro n
  induction n with
  | zero =>
    intro _ l g sz h
    cases h
  | succ n ih =>
    intro hn l g sz h
    have hnl : n < run.length := by omega
    rw [after_succ _ run hnl] at h
    revert h
    generalize hgenx : run[n] = st
    intro h
    cases st with
    | revoke c' via' =>
      cases hcell : ((State.empty dom dR).after (run.take n)).cells via'.loc with
      | none =>
        change (l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
          | some cell => if cell.gen = via'.gen then
              (via'.loc, via'.gen, cell.size) :: ((State.empty dom dR).after (run.take n)).devCache
            else ((State.empty dom dR).after (run.take n)).devCache
          | none => ((State.empty dom dR).after (run.take n)).devCache) at h
        rw [hcell] at h
        obtain ⟨r, hrlen, c0, via0, cell, hr, hstep, hloc, hgen, hcell0, hgen0, hsz0, hfree⟩ :=
          ih (by omega) l g sz h
        refine ⟨r, hrlen, c0, via0, cell, by omega, hstep, hloc, hgen, hcell0, hgen0, hsz0, ?_⟩
        intro f cf hf1 hf2 _ hcon
        by_cases hf3 : f < n
        · exact hfree f cf hf1 hf3 (by omega) hcon
        · have hfn : f = n := by omega
          subst hfn
          rw [hgenx] at hcon
          cases hcon
      | some cell =>
        by_cases hgen : cell.gen = via'.gen
        · change (l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                (via'.loc, via'.gen, cell.size) :: ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          rcases List.mem_cons.mp h with hhead | htail
          · cases hhead
            exact ⟨n, by omega, c', via', cell, Nat.lt_succ_self n, hgenx, rfl, rfl, hcell, hgen, rfl,
              fun f cf hf1 hf2 _ _ => by omega⟩
          · obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
              ih (by omega) l g sz htail
            refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
            intro f cf hf1 hf2 _ hcon
            by_cases hf3 : f < n
            · exact hfree f cf hf1 hf3 (by omega) hcon
            · have hfn : f = n := by omega
              subst hfn
              rw [hgenx] at hcon
              cases hcon
        · change (l, g, sz) ∈ (match ((State.empty dom dR).after (run.take n)).cells via'.loc with
            | some cell => if cell.gen = via'.gen then
                (via'.loc, via'.gen, cell.size) :: ((State.empty dom dR).after (run.take n)).devCache
              else ((State.empty dom dR).after (run.take n)).devCache
            | none => ((State.empty dom dR).after (run.take n)).devCache) at h
          rw [hcell] at h
          simp only [hgen, ↓reduceIte] at h
          obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
            ih (by omega) l g sz h
          refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
          intro f cf hf1 hf2 _ hcon
          by_cases hf3 : f < n
          · exact hfree f cf hf1 hf3 (by omega) hcon
          · have hfn : f = n := by omega
            subst hfn
            rw [hgenx] at hcon
            cases hcon
    | flushDev cf' loc' gen' =>
      change (l, g, sz) ∈ (((State.empty dom dR).after (run.take n)).devCache.filter
        (fun e => !(e.1 = loc' ∧ e.2.1 = gen'))) at h
      rw [List.mem_filter] at h
      obtain ⟨hmem, hne⟩ := h
      obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
        ih (by omega) l g sz hmem
      refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
      intro f cf hf1 hf2 _ hcon
      by_cases hf3 : f < n
      · exact hfree f cf hf1 hf3 (by omega) hcon
      · have hfn : f = n := by omega
        subst hfn
        rw [hgenx] at hcon
        cases hcon
        have hcontra := hne
        simp only [Bool.not_eq_true, decide_eq_false_iff_not] at hcontra
        have hcontra' : Bool.false = true := hcontra
        cases hcontra'
    | crash =>
      change (l, g, sz) ∈ ([] : List (Loc × Nat × Nat)) at h
      cases h
    | restore snap =>
      exact absurd (List.mem_of_getElem? (hgenx ▸ List.getElem?_eq_getElem hnl)) (hres snap)
    | _ =>
      obtain ⟨r, hrlen, c0, via0, cell0, hr, hstep, hloc, hgen0, hcell0, hgen00, hsz0, hfree⟩ :=
        ih (by omega) l g sz h
      refine ⟨r, hrlen, c0, via0, cell0, by omega, hstep, hloc, hgen0, hcell0, hgen00, hsz0, ?_⟩
      intro f cf hf1 hf2 _ hcon
      by_cases hf3 : f < n
      · exact hfree f cf hf1 hf3 (by omega) hcon
      · have hfn : f = n := by omega
        subst hfn
        rw [hgenx] at hcon
        cases hcon

end Gabbro.Core.AB
