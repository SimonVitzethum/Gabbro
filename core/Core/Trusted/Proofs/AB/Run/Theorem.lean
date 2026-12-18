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
    obtain ⟨k, hk, hrk, _⟩ := ended_origin dom run c n hn he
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
      obtain ⟨s, d, hsk, hrs, _⟩ := spawner_origin dom run c₀ c k (Nat.le_of_lt hkl) hcf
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
theorem revoked_apply (s : State) (r : Step) {p : Loc × Nat} (h : p ∈ s.revoked) :
    p ∈ (Step.apply s r).revoked := by
  cases r with
  | revoke c via => exact List.mem_cons_of_mem _ h
  | _ => exact h

/-- A cell revoked before step `n` stays among the revoked cells. -/
theorem revoked_kept (s₀ : State) (run : Run) :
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
    · have hrn : r = n := by omega
      subst hrn
      rw [List.getElem?_eq_getElem hnl] at hrr
      rw [Option.some.inj hrr]
      exact List.mem_cons_self ..

/-- A context forced out stays forced out until a crash. -/
theorem forced_stays (dom : Ctx → Domain) (run : Run) (c : Ctx) {a : Nat}
    (h : c ∈ ((State.empty dom dR).after (run.take a)).forced) :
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
    generalize run[a + d] = r at hnr
    cases r with
    | preempt c₀ c' => exact List.mem_cons_of_mem _ hp
    | crash => exact absurd rfl hnr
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
      obtain ⟨k, h1, h2, h3⟩ := crash_between_of_ended hin (p.1 - (j + 1)) (by omega)
        (by rw [show j + 1 + (p.1 - (j + 1)) = p.1 by omega]; exact he)
      exact (hcr ⟨k, by omega, by omega, (crash_reading (dR := dR) (dom := dom)).mp h3⟩).elim
  have hstayF : c ∈ ((State.empty dom dR).after (run.take p.1)).forced := by
    have := forced_stays dom run c hinF (p.1 - (j + 1)) (by omega) (fun m h1 h2 hm =>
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
theorem devCache_mem_revoke {dom : Ctx → Domain} {run : Run} :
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

theorem readX_executionOf {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain}
    {es : List (Option CEv)} {u : CSys} (hreach : ReachesBy (CStep code decl hw) (codeInit code dom dR) es u)
    (hg : RunGuarantees decl (State.empty dom dR) (emitted CEv.emit es) hw)
    (hconf : Gabbro.Core.Axiomatic.Confined (readX dom dR (emitted CEv.emit es)))
    (hsh : SharesConfined (readX dom dR (emitted CEv.emit es))) :
    ExecutionOf code hw decl.outside decl.device dom
      (Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR) := by
  have horig := (reaches_origin hreach (fun _ h => absurd h List.not_mem_nil)).2
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) := ⟨horig, hg⟩
  have hdom := hR.wf.domain
  refine ⟨hR.wf, rfl, reading_runtime horig hg, reading_faults horig, reading_crashes horig,
    fun _ => reading_mca decl.outside (reading_hb_forward horig hg), reading_noise horig, reading_writeBack horig,
    reading_drainDev horig, reading_devWrite horig,
    fun c => ⟨evsFrom (readX dom dR (emitted CEv.emit es)) c 0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · exact fun i e he hc => (mem_evsFrom hdom _ 0 rfl (i, e)).mpr ⟨Nat.zero_le _, he, mine_iff.mpr hc⟩
  · exact fun p hp => have h := (mem_evsFrom hdom _ 0 rfl p).mp hp; ⟨h.2.1, mine_iff.mp h.2.2⟩
  · refine (evsFrom_sorted _ c _ 0 rfl).1.imp_of_mem (fun {a b} ha hb hab => ?_)
    obtain ⟨_, ha2, ha3⟩ := (mem_evsFrom hdom _ 0 rfl a).mp ha
    obtain ⟨_, hb2, hb3⟩ := (mem_evsFrom hdom _ 0 rfl b).mp hb
    exact hb_of_mine hR hab ha2 ha3 hb2 hb3
  · intro hc
    refine ⟨sim_run hR c hc _ es u hreach 0 (Nat.zero_le _) rfl rfl (simInv_init code hw dom _ c)
      (timeInv_init code dom _), ?_, reading_preempted hR hc, reading_between hreach hR hc⟩
    intro hc0 p hp hpnc
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    have hpc : p.2.ctx = c := by
      rcases mine_iff.mp hpm with h | h
      · exact h.1
      · exact absurd h hpnc
    obtain ⟨hpl, hep⟩ := reading_at hpe
    have hctx : (emitted CEv.emit es)[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc
    have hnc : (emitted CEv.emit es)[p.1] ≠ .crash := by
      intro hcr
      rw [hcr] at hep
      exact hpnc hep
    have ho := origin_ctx (allSteps_at horig hpl) hnc (fun h => hc0 (by rw [← hctx]; exact h))
    rw [hctx, hc] at ho
    have hstarted : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).started c = true := by
      rcases ho with h | h
      · exact h
      · cases h
    obtain ⟨k, c0, d, hkp, hrk, hnk⟩ := started_origin dom _ c hc0 p.1 (Nat.le_of_lt hpl) hstarted
    have hek := reading_at_step (s₀ := State.empty dom dR) hrk
    have hof : p.2.ofHw = false := by
      rcases mine_iff.mp hpm with ⟨_, hof⟩ | hcr
      · exact hof
      · exact (hpnc hcr).elim
    refine ⟨k, c0, d, hek, Hb.sw (Or.inr (Or.inr (Or.inl ⟨c0, c, d, p.2, hkp, hek, hpe, hpc, hof⟩))), ?_⟩
    rintro ⟨m, hm, h1, h2⟩
    have hkm := hR.hb _ _ h1
    have hmp := hR.hb _ _ h2
    have hml : m < (emitted CEv.emit es).length := by omega
    obtain ⟨_, hme⟩ := reading_at hm
    exact hnk m hkm hmp (by rw [List.getElem?_eq_getElem hml, readStep_crash_inv hme.symm])
  · intro hc p hp
    obtain ⟨_, hpe, hpm⟩ := (mem_evsFrom hdom _ 0 rfl p).mp hp
    rcases mine_iff.mp hpm with hpc | hpcr
    rotate_left
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpcr)))
    obtain ⟨hpl, hep⟩ := reading_at hpe
    have hctx : (emitted CEv.emit es)[p.1].ctx = c := by rw [reading_step_ctx hR hpl hep]; exact hpc.1
    have ho := allSteps_at horig hpl
    rcases ho with ⟨c', _, _, hout, hc', _⟩ | ho | ⟨hTk, hTb⟩
    · rw [hctx] at hc'
      rw [← hc', hc] at hout
      cases hout
    · cases hr : (emitted CEv.emit es)[p.1] with
      | recv c'' m =>
        left
        rw [hr] at hctx hep
        have hcc : c'' = c := hctx
        subst hcc
        exact ⟨toMessage m, hep⟩
      | access o cap ev a dur =>
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨_, _, hconf, _, hkind, horder, hrf, hlab, ha, hdur, _, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        subst ha
        subst hdur
        refine ⟨_, _, hep, hkind, horder, hlab, fun hconfc => ?_⟩
        obtain ⟨hheld, hwr, hrev⟩ := hconf hconfc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) o cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        refine ⟨holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
          hg' hgive hnone, hwr, ?_, ?_⟩
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · left
            intro r c' h' hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
              (by rw [List.getElem?_eq_getElem (by omega), hr0])
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = cap.loc := hb
            have hgg : cap0.gen = cap.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · right
            obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cap.gen sz hcache
            refine ⟨hflush, r, c', toHandle via', hrlt, ?_, ?_, ?_, ?_⟩
            · exact reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                  (congrArg some hrevstep))
            · exact hloc'
            · exact hgen'
            · intro f hf1 hf2 hcon
              obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
              cases hrf : (emitted CEv.emit es)[f] with
              | flushDev cf l g =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
                exact hfree f o hf1 hf2 (by omega) hrf
              | _ =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cellU hcellU
            refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, hpg⟩
            show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
              some (.alloc c' cap.loc cellU.size cap.gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
            rw [hgenU]
            exact he
          · obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) cap.loc cap.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) cap.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' cap.loc cellU.size cap.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              exact hpg
      | devWrite o via ev =>
        right
        right
        left
        rw [hr] at ho hctx hep
        obtain ⟨_, hdma, hkind, hconf, _, horder, _, hlab, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        refine ⟨toHandle via, ev, hep, hkind, hdma, horder, hlab, fun hconfc => ?_⟩
        obtain ⟨hheld, hwr, hrev⟩ := hconf hconfc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) o via hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        refine ⟨holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc)
          (fun l _ h1 h2 _ => absurd h2 (by omega)) hg' hgive hnone, hwr, ?_, ?_⟩
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · left
            intro r c' h' hrp hev hbg
            obtain ⟨_, hs⟩ := reading_at (hev : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[r]? = _)
            obtain ⟨cap0, hr0, hh⟩ := readStep_revoke_inv hs.symm
            have hin := revoked_kept (State.empty dom dR) (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) r c' cap0 hrp
              (by rw [List.getElem?_eq_getElem (by omega), hr0])
            obtain ⟨hb, hg⟩ := hbg
            rw [hh] at hb hg
            have hl : cap0.loc = via.loc := hb
            have hgg : cap0.gen = via.gen := hg
            rw [hl, hgg] at hin
            exact hnotrev hin
          · right
            obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc via.gen sz hcache
            refine ⟨hflush, r, c', toHandle via', hrlt, ?_, ?_, ?_, ?_⟩
            · exact reading_at_step (s₀ := State.empty dom dR)
                ((List.getElem?_eq_getElem (by omega : r < (emitted CEv.emit es).length)).trans
                  (congrArg some hrevstep))
            · exact hloc'
            · exact hgen'
            · intro f hf1 hf2 hcon
              obtain ⟨_, hfstep⟩ := reading_at (hcon : (readRun (State.empty dom dR) [] (emitted CEv.emit es))[f]? = _)
              cases hrf : (emitted CEv.emit es)[f] with
              | flushDev cf l g =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
                exact hfree f o hf1 hf2 (by omega) hrf
              | _ =>
                simp only [hrf, readStep] at hfstep
                cases hfstep
        · rcases hrev with ⟨hnotrev, cellU, hcellU, hgenU, hpg⟩ | ⟨hflush, sz, hcache, hpg⟩
          · obtain ⟨a, c', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc cellU hcellU
            refine ⟨a, c', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, hpg⟩
            show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
              some (.alloc c' via.loc cellU.size via.gen cellU.owner cellU.label
                (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
            rw [hgenU]
            exact he
          · obtain ⟨r, _, c', via', cellU, hrlt, hrevstep, hloc', hgen', hcellU, hgenU, hszU, hfree⟩ :=
              devCache_mem_revoke (run := emitted CEv.emit es) p.1 (Nat.le_of_lt hpl) via.loc via.gen sz hcache
            obtain ⟨a, c'', du, shp, _, he⟩ :=
              cells_created_kind dom (emitted CEv.emit es) r (by omega) via.loc cellU hcellU
            refine ⟨a, c'', cellU.size, cellU.owner, cellU.label, toCellKind cellU.kind cellU.exec,
              cellU.purpose, du, cellU.layout, shp, ?_, ?_⟩
            · show (readRun (State.empty dom dR) [] (emitted CEv.emit es))[a]? =
                some (.alloc c'' via.loc cellU.size via.gen cellU.owner cellU.label
                  (toCellKind cellU.kind cellU.exec) cellU.purpose du cellU.layout shp)
              rw [← hgenU]
              exact he
            · rw [hszU]
              exact hpg
      | crash =>
        rw [hr] at hep
        exact Or.inr (Or.inr (Or.inr (Or.inl hep)))
      | fault l v =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | alloc c' base size label kind purpose dur layout exec shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hdur, hshape, hkind, hpos, hexec, _, hdr, _, _, hly, hpb, hps, hbnd⟩ := ho
        subst hdur hshape hkind hexec hly
        have hcc : c' = c := hctx
        subst hcc
        have hgen : (((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base).elim 0
              (fun cell => cell.gen + 1) =
            (((Execution.ofList (readRun (State.empty dom dR) [] (emitted CEv.emit es)) dom dR).cellsAt p.1
              base).elim 0 fun c => c.2.1 + 1) := by
          rw [cellsAt_after dom dom _ p.1 (Nat.le_of_lt hpl) base]
          cases hc : ((State.empty dom dR).after ((emitted CEv.emit es).take p.1)).cells base <;> rfl
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, hep, ?_, hpos, hpb, hps, hbnd,
          hgen⟩))))
        exact fun b n hd => hdr b n ((empty_after_durRegion _ _ _).trans hd)
      | grant c' d cap a shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, ha, hshp, hdev⟩ := ho
        subst ha
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hconf _ _ _ _ _ _ (hep ▸ hpe)).2⟩)))))
      | share c' d cap shp =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hd, ⟨hheld, _⟩, hshp, hdev⟩ := ho
        have hcc : c' = c := hctx
        subst hcc
        obtain ⟨g, hg', hgive, hnone⟩ := held_inv dom _ dom p.1 (Nat.le_of_lt hpl) c' cap hheld
          (outside_not_ended hR hc p.1 (Nat.le_of_lt hpl))
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, _, shp, hep, hd, hdev,
          holds_of_given hR.sw (Nat.le_refl _) hpe (Or.inl hpc) (fun l _ h1 h2 _ => absurd h2 (by omega))
            hg' hgive hnone, (hsh _ _ _ _ _ (hep ▸ hpe)).2⟩))))))
      | writeBack l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | preempt o c' =>
        rw [hr] at ho hctx hep
        obtain ⟨_, hout', _, _⟩ := ho
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c', _, hep, hout'⟩))))))))
      | flushDev o loc gen =>
        rw [hr] at hep hctx
        have hoc : o = c := hctx
        subst hoc
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨loc, gen, hep⟩)))))))
      | drainDev l =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | _ =>
        rw [hr] at ho
        exact (ho : False).elim
    · cases hr : (emitted CEv.emit es)[p.1] with
      | noise cl w =>
        rw [hr] at hep
        have h2 := hpc.2
        rw [hep] at h2
        cases h2
      | tick c'' d =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | touch c'' _ _ =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | spec c'' _ _ _ _ =>
        rw [hr] at hctx hTb
        have hcc : c'' = c := hctx
        have hout'' := (hTb.1 c'' rfl).2
        rw [hcc, hc] at hout''
        cases hout''
      | _ =>
        rw [hr] at hTk
        cases hTk

end Gabbro.Core.AB
