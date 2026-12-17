module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF
public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Tag

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The jump-loop invariant for the `Continues`/`SharesKept`/`Progresses`
  refuters (NV:235, indices `9`, `8`, `7`): from the start state of the
  generic host, every state of a run of the one-instruction jump loop still
  holds exactly the start thread at `0`, and no step of such a run is a call
  of thread `0`.
-/

/-- The jump-loop invariant: threads at every reached state, and no call step. -/
theorem jmp_inv {img : S.SImage} {hw : S.SHw}
    (hcode0 : img.code 0 = some (.jmp 0))
    (hcrashes : hw.crashes = false) (hfaults : hw.faults = false)
    (hcpu : hw.cpuFaults = false) (hsamp : hw.sampling = false)
    (hspec : hw.specFollowsCode = true) :
    ∀ {s0 : S.SState} {tr : S.STrace} {s : S.SState},
      S.SRun img S.genericOs hw s0 tr s →
      (∀ j, s0.threads j = if j = 0 then
        some (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags) else none) →
      ∀ (i : Nat) (st : S.SState) (e : S.SEv), tr[i]? = some (st, e) →
      (∀ j, st.threads j = if j = 0 then
        some (S.Thread.start S.genericOs.startRegs S.genericOs.startFlags) else none) ∧
      ∀ n args r ps, e ≠ S.SEv.call 0 n args r ps := by
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0rip : t0.rip = 0 := rfl
  intro s0 tr s hrun
  have hstep_event : ∀ {s : S.SState} {e : S.SEv} {s' : S.SState},
      S.SStep img.code S.genericOs hw s e s' →
      (∀ j, s.threads j = if j = 0 then some t0 else none) →
      (∀ j, s'.threads j = if j = 0 then some t0 else none) ∧
      ∀ n args r ps, e ≠ S.SEv.call 0 n args r ps := by
    intro s e s' hstep hP
    have hk0t : ∀ {k t}, s.threads k = some t → k = 0 ∧ t = t0 := by
      intro k t hk
      rw [hP k] at hk
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte] at hk
        exact ⟨rfl, (Option.some.inj hk).symm⟩
      · simp only [if_neg hk0] at hk
        cases hk
    cases hstep with
    | exec hk hdone hblocked hcode henc hexec hbuf _ _ _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        rw [ht0rip, hcode0] at hcode
        cases hcode
        cases hexec
        constructor
        · intro j
          show (if j = 0 then some ({ t0 with rip := 0 } : S.Thread) else s.threads j) =
            if j = 0 then some t0 else none
          by_cases hj : j = 0
          · subst hj
            simp only [↓reduceIte]
            rfl
          · simp only [hj, ↓reduceIte]
            have hPj := hP j
            simp only [if_neg hj] at hPj
            exact hPj
        · intro n args r ps hc
          cases hc
    | drain hk hbuf =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        have hbuf0 : t0.buf = [] := rfl
        rw [hbuf0] at hbuf
        cases hbuf
    | call hk hdone hcode hstop hspawn hbuf hblocks hr hbytes hans _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        cases hcode
    | flush hk hdone hblocked hcode henc _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        cases hcode
    | evict =>
        exact ⟨hP, fun n args r ps hc => by cases hc⟩
    | crash hcr =>
        rw [hcrashes] at hcr
        cases hcr
    | fault hf hv =>
        rw [hfaults] at hf
        cases hf
    | glitch hcpu' hv hk hdone hblocked _ =>
        rw [hcpu] at hcpu'
        cases hcpu'
    | spec hk hdone hblocked htrans _ =>
        exact ⟨hP, fun n args r ps hc => by cases hc⟩
    | outside hv =>
        exact ⟨hP, fun n args r ps hc => by cases hc⟩
    | outsideRead =>
        exact ⟨hP, fun n args r ps hc => by cases hc⟩
    | sampled hcond hrun' hv hcast =>
        exfalso
        rw [hsamp, hspec] at hcond
        rcases hcond with h | h
        · cases h
        · cases h.1
    | trap hk hdone hblocked hcode hnot _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        cases hcode
    | flushDone hf =>
        exact ⟨hP, fun n args r ps hc => by cases hc⟩
    | wait hk hdone hcode hblocks hblocked _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        cases hcode
    | splitTrap hk hdone hblocked henc hsplit hcode haddr _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        rcases hcode with h | h <;> cases h
    | outsideOffer hk hdone hcode hblocks =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip, hcode0] at hcode
        cases hcode
    | udTrap hk hdone hblocked hcode _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        exfalso
        rw [ht0rip] at hcode
        rcases hcode with h | ⟨i, hi, henc⟩
        · rw [hcode0] at h
          cases h
        · rw [hcode0] at hi
          cases hi
          simp only [S.SInstr.encodable] at henc
          cases henc
    | stopNow hk hdone _ _ =>
        obtain ⟨rfl, rfl⟩ := hk0t hk
        constructor
        · intro j
          by_cases hj : j = 0
          · subst hj
            have hne : S.Thread.stopped t0 ≠ t0 := by
              intro hcontra
              have hd := congrArg S.Thread.done hcontra
              have hd1 : (S.Thread.stopped t0).done = true := rfl
              rw [hdone] at hd
              rw [hd1] at hd
              cases hd
            simp only [↓reduceIte, Option.some.injEq]
            exact absurd rfl hne
          · simp only [hj, ↓reduceIte]
            have hPj := hP j
            simp only [if_neg hj] at hPj
            exact hPj
        · intro n args r ps hc
          cases hc
  induction hrun with
  | nil s =>
      intro hP i st e hi
      simp only [List.getElem?_nil] at hi
      cases hi
  | cons hstep hrest ih =>
      rename_i s s' s'' e rest
      intro hP i st e' hi
      obtain ⟨hP', hev⟩ := hstep_event hstep hP
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hi
          obtain ⟨rfl, rfl⟩ := hi
          exact ⟨hP, hev⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          exact ih hP' i st e' hi

/-- NV:235 index `9` (`Continues`): the looping thread at the start neither
waits for the outside nor can advance in any continuation. -/
theorem ref235_9 {M : CodeModel} (hE : ∀ p, M.elaborate p = elaborateText p)
    (hacc : M.accepts (rText [.switch 20009 20009]) = false)
    (hforms : M.srules.forms (rText [.switch 20009 20009]) = [rText [.switch 20009 20009]])
    (hT : M.srules.template (rText [.switch 20009 20009]) =
      [(S.SInstr.jmp 0, none)]) :
    ∃ os hw, ¬ M.accepts (rText [.switch 20009 20009]) ∧ WellFormedText (rText [.switch 20009 20009]) ∧
      M.hwOkS (rText [.switch 20009 20009]) hw ∧ S.OsOk (M.scontract (rText [.switch 20009 20009])) os ∧
      ¬ (sImageList (M.simage (rText [.switch 20009 20009])) os hw).getD 9 True := by
  obtain ⟨hw, hhw, hcrashes, hfaults, -, hcpu, hsamp, -, hspec, -, -, -, -, -⟩ :=
    exists_hwOkS_rText (crashes := false) (faults := false) (rowsOfS_rText_switch hE)
      (fun i hi => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl))
      (fun c hc => by
        obtain ⟨i, hi, hm, -⟩ := hc
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega)
      (image_code_lt hforms hT) (by simp only [List.length_cons, List.length_nil]; omega)
      (fun _ => rfl)
  have hcode0 : (M.simage (rText [.switch 20009 20009])).code 0 = some (.jmp 0) := by
    rw [(image_code_of hforms hT 0).1]
    simp only [List.getElem?_cons_zero, Option.map_some]
  have hann0 : (M.simage (rText [.switch 20009 20009])).ann 0 = none := by
    rw [(image_code_of hforms hT 0).2]
    simp only [List.getElem?_cons_zero, Option.bind_some]
  set t0 : S.Thread := S.Thread.start S.genericOs.startRegs S.genericOs.startFlags with ht0def
  have ht0 : (S.SState.start S.genericOs).threads 0 = some t0 := rfl
  have ht0rip : t0.rip = 0 := rfl
  have hPstart : ∀ j, (S.SState.start S.genericOs).threads j =
      if j = 0 then some t0 else none := by
    intro j
    show (if j = 0 then some t0 else none) = if j = 0 then some t0 else none
    by_cases hj : j = 0
    · subst hj
      rfl
    · simp only [if_neg hj]
  have hrunsNil : S.Runs (M.simage (rText [.switch 20009 20009])) S.genericOs hw [] :=
    ⟨⟨S.SState.start S.genericOs, S.SRun.nil _⟩,
      outsideKeeps_none (fun p hp => absurd hp List.not_mem_nil)⟩
  refine ⟨S.genericOs, hw, by rw [hacc]; exact Bool.false_ne_true, (wellFormed_rText_switch (n := 20009) (by omega)),
    hhw, osOk_switch, ?_⟩
  intro hget
  change S.Continues (M.simage (rText [.switch 20009 20009])) S.genericOs hw at hget
  have hdone0 : t0.done = false := thread_start_facts.2.1
  rcases hget [] (S.SState.start S.genericOs) 0 t0 (S.SRun.nil _) hrunsNil ht0 hdone0 with
    hwait | ⟨tr', s', m, hrun', -, -, -, -, hm2, hadv⟩
  · obtain ⟨t, ht, -, hcode, -⟩ := hwait
    rw [ht0] at ht
    obtain rfl : t = t0 := (Option.some.inj ht).symm
    rw [ht0rip, hcode0] at hcode
    cases hcode
  · have hm2' : m < tr'.length := by
      simp only [List.length_nil, Nat.zero_add] at hm2
      exact hm2
    have hne : tr'[m]? ≠ none := by
      intro hn
      rw [List.getElem?_eq_none_iff] at hn
      omega
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hne
    obtain ⟨st_m, e_m⟩ := x
    have htrm : tr'[m]? = some (st_m, e_m) := hx.symm
    obtain ⟨hPinv, hnotcall⟩ := jmp_inv hcode0 hcrashes hfaults hcpu hsamp hspec hrun'
      hPstart m st_m e_m htrm
    have hx2 : (([] : S.STrace) ++ tr')[m]? = some (st_m, e_m) := by
      rw [List.nil_append]
      exact htrm
    rcases hadv with ⟨n, args, r, ps, hlb, -⟩ | ⟨t, o, -, ht, hann, -, -⟩
    · have hlb' : (fun j => ((([] : S.STrace) ++ tr')[j]?).elim S.SEv.crash Prod.snd) m =
          e_m := by
        show ((([] : S.STrace) ++ tr')[m]?).elim S.SEv.crash Prod.snd = e_m
        rw [hx2]
        rfl
      rw [hlb'] at hlb
      exact hnotcall n args r ps hlb
    · have hstFun : (fun j => ((([] : S.STrace) ++ tr')[j]?).elim s' Prod.fst) m = st_m := by
        show ((([] : S.STrace) ++ tr')[m]?).elim s' Prod.fst = st_m
        rw [hx2]
        rfl
      rw [hstFun] at ht
      have ht0eq : t = t0 := by
        have h0 := hPinv 0
        simp only [↓reduceIte] at h0
        rw [h0] at ht
        exact (Option.some.inj ht).symm
      subst ht0eq
      rw [ht0rip, hann0] at hann
      cases hann

end Gabbro.Core.Goal.M1.RefS
