module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsBClass
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.System.SystemWalksA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The session-walks and flows clauses of `SystemKeptB` for the session pair
  (assignment K3-W5b r2, task 1): every session step an end of the one link sees
  in its executions over B is `(false, 0)` or `(true, 0)`, so every segment of
  `endViewSeg` walks the session automaton from `0`; and every delivered label
  is `0`, so it flows into the receiver's declared label `0`. The characterisation
  of a `WaitsOnB` of the pair, needed by the extension and stuck clauses, is here
  as well.
-/

/-- The step function of `endViewSeg`, named for the fold lemma below. -/
noncomputable def sessViewStep (l : Link) (xs : Nat → Execution) (dlv : DlvB)
    (k mine peer peerCh : Nat)
    (acc : List (Option (Bool × Nat)) × Bool × Option Nat × Bool) (i : Nat) :
    List (Option (Bool × Nat)) × Bool × Option Nat × Bool :=
  let (out, stopped, lastReset, ownCrash) := acc
  match (xs k).event i with
  | some .crash => (out, true, lastReset, true)
  | _ => match endStep l xs dlv k i with
    | none => acc
    | some step =>
      let bc := (arrivalFrom xs dlv peer peerCh i).bind fun i' =>
        ((List.range i').filter fun c =>
          match (xs peer).event c with | some .crash => true | _ => false).getLast?
      let pc := match sentArrival xs dlv k peer i with
        | some j => ((List.range j).filter fun c =>
            match (xs peer).event c with | some .crash => true | _ => false).getLast?
        | none => ((List.range (xs peer).size).filter fun c =>
            match (xs peer).event c with | some .crash => true | _ => false).getLast?
      if bc.any (fun cMax => lastReset.all (· < cMax)) && ownCrash then
        (out ++ [none, some step], false, bc, false)
      else if bc.any (fun cMax => lastReset.all (· < cMax)) then
        (out, true, lastReset, ownCrash)
      else if ownCrash && pc.any (fun cMax => lastReset.all (· < cMax)) &&
          (sentQid (xs k) mine i).isSome then
        (out ++ [none, some step], (sentArrival xs dlv k peer i).isNone, pc, false)
      else if stopped then acc
      else if (sentQid (xs k) mine i).isSome && (sentArrival xs dlv k peer i).isNone then
        (out ++ [some step], true, lastReset, ownCrash)
      else (out ++ [some step], false, lastReset, ownCrash)

/-- `endViewSeg` is the fold of `sessViewStep` over the events of the end. -/
theorem endViewSeg_eq_sessViewStep (l : Link) (xs : Nat → Execution)
    (dlv : DlvB) (k : Nat) :
    endViewSeg l xs dlv k =
      ((List.range (xs k).size).foldl
        (sessViewStep l xs dlv k (linkSide l k).2.1 (linkSide l k).2.2.1
          (linkSide l k).2.2.2) ([], false, none, false)).1 :=
  rfl

/-- A sent question of a session execution on channel `0` is question `0`. -/
theorem sentQid_sess_zero {base : Nat} {x : Execution}
    (hform : ∀ i e, x.event i = some e → SessBEventForm base e) {i q : Nat}
    (h : sentQid x 0 i = some q) : q = 0 := by
  cases hev : x.event i with
  | none =>
    simp only [sentQid, hev] at h
    cases h
  | some e =>
    rcases hform i e hev with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ |
      ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
      ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev, ↓reduceIte] at h
      exact (Option.some.inj h).symm
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h
    · simp only [sentQid, hev] at h
      cases h

/-- One session step of the pair over B is nothing or `(dir, 0)`. -/
theorem endStep_sess_form {base : Nat} {xs : Nat → Execution}
    (hform : ∀ kk, kk < 2 → ∀ i e, (xs kk).event i = some e → SessBEventForm base e)
    {k : Nat} (hk : k < 2) (dlv : DlvB) (i : Nat) :
    endStep sessLink xs dlv k i = none ∨
      ∃ b, endStep sessLink xs dlv k i = some (b, 0) := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · have hEnd : endStep sessLink xs dlv 0 i =
        (match sentQid (xs 0) 0 i with
        | some q => some (false, q)
        | none => ((arrivalFrom xs dlv 1 0 i).bind (sentQid (xs 1) 0)).map
            fun q => (!false, q)) := rfl
    rw [hEnd]
    cases h1 : sentQid (xs 0) 0 i with
    | some q =>
      have hq0 : q = 0 := sentQid_sess_zero (hform 0 (by omega)) h1
      subst hq0
      exact Or.inr ⟨false, rfl⟩
    | none =>
      cases hb : (arrivalFrom xs dlv 1 0 i).bind (sentQid (xs 1) 0) with
      | none =>
        exact Or.inl rfl
      | some q =>
        obtain ⟨i', hi'⟩ : ∃ i', sentQid (xs 1) 0 i' = some q := by
          cases ha : arrivalFrom xs dlv 1 0 i with
          | none =>
            simp only [ha, Option.bind_none] at hb
            cases hb
          | some i' =>
            exact ⟨i', by simpa only [ha, Option.bind_some] using hb⟩
        have hq0 : q = 0 := sentQid_sess_zero (hform 1 (by omega)) hi'
        subst hq0
        exact Or.inr ⟨true, rfl⟩
  · have hEnd : endStep sessLink xs dlv 1 i =
        (match sentQid (xs 1) 0 i with
        | some q => some (true, q)
        | none => ((arrivalFrom xs dlv 0 0 i).bind (sentQid (xs 0) 0)).map
            fun q => (!true, q)) := rfl
    rw [hEnd]
    cases h1 : sentQid (xs 1) 0 i with
    | some q =>
      have hq0 : q = 0 := sentQid_sess_zero (hform 1 (by omega)) h1
      subst hq0
      exact Or.inr ⟨true, rfl⟩
    | none =>
      cases hb : (arrivalFrom xs dlv 0 0 i).bind (sentQid (xs 0) 0) with
      | none =>
        exact Or.inl rfl
      | some q =>
        obtain ⟨i', hi'⟩ : ∃ i', sentQid (xs 0) 0 i' = some q := by
          cases ha : arrivalFrom xs dlv 0 0 i with
          | none =>
            simp only [ha, Option.bind_none] at hb
            cases hb
          | some i' =>
            exact ⟨i', by simpa only [ha, Option.bind_some] using hb⟩
        have hq0 : q = 0 := sentQid_sess_zero (hform 0 (by omega)) hi'
        subst hq0
        exact Or.inr ⟨false, rfl⟩

/-- Steps that are markers or `(false, 0)` or `(true, 0)` walk the session from
    `0` in every segment. -/
theorem walksSessionStarts_sess_steps {ss : List (Option (Bool × Nat))}
    (hss : ∀ z ∈ ss, z = none ∨ z = some (false, 0) ∨ z = some (true, 0)) :
    walksSessionStarts sessTs 0 ss = true := by
  induction ss with
  | nil => rfl
  | cons z rest ih =>
    rcases hss z List.mem_cons_self with rfl | rfl | rfl
    · have hstep : walksSessionStarts sessTs 0 (none :: rest) =
          walksSessionStarts sessTs 0 rest := rfl
      rw [hstep]
      exact ih (fun q hq => hss q (List.mem_cons_of_mem none hq))
    · have hstep : walksSessionStarts sessTs 0 (some (false, 0) :: rest) =
          walksSessionStarts sessTs 0 rest := rfl
      rw [hstep]
      exact ih (fun q hq => hss q (List.mem_cons_of_mem (some (false, 0)) hq))
    · have hstep : walksSessionStarts sessTs 0 (some (true, 0) :: rest) =
          walksSessionStarts sessTs 0 rest := rfl
      rw [hstep]
      exact ih (fun q hq => hss q (List.mem_cons_of_mem (some (true, 0)) hq))

/-- One `endViewSeg` fold step keeps the session-step form of its output. -/
theorem sessViewStep_fst_mem {l : Link} {xs : Nat → Execution}
    {dlv : DlvB} {k mine peer peerCh : Nat}
    {acc : List (Option (Bool × Nat)) × Bool × Option Nat × Bool} {i : Nat}
    (hacc : ∀ z ∈ acc.1, z = none ∨ z = some (false, 0) ∨ z = some (true, 0))
    (hstep : endStep l xs dlv k i = none ∨
      ∃ b, endStep l xs dlv k i = some (b, 0)) :
    ∀ z ∈ (sessViewStep l xs dlv k mine peer peerCh acc i).1,
      z = none ∨ z = some (false, 0) ∨ z = some (true, 0) := by
  obtain ⟨out, stopped, lastReset, ownCrash⟩ := acc
  intro z hz
  cases hev : (xs k).event i with
  | none =>
    cases hend : endStep l xs dlv k i with
    | none =>
      simp only [sessViewStep, hev, hend] at hz
      exact hacc z hz
    | some step =>
      obtain ⟨b, hb⟩ : ∃ b, step = (b, 0) := by
        rcases hstep with h | ⟨b, hb⟩
        · rw [hend] at h
          cases h
        · exact ⟨b, by rw [hend] at hb; exact Option.some.inj hb⟩
      subst hb
      simp only [sessViewStep, hev, hend] at hz
      split at hz <;> (try split at hz) <;> (try split at hz) <;>
        (try split at hz) <;> (try split at hz) <;> (try split at hz) <;>
        first
          | exact hacc z hz
          | (have hz2 : z ∈ out ++ [none, some (b, 0)] := hz
             simp only [List.mem_append, List.mem_cons, List.mem_singleton,
               List.not_mem_nil, or_false] at hz2
             rcases hz2 with hz2 | hz2 | hz2 <;>
             first
               | exact hacc z hz2
               | exact Or.inl hz2
               | (cases b <;> first
                   | exact Or.inr (Or.inl hz2)
                   | exact Or.inr (Or.inr hz2)))
          | (have hz2 : z ∈ out ++ [some (b, 0)] := hz
             simp only [List.mem_append, List.mem_singleton, or_false] at hz2
             rcases hz2 with hz2 | hz2 <;>
             first
               | exact hacc z hz2
               | (cases b <;> first
                   | exact Or.inr (Or.inl hz2)
                   | exact Or.inr (Or.inr hz2)))
  | some e =>
    by_cases hcrash : e = .crash
    · subst hcrash
      simp only [sessViewStep, hev] at hz
      exact hacc z hz
    · cases hend : endStep l xs dlv k i with
      | none =>
        simp only [sessViewStep, hev, hend] at hz
        split at hz <;> exact hacc z hz
      | some step =>
        obtain ⟨b, hb⟩ : ∃ b, step = (b, 0) := by
          rcases hstep with h | ⟨b, hb⟩
          · rw [hend] at h
            cases h
          · exact ⟨b, by rw [hend] at hb; exact Option.some.inj hb⟩
        subst hb
        simp only [sessViewStep, hev, hend] at hz
        split at hz <;> (try split at hz) <;> (try split at hz) <;>
          (try split at hz) <;> (try split at hz) <;> (try split at hz) <;>
          (try split at hz) <;>
          first
            | exact hacc z hz
            | (have hz2 : z ∈ out ++ [none, some (b, 0)] := hz
               simp only [List.mem_append, List.mem_cons, List.mem_singleton,
                 List.not_mem_nil, or_false] at hz2
               rcases hz2 with hz2 | hz2 | hz2 <;>
               first
                 | exact hacc z hz2
                 | exact Or.inl hz2
                 | (cases b <;> first
                     | exact Or.inr (Or.inl hz2)
                     | exact Or.inr (Or.inr hz2)))
            | (have hz2 : z ∈ out ++ [some (b, 0)] := hz
               simp only [List.mem_append, List.mem_singleton, or_false] at hz2
               rcases hz2 with hz2 | hz2 <;>
               first
                 | exact hacc z hz2
                 | (cases b <;> first
                     | exact Or.inr (Or.inl hz2)
                     | exact Or.inr (Or.inr hz2)))

/-- The fold of `endViewSeg` keeps the session-step form. -/
theorem sessViewStep_foldl_mem {l : Link} {xs : Nat → Execution}
    {dlv : DlvB} {k mine peer peerCh : Nat}
    (hstep : ∀ i, endStep l xs dlv k i = none ∨
      ∃ b, endStep l xs dlv k i = some (b, 0)) :
    ∀ (L : List Nat)
      (acc : List (Option (Bool × Nat)) × Bool × Option Nat × Bool),
      (∀ z ∈ acc.1, z = none ∨ z = some (false, 0) ∨ z = some (true, 0)) →
      ∀ z ∈ (L.foldl (sessViewStep l xs dlv k mine peer peerCh) acc).1,
        z = none ∨ z = some (false, 0) ∨ z = some (true, 0) := by
  intro L
  induction L with
  | nil =>
    intro acc hacc z hz
    exact hacc z hz
  | cons i L ih =>
    intro acc hacc z hz
    exact ih (sessViewStep l xs dlv k mine peer peerCh acc i)
      (sessViewStep_fst_mem hacc (hstep i)) z hz

/-- Every element of an end's view of the session link over B is a marker or a
    session self-loop step. -/
theorem endViewSeg_sess_mem {base : Nat} {xs : Nat → Execution}
    (hform : ∀ kk, kk < 2 → ∀ i e, (xs kk).event i = some e → SessBEventForm base e)
    {k : Nat} (hk : k < 2) (dlv : DlvB) :
    ∀ z ∈ endViewSeg sessLink xs dlv k,
      z = none ∨ z = some (false, 0) ∨ z = some (true, 0) := by
  rw [endViewSeg_eq_sessViewStep]
  exact sessViewStep_foldl_mem (fun i => endStep_sess_form hform hk dlv i)
    (List.range (xs k).size) ([], false, none, false)
    (fun z hz => (List.not_mem_nil hz).elim)

/-- The classification of the pair's executions under a system execution over B. -/
theorem sess_pair_b_class {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {xs : Nat → Execution}
    (hxs : ∀ k, k < 2 → M.execsB (sessPair.getD k "") (hs k) (xs k)) :
    ∀ kk, kk < 2 → ∀ i e, (xs kk).event i = some e → SessBEventForm pSessAD.length e := by
  intro kk hk
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hc : (hs kk).cpuFaults = false := (sessPair_faultfree hE hrows hk).2
  have hFk : SessFacts M (sessPair.getD kk "") pSessAD.length := by
    rcases (by omega : kk = 0 ∨ kk = 1) with hh | hh
    · rw [hh]; exact FA
    · rw [hh]; exact FB
  exact sess_b_class hFk hc (hxs kk hk)

/-- The session-walks clause of `SystemKeptB` for the session pair over B. -/
theorem k3m1_sess_sysWalksB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k)) :
    ∀ xs dlv, SysExecB (fun k => M.execsB (sessPair.getD k "") (hs k))
        (fun k q => ((fun k => M.decl (sessPair.getD k "")) k).qlabel q)
        (fun k => (hs k).authenticLink) 2 sessWiring
        xs dlv →
      ∀ l ∈ sessWiring, (hs l.a).authenticLink = true → (hs l.b).authenticLink = true →
        ∀ q ts,
        ((fun k => M.decl (sessPair.getD k "")) l.a).session l.ch₁ = some (q, false, ts) →
        walksSessionStarts ts 0 (endViewSeg l xs dlv l.a) = true ∧
          walksSessionStarts ts 0 (endViewSeg l xs dlv l.b) = true := by
  intro xs dlv hsys l hl _ _ q ts hsession
  simp only [sessWiring, List.mem_singleton] at hl
  subst hl
  have hts : ts = sessTs := by
    have hsess : (Decl.ofText p_sessA).session 0 = some (q, false, ts) := hsession
    rw [pSessA_decl] at hsess
    have h2 := Option.some.inj hsess
    simp only [Prod.mk.injEq] at h2
    exact h2.2.2.symm
  subst hts
  have hform := sess_pair_b_class hE hrows hsys.1
  have ha2 : sessLink.a < 2 := (by omega : (0 : Nat) < 2)
  have hb2 : sessLink.b < 2 := (by omega : (1 : Nat) < 2)
  refine ⟨?_, ?_⟩
  · exact walksSessionStarts_sess_steps
      (endViewSeg_sess_mem hform ha2 dlv)
  · exact walksSessionStarts_sess_steps
      (endViewSeg_sess_mem hform hb2 dlv)

/-- The flows clause of `SystemKeptB` for the session pair over B: every delivered
    label is `0` and flows into the receiver's declared label. -/
theorem k3m1_sess_sysFlowsB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k)) :
    ∀ xs dlv, SysExecB (fun k => M.execsB (sessPair.getD k "") (hs k))
        (fun k q => ((fun k => M.decl (sessPair.getD k "")) k).qlabel q)
        (fun k => (hs k).authenticLink) 2 sessWiring
        xs dlv → ∀ k i j c m ch r a x, dlv k i j = true →
      (xs k).event i = some (.send c m ch r a) → wireOf sessWiring k ch = some x →
      Flows m.label (((fun k => M.decl (sessPair.getD k "")) x.prog).qlabel x.qid) := by
  intro xs dlv hsys k i j c m ch r a x hdlv hev _
  obtain ⟨hk2, c', m', ch', r', a', x', hev', -, m'', -, -, -⟩ := hsys.2.1 k i j hdlv
  have hform := sess_pair_b_class hE hrows hsys.1 k hk2 i _ hev
  rcases hform with hcase | ⟨v, hcase, -⟩ | ⟨d, rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m2, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ |
    ⟨l, v2, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩
  · cases hcase
  · have hm : m = ⟨0, 0, v⟩ := by
      simp only [Ev.send.injEq, Option.some.injEq] at hcase
      exact hcase.2.1
    rw [hm]
    simp only [Flows, Nat.zero_and]
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase
  · cases hcase

/-- A `WaitsOnB` of the pair: the waiting program is one of the two, fed from the
    other, the context is `0` standing at the loop head `take` with register `0`
    equal to `0`, and its visit through its events ends there. -/
theorem sess_waitsOnB_char {M : CodeModel} (hE : M.elaborate = elaborateText)
    {hs : Nat → Hw} (hrows : ∀ k, k < 2 → M.rowsHold (sessPair.getD k "") (hs k))
    {xs : Nat → Execution}
    (hxs : ∀ k, k < 2 → M.execsB (sessPair.getD k "") (hs k) (xs k))
    {k k' c : Nat}
    (hw : WaitsOnB sessWiring (M.code (sessPair.getD k "")) (hs k) k k' (xs k) c) :
    k < 2 ∧ k' < 2 ∧ k' ≠ k ∧ c = 0 ∧
      (∃ evs u, (xs k).EventsOf c evs ∧
        Visits (xs k) (M.code (sessPair.getD k "")) (hs k) c
          (TCtl.init (M.code (sessPair.getD k "")) c) evs u [] ∧
        u.owed = none ∧ u.pc = pSessAD.length + 1 ∧ u.reg 0 = 0 ∧
        (xs k).StartedThisStart c ∧ (xs k).NotEnded c ∧
        (∀ j msg, (xs k).event j = some (.recv c msg) → msg.qid = u.reg 0 →
          (∃ i, (xs k).event i = some .crash ∧ Hb (xs k) j i) ∨
          ∃ j' msg', u.msg 1 = some (j', msg') ∧ (j' = j ∨ Hb (xs k) j j'))) := by
  obtain ⟨evs, u, m, q, hstarted, hnotended, hevof, hvisits, howed, hinstr, hfeeds, hmsgs⟩ :=
    hw
  obtain ⟨x, hx, hprog, hdst, hqid⟩ := hfeeds
  have hk2 : k < 2 ∧ k' < 2 ∧ ((k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) := by
    rcases sessWiring_out k' x hx with ⟨hkx, rfl⟩ | ⟨hkx, rfl⟩
    · have hk1 : k = 1 := hprog.symm
      exact ⟨by omega, by omega, Or.inr ⟨hk1, hkx⟩⟩
    · have hk0 : k = 0 := hprog.symm
      exact ⟨by omega, by omega, Or.inl ⟨hk0, hkx⟩⟩
  obtain ⟨FA, FB⟩ := sessPair_facts hE
  have hFk : SessFacts M (sessPair.getD k "") pSessAD.length := by
    rcases hk2.2.2 with ⟨hh, -⟩ | ⟨hh, -⟩
    · rw [hh]; exact FA
    · rw [hh]; exact FB
  have hc0 : c = 0 := by
    rcases sessWiring_out k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hdst.symm
    · exact hdst.symm
  have hregq : u.reg q = 0 := by
    rcases sessWiring_out k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hqid.symm
    · exact hqid.symm
  obtain (⟨hpc, hins⟩ | ⟨hpc, hins⟩ | ⟨hpc, hins⟩ | ⟨hpc, hins⟩ | ⟨hpc, hins⟩) :=
    hFk.instrCases _ _ hinstr
  · simp only [reduceCtorEq] at hins
  · simp only [Instr.take.injEq] at hins
    obtain ⟨rfl, rfl⟩ := hins
    refine ⟨hk2.1, hk2.2.1, ?_, hc0, evs, u, hevof, hvisits, howed, hpc, hregq,
      hstarted, hnotended, hmsgs⟩
    rcases hk2.2.2 with ⟨hh, hh'⟩ | ⟨hh, hh'⟩ <;> omega
  · simp only [reduceCtorEq] at hins
  · simp only [reduceCtorEq] at hins
  · simp only [reduceCtorEq] at hins

end Gabbro.Core.Goal.M1.Session
