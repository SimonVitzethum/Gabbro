module

public import Core.Trusted.Proofs.K3.M1.F1.FamB6.RefBPhaseCorrF1B
public import Core.Trusted.Proofs.K3.BR.DoneB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.IdealRun

/-!
  Steps of machine B at a family program classified (assignment K3-W1e): a step's next
  event, read untimed, has the classified family form; if it belongs to context `0`
  or is a crash, it has the head form of the phase the prefix stands in (trimming
  plus the phase identification); otherwise it is a fault, noise or a write-back. At
  phase `p0` every step of context `0` is the visible send, so the machine is `Done`
  there. The shown, visible, actor, error, probe and mid computations of `implB` on
  the classified forms are the `p0` ones with the send label as a parameter, plus
  the fault label: shown, an error step, and not visible, so a fault forms no
  counted visible step. The `p0` original is `Proofs/K3/BR/DoneB.lean`.
  -/

/-- The head form of a phase at a family program is preserved by untiming. -/
theorem f1_nextForm_untimed {head lbl ch : Nat} {φ : BPhaseL} {e : Ev}
    (h : NextFormF1 head lbl ch φ e) : NextFormF1 head lbl ch φ e.untimed := by
  cases φ with
  | p0 =>
    rcases h with rfl | ⟨m, rfl⟩ | ⟨n, cell, w, sc, ds, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | ps1 =>
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | ps2 =>
    rcases h with ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨cell, w, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  | pj1 =>
    rcases h with ⟨d, rfl⟩ | ⟨m, rfl⟩ | ⟨n, cell, w, sc, ds, rfl⟩ | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, 0, 0, sc, ds, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr rfl))
  | pj2 =>
    rcases h with ⟨cell, w, rfl⟩ | ⟨m, rfl⟩ | rfl
    · exact Or.inl ⟨cell, w, rfl⟩
    · exact Or.inr (Or.inl ⟨m, rfl⟩)
    · exact Or.inr (Or.inr rfl)

/-- One step of machine B at a family program: the appended event read untimed has
    the classified family form, and either it is a context-`0` or crash event with
    the head form of the phase of the prefix, or it is a fault, noise or a
    write-back. -/
theorem f1_mb_step_cases {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {s : List Ev} {l : Option (f1MB M p h).Label} {u : List Ev}
    (hstep : (f1MB M p h).step s l u) :
    ∃ e x w, u = s ++ [e] ∧
      l = (some (e.untimed, e.shown (fun _ => false) none s) : Option (f1MB M p h).Label) ∧
      M.execsB p {h with isolated := fun _ => false, wall := w} x ∧
      x.StartsWithUntimed (s ++ [e]) ∧ f1BEventForm head lbl ch qlab e.untimed ∧
      (NextFormF1 head lbl ch (phaseOf s) e.untimed ∨ (∃ l v, e.untimed = .fault l v) ∨
        (∃ cell wv, e.untimed = .noise cell wv) ∨ (∃ lv, e.untimed = .writeBack lv) ∨
        ∃ l, e.untimed = .drainDev l) := by
  obtain ⟨e, x, hxB, hstart, rfl, rfl⟩ := hstep
  obtain ⟨w, hx⟩ := hxB
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hx.1
  obtain ⟨evs, hEv, hcInfo⟩ := hctxs 0
  have hThread := (hcInfo.1 (hout 0)).1
  have hsorted : evs.Pairwise (fun a b => a.1 < b.1) :=
    hEv.2.2.imp (fun hd => hwf.hbForward _ _ hd)
  have hstart_s : x.StartsWithUntimed s := by
    intro i hi
    have h := hstart i (by simp only [List.length_append, List.length_singleton]; omega)
    rwa [List.getElem?_append_left hi] at h
  have hlen_e : (s ++ [e])[s.length]?.map Ev.untimed = some e.untimed := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    rfl
  obtain ⟨evx, hevx, heu⟩ : ∃ evx, x.event s.length = some evx ∧ e.untimed = evx.untimed := by
    have h := hstart s.length (by simp only [List.length_append, List.length_singleton]; omega)
    rw [hlen_e] at h
    cases hevx : x.event s.length with
    | none =>
      rw [hevx] at h
      cases h
    | some evx =>
      refine ⟨evx, rfl, ?_⟩
      rw [hevx] at h
      exact (Option.some.inj h).symm
  have hform_evx : f1BEventForm head lbl ch qlab evx :=
    f1_b_class (h := {h with isolated := fun _ => false, wall := w}) hInstr hentry hout
      hlabel hcpu hx _ _ hevx
  have hformU : f1BEventForm head lbl ch qlab e.untimed := by
    rw [heu]
    exact f1BEventForm_untimed hform_evx
  refine ⟨e, x, w, rfl, rfl, hx, hstart, hformU, ?_⟩
  have htrim : ∀ {e' : Ev}, x.event s.length = some e' → e'.ctx = 0 ∧ e'.ofHw = false →
      NextFormF1 head lbl ch (phaseOf s) e.untimed := by
    intro e' he' hcond
    have hmem : (s.length, e') ∈ evs := hEv.1 _ _ he' (Or.inl hcond)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      f1_thread_trim_head hInstr hentry (hw := {h with isolated := fun _ => false, wall := w}) hcpu
        hThread .p0 (f1BPhaseOf_init hentry 0) hsorted s.length
    have hφ : φ' = phaseOf s := by
      rw [hφ'eq]
      exact f1_phaseAfter_eq_phaseOf hInstr hentry hout hlabel hcpu ⟨w, hx⟩ hstart_s hEv hsorted
    have he'eq : e' = evx := Option.some.inj (he'.symm.trans hevx)
    subst he'eq
    exact heu.symm ▸ (hφ ▸ f1_nextForm_untimed (hnext s.length _ hmem rfl))
  rcases hform_evx with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inl (htrim hevx ⟨rfl, rfl⟩)
  · exact Or.inl (htrim hevx ⟨rfl, rfl⟩)
  · exact Or.inl (htrim hevx ⟨rfl, rfl⟩)
  · exact Or.inl (htrim hevx ⟨rfl, rfl⟩)
  · have hmem : (s.length, Ev.crash) ∈ evs := hEv.1 _ _ hevx (Or.inr rfl)
    obtain ⟨φ', t', -, hφ'eq, -, hnext⟩ :=
      f1_thread_trim_head hInstr hentry (hw := {h with isolated := fun _ => false, wall := w}) hcpu
        hThread .p0 (f1BPhaseOf_init hentry 0) hsorted s.length
    have hφ : φ' = phaseOf s := by
      rw [hφ'eq]
      exact f1_phaseAfter_eq_phaseOf hInstr hentry hout hlabel hcpu ⟨w, hx⟩ hstart_s hEv hsorted
    exact Or.inl (heu.symm ▸ (hφ ▸ f1_nextForm_untimed (hnext s.length _ hmem rfl)))
  · exact Or.inl (htrim hevx ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨l, v, heu⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, wv, heu⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨lv, heu⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l, heu⟩)))

/-- At phase `p0` machine B at a family program is done for context `0`: its only
    step is the visible send. -/
theorem f1_done_p0 {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {s : List Ev} (hphase : phaseOf s = .p0) : Done (f1MB M p h) 0 s := by
  intro l u hstep hactor
  obtain ⟨e, x, w, -, rfl, -, -, -, hor⟩ :=
    f1_mb_step_cases hInstr hentry hout hlabel hcpu hstep
  have hactor' : (implB (M.code p) (f1EB M p h) (fun _ => false) none).actor s
      (some (e.untimed, e.shown (fun _ => false) none s)) = some 0 := hactor
  rw [actor_label] at hactor'
  have hofEv : e.untimed.ofEnv (fun _ => false) = false := by
    cases hof : e.ofEnv (fun _ => false) with
    | false =>
      rw [ofEnv_untimed]
      exact hof
    | true =>
      rw [hof] at hactor'
      cases hactor'
  rcases hor with hnext | ⟨l, v, hfault⟩ | ⟨cell, wv, hnoise⟩ | ⟨lv, hwb⟩ | ⟨l, hdrain⟩
  · rw [hphase] at hnext
    rcases hnext with hsend | ⟨m, hrecv⟩ | ⟨n, cell, wv, sc, ds, hspec⟩ | hcrash
    · have hv : e.shown (fun _ => false) none s = true := by
        rw [← shown_untimed e s, hsend]
        exact f1_shown_send s lbl ch
      show (f1MB M p h).visible (some (e.untimed, e.shown (fun _ => false) none s)) = true
      rw [hsend, hv]
      rfl
    · rw [hrecv] at hofEv
      cases hofEv
    · rw [hspec] at hofEv
      cases hofEv
    · rw [hcrash] at hofEv
      cases hofEv
  · rw [hfault] at hofEv
    cases hofEv
  · rw [hnoise] at hofEv
    cases hofEv
  · rw [hwb] at hofEv
    cases hofEv
  · rw [hdrain] at hofEv
    cases hofEv

/-- The shown flag of a send label at a family program is its shown bit. -/
theorem f1_shown_label_send {M : CodeModel} {p : String} {h : Hw} {lbl ch : Nat} (v : Bool) :
    (f1MB M p h).shown (some (.send 0 ⟨0, lbl, 0⟩ ch false none, v)) = v := by
  show (v || false || false || false) = v
  simp only [Bool.or_false]

/-- The shown flag of a fault label is true: a fault is shown, but invisible. -/
theorem f1_shown_label_fault {M : CodeModel} {p : String} {h : Hw} (l v : Nat) (b : Bool) :
    (f1MB M p h).shown (some (.fault l v, b)) = true := by
  show (false || true || false || false) = true
  simp only [Bool.or_false, Bool.or_true]

/-- The visibility of a fault label is false: a fault forms no counted visible step. -/
theorem f1_visible_label_fault {M : CodeModel} {p : String} {h : Hw} (l v : Nat) (b : Bool) :
    (f1MB M p h).visible (some (.fault l v, b)) = false := rfl

/-- A fault label is an error step. -/
theorem f1_error_label_fault {M : CodeModel} {p : String} {h : Hw} (l v : Nat) (b : Bool) :
    (f1MB M p h).error (some (.fault l v, b)) = true := rfl

/-- The visibility of the send label at a family program is its shown bit. -/
theorem f1_visible_label_send {M : CodeModel} {p : String} {h : Hw} {lbl ch : Nat} (v : Bool) :
    (f1MB M p h).visible (some (.send 0 ⟨0, lbl, 0⟩ ch false none, v)) = v := rfl

/-- A send label at a family program is no error step and no mid step. -/
theorem f1_error_label_send {M : CodeModel} {p : String} {h : Hw} {lbl ch : Nat} (v : Bool) :
    (f1MB M p h).error (some (.send 0 ⟨0, lbl, 0⟩ ch false none, v)) = false := rfl

theorem f1_midCan_label_send {M : CodeModel} {p : String} {h : Hw} {lbl ch : Nat}
    (s : List Ev) (v : Bool) :
    (f1MB M p h).midCan s (some (.send 0 ⟨0, lbl, 0⟩ ch false none, v)) 0 = false := rfl

/-- The classified label computations of `f1MB` (the `p0` ones of `BR/DoneB.lean` at
    `f1MB`). -/
theorem f1_shown_label_tick {M : CodeModel} {p : String} {h : Hw} (d : Nat) :
    (f1MB M p h).shown (some (.tick 0 d false, false)) = false := rfl

theorem f1_shown_label_touch {M : CodeModel} {p : String} {h : Hw} (cell w : Nat) :
    (f1MB M p h).shown (some (.touch 0 cell w, false)) = false := rfl

theorem f1_shown_label_crash {M : CodeModel} {p : String} {h : Hw} (v : Bool) :
    (f1MB M p h).shown (some (.crash, v)) = true := by
  show (true || false || false || false) = true
  simp only [Bool.or_false]

theorem f1_visible_label_tick {M : CodeModel} {p : String} {h : Hw} (d : Nat) (v : Bool) :
    (f1MB M p h).visible (some (.tick 0 d false, v)) = v := rfl

theorem f1_visible_label_touch {M : CodeModel} {p : String} {h : Hw} (cell w : Nat) (v : Bool) :
    (f1MB M p h).visible (some (.touch 0 cell w, v)) = v := rfl

theorem f1_visible_label_spec {M : CodeModel} {p : String} {h : Hw}
    (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) (v : Bool) :
    (f1MB M p h).visible (some (.spec 0 pc n cell w sc ds, v)) = v := rfl

theorem f1_error_label_tick {M : CodeModel} {p : String} {h : Hw} (d : Nat) (v : Bool) :
    (f1MB M p h).error (some (.tick 0 d false, v)) = false := rfl

theorem f1_error_label_touch {M : CodeModel} {p : String} {h : Hw} (cell w : Nat) (v : Bool) :
    (f1MB M p h).error (some (.touch 0 cell w, v)) = false := rfl

theorem f1_probe_label_spec {M : CodeModel} {p : String} {h : Hw}
    (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) (v : Bool) :
    (f1MB M p h).probe (some (.spec 0 pc n cell w sc ds, v)) = some 0 := rfl

theorem f1_midCan_label_recv {M : CodeModel} {p : String} {h : Hw}
    (s : List Ev) (m : Message) (v : Bool) :
    (f1MB M p h).midCan s (some (.recv 0 m, v)) 0 =
      (0 == 0 && openInstr (fun _ => false) s 0 && !readsAnswerSinceCrash s 0 &&
        !recvSinceCrash s 0 &&
        !@decide (ReachReadsB (M.code p) ((M.code p).entry 0))
          (Classical.propDecidable _)) := rfl

theorem f1_midCan_label_noise {M : CodeModel} {p : String} {h : Hw}
    (s : List Ev) (cell w : Nat) (v : Bool) :
    (f1MB M p h).midCan s (some (.noise cell w, v)) 0 = openInstr (fun _ => false) s 0 := rfl

theorem f1_midCan_label_writeBack {M : CodeModel} {p : String} {h : Hw}
    (s : List Ev) (lv : Nat) (v : Bool) :
    (f1MB M p h).midCan s (some (.writeBack lv, v)) 0 =
      openInstr (fun _ => false) s 0 := rfl

theorem f1_midCan_label_drainDev {M : CodeModel} {p : String} {h : Hw}
    (s : List Ev) (lv : Nat) (v : Bool) :
    (f1MB M p h).midCan s (some (.drainDev lv, v)) 0 = false := rfl

end Gabbro.Core.Goal.M1.FamB6
