module

public import Core.Trusted.Proofs.AB.Agree.All
public import Core.Trusted.Proofs.AB.OnceCountsB
public import Core.Trusted.Proofs.Platform.Start
public import Core.Trusted.Goal.Legs2

/-
  The coupling of the goal for a program without a durable region: every run of A that keeps A's guarantees, read
  event by event, is an execution of B with everything the goal pins about the outside, from the start of the program
  (`coupled`) and from every free start (`coupled_free`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {dR : Option (Nat × Nat)} {ua : Nat → Nat}
    {run : Run}

/-- What the outside does in the reading of a run is what the outside may do in A. -/
theorem outside_at (hR : RunFit decl hw dom dR run) {i : Nat} (hi : i < run.length)
    (h : (∃ c m, run[i] = .recv c m) ∨ (∃ l v, run[i] = .fault l v) ∨ decl.outside run[i].ctx = true)
    (ht : run[i].isTime = false) :
    OutsideStep decl hw hw.confined hw.faults hw.crashes ((State.empty dom dR).after (run.take i)) run[i] := by
  rcases allSteps_at hR.origin hi with ⟨c, _, _, h1, rfl, h2, h3⟩ | h1 | ⟨h1, _⟩
  · rcases h with ⟨c, m, h⟩ | ⟨l, v, h⟩ | h
    · rw [h] at h2
      exact h2.elim
    · exact (h3 l v h).elim
    · rw [h1] at h
      cases h
  · exact h1
  · rw [h1] at ht
    cases ht

/-- The answers of the reading carry the declared label and a word. -/
theorem recv_pinned (hR : RunFit decl hw dom dR run) {i : Nat} {c : Ctx} {m : Message}
    (h : (readX dom dR ua run).event i = some (.recv c m)) : m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64 := by
  obtain ⟨hi, he⟩ := reading_at (h : (readRun (State.empty dom dR) [] run)[i]? = _)
  cases hr : run[i] with
  | recv c' m' =>
    have h1 := outside_at hR hi (.inl ⟨c', m', hr⟩) (by rw [hr]; rfl)
    rw [hr] at h1 he
    cases he
    exact ⟨h1.2.1, h1.2.2.1⟩
  | _ => rw [hr] at he; cases he

/-- With row 34 a random question is answered at most as often as it was asked. -/
theorem recv_counted (hR : RunFit decl hw dom dR run) (hf : hw.freshRandom = true) {i : Nat} {c : Ctx} {m : Message}
    (h : (readX dom dR ua run).event i = some (.recv c m)) (hm : decl.random m.qid ≠ []) :
    (readX dom dR ua run).recvCount i c m.qid < (readX dom dR ua run).askCount i c m.qid := by
  obtain ⟨hi, he⟩ := reading_at (h : (readRun (State.empty dom dR) [] run)[i]? = _)
  cases hr : run[i] with
  | recv c' m' =>
    have h1 := outside_at hR hi (.inl ⟨c', m', hr⟩) (by rw [hr]; rfl)
    rw [hr] at h1 he
    cases he
    have h2 := h1.2.2.2 hm hf
    obtain ⟨h3, h4⟩ := counts_agree (dR := dR) (ua := ua) (dom := dom) c m'.qid
      (not_mem_restore_of_keys hR.guar.cryptoHygienic) i (Nat.le_of_lt hi)
    show Execution.recvCount _ i c m'.qid < Execution.askCount _ i c m'.qid
    rw [h3, h4, List.countP_eq_length_filter, List.count, List.countP_eq_length_filter]
    exact h2
  | _ => rw [hr] at he; cases he

/-- The outside writes words. -/
theorem access_pinned (hR : RunFit decl hw dom dR run) {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (he : (readX dom dR ua run).event i = some (.access h e a d))
        (ho : decl.outside e.ctx = true) : e.value < 2 ^ 64 := by
  obtain ⟨hi, he'⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  cases hr : run[i] with
  | access c via ev b dur =>
    have hc : run[i].ctx = e.ctx := by
      rw [reading_step_ctx hR hi he']
      rfl
    have h1 := outside_at hR hi (.inr (.inr (by rw [hc]; exact ho))) (by rw [hr]; rfl)
    rw [hr] at h1 he'
    cases he'
    exact h1.2.2.2.2.2.2.2.2.2.2.2.2.1
  | _ => rw [hr] at he'; cases he'

/-- A fault of the memory leaves a word. -/
theorem fault_pinned (hR : RunFit decl hw dom dR run) {i l v : Nat}
    (he : (readX dom dR ua run).event i = some (.fault l v)) : v < 2 ^ 64 := by
  obtain ⟨hi, he'⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  cases hr : run[i] with
  | fault l' v' =>
    have h1 := outside_at hR hi (.inr (.inl ⟨l', v', hr⟩)) (by rw [hr]; rfl)
    rw [hr] at h1 he'
    cases he'
    exact h1.2
  | _ => rw [hr] at he'; cases he'

section outside

variable {outside device : Ctx → Bool} {clearance : Ctx → Nat} {t₀ : Ctx → TCtl} {im : Nat → Nat} {x : Execution}

/-- A cell the outside creates carries its clearance and belongs to its domain. -/
theorem alloc_pinned (hx : ExecutionOfFrom code hw outside device clearance dom t₀ im ua x) {i : Nat} {c : Ctx}
    {base size gen owner label purpose dur shp : Nat} {kind : CellKind} {ly : Nat → Option (Nat × Nat)}
    (h : x.event i = some (.alloc c base size gen owner label kind purpose dur ly shp)) (ho : outside c = true) :
    label = clearance c ∧ owner = dom c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := hx
  obtain ⟨evs, h2, _, h3⟩ := h1 c
  rcases h3 ho _ (h2.1 i _ h (.inl ⟨rfl, rfl⟩)) with ⟨_, h4⟩ | ⟨_, _, h4, _⟩ | ⟨_, _, h4, _⟩ | h4 | h4 |
    ⟨_, _, _, _, _, _, _, _, h4, _, _, _, _, _, _, _, h5, h6, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, h4, _⟩
        |
    ⟨_, _, _, h4, _⟩ | ⟨_, _, _, h4, _⟩ | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
  exact ⟨h5, h6⟩

/-- The same for a cell created with contents left in it, which only hardware without row 31 creates. -/
theorem allocFresh_pinned (hx : ExecutionOfFrom code hw outside device clearance dom t₀ im ua x) {i : Nat} {c : Ctx}
    {base size gen owner label purpose dur shp : Nat} {kind : CellKind} {ly : Nat → Option (Nat × Nat)}
        {content : Nat → Nat}
    (h : x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content))
    (ho : outside c = true) : label = clearance c ∧ owner = dom c ∧ hw.zeroesFresh = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := hx
  obtain ⟨evs, h2, _, h3⟩ := h1 c
  rcases h3 ho _ (h2.1 i _ h (.inl ⟨rfl, rfl⟩)) with ⟨_, h4⟩ | ⟨_, _, h4, _⟩ | ⟨_, _, h4, _⟩ | h4 | h4 |
    ⟨_, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h4, h7, _, _, _, _, _, _, _, _, _, h5, h6⟩ | ⟨_, _, _,
        h4, _⟩ |
    ⟨_, _, _, h4, _⟩ | ⟨_, _, _, h4, _⟩ | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
  exact ⟨h5, h6, h7⟩

/-- A handle the outside grants is labelled with its clearance. -/
theorem grant_pinned (hx : ExecutionOfFrom code hw outside device clearance dom t₀ im ua x) {i : Nat} {c d : Ctx}
    {hh : Handle} {a : Option Nat} {shp : Nat} (h : x.event i = some (.grant c d hh a shp)) (ho : outside c = true) :
    shp = clearance c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := hx
  obtain ⟨evs, h2, _, h3⟩ := h1 c
  rcases h3 ho _ (h2.1 i _ h (.inl ⟨rfl, rfl⟩)) with ⟨_, h4⟩ | ⟨_, _, h4, _⟩ | ⟨_, _, h4, _⟩ | h4 | h4 |
    ⟨_, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, h4, _, h5, _⟩ |
    ⟨_, _, _, h4, _⟩ | ⟨_, _, _, h4, _⟩ | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
  exact h5

/-- A handle the outside shares is labelled with its clearance. -/
theorem share_pinned (hx : ExecutionOfFrom code hw outside device clearance dom t₀ im ua x) {i : Nat} {c d : Ctx}
    {hh : Handle} {shp : Nat} (h : x.event i = some (.share c d hh shp))
        (ho : outside c = true) : shp = clearance c := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ := hx
  obtain ⟨evs, h2, _, h3⟩ := h1 c
  rcases h3 ho _ (h2.1 i _ h (.inl ⟨rfl, rfl⟩)) with ⟨_, h4⟩ | ⟨_, _, h4, _⟩ | ⟨_, _, h4, _⟩ | h4 | h4 |
    ⟨_, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h4, _⟩ | ⟨_, _, _, h4, _⟩ |
    ⟨_, _, _, h4, _, h5, _⟩ | ⟨_, _, _, h4, _⟩ | ⟨_, _, h4⟩ | ⟨_, h4⟩ <;> cases h4
  exact h5

end outside

/-- A run of A from free registers and free timing cells that keeps A's guarantees, as an execution of B. -/
theorem reaches_execution {ctl₀ : Ctx → Ctl} {es : List (Option CEv)} {u : CSys} (hc : AdmissibleCtl code ctl₀)
    (hreach : ReachesBy (CStep code decl hw) ⟨State.empty dom dR, ctl₀, ua, []⟩ es u)
    (hg : RunGuarantees decl (State.empty dom dR) (emitted CEv.emit es) hw) (hcoh : hw.dmaCoherent = true) :
    RunOk decl hw dom dR (emitted CEv.emit es) ∧
      ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom (fun c => entryCtl (ctl₀ c)) (fun _ => 0) ua
        (readX dom dR ua (emitted CEv.emit es)) := by
  have hR : RunOk decl hw dom dR (emitted CEv.emit es) :=
    ⟨(reaches_origin hreach (fun _ h => absurd h List.not_mem_nil)
      (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2, hg, hcoh⟩
  exact ⟨hR, readX_executionOfFrom (fun c r => ((hc c).2.1 r).2.2.2.2.2.2.1) (fun c => .inl (entryCtl_ok (hc c)))
    (fun c => entryCtl_rel (hc c) _ 0) hreach (keeps_of_guarantees hg) hcoh (agree_confined hR) (agree_sharesConfined hR)⟩

/-- The declarations of a free start read by A's steps: only the recovery invariant differs, and no step reads it. -/
theorem step_recoverFrom {img : Nat → Nat} {u v : CSys} {e : Option CEv} (h : CStep code decl hw u e v) :
    CStep code (decl.recoverFrom img) hw u e v := by
  cases h with
  | act h1 h2 h3 h4 h5 h6 => exact .act h1 h2 h3 h4 h5 h6
  | env h1 h2 => exact .env (by revert h1; rename_i r _; cases r <;> exact id) h2
  | spec h1 h2 h3 h4 h5 h6 h7 => exact .spec h1 h2 h3 h4 h5 h6 h7
  | noise h1 => exact .noise h1
  | glitch h1 h2 h3 h4 h5 => exact .glitch h1 h2 h3 h4 h5
  | undSet h1 h2 h3 h4 h5 h6 h7 => exact .undSet h1 h2 h3 h4 h5 h6 h7
  | restore h1 => exact .restore h1
  | clockJump h1 => exact .clockJump h1
  | undRegRead h1 h2 h3 => exact .undRegRead h1 h2 h3
  | physObsCF h1 h2 h3 => exact .physObsCF h1 h2 h3
  | glitchPc h1 h2 h3 h4 h5 h6 => exact .glitchPc h1 h2 h3 h4 h5 h6

theorem reaches_recoverFrom {img : Nat → Nat} {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es v) : ReachesBy (CStep code (decl.recoverFrom img) hw) u es v := by
  induction h with
  | refl u => exact .refl u
  | cons e h1 _ ih => exact .cons e (step_recoverFrom h1) ih

/-- A run of A that keeps what the coupling needs, read event by event, is an execution of B with everything the goal
    pins about the outside, whatever other guarantee it breaks. -/
theorem coupled_fit (M : CodeModel) {p : String} (hcoh : hw.dmaCoherent = true) {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p hw) (M.init p) es u)
    (hg : RunKeeps (M.decl p) (M.start p) (emitted CEv.emit es) hw)
    (hc : Confined (readX (M.initDom p) (durableOfText p) (fun _ => 0) (emitted CEv.emit es)))
    (hs : SharesConfined (readX (M.initDom p) (durableOfText p) (fun _ => 0) (emitted CEv.emit es))) :
    M.execsB p hw (readX (M.initDom p) (durableOfText p) (fun _ => 0) (emitted CEv.emit es)) := by
  have hR : RunFit (M.decl p) hw (M.initDom p) (durableOfText p) (emitted CEv.emit es) :=
    ⟨(reaches_origin hr (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_keys hg.cryptoHygienic)).2, hg, hcoh⟩
  have hx := readX_executionOf hr hg hcoh hc hs
  exact ⟨hx, rfl, fun _ _ _ h => recv_pinned hR h, fun h _ _ _ h1 h2 => recv_counted hR h h1 h2,
    fun _ _ _ _ _ h h1 => access_pinned hR h h1, fun _ _ _ h => fault_pinned hR h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h h1 => alloc_pinned hx h h1,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h1 => allocFresh_pinned hx h h1, fun _ _ _ _ _ _ h h1 => grant_pinned hx h h1,
    fun _ _ _ _ _ h h1 => share_pinned hx h h1⟩

/-- The coupling from the start of the program. -/
theorem coupled (M : CodeModel) {p : String} (hcoh : hw.dmaCoherent = true)
    (hg : ∀ es u, ReachesBy (M.step p hw) (M.init p) es u →
      RunGuarantees (M.decl p) (M.start p) (emitted CEv.emit es) hw) : ∀ x, M.execsA p hw x → M.execsB p hw x := by
  rintro x ⟨es, u, hr, rfl⟩
  have h1 := hg es u hr
  have hR : RunOk (M.decl p) hw (M.initDom p) (durableOfText p) (emitted CEv.emit es) :=
    ⟨(reaches_origin hr (fun _ h => absurd h List.not_mem_nil)
      (not_mem_restore_of_cryptoHygienic h1.cryptoHygienic)).2, h1, hcoh⟩
  exact coupled_fit M hcoh hr (keeps_of_guarantees h1) (agree_confined hR) (agree_sharesConfined hR)

/-- A free start without a durable region is the empty state. -/
theorem admissible_empty {s : State} (h : AdmissibleStart s) (h1 : s.durRegion = none) :
    s = State.empty s.dom none ∧ s.durable = fun _ => 0 := by
  have h2 := (admissibleStart_iff s).mp h
  rw [h1] at h2
  exact ⟨h2, by rw [h2]; rfl⟩

/-- The coupling from every free start. -/
theorem coupled_free (M : CodeModel) {p : String} (hcoh : hw.dmaCoherent = true) (hd : durableOfText p = none)
    {s : State} {ctl : Ctx → Ctl} (h1 : AdmissibleStart s) (h2 : s.dom = M.initDom p)
        (h3 : s.durRegion = durableOfText p)
    (h4 : AdmissibleCtl (M.code p) ctl)
    (hg : ∀ es u, ReachesBy (M.step p hw) ⟨s, ctl, ua, []⟩ es u →
      RunGuarantees ((M.decl p).recoverFrom s.durable) s (emitted CEv.emit es) hw) :
    ∀ x, M.execsAFrom p hw s ctl ua x →
      ∃ t0, CtlAgrees ctl t0 ∧ AdmissibleTCtl (M.code p) t0 ∧ M.execsBFrom p hw t0 s.durable ua x := by
  rintro x ⟨_, _, _, _, es, u, hr, rfl⟩
  obtain ⟨h5, h6⟩ := admissible_empty h1 (h3.trans hd)
  have h7 := hg es u hr
  rw [h2] at h5
  rw [h6] at h7
  rw [h6, hd]
  subst h5
  obtain ⟨hR, hx⟩ := reaches_execution h4 (reaches_recoverFrom hr) h7 hcoh
  refine ⟨fun c => entryCtl (ctl c), fun c => ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun m => ?_⟩,
    fun c => entryCtl_ok (h4 c), hx, hd.symm, fun c => entryCtl_ok (h4 c), fun _ _ _ h => recv_pinned hR.fit h,
    fun h _ _ _ h1 h2 => recv_counted hR.fit h h1 h2,
    fun _ _ _ _ _ h h1 => access_pinned hR.fit h h1, fun _ _ _ h => fault_pinned hR.fit h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ h h1 => alloc_pinned hx h h1,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h1 => allocFresh_pinned hx h h1, fun _ _ _ _ _ _ h h1 => grant_pinned hx h h1,
    fun _ _ _ _ _ h h1 => share_pinned hx h h1⟩
  rw [((h4 c).2.1 m).2.2.2.2.1]
  rfl

end Gabbro.Core.AB
