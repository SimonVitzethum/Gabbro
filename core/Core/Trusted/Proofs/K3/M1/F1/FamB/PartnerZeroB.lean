module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.PartnerExecB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Zeroing secret answer payloads at a level `ℓ`, and restoring them (assignment K3-W1c,
  part 4): `zeroEv ℓ` keeps an answer exactly when its label flows to `ℓ` and zeroes its
  payload otherwise; it is a `recvOnly` map. `restoreMap x j` is the inverse on the first
  `j` events of an execution `x`: it puts the answers of `x` back where a partner
  execution has answers with the same question and label, and is the identity elsewhere.
  Both preserve the low inputs, low outputs, noise list and shared timing cells of a
  family execution, because the classified events other than answers are fixed and an
  answer's label decides its visibility.
-/

/-- Zeroing the payload of every answer whose label does not flow to `ℓ`. -/
def zeroEv (ℓ : Nat) : Ev → Ev
  | .recv c m => if Flows m.label ℓ then .recv c m else .recv c { m with payload := 0 }
  | e => e

/-- Zeroing fixes every non-answer event. -/
theorem zeroEv_of_not_recv {ℓ : Nat} {e : Ev} (h : ∀ c m, e ≠ .recv c m) : zeroEv ℓ e = e := by
  cases e with
  | recv c m => exact (h c m rfl).elim
  | _ => rfl

/-- Zeroing keeps an answer whose label flows to the level. -/
theorem zeroEv_recv_of_flows {ℓ c : Nat} {m : Message} (h : Flows m.label ℓ) :
    zeroEv ℓ (.recv c m) = .recv c m := by
  show (if Flows m.label ℓ then Ev.recv c m else Ev.recv c { m with payload := 0 }) =
    Ev.recv c m
  rw [if_pos h]

/-- Zeroing zeroes an answer whose label does not flow to the level. -/
theorem zeroEv_recv_of_not_flows {ℓ c : Nat} {m : Message} (h : ¬ Flows m.label ℓ) :
    zeroEv ℓ (.recv c m) = .recv c { m with payload := 0 } := by
  show (if Flows m.label ℓ then Ev.recv c m else Ev.recv c { m with payload := 0 }) =
    Ev.recv c { m with payload := 0 }
  rw [if_neg h]

/-- Zeroing is a `recvOnly` map. -/
theorem zeroEv_recvOnly (ℓ : Nat) : recvOnly (fun _ e => zeroEv ℓ e) := by
  intro i e
  by_cases he : ∃ c m, e = .recv c m
  · obtain ⟨c, m, rfl⟩ := he
    by_cases hf : Flows m.label ℓ
    · exact Or.inl (zeroEv_recv_of_flows hf)
    · exact Or.inr ⟨c, m, { m with payload := 0 }, rfl, zeroEv_recv_of_not_flows hf, rfl, rfl,
        by show (0 : Nat) < 2 ^ 64; omega⟩
  · refine Or.inl ?_
    exact zeroEv_of_not_recv (fun c m hc => he ⟨c, m, hc⟩)

/-- Restoring the answers of `x` on the first `j` events: an answer is replaced by the
    answer `x` carries at that index when it is an answer to the same question at the
    same label; everything else is unchanged. -/
def restoreEv (x : Execution) (j i : Nat) : Ev → Ev
  | .recv c m => if i < j then
      match x.event i with
      | some (.recv c2 m2) =>
        if c2 = c ∧ m2.qid = m.qid ∧ m2.label = m.label then .recv c m2 else .recv c m
      | _ => .recv c m
    else .recv c m
  | e => e

/-- Restoring is a `recvOnly` map over an execution: a restored answer keeps question
    and label, and its payload is a word because the original execution's answers are. -/
theorem restoreEv_recvOnly {M : CodeModel} {p : String} {x : Execution} {h : Hw}
    (hx : M.execsB p h x) (j : Nat) : recvOnly (restoreEv x j) := by
  obtain ⟨-, -, hrecv, -, -, -⟩ := hx
  intro i e
  by_cases he : ∃ c m, e = .recv c m
  · obtain ⟨c, m, rfl⟩ := he
    by_cases hij : i < j
    · cases hxi : x.event i with
      | none =>
        refine Or.inl ?_
        simp only [restoreEv, hij, ↓reduceIte, hxi]
      | some e0 =>
        cases e0 with
        | recv c2 m2 =>
          by_cases hcond : c2 = c ∧ m2.qid = m.qid ∧ m2.label = m.label
          · refine Or.inr ⟨c, m, m2, rfl, ?_, hcond.2.1, hcond.2.2, (hrecv i c2 m2 hxi).2⟩
            simp only [restoreEv, hij, ↓reduceIte, hxi, if_pos hcond]
          · refine Or.inl ?_
            simp only [restoreEv, hij, ↓reduceIte, hxi, hcond]
        | _ =>
          refine Or.inl ?_
          simp only [restoreEv, hij, ↓reduceIte, hxi]
    · refine Or.inl ?_
      simp only [restoreEv, hij, ↓reduceIte]
  · refine Or.inl ?_
    cases e with
    | recv c m => exact (he ⟨c, m, rfl⟩).elim
    | _ => rfl

/-- Restoring at or after `j` is the identity, and on non-answers everywhere. -/
theorem restoreEv_of_ge {x : Execution} {j i : Nat} (h : j ≤ i) (e : Ev) :
    restoreEv x j i e = e := by
  by_cases he : ∃ c m, e = .recv c m
  · obtain ⟨c, m, rfl⟩ := he
    have hij : ¬ i < j := by omega
    simp only [restoreEv, hij, ↓reduceIte]
  · cases e with
    | recv c m => exact (he ⟨c, m, rfl⟩).elim
    | _ => rfl

/-- The partner under zeroing at `ℓ` is secret-free: an answer above `ℓ` carries payload
    `0`, and no access occurs in a family execution. -/
theorem secretsZero_zeroRecvMap {M : CodeModel} {p : String} {head lbl ch : Nat}
    {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) (ℓ : Nat) :
    (recvMap (fun _ e => zeroEv ℓ e) x).SecretsZero (M.decl p).outside (M.decl p).clearance ℓ := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  have hformz : ∀ i e, (recvMap (fun _ e => zeroEv ℓ e) x).event i = some e →
      f1BEventForm head lbl ch qlab e :=
    fun i e hi => f1BEventForm_recvMap (zeroEv_recvOnly ℓ) hform hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c m' hi hnot
    obtain ⟨m, hi0, hqid, hlab⟩ := recvMap_event_recv_elim (zeroEv_recvOnly ℓ) hi
    by_cases hf : Flows m.label ℓ
    · exact (hnot (by rw [hlab]; exact hf)).elim
    · have he2 : (recvMap (fun _ e => zeroEv ℓ e) x).event i =
          some (.recv c { m with payload := 0 }) := by
        show (x.event i).map (fun e => zeroEv ℓ e) = some (.recv c { m with payload := 0 })
        rw [hi0, Option.map_some, zeroEv_recv_of_not_flows hf]
      rw [he2] at hi
      cases hi
      rfl
  · intro i hh e a d hev _ _ _
    rcases hformz i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c b sz g o l k pu du ly shp hev hout _
    rcases hformz i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh a shp hev hout _ _
    rcases hformz i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · intro i c d hh shp hev hout _
    rcases hformz i _ hev with heq | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ | heq |
      ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq

/-- Two functions agreeing on a list agree in `flatMap` over it. -/
theorem flatMap_congr_mem {α β : Type} {f g : α → List β} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The low inputs of a partner execution agree with the original when the partner map
    fixes every answer whose label flows to the level: answers above the level are
    invisible on both sides, and every other classified event is fixed. -/
theorem lowInputs_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {ℓ : Nat}
    (hflows : ∀ i c m, x.event i = some (.recv c m) → Flows m.label ℓ →
      φ i (.recv c m) = .recv c m) :
    (recvMap φ x).lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ =
      x.lowInputs (M.decl p).outside (M.decl p).clearance h.wall h.isolated ℓ := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  have hin : ∀ i, (recvMap φ x).inputOf (M.decl p).outside (M.decl p).clearance ℓ i ((recvMap φ x).event i) =
      x.inputOf (M.decl p).outside (M.decl p).clearance ℓ i (x.event i) := by
    intro i
    cases hxi : x.event i with
    | none => simp only [recvMap, hxi, Option.map_none, Execution.inputOf]
    | some e =>
      have hz : (recvMap φ x).event i = some (φ i e) := by
        show (x.event i).map (φ i) = some (φ i e)
        rw [hxi, Option.map_some]
      rcases hform i e hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · by_cases hf : Flows m.label ℓ
        · rw [hz, hflows i 0 m hxi hf]
          simp only [Execution.inputOf, hf, ↓reduceIte]
        · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m2, he, h2, -, hlab, -⟩
          · rw [hz, h1]
            simp only [Execution.inputOf, hf, ↓reduceIte]
          · cases he
            rw [hz, h2]
            have hnf : ¬ Flows m2.label ℓ := by rw [hlab]; exact hf
            simp only [Execution.inputOf, hnf, hf, ↓reduceIte]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.inputOf]
  simp only [Execution.lowInputs]
  apply filterMap_congr_mem
  intro i _
  rw [hin i, wallAt_recvMap hφ x h.wall i]

/-- The low outputs of a partner execution agree with the original: the only observed
    classified event is the send, which the partner fix, and the views are empty. -/
theorem lowOutputs_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {ℓ : Nat} :
    (recvMap φ x).lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release (M.decl p).level h.isolated ℓ =
      x.lowOutputs h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
        (M.decl p).level h.isolated ℓ := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  have hobs : ∀ i, (recvMap φ x).obsOf h (M.decl p).outside h.confined (M.decl p).clearance
        (M.decl p).release ℓ i ((recvMap φ x).event i) =
      x.obsOf h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release ℓ i
        (x.event i) := by
    intro i
    cases hxi : x.event i with
    | none => simp only [recvMap, hxi, Option.map_none, Execution.obsOf]
    | some e =>
      have hz : (recvMap φ x).event i = some (φ i e) := by
        show (x.event i).map (φ i) = some (φ i e)
        rw [hxi, Option.map_some]
      rcases hform i e hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m2, he, h2, -, -, -⟩
        · rw [hz, h1]
          simp only [Execution.obsOf]
        · cases he
          rw [hz, h2]
          simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
      · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
        simp only [Execution.obsOf]
  have hview1 : ∀ i, x.viewOf (M.decl p).outside (M.decl p).level ℓ i = none := by
    intro i
    cases hxi : x.event i with
    | none => simp only [Execution.viewOf, hxi]
    | some e =>
      rcases hform i e hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;>
        simp only [Execution.viewOf, hxi]
  have hview2 : ∀ i, (recvMap φ x).viewOf (M.decl p).outside (M.decl p).level ℓ i = none := by
    intro i
    cases hxi : x.event i with
    | none => simp only [Execution.viewOf, recvMap, hxi, Option.map_none]
    | some e =>
      have hz : (recvMap φ x).event i = some (φ i e) := by
        show (x.event i).map (φ i) = some (φ i e)
        rw [hxi, Option.map_some]
      rcases hform i e hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
        ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m2, he, h2, -, -, -⟩
        · simp only [Execution.viewOf, hz, h1]
        · cases he
          simp only [Execution.viewOf, hz, h2]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
      · simp only [Execution.viewOf, hz] <;> rw [recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)] <;> simp only [Execution.viewOf]
  simp only [Execution.lowOutputs]
  apply flatMap_congr_mem
  intro i _
  rw [hobs i, hview1 i, hview2 i, wallAt_recvMap hφ x h.wall i]
  simp only [Option.toList_none, List.map_nil, List.append_nil]

/-- The noise list of a partner execution agrees with the original: noise and transient
    events are fixed, every other classified event carries no noise. -/
theorem noiseList_recvMap {M : CodeModel} {p : String} {head lbl ch : Nat} {qlab : Nat → Nat}
    (hInstr : ∀ pc i, (M.code p).instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, (M.code p).entry c = head)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) {φ : Nat → Ev → Ev} (hφ : recvOnly φ) :
    (recvMap φ x).noiseList = x.noiseList := by
  have hform : ∀ i e, x.event i = some e → f1BEventForm head lbl ch qlab e :=
    f1_b_class hInstr hentry hout hlabel hcpu hx
  simp only [Execution.noiseList]
  apply filterMap_congr_mem
  intro i _
  cases hxi : x.event i with
  | none => simp only [recvMap, hxi, Option.map_none, Option.bind_none]
  | some e =>
    have hz : (recvMap φ x).event i = some (φ i e) := by
      show (x.event i).map (φ i) = some (φ i e)
      rw [hxi, Option.map_some]
    rcases hform i e hxi with rfl | ⟨dd, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rcases hφ i (.recv 0 m) with h1 | ⟨c0, m0, m2, he, h2, -, -, -⟩
      · rw [hz, h1]
      · cases he
        rw [hz, h2]
        rfl
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]
    · rw [hz, recvOnly_of_ne_recv hφ (fun c0 m hc => by cases hc)]

/-- The shared timing cells seen along a partner execution agree with the original:
    timing-cell states and timelines agree pointwise. -/
theorem sharedSeen_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    (shared : Nat → Bool) (wall : List (Ctx × Nat) → Nat) :
    (recvMap φ x).sharedSeen shared wall = x.sharedSeen shared wall := by
  simp only [Execution.sharedSeen]
  congr 1
  apply List.map_congr_left
  intro j _
  congr 1
  · funext cell
    simp only [Execution.sharedViewAt, uarchAt_recvMap hφ x]
  · exact congrArg wall (timelineBefore_recvMap hφ x (j + 1))

end Gabbro.Core.Goal.M1.FamB
