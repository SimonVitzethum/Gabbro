module

public import Core.Trusted.Proofs.K3.M1.Inout.ClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B classification for the ask-once family (assignment K3-W2): a thread of the
  family from its entry runs the five body instructions in order, owing the tick and
  touch of each; transient runs stand at a body address, answers arrive at label `0`
  (from the execution's receive clause), and every other context does nothing but
  crash (no spawn occurs, as in `b_class`). The control invariant tracks the owed
  instruction and the address it leaves, the taken answer in message register `1`,
  and register `2` holding its payload once the payload read is done.
-/

/-- The control invariant of a context thread of the ask-once family. -/
def InoutBCtlInv (t : TCtl) : Prop :=
  (∀ r, r ≠ 2 → t.reg r = 0) ∧ t.reg 2 < 2 ^ 64 ∧ (∀ r, t.lab r = 0) ∧
  (∀ r, t.rel r = false) ∧ (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msgLab r = 0) ∧ t.ctl = [] ∧ (∀ r, r ≠ 1 → t.msg r = none) ∧
  ∀ j m, t.msg 1 = some (j, m) → m.qid = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64

/-- The thread invariant of the ask-once family: the control invariant, the owed
    instruction (if any) leaving at the address it should, and register `2` holding
    the taken payload once the payload read is done. -/
def InoutBInv (base : Nat) (t : TCtl) : Prop :=
  InoutBCtlInv t ∧
  ((t.owed = none ∧ ((t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨
      t.pc = base + 3 ∨ t.pc = base + 4))) ∨
   (∃ p, t.owed = some p ∧ ((p.ins = .ask 0 ∧ t.pc = base + 1) ∨
     (p.ins = .take 1 0 ∧ t.pc = base + 2) ∨
     (p.ins = .msgPayload 2 1 ∧ t.pc = base + 3) ∨
     (p.ins = .send 0 2 0 0 false none ∧ t.pc = base + 4) ∨
     (p.ins = .jump (base + 1) ∧ t.pc = base + 1)))) ∧
  ((t.pc = base + 3 ∨ t.pc = base + 4) →
    t.reg 2 = ((t.msg 1).elim 0 fun p => p.2.payload))

/-- An event of a thread of the ask-once family. -/
def AllowedBEvInout (base : Nat) (c : Ctx) (e : Ev) : Prop :=
  e = .ask c 0 ∨ (∃ v, e = .send c ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, e = .tick c d _rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4)

/-- An event of an execution of the ask-once family. -/
def BEventFormInout (base : Nat) (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
  (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4)) ∨
  (∃ cell w, e = .noise cell w) ∨ ∃ l, e = .writeBack l

/-- The starting control of a context in the ask-once family keeps the invariant. -/
theorem bInv_init_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) (c : Ctx) : InoutBInv base (TCtl.init (M.code txt) c) := by
  refine ⟨⟨fun _ _ => rfl, pow_pos (show (0 : Nat) < 2 by omega) 64, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ _ => rfl,
    ?_⟩, Or.inl ⟨rfl, Or.inl ?_⟩, ?_⟩
  · intro j m hm
    change (TCtl.init (M.code txt) c).msg 1 = some (j, m) at hm
    simp only [TCtl.init] at hm
    cases hm
  · show (M.code txt).entry c = base
    exact F.entryEq c
  · intro hbad
    have hpcv : (TCtl.init (M.code txt) c).pc = base := F.entryEq c
    rcases hbad with h | h <;> omega

/-- Closing the branches of an invariant thread control changes no field but the
    (empty) branch list. -/
theorem bInv_atJoin_inout {base : Nat} {t : TCtl} (ht : InoutBInv base t)
    (joinAt : Nat → Option Nat) : InoutBInv base (t.atJoin joinAt) := by
  obtain ⟨hctl, howed, hsend⟩ := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hctl
  refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, h10⟩, howed, hsend⟩
  simp only [TCtl.atJoin, h8, List.filter_nil]

/-- The address of an invariant thread control. -/
theorem bInv_pc_inout {base : Nat} {t : TCtl} (ht : InoutBInv base t) :
    t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨ t.pc = base + 3 ∨
    t.pc = base + 4 := by
  obtain ⟨-, howed, -⟩ := ht
  rcases howed with ⟨-, hpc⟩ | ⟨p, -, hcorr⟩
  · exact hpc
  · rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
    · exact Or.inr (Or.inl hpc)
    · exact Or.inr (Or.inr (Or.inl hpc))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
    · exact Or.inr (Or.inl hpc)

/-- Thread classification for the ask-once family (`thread_inout_class`): by induction
    on the thread derivation, every event of a context starting from an invariant
    control is allowed, under hardware whose registers do not fault and answers at
    label `0` with word payloads. -/
theorem thread_inout_class {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    (hrecv : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      InoutBInv base t → ∀ p ∈ evs, AllowedBEvInout base c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨hctl, howed, hsend⟩ := ht
    obtain ⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctl0, hmsg, hmsg1⟩ := hctl
    have hctlA : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl0, List.filter_nil]
    have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
      simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
    have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun h => Nat.succ_ne_zero 1 h.symm)
    have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
    · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
        F.instrCases _ _ hins
      · cases hs
      · cases hs with
        | @take _ _ j msg hev hqid hhb hnc hmax =>
          set t' := { t.atJoin (M.code txt).joinAt with
            msg := fun r => if r = 1 then some (j, msg) else
              (t.atJoin (M.code txt).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r,
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
          have hsucc : InoutBInv base
              { t' with
                owed := some ⟨.take 1 0, t.view (.take 1 0),
                  t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, ?_, hctlA, ?_, ?_⟩,
              Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · intro r
              by_cases hr1 : r = 1
              · subst hr1
                show (if 1 = 1 then joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).msgLab 1) = 0
                rw [if_pos rfl, hlabA0, hctlLabA]
                simp only [joinLabel, Nat.or_zero]
              · show (if r = 1 then joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).msgLab r) = 0
                rw [if_neg hr1]
                exact hmsgLab r
            · intro r hr
              show (if r = 1 then some (j, msg)
                  else (t.atJoin (M.code txt).joinAt).msg r) = none
              rw [if_neg hr]
              exact hmsg r hr
            · intro j' m' hm'
              have hm2 : (if 1 = 1 then some (j, msg)
                  else (t.atJoin (M.code txt).joinAt).msg 1) = some (j', m') := hm'
              rw [if_pos rfl] at hm2
              cases hm2
              obtain ⟨hlab0, hpay0⟩ := hrecv j c msg hev
              exact ⟨by rw [hqid, hregA0], hlab0, hpay0⟩
            · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
              show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
              rw [hpc]
            · intro hbad
              rcases hbad with hbad | hbad
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3 at hbad
                rw [hpc] at hbad
                omega
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4 at hbad
                rw [hpc] at hbad
                omega
          exact ih hsucc q hq
        | @takeNone _ _ hnone =>
          set t' := { t.atJoin (M.code txt).joinAt with
            msg := fun r => if r = 1 then none else
              (t.atJoin (M.code txt).joinAt).msg r,
            msgLab := fun r => if r = 1 then
              joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                ((t.atJoin (M.code txt).joinAt).ctlLab)
              else (t.atJoin (M.code txt).joinAt).msgLab r,
            pc := (t.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
          have hsucc : InoutBInv base
              { t' with
                owed := some ⟨.take 1 0, t.view (.take 1 0),
                  t.touchOf t' (.take 1 0), hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, ?_, hctlA, ?_, ?_⟩,
              Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · intro r
              by_cases hr1 : r = 1
              · subst hr1
                show (if 1 = 1 then joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).msgLab 1) = 0
                rw [if_pos rfl, hlabA0, hctlLabA]
                simp only [joinLabel, Nat.or_zero]
              · show (if r = 1 then joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).msgLab r) = 0
                rw [if_neg hr1]
                exact hmsgLab r
            · intro r hr
              show (if r = 1 then none
                  else (t.atJoin (M.code txt).joinAt).msg r) = none
              rw [if_neg hr]
              exact hmsg r hr
            · intro j' m' hm'
              have hm2 : (if 1 = 1 then none
                  else (t.atJoin (M.code txt).joinAt).msg 1) = some (j', m') := hm'
              rw [if_pos rfl] at hm2
              cases hm2
            · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
              show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
              rw [hpc]
            · intro hbad
              rcases hbad with hbad | hbad
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3 at hbad
                rw [hpc] at hbad
                omega
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4 at hbad
                rw [hpc] at hbad
                omega
          exact ih hsucc q hq
      · cases hs with
        | @msgPayload _ _ =>
          have hlab2 : joinLabel (joinLabel
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
              (((t.atJoin (M.code txt).joinAt).msgLab 1)))
              (((t.atJoin (M.code txt).joinAt)).ctlLab) = 0 := by
            have hml : ((t.atJoin (M.code txt).joinAt)).msgLab 1 = 0 := hmsgLab 1
            cases hm1 : ((t.atJoin (M.code txt).joinAt)).msg 1 with
            | none =>
              simp only [hm1, Option.elim_none, hml, hctlLabA, joinLabel, Nat.or_zero]
            | some p =>
              have hmprop := hmsg1 p.1 p.2 hm1
              simp only [hm1, Option.elim_some, hmprop.2.1, hml, hctlLabA, joinLabel,
                Nat.or_zero]
          set t' := (((t.atJoin (M.code txt).joinAt).put 2
              (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
              (joinLabel (joinLabel
                (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
                (((t.atJoin (M.code txt).joinAt).msgLab 1)))
                (((t.atJoin (M.code txt).joinAt)).ctlLab))).next with ht'def
          have hsucc : InoutBInv base
              { t' with
                owed := some ⟨.msgPayload 2 1, t.view (.msgPayload 2 1),
                  t.touchOf t' (.msgPayload 2 1), hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · intro r' hr'
              show (if r' = 2 then
                  (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
                    fun p => p.2.payload) % 2 ^ 64
                else (t.atJoin (M.code txt).joinAt).reg r') = 0
              by_cases hrr : r' = 2
              · subst hrr
                exact absurd rfl hr'
              · rw [if_neg hrr]
                exact hreg r' hr'
            · show (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
                  fun p => p.2.payload) % 2 ^ 64 < 2 ^ 64
              exact Nat.mod_lt _ (pow_pos (show (0 : Nat) < 2 by omega) 64)
            · intro r'
              show (if r' = 2 then joinLabel (joinLabel
                  (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.label)
                  (((t.atJoin (M.code txt).joinAt).msgLab 1)))
                  (((t.atJoin (M.code txt).joinAt)).ctlLab)
                else (t.atJoin (M.code txt).joinAt).lab r') = 0
              by_cases hrr : r' = 2
              · subst hrr
                rw [if_pos rfl]
                exact hlab2
              · rw [if_neg hrr]
                exact hlab r'
            · intro r'
              show (if r' = 2 then false
                else (t.atJoin (M.code txt).joinAt).rel r') = false
              by_cases hrr : r' = 2
              · subst hrr
                rw [if_pos rfl]
              · rw [if_neg hrr]
                exact hrel r'
            · intro r'
              exact hcap r'
            · intro r'
              exact hcapLab r'
            · intro r'
              exact hmsgLab r'
            · exact hctlA
            · intro r' hr'
              show (t.atJoin (M.code txt).joinAt).msg r' = none
              exact hmsg r' hr'
            · intro j' m' hm'
              exact hmsg1 j' m' hm'
            · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))
              show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3
              rw [hpc]
            · intro hbad
              rcases hbad with hbad | hbad
              · show (((t.atJoin (M.code txt).joinAt).msg 1).elim 0
                    fun p => p.2.payload) % 2 ^ 64 =
                  (((t.atJoin (M.code txt).joinAt).msg 1).elim 0 fun p => p.2.payload)
                cases hm1 : ((t.atJoin (M.code txt).joinAt)).msg 1 with
                | none =>
                  simp only [hm1, Option.elim_none]
                | some p =>
                  have hmprop := hmsg1 p.1 p.2 hm1
                  simp only [hm1, Option.elim_some]
                  exact Nat.mod_eq_of_lt hmprop.2.2
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4 at hbad
                rw [hpc] at hbad
                omega
          exact ih hsucc q hq
      · cases hs
      · cases hs with
        | @jump _ =>
          have hsucc : InoutBInv base
              { { (t.atJoin (M.code txt).joinAt) with pc := base + 1 } with
                owed := some ⟨.jump (base + 1), t.view (.jump (base + 1)),
                  t.touchOf ({ (t.atJoin (M.code txt).joinAt) with pc := base + 1 }) (.jump (base + 1)), hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
              hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            · intro hbad
              rcases hbad with hbad | hbad <;> omega
          exact ih hsucc q hq
    · rw [h0] at hown
      cases hown
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨hctl, howed, hsend⟩ := ht
    obtain ⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctl0, hmsg, hmsg1⟩ := hctl
    have hctlA : (t.atJoin (M.code txt).joinAt).ctl = [] := by
      simp only [TCtl.atJoin, hctl0, List.filter_nil]
    have hctlLabA : (t.atJoin (M.code txt).joinAt).ctlLab = 0 := by
      simp only [TCtl.ctlLab, hctlA, List.foldl_nil]
    have hregA0 : (t.atJoin (M.code txt).joinAt).reg 0 = 0 :=
      hreg 0 (fun h => Nat.succ_ne_zero 1 h.symm)
    have hlabA0 : (t.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
    rcases howed with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
    · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
        F.instrCases _ _ hins
      · cases hem with
        | @ask _ =>
          have hsucc : InoutBInv base
              { (t.atJoin (M.code txt).joinAt).next with
                owed := some ⟨.ask 0, t.view (.ask 0),
                  t.touchOf ((t.atJoin (M.code txt).joinAt).next) (.ask 0), hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
              hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · exact Or.inl ⟨rfl, by
                show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 1
                rw [hpc]⟩
            · intro hbad
              rcases hbad with hbad | hbad
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3 at hbad
                rw [hpc] at hbad
                omega
              · show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4 at hbad
                rw [hpc] at hbad
                omega
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · refine Or.inl ?_
            show (.ask c ((t.atJoin (M.code txt).joinAt).reg 0)) = .ask c 0
            rw [hregA0]
          · exact ih hsucc q hq
      · cases hem
      · cases hem
      · cases hem with
        | @send _ _ _ _ _ _ _ hA =>
          have hai : _ = none := hA
          have hsucc : InoutBInv base
              { (t.atJoin (M.code txt).joinAt).next with
                owed := some ⟨.send 0 2 0 0 false none,
                  t.view (.send 0 2 0 0 false none),
                  t.touchOf ((t.atJoin (M.code txt).joinAt).next) (.send 0 2 0 0 false none),
                  hw.timingCell dm, w, false⟩ } := by
            refine ⟨⟨hreg, hreg2, hlab, hrel, hcap, hcapLab, hmsgLab, hctlA,
              hmsg, hmsg1⟩, Or.inr ⟨_, rfl, ?_⟩, ?_⟩
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by
                show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4
                rw [hpc]⟩)))
            · intro _
              exact hsend (Or.inl hpc)
          simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · refine Or.inr (Or.inl ⟨(t.atJoin (M.code txt).joinAt).reg 2, ?_, hreg2⟩)
            have hlabA2 : (t.atJoin (M.code txt).joinAt).lab 2 = 0 := hlab 2
            have hrelA2 : (t.atJoin (M.code txt).joinAt).rel 2 = false := hrel 2
            simp only [hregA0, hlabA0, hlabA2, hrelA2, hctlLabA, hai, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte, joinLabel_zero_zero]
          · exact ih hsucc q hq
      · cases hem
    · rw [h0] at hown
      cases hown
  | @tick t p i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨hctl, howed, hsend⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : InoutBInv base { t with owed := some { p0 with ticked := true } } :=
        ⟨hctl, Or.inr ⟨_, rfl, hcorr⟩, hsend⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view, p0.ins.readsArrival,
          rfl⟩))
      · exact ih hsucc q hq
  | @touch t p i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨hctl, howed, hsend⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : InoutBInv base { t with owed := none } := by
        refine ⟨hctl, Or.inl ⟨rfl, ?_⟩, hsend⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr (Or.inl hpc)
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p.cell,
          hw.touch (x.uarchAt i p.cell) p.ins p.touch, rfl⟩)))
      · exact ih hsucc q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    obtain ⟨-, howed, -⟩ := ht
    rcases howed with ⟨-, hpc⟩ | ⟨p0, h0, hcorr⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, hw.timingCell dm,
          w, sc, ds, rfl, ?_⟩))))))
        rw [hpcEq]
        exact hpc
      · exact ih ht q hq
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ih (bInv_init_inout F c) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.Inout
