module

public import Core.Trusted.Proofs.K3.B.EffectsB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Flows and current answers over machine B for `p0` (assignment K3-B5): following the code with
  its shadow from the empty shadow keeps the control invariant `BInv` and an untainted shadow
  (`shadowVisits_class`, by induction on `ShadowVisits` as `visits_bInv`): the send and the jump
  write no labelled register and open no branch, a crash restarts the shadow empty and planted
  memory faults touch only the memory answers, so at the send the shadow label is `0` within
  channel `0` and neither instruction depends on any answer.
-/

/-- An untainted shadow over `Nat`: every register label and answer list is empty, no handle
    register is tainted and no branch is open. -/
def BShadowInv (sh : Shadow Nat) : Prop :=
  (∀ r, sh.lab r = 0) ∧ (∀ r, sh.capLab r = 0) ∧ (∀ r, sh.ans r = []) ∧
    (∀ r, sh.capAns r = []) ∧ sh.ctl = []

/-- The empty shadow is untainted. -/
theorem bShadowInv_empty : BShadowInv Shadow.empty :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- Closing the branches at an address keeps a shadow untainted. -/
theorem bShadowInv_at {sh : Shadow Nat} (h : BShadowInv sh) (pc : Nat) :
    BShadowInv (sh.at pc) := by
  obtain ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ := h
  exact ⟨hlab, hcapLab, hans, hcapAns, by simp only [Shadow.at, hctl, List.filter_nil]⟩

/-- The shadow a crash leaves of an untainted shadow is untainted. -/
theorem bShadowInv_keepDur {sh : Shadow Nat} (h : BShadowInv sh) (inDur : Nat → Bool) :
    BShadowInv (sh.keepDur inDur) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩

/-- A send, jump or write step of the shadow: none of these instructions writes a labelled
    register, a handle register or opens a branch (the write's label is the shadow control
    label, which is `0` here), so an untainted shadow stays untainted. -/
theorem bShadowInv_step_p0 {sh : Shadow Nat} (h : BShadowInv sh) {pc : Nat}
    {ins : Instr} (hins : ins = .send 0 0 0 0 false none ∨ ins = .jump 0 ∨
      ins = .const 0 0) (post : Reg → Nat) (hpost : post 0 = 0)
    (join : Option Nat) (postCap : Reg → Nat) (msgAns : Reg → List Nat)
    (took : Option (Nat × Option Nat)) (words : List Nat) (tookLab freeLab : Nat) (ph : Nat) (phQ : Nat) :
    BShadowInv (sh.step pc ins join post postCap msgAns took words tookLab freeLab ph phQ) := by
  obtain ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ := h
  have hat := bShadowInv_at ⟨hlab, hcapLab, hans, hcapAns, hctl⟩ pc
  rcases hins with rfl | rfl | rfl
  · simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, rfl⟩
  · simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨hat.1, hat.2.1, hat.2.2.1, hat.2.2.2.1, rfl⟩
  · have hlb : (sh.at pc).inLab (.const 0 0) = 0 := by
      simp only [Shadow.inLab, Shadow.ctlLab, Instr.flow, hat.2.2.2.2, List.map_nil,
        List.append_nil, List.foldl_nil, Nat.zero_or]
    simp only [Shadow.step, Shadow.at, hctl, List.filter_nil, Instr.flow, List.mem_nil_iff,
      Bool.false_eq_true, ↓reduceIte, hlb, Shadow.inAns, Shadow.ctlAns, hat.2.2.1,
      hat.2.2.2.1, hat.2.2.2.2, List.flatMap_nil, List.append_nil, List.nil_append]
    refine ⟨fun r => ?_, hat.2.1, fun r => ?_, hat.2.2.2.1, rfl⟩
    · by_cases hr : r = 0
      · subst hr
        split
        · simp only [hpost, Shadow.inLab, Shadow.ctlLab, Instr.flow, hat.2.2.2.2,
            List.map_nil, List.append_nil, List.foldl_nil, Nat.zero_or, Nat.or_zero]
        · rename_i hmem
          exact absurd (List.mem_singleton_self 0) hmem
      · split
        · rename_i hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact absurd hmem hr
        · exact hat.1 r
    · by_cases hr : r = 0
      · subst hr
        split
        · simp only [Shadow.inAns, Instr.flow, hat.2.2.1, hat.2.2.2.1, Shadow.ctlAns,
            hat.2.2.2.2, List.flatMap_nil, List.append_nil, List.nil_append]
        · rename_i hmem
          exact absurd (List.mem_singleton_self 0) hmem
      · split
        · rename_i hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          exact absurd hmem hr
        · exact hat.2.2.1 r

/-- Planting memory faults one index at a time in an untainted shadow keeps it untainted: a
    planted fault changes only the memory answers and the bound. -/
theorem bShadowInv_foldlFaults {x : Execution} :
    ∀ (l : List Nat) {sh : Shadow Nat}, BShadowInv sh → BShadowInv (l.foldl (fun sh j =>
      if sh.faultsTo ≤ j then
        (match x.event j with
        | some (.fault l _) =>
            { sh with memAns := fun w => if w = l then [x.size] else sh.memAns w,
                      faultsTo := j + 1 }
        | _ => { sh with faultsTo := j + 1 })
      else sh) sh) := by
  intro l
  induction l with
  | nil =>
    intro sh h
    exact h
  | cons j l ih =>
    intro sh h
    simp only [List.foldl_cons]
    by_cases hj : sh.faultsTo ≤ j
    · cases hev : x.event j with
      | none =>
        simp only [hj, ↓reduceIte, hev]
        exact ih ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      | some e =>
        cases e <;> simp only [hj, ↓reduceIte, hev] <;>
          exact ih ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · simp only [hj, ↓reduceIte]
      exact ih h

/-- Planting the memory faults below a bound in an untainted shadow keeps it untainted. -/
theorem bShadowInv_applyFaults {x : Execution} {n : Nat} {sh : Shadow Nat} (h : BShadowInv sh) :
    BShadowInv (Shadow.applyFaults x n sh) :=
  bShadowInv_foldlFaults (List.range n) h

/-- Following the code of `p0` with its shadow from an invariant control and an untainted shadow
    keeps both, under hardware whose registers do not fault. -/
theorem shadowVisits_class {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) {c : Ctx} :
    ∀ {t : TCtl} {sh : Shadow Nat} {evs : List (Nat × Ev)} {u : TCtl} {sh' : Shadow Nat}
      {rest : List (Nat × Ev)},
      ShadowVisits x (M0.code p0) hw c t sh evs u sh' rest → BInv t → BShadowInv sh →
        BInv u ∧ BShadowInv sh' := by
  intro t sh evs u sh' rest hvis
  induction hvis with
  | @here t sh evs _ =>
    intro ht hsh
    exact ⟨ht, hsh⟩
  | @silent t t' u sh sh' ins evs rest dm w hown hins hs hdm _ ih =>
    intro ht hsh
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        cases hs with
        | const r v =>
          have hpc1 : t.pc + 1 = 4 := by rw [hpc]
          have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          refine ih ?_ ?_
          · refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)))))⟩
            · by_cases hr : r = 0
              · subst hr
                show (if (0 : Reg) = 0 then 0 % 2 ^ 64 else t.reg 0) = 0
                simp only [↓reduceIte, Nat.zero_mod]
              · show (if r = 0 then 0 % 2 ^ 64 else t.reg r) = 0
                rw [if_neg hr]
                exact hreg r
            · by_cases hr : r = 0
              · subst hr
                show (if (0 : Reg) = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab else t.lab 0) = 0
                simp only [↓reduceIte, TCtl.ctlLab, TCtl.atJoin, hctl, List.filter_nil,
                  List.foldl_nil]
              · show (if r = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab else t.lab r) = 0
                rw [if_neg hr]
                exact hlab r
            · by_cases hr : r = 0
              · subst hr
                show (if (0 : Reg) = 0 then false else t.rel 0) = false
                simp only [↓reduceIte]
              · show (if r = 0 then false else t.rel r) = false
                rw [if_neg hr]
                exact hrel r
          · show BShadowInv ((Shadow.applyFaults x (nextIndex x evs) sh).step t.pc (.const 0 0)
                ((M0.code p0).joinAt t.pc) ((((t.atJoin (M0.code p0).joinAt).put 0 0 (t.atJoin (M0.code p0).joinAt).ctlLab).next).lab)
                ((((t.atJoin (M0.code p0).joinAt).put 0 0 (t.atJoin (M0.code p0).joinAt).ctlLab).next).capLab)
                (fun m => ((t.msg m).map Prod.fst).toList)
                (tookB t (((t.atJoin (M0.code p0).joinAt).put 0 0 (t.atJoin (M0.code p0).joinAt).ctlLab).next) (.const 0 0))
                ((Instr.const 0 0).memWords (fun r => (t.cap r).base) t.addr)
                0 0 (x.size + 1) (2 ^ 64))
            exact bShadowInv_step_p0 (bShadowInv_applyFaults hsh) (Or.inr (Or.inr rfl)) _
              (by show (t.atJoin (M0.code p0).joinAt).ctlLab = 0
                  simp only [TCtl.ctlLab, TCtl.atJoin, hctl, List.filter_nil, List.foldl_nil])
              _ _ _ _ _ _ _ _ _
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
          have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          refine ih ?_ ?_
          · exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩
          · show BShadowInv ((Shadow.applyFaults x (nextIndex x evs) sh).step t.pc (.jump 0)
                ((M0.code p0).joinAt t.pc) ({ t.atJoin (M0.code p0).joinAt with pc := 0 }).lab
                ({ t.atJoin (M0.code p0).joinAt with pc := 0 }).capLab
                (fun m => ((t.msg m).map Prod.fst).toList)
                (tookB t { t.atJoin (M0.code p0).joinAt with pc := 0 } (.jump 0))
                ((Instr.jump 0).memWords (fun r => (t.cap r).base) t.addr) 0 0 (x.size + 1) (2 ^ 64))
            exact bShadowInv_step_p0 (bShadowInv_applyFaults hsh) (Or.inr (Or.inl rfl)) _ (hlab 0)
              _ _ _ _ _ _ _ _ _
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @emit t t' u sh sh' ins i e evs rest dm w hown hins hem hdm _ ih =>
    intro ht hsh
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨-, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ |
      ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩ | ⟨p0, h0, -, -, -⟩
    · obtain (⟨hpc, rins⟩ | ⟨hpc, rins⟩ | ⟨hpc, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hem
        cases hem
      · subst rins
        have hpc1 : t.pc + 1 = 5 := by rw [hpc]
        cases hem with
        | send q0 p0 lb ch rel auth ai hA =>
          have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
            simp only [TCtl.atJoin, hctl, List.filter_nil]
          refine ih ?_ ?_
          · exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
              Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)⟩
          · show BShadowInv ((Shadow.applyFaults x i sh).step t.pc (.send 0 0 0 0 false none)
                ((M0.code p0).joinAt t.pc) ((t.atJoin (M0.code p0).joinAt).next).lab
                ((t.atJoin (M0.code p0).joinAt).next).capLab
                (fun m => ((t.msg m).map Prod.fst).toList)
                (tookB t ((t.atJoin (M0.code p0).joinAt).next) (.send 0 0 0 0 false none))
                ((Instr.send 0 0 0 0 false none).memWords (fun r => (t.cap r).base) t.addr)
                0 0 (x.size + 1) (2 ^ 64))
            exact bShadowInv_step_p0 (bShadowInv_applyFaults hsh) (Or.inl rfl) _ (hlab 0)
              _ _ _ _ _ _ _ _ _
      · rw [rins] at hem
        cases hem
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
    · rw [h0] at hown
      cases hown
  | @tick t u sh sh' p i evs rest hown htk hu _ ih =>
    intro ht hsh
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, hins, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, hins, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))⟩ hsh
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))))⟩ hsh
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))))⟩ hsh
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
  | @touch t u sh sh' p i evs rest hown htk _ ih =>
    intro ht hsh
    obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ |
      ⟨p0, h0, -, htk0, -⟩ | ⟨p0, h0, -, -, hpc⟩ | ⟨p0, h0, -, htk0, -⟩ |
      ⟨p0, h0, -, -, hpc⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inr (Or.inr hpc)⟩⟩ hsh
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inl hpc⟩⟩ hsh
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      rw [htk0] at htk
      cases htk
    · exact ih ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl,
        Or.inl ⟨rfl, Or.inr (Or.inl hpc)⟩⟩ hsh
  | @spec t u sh sh' i pc n w ds sc evs rest dm hown hdom hpcEq hn htr ih =>
    intro ht hsh
    exact ih ht hsh
  | @answer t u sh sh' i m evs rest _ ih =>
    intro ht hsh
    exact ih ht hsh
  | @crash t u sh sh' i evs rest _ ih =>
    intro _ hsh
    exact ih (bInv_init c) (bShadowInv_keepDur hsh _)
  | @glitch t u sh sh' i r v h evs rest hg hown _ ih =>
    intro _ _
    rw [hc] at hg
    cases hg
  | @stopCrash t u sh sh' i k evs rest rest' dm hown hins hdom htail _ ih =>
    intro _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq

/-- Flows over B for `p0`: the jump step is no flow case, and the send of context `0` carries
    the empty shadow label within channel `0`. -/
theorem k3_flowsB : ∀ p h, M0.accepts p → M0.rowsHold p h → h.faults = false →
    h.cpuFaults = false → FlowsKeptB (M0.execsB p h) (M0.code p) h (M0.decl p).outside
      (M0.decl p).level := by
  intro p h haccept _ _ hcpu
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  constructor
  · intro x _ c evs u sh i e rest ins w t' _ _ hvis howed hins _
    obtain ⟨hu, hsh⟩ := shadowVisits_class hcpu hvis (bInv_init c) bShadowInv_empty
    obtain (hpc | hpc | hpc) := bInv_pc hu
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩ | ⟨hpc'', rins⟩) := p0_code_instr_cases u.pc ins hins
      · rw [rins]
        exact True.intro
      · omega
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨-, rins⟩ | ⟨hpc2, rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · rw [rins]
        have hat := bShadowInv_at hsh u.pc
        have hlab0 : ((sh.at u.pc).lab 0) = 0 := hat.1 0
        have hctlLab0 : ((sh.at u.pc).ctlLab) = 0 := by
          simp only [Shadow.ctlLab, hat.2.2.2.2, List.foldl_nil]
        have hrel : u.rel 0 = false := (hu.2.2.1 0)
        show Flows (((sh.at u.pc).sendLab 0 0 0 false (u.rel 0))) 0
        have hsend0 : ((sh.at u.pc).sendLab 0 0 0 false (u.rel 0)) = 0 := by
          simp only [Shadow.sendLab, hlab0, hctlLab0, hrel, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, ite_false, Nat.zero_or, Nat.or_zero]
        rw [hsend0]
        simp only [Flows, Nat.zero_and]
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨hpc1, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · omega
      · rw [rins]
        exact True.intro
  · intro x _ c evs u sh i rest _ _ hvis howed hins
    obtain ⟨hu, -⟩ := shadowVisits_class hcpu hvis (bInv_init c) bShadowInv_empty
    obtain (hpc | hpc | hpc) := bInv_pc hu
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins

/-- Answers over B for `p0` are current: neither the send nor the jump depends on any answer,
    since every shadow register and control answer list along the visit is empty. -/
theorem k3_answersB : ∀ p h, M0.accepts p → M0.rowsHold p h → h.faults = false →
    h.cpuFaults = false → AnswersCurrentB (M0.execsB p h) (M0.code p) h (M0.decl p).outside := by
  intro p h haccept _ _ hcpu
  have hp : p = p0 := (m0_accepts_iff p).mp haccept
  subst hp
  constructor
  · intro x _ c evs u sh i e rest ins w t' _ _ hvis howed hins _ j hm
    obtain ⟨hu, hsh⟩ := shadowVisits_class hcpu hvis (bInv_init c) bShadowInv_empty
    obtain (hpc | hpc | hpc) := bInv_pc hu
    · obtain (⟨-, rins⟩ | ⟨hpc', rins⟩ | ⟨hpc'', rins⟩) := p0_code_instr_cases u.pc ins hins
      · have hat := bShadowInv_at hsh u.pc
        subst rins
        have hdeps : ((sh.at u.pc).deps (.const 0 0)
            (fun m => (((u.msg m).map Prod.fst)).toList)) = [] := by
          simp only [Shadow.deps, Instr.effect, Bool.false_eq_true, ↓reduceIte, ite_false,
            Shadow.inAns, Shadow.ctlAns, hat.2.2.2.2, hat.2.2.1, hat.2.2.2.1, Instr.flow,
            Option.toList_none, List.append_nil, List.flatMap_nil, List.flatMap_cons,
            List.nil_append]
        rw [hdeps] at hm
        cases hm
      · omega
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨-, rins⟩ | ⟨hpc2, rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · have hat := bShadowInv_at hsh u.pc
        subst rins
        have hdeps : ((sh.at u.pc).deps (.send 0 0 0 0 false none)
            (fun m => (((u.msg m).map Prod.fst)).toList)) = [] := by
          simp only [Shadow.deps, Instr.effect, ↓reduceIte, Shadow.inAns, Shadow.ctlAns,
            hat.2.2.2.2, hat.2.2.1, hat.2.2.2.1, Instr.flow, Option.toList_none, List.append_nil,
            List.flatMap_nil, List.flatMap_cons, List.nil_append]
        rw [hdeps] at hm
        cases hm
      · omega
    · obtain (⟨hpc0, rins⟩ | ⟨hpc1, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc ins hins
      · omega
      · omega
      · subst rins
        have hdeps : ((sh.at u.pc).deps (.jump 3)
            (fun m => (((u.msg m).map Prod.fst)).toList)) = [] := by
          simp only [Shadow.deps, Instr.effect, Bool.false_eq_true, ↓reduceIte, ite_false]
        rw [hdeps] at hm
        cases hm
  · intro x _ c evs u sh i rest _ _ hvis howed hins j hm
    obtain ⟨hu, -⟩ := shadowVisits_class hcpu hvis (bInv_init c) bShadowInv_empty
    obtain (hpc | hpc | hpc) := bInv_pc hu
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins
    · obtain (⟨-, rins⟩ | ⟨-, rins⟩ | ⟨-, rins⟩) := p0_code_instr_cases u.pc .stop hins <;>
        cases rins

end Gabbro.Core.Goal
