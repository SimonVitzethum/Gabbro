module

public import Core.Trusted.Proofs.K3.Goal.Ac.BookA
public import Core.Trusted.Proofs.K3.Goal.Ac.Pg.PrivActEarlyA
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsInv

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free-start invariant of `p_ends`: the reference core, every other context at its
  entry with canonical bookkeeping, context `0` booked, at an address of its body
  (`6` to `13`), register `0` holding the free question `q` a loader left there (no
  instruction of the body writes it), no question asked at the ask address and exactly
  `q` asked from the next address on, and no device write pending. The send loop sends
  question `q` at label `0`.
-/

/-- The free-start invariant of `p_ends`. -/
def InvEndsFree (u : CSys) : Prop :=
  RefCore u.ref ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 6 ∧ CtlBook (u.ctl c)) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧
  CtlBook (u.ctl 0) ∧
  (∃ q, (u.ctl 0).reg 0 = q ∧ (6 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 13) ∧
    ((u.ctl 0).pc = 6 → u.ref.askedBy = []) ∧
    (7 ≤ (u.ctl 0).pc → u.ref.askedBy = [(0, q)]) ∧
    ((u.ctl 0).pc ≠ 10 → u.ref.ended 0 = false) ∧
    u.ref.devPending = [])

/-- The steps a free-start run of `p_ends` emits. -/
def AllowedEndsFree (r : Step) : Prop :=
  (∃ q, r = .ask 0 q) ∨
  (∃ q v, r = .send 0 ⟨q, 0, v⟩ 0 false none) ∨
  (∃ d rd, r = .tick 0 d rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨
  (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ r = .endCtx 0 ∨ ∃ c d, r = .clockJump c d

/-- The events of a free-start step at `p_ends`. -/
def EndsEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ q d cell w vv rd, e = some (.act 0 (some (.ask 0 q)) vv d cell w rd) ∧
    (u.ctl 0).pc = 6 ∧ (u.ctl 0).reg 0 = q) ∨
  (∃ q d cell w vv rd, e = some (.act 0 (some (.send 0 ⟨q, 0, q⟩ 0 false none))
    vv d cell w rd) ∧ (u.ctl 0).pc = 12 ∧ (u.ctl 0).reg 0 = q) ∨
  (∃ d cell w vv rd, e = some (.act 0 none vv d cell w rd)) ∨
  (∃ d cell w vv rd, e = some (.act 0 (some (.endCtx 0)) vv d cell w rd) ∧
    (u.ctl 0).pc = 10) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (u.ctl 0).pc = pc) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ ∃ c d, e = some (.clockJump c d)

def orterm9 (core : Prop) : Prop := core

/-- The steps a classified free-start event at `p_ends` emits are allowed steps. -/
theorem ends_allowed_emit {u : CSys} {e : Option CEv} (he : EndsEvForm u e) :
    ∀ st ∈ CEv.emit e, AllowedEndsFree st := by
  intro st hst
  rcases he with (⟨q, d, cell, w, vv, rd, rfl, -, -⟩ | ⟨q, d, cell, w, vv, rd, rfl, -, -⟩ |
    ⟨d, cell, w, vv, rd, rfl⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨c, d, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨q, q, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl rfl)))))))))
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨cell, w, rfl⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨c, d, rfl⟩)))))))))

/-- A free admissible start at `p_ends` keeps the free-start invariant. -/
theorem invEndsFree_init {M : CodeModel} (hE : M.elaborate = elaborateText)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_ends) (hdur : s.durRegion = none)
    (hctl : AdmissibleCtl (M.code p_ends) ctl) :
    InvEndsFree ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := by
    intro c
    have hdomT : domainsOfText p_ends = fun _ => 0 := by
      funext c
      simp only [p_ends, domainsOfText_printTextOf pEnds_declPrintable pEnds_textOk pEnds_ne]
      simp only [pEndsD]
      rfl
    exact (congrFun hdom c).trans (congrFun hdomT c)
  have hentry : ∀ c, (ctl c).pc = 6 := by
    intro c
    rw [(hctl c).1, ends_code_eq hE]
    exact ends_entry_elab c
  have hended : ∀ c, s.ended c = false := fun c => congrFun hs.2.2.2.1 c
  have haskedBy : s.askedBy = [] := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc0 : (ctl 0).pc = 6 := hentry 0
  have hpend : s.devPending = [] := by
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14,
      hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27,
      hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hdevPending, hfreshFree⟩ := hs
    exact hdevPending
  refine ⟨refCore_of_admissible hs hdom0 hdur, fun c _ => ⟨hentry c,
      ctlBook_of_admissible hctl c⟩, fun c hc => hended c, ctlBook_of_admissible hctl 0,
    ⟨(ctl 0).reg 0, rfl, ⟨?_, ?_⟩, ?_, ?_, ?_, hpend⟩⟩
  · change 6 ≤ (ctl 0).pc; omega
  · change (ctl 0).pc ≤ 13; omega
  · intro h
    rw [haskedBy]
  · intro h
    change 7 ≤ (ctl 0).pc at h; omega
  · intro h
    exact hended 0

/-- An outside step at `p_ends` in a core state with no device write pending is a
    receive of context `0`, a crash or a write-back. -/
theorem ends_outside_free {hw : Hw} (hf : hw.faults = false) (hstable : hw.stableHw = true)
    {s : State} (hs : RefCore s)
    (hpend : s.devPending = []) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_ends) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := ends_decl_outside
  have hqlab := ends_decl_qlabel
  have hdev : ∀ c, (Decl.ofText p_ends).device c = false := by
    intro c
    show (declLines p_ends).any (fun l => match l with | .device _ c' _ => c' == c | _ => false) = false
    rw [pEnds_text.1]
    rfl
  cases r <;> simp only [OutsideStep, hout, hf, hstable, Bool.false_eq_true, Bool.true_eq_false, false_or, false_and] at hOut
  · refine Or.inl ⟨_, _, rfl, ?_, ?_, hOut.2.2⟩
    · have hst := hOut.1
      rw [hs.1] at hst
      simp only [decide_eq_true_eq] at hst
      exact hst
    · have hl := hOut.2.1
      rw [hqlab] at hl
      exact hl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · obtain ⟨-, c, v, hmem, -⟩ := hOut
    rw [hpend] at hmem
    cases hmem
  · rw [hdev] at hOut
    cases hOut.1

end Gabbro.Core.Goal.M1.Ac
