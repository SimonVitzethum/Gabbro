module

public import Core.Trusted.Proofs.K3.Goal.Ac.BookA
public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.Priv.PrivInv

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The free-start invariant of `p_priv`: the reference core, every other context at its
  entry with canonical bookkeeping, context `0` booked, at an address of its body
  (`10` to `35`), register `7` zero from the first `const` on, register `8` one and
  register `9` two between their setting `const`s and their clearing ones, register `0`
  zero from its clearing `const` on (so the send at `34` asks question `0`), and the
  asked questions by address: none up to the first ask, then `0`, then `1`, then `2`.
  Registers that are read before they are written in the canonical text are written by
  the three leading `const`s before any read, so no other register fact is needed; the
  free entry registers that are never read again before a write are simply not tracked.
-/

/-- The free-start invariant of `p_priv`. -/
def InvPrivFree (u : CSys) : Prop :=
  RefCore u.ref ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = 10 ∧ CtlBook (u.ctl c)) ∧
  (∀ c, c ≠ 0 → u.ref.ended c = false) ∧
  CtlBook (u.ctl 0) ∧
  (10 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 35) ∧
  (11 ≤ (u.ctl 0).pc → (u.ctl 0).reg 7 = 0) ∧
  (12 ≤ (u.ctl 0).pc → (u.ctl 0).pc ≤ 32 → (u.ctl 0).reg 8 = 1) ∧
  (13 ≤ (u.ctl 0).pc → (u.ctl 0).pc ≤ 33 → (u.ctl 0).reg 9 = 2) ∧
  (26 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 0) ∧
  ((u.ctl 0).pc ≤ 13 → u.ref.askedBy = []) ∧
  (14 ≤ (u.ctl 0).pc → (u.ctl 0).pc ≤ 16 → u.ref.askedBy = [(0, 0)]) ∧
  (17 ≤ (u.ctl 0).pc → (u.ctl 0).pc ≤ 19 → u.ref.askedBy = [(0, 0), (0, 1)]) ∧
  (20 ≤ (u.ctl 0).pc → u.ref.askedBy = [(0, 0), (0, 1), (0, 2)]) ∧
  ((u.ctl 0).pc < 35 → u.ref.ended 0 = false) ∧
  u.ref.devPending = []

/-- The steps a free-start run of `p_priv` emits. -/
def AllowedPrivFree (r : Step) : Prop :=
  (∃ q, q ≤ 2 ∧ r = .ask 0 q) ∨
  (∃ v, r = .send 0 ⟨0, 0, v⟩ 0 false none) ∨
  (∃ d rd, r = .tick 0 d rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨
  (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  (∃ cell w, r = .noise cell w) ∨ r = .endCtx 0 ∨ (∃ d, r = .resetDev d) ∨
  ∃ c d, r = .clockJump c d

/-- The events of a free-start step at `p_priv`. -/
def PrivEvForm (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w vv rd, e = some (.act 0 (some (.ask 0 0)) vv d cell w rd) ∧
    (u.ctl 0).pc = 13) ∨
  (∃ d cell w vv rd, e = some (.act 0 (some (.ask 0 1)) vv d cell w rd) ∧
    (u.ctl 0).pc = 16) ∨
  (∃ d cell w vv rd, e = some (.act 0 (some (.ask 0 2)) vv d cell w rd) ∧
    (u.ctl 0).pc = 19) ∨
  (∃ d cell w vv rd v, e = some (.act 0 (some (.send 0 ⟨0, 0, v⟩ 0 false none))
    vv d cell w rd) ∧ (u.ctl 0).pc = 34) ∨
  (∃ d cell w vv rd, e = some (.act 0 none vv d cell w rd)) ∨
  (∃ d cell w vv rd, e = some (.act 0 (some (.endCtx 0)) vv d cell w rd) ∧
    (u.ctl 0).pc = 35) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (u.ctl 0).pc = pc) ∨
  (∃ cell w, e = some (.noise cell w)) ∨ (∃ d, e = some (.env (.resetDev d))) ∨
  ∃ c d, e = some (.clockJump c d)

/-- The steps a classified free-start event at `p_priv` emits are allowed steps. -/
theorem priv_allowed_emit {u : CSys} {e : Option CEv} (he : PrivEvForm u e) :
    ∀ st ∈ CEv.emit e, AllowedPrivFree st := by
  intro st hst
  rcases he with (⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, rfl, -⟩ |
    ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨d, cell, w, vv, rd, v, rfl, -⟩ |
    ⟨d, cell, w, vv, rd, rfl⟩ |     ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨m, rfl, hl, hp⟩ | rfl |
    ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨0, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨1, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨2, by omega, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨v, rfl⟩)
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
      (Or.inl ⟨d, rfl⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨c, d, rfl⟩)))))))))))

/-- A free admissible start at `p_priv` keeps the free-start invariant. -/
theorem invPrivFree_init {M : CodeModel} (hE : M.elaborate = elaborateText)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_priv) (hdur : s.durRegion = none)
    (hctl : AdmissibleCtl (M.code p_priv) ctl) :
    InvPrivFree ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := by
    intro c
    have hdomT : domainsOfText p_priv = fun _ => 0 := by
      funext c
      simp only [p_priv, domainsOfText_printTextOf pPriv_declPrintable pPriv_textOk pPriv_ne]
      simp only [pPrivD]
      rfl
    exact (congrFun hdom c).trans (congrFun hdomT c)
  have hentry : ∀ c, (ctl c).pc = 10 := by
    intro c
    rw [(hctl c).1, priv_code_eq hE]
    exact priv_entry_elab c
  have hended : ∀ c, s.ended c = false := fun c => congrFun hs.2.2.2.1 c
  have haskedBy : s.askedBy = [] := hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpc0 : (ctl 0).pc = 10 := hentry 0
  have hpend : s.devPending = [] := by
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14,
      hc15, hc16, hc17, hc18, hc19, hc20, hc21, hc22, hc23, hc24, hc25, hc26, hc27,
      hc28, hc29, hc30, hc31, hc32, hc33, hc34, hc35, hc36, hc37, hdevPending, hfreshFree⟩ := hs
    exact hdevPending
  refine ⟨refCore_of_admissible hs hdom0 hdur, fun c _ => ⟨hentry c,
      ctlBook_of_admissible hctl c⟩, fun c hc => hended c, ctlBook_of_admissible hctl 0,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 10 ≤ (ctl 0).pc; omega
  · change (ctl 0).pc ≤ 35; omega
  · intro h; change 11 ≤ (ctl 0).pc at h; exact absurd h (by omega)
  · intro h1 h2; change 12 ≤ (ctl 0).pc at h1; exact absurd h1 (by omega)
  · intro h1 h2; change 13 ≤ (ctl 0).pc at h1; exact absurd h1 (by omega)
  · intro h; change 26 ≤ (ctl 0).pc at h; exact absurd h (by omega)
  · intro h
    rw [haskedBy]
  · intro h1 h2; change 14 ≤ (ctl 0).pc at h1; exact absurd h1 (by omega)
  · intro h1 h2; change 17 ≤ (ctl 0).pc at h1; exact absurd h1 (by omega)
  · intro h; change 20 ≤ (ctl 0).pc at h; exact absurd h (by omega)
  · intro h
    exact hended 0
  · exact hpend

/-- An outside step at `p_priv` in a core state with no device write pending is a
    receive of context `0`, a crash or a write-back. -/
theorem priv_outside_free {hw : Hw} (hf : hw.faults = false) (hstable : hw.stableHw = true)
    {s : State} (hs : RefCore s)
    (hpend : s.devPending = []) {r : Step}
    (hOut : OutsideStep (Decl.ofText p_priv) hw hw.confined hw.faults hw.crashes s r) :
    (∃ c m, r = .recv c m ∧ c = 0 ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ r = .crash ∨
      ∃ l, r = .writeBack l := by
  have hout := priv_decl_outside
  have hqlab := priv_decl_qlabel
  have hdev : ∀ c, (Decl.ofText p_priv).device c = false := by
    intro c
    show (declLines p_priv).any (fun l => match l with | .device _ c' _ => c' == c | _ => false) = false
    rw [pPriv_text.1]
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
