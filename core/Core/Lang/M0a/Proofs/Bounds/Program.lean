module

public import Core.Lang.M0a.Proofs.Bounds.Free
public import Core.Lang.M0a.Proofs.Bounds.OnA
public import Core.Lang.M0a.Proofs.Bounds.OnB
public import Core.Lang.M0a.Proofs.Bounds.Paces
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring

/-
  What an accepted program says of its end is true on every machine: the probabilistic guarantees of the goal.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- A text that says that a context ends has the line. -/
theorem terminates_line {t : String} {c : Ctx} (h : (Decl.ofText t).terminates c = true) :
    .terminates (headOfText t c) ∈ declLines t := by
  refine Classical.byContradiction fun hk => ?_
  have hn : (Decl.ofText t).terminates c = false := by
    refine List.any_eq_false.mpr fun d hd h => hk ?_
    cases d with
    | terminates c' => rw [beq_iff_eq] at h; rwa [h] at hd
    | _ => cases h
  rw [hn] at h
  cases h

/-- A text that says how many steps it expects of a context has the line. -/
theorem expected_line {t : String} {c : Ctx} : ∀ b, (Decl.ofText t).expected c = some b →
    .expected (headOfText t c) b ∈ declLines t := by
  refine foldl_or (fun o => ∀ b, o = some b → .expected (headOfText t c) b ∈ declLines t) _ none (fun _ h => by cases h)
    fun o d hd ho b h => ?_
  cases d with
  | expected c' b' =>
    dsimp only at h
    split at h
    · rename_i hc
      cases h
      rwa [hc] at hd
    · exact ho b h
  | _ => exact ho b h

variable {p : Prog} {hw : Hw}

/-- The lines of the entry of a program without a lock cost what the header computes, if its only loops look for an
    answer. -/
theorem Prog.entry_costs (hl : p.locks = []) (hw : p.main.whileless = true) : p.code.Costs fun _ => p.code.cost :=
  ((p.entry_loops hl).2 hw).costs 0 0 0

theorem Prog.cost_most (p : Prog) : p.code.cost ≤ p.most ∧ 4 * p.code.cost + 1 ≤ p.most := by
  have h : (2 * p.code.cost + 1) * 3 ≤ p.most := Nat.mul_le_mul_left _ (Nat.le_add_left 3 _)
  rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_one] at h
  rw [show 4 * p.code.cost = 2 * p.code.cost + 2 * p.code.cost from Nat.add_mul 2 2 _]
  have h1 : p.code.cost ≤ 2 * p.code.cost := Nat.le_mul_of_pos_left _ Nat.two_pos
  generalize 2 * p.code.cost = a at h h1 ⊢
  omega

/-- What the text of an accepted program says of ends: only of that of context `0`, whose lines take no lock; and the
    number it gives is one for lines that cost what the header computes. -/
theorem Prog.Ok.says (hp : p.Ok) :
    (∀ c, (Decl.ofText p.text).terminates c = true → c = 0 ∧ p.locks = []) ∧
    ∀ c b, (Decl.ofText p.text).expected c = some b → c = 0 ∧ p.locks = [] ∧
      (p.code.Costs fun _ => p.code.cost) ∧ b = p.most := by
  have key : ∀ d ∈ declLines p.text, (∀ c, d = .terminates c → c = 0 ∧ p.locks = []) ∧
      ∀ c b, d = .expected c b → c = 0 ∧ p.locks = [] ∧ (p.code.Costs fun _ => p.code.cost) ∧ b = p.most := by
    intro d hd
    have hs := hp.headed d hd
    rw [show p.text = coreText (headerWith _ _ _ _ _ _) p.whole from rfl, declLines_core] at hd
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
    obtain ⟨h1, h2⟩ := end_decls (mem_decls (k := p.whole) hl)
    constructor
    · intro c h
      rw [h] at hs
      exact ⟨hs, Prog.locks_none (Prog.unlatched (.inl (h1 c h)))⟩
    · intro c b h
      rw [h] at hs
      have h3 := h2 c b h
      have h4 := Prog.locks_none (Prog.unlatched (.inr (Option.isSome_iff_exists.mpr ⟨b, h3⟩)))
      obtain ⟨_, h5, h6⟩ := Prog.expects h3
      exact ⟨hs, h4, Prog.entry_costs h4 h5, h6⟩
  constructor
  · intro c h
    have h1 := (key _ (terminates_line h)).1 _ rfl
    rwa [hp.headed.head_self c] at h1
  · intro c b h
    have h1 := (key _ (expected_line b h)).2 _ b rfl
    rwa [hp.headed.head_self c] at h1

/-- **The probabilistic guarantees of an accepted program over A**, from each of its starts. -/
theorem Prog.Ok.probGuarantees (hp : p.Ok) (hs : Selected p.text hw) {u₀ : CSys} (h0 : Starts p hw u₀) {ℓ : Nat}
    {within : List (Option CEv) → Prop} {kept : Prop} :
    ProbGuarantees (elaborateText p.text) (Decl.ofText p.text) hw u₀ ℓ within kept := by
  have form : ∀ a i, (elaborateText p.text).instr a = some i → TeamForm i := fun _ _ hi => (Prog.heldForm hi).team
  have bd := fun (hl : p.locks = []) K (hK : p.code.Costs fun _ => K) N (hN : K ≤ N) (A : Adversary)
    (hA : A.ValidF hw.freshRandom (elaborateText p.text) (Decl.ofText p.text) hw u₀) =>
    bounds_within (hp.calm hs) form (fun _ h1 h2 => Nat.le_trans (h0.counts hp hl hK hs hA h1 h2) hN) hA
      (h0.begins.ended 0) (h0.goesOn hp hs hA)
  obtain ⟨says1, says2⟩ := hp.says
  refine hp.headed.probGuarantees (fun c h A hA => ?_) fun c b h A hA k => ?_
  · obtain ⟨rfl, hl⟩ := says1 c h
    obtain ⟨K, hK⟩ := hp.stopsEntry.costs
    exact ⟨K + 1, (bd hl K hK K (Nat.le_refl _) A hA).1⟩
  · obtain ⟨rfl, hl, hK, rfl⟩ := says2 c b h
    exact (bd hl _ hK _ p.cost_most.1 A hA).2 k

/-- **Those over B**, from each set of executions that has the empty one and is closed under the next event. -/
theorem Prog.Ok.probGuaranteesB (hp : p.Ok) (hs : Selected p.text hw) {t0 : Ctx → TCtl} {img ua : Nat → Nat}
    {E : Execution → Prop} (C : OpenEnded p hw t0 img ua E) (hE : E (stillness p img ua)) {shared : Nat → Bool}
    {wall : List (Ctx × Nat) → Nat} {isolated : Nat → Bool} {fresh : Bool} {ℓ : Nat} {kept : Prop} :
    ProbGuaranteesB E (Decl.ofText p.text) shared wall isolated fresh ℓ (domainsOfText p.text) kept := by
  obtain ⟨says1, says2⟩ := hp.says
  refine hp.headed.probGuaranteesB (fun c h A hA => ?_) fun c b h A hA k => ?_
  · obtain ⟨rfl, hl⟩ := says1 c h
    obtain ⟨K, hK⟩ := hp.stopsEntry.costs
    exact ⟨4 * K + 1 + 1, (bounds_mainB hp hs hl hK (Nat.le_refl _) C hE hA).1⟩
  · obtain ⟨rfl, hl, hK, rfl⟩ := says2 c b h
    exact (bounds_mainB hp hs hl hK p.cost_most.2 C hE hA).2 k

theorem simage_terminates (M : CodeModel) (t : String) :
    (M.simage t).decl.terminates = (Decl.ofText t).terminates := rfl
theorem simage_expected (M : CodeModel) (t : String) :
    (M.simage t).decl.expected = (Decl.ofText t).expected := rfl

/-- Those over S. -/
theorem Prog.Ok.probGuaranteesS (M : CodeModel) (hr : M.srules = srules) (hm : M.ownMemory = ownMemory) (hp : p.Ok)
    {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.ProbGuaranteesS (M.simage p.text) os hw := by
  have b : OnS.Bare (M.simage p.text).decl := by
    rw [OnS.simage_decl]
    exact OnS.sdecl_bare M hp.headed
  obtain ⟨says1, says2⟩ := hp.says
  rw [← simage_terminates M] at says1
  rw [← simage_expected M] at says2
  refine b.probGuarantees (fun c h A hA => ?_) fun c b' h A hA k => ?_
  · obtain ⟨rfl, hl⟩ := says1 c h
    obtain ⟨K, hK⟩ := hp.stopsEntry.costs
    obtain ⟨V, _, P⟩ := hp.paces M hr hm hl hos hh hK
    exact ⟨V + 1, (P.bounds b.random hA (Nat.le_refl _)).1⟩
  · obtain ⟨rfl, hl, hK, rfl⟩ := says2 c b' h
    obtain ⟨V, hV, P⟩ := hp.paces M hr hm hl hos hh hK
    exact (P.bounds b.random hA hV).2 k

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t =
    none)
include ha he

theorem goal_probGuarantees : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
      ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p) h.outsideTouches h.wall h.isolated
        h.freshRandom ℓ (M.initDom p) (timeKept p h) := by
  intro t h hac hr _ ℓ
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  have hs : Selected p.text h := ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  constructor
  · rw [CodeModel.init, hp.model_code M he]
    exact hp.probGuarantees hs (hp.init h)
  · exact hp.probGuaranteesB hs (hp.openEndedB M he hr) (still_exec M he hp hr)

theorem goal_probFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ
    (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    ProbGuarantees (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
    ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p) h.outsideTouches h.wall
      h.isolated h.freshRandom ℓ (M.initDom p) (timeKept p h) := by
  intro t h hac hr _ ℓ s ctl ua t0 img ua0 h1 h2 h3 h4 h5
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  have hs : Selected p.text h := ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  constructor
  · rw [hp.model_code M he] at h4 ⊢
    exact hp.probGuarantees hs (hp.free h h1 h2 h3 h4)
  · exact hp.probGuaranteesB hs (hp.openEndedBFree M he hr t0 img ua0) (still_execFrom M he hp hr h5)

end model

end Gabbro.Core.Lang.M0a
