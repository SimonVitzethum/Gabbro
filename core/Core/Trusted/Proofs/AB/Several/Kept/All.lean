module

public import Core.Trusted.Proofs.AB.Several.Kept.Spawns
public import Core.Trusted.Goal.Legs2

/-
  All guarantees of B in an execution with several contexts, from those of the runs of A beside it (`Watch.guarantees`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB Gabbro.Core.Goal

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {t0 : Ctx → TCtl}
  {img ua : Nat → Nat} (W : Watch code decl hw dom t0 img ua x)
include W

theorem Watch.clauses : ClausesKept x := fun i c b he => by
  obtain ⟨_, _, _, _, _, _, _, -, h1, -, -, -, h2⟩ := W.step he rfl rfl
  have h3 := h2 _ fun _ hK _ => hK.guar.clausesHold
  cases h1
  exact h3

theorem Watch.noFlow : NoDownFlow x decl.channelLevel := fun i c m ch r a he => by
  obtain ⟨_, _, _, _, _, _, _, -, h1, -, -, -, h2⟩ := W.step he rfl rfl
  have h3 := h2 _ fun _ hK _ => hK.guar.noDownFlow
  cases h1
  exact h3

/-- Every context speaks, asks, passes on and starts within its declared reach. -/
theorem Watch.reaches {device : Ctx → Bool} (hd : ∀ c, device c = false) :
    x.ReachKept decl.reach (fun c => decl.outside c || device c) decl.channel decl.random := fun i e he => by
  have ho : (fun c => decl.outside c || device c) = decl.outside := funext fun c => by rw [hd c, Bool.or_false]
  rw [ho]
  have hP := W.several.plain _ _ he
  cases e with
  | send | ask | grant | share | spawn =>
    obtain ⟨_, _, _, _, _, _, _, -, h1, -, -, -, h2⟩ := W.step he rfl rfl
    have h3 := h2 _ fun _ _ hr => hr
    cases h1 <;> exact h3
  | preempt => exact hP.elim
  | _ => exact trivial

/-- A context of the program uses and passes on only what was made in the current start. -/
theorem Watch.scoped : CrashScoped x decl.outside none := by
  refine ⟨fun i e c h he hn _ a m o l k pu hc => ?_, fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h⟩
  obtain ⟨_, _, _, _, h1⟩ := W.created hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h2, -, h3, -⟩ := W.live he hn
  cases W.once h1 h2
  exact h3

theorem Watch.faithful : FaithfulB x := by
  have S := W.several
  refine ⟨fun j h e a d he hk hr => ⟨?_, S.rt.fresh j h e a d he (by rw [hk]; nofun) hr⟩,
    fun j h e a d w he hw => S.rt.coherent j h e a d w he hw, S.rt.partsInLine⟩
  have key : ReadValue x e.loc e.rf e.value := by
    cases hc : decl.outside e.ctx with
    | false => exact (W.exact he hc).2 hk
    | true => exact (W.loose he hc).2.1 hk
  rw [hr] at key
  rw [(S.plain _ _ he).2.2.2.1, Bytes.keep_whole]
  exact key

/-- Nobody reads and writes in one access, and there is no device. -/
theorem Watch.registers {device : Ctx → Bool} (hd : ∀ c, device c = false) : RegistersKept x device decl.outside :=
  fun i h e a d he => ⟨fun h => (by cases (hd e.ctx).symm.trans h), fun _ hc hk => by
    rcases hk with hk | hk
    · exact ((W.several.plain _ _ he).2.1 hk).elim
    · rw [(W.exact he hc).1] at hk
      cases hk⟩

theorem Watch.silent : PreemptSilent x decl.outside := fun c _ => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := W.exec
  obtain ⟨evs, h, -⟩ := ht c
  exact ⟨evs, h, fun _ _ _ _ he => (W.several.plain _ _ he).elim, fun _ _ _ _ he => (W.several.plain _ _ he).elim⟩

theorem Watch.switches {sw : Nat → Nat → Bool} : x.SwitchesDeclared sw :=
  ⟨fun _ _ _ _ he => (W.several.plain _ _ he).elim, fun i c c' d he => by
    obtain ⟨_, _, _, _, _, _, H, -⟩ := W.seen he rfl
    exact H.neat.homes i c c' d (Nat.lt_succ_self i) he⟩

theorem Watch.releases {release : Ctx → Nat → Bool} {reveal : Ctx → Nat} : x.ReleasesDeclared release reveal := by
  refine ⟨fun i c m ch a he => (by cases (W.several.plain _ _ he).1), fun c i j _ => ?_⟩
  refine Nat.le_trans (Nat.le_of_eq (List.countP_eq_zero.mpr fun k _ h => ?_)) (Nat.zero_le _)
  obtain ⟨-, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨e, he, h⟩ := (Option.any_eq_true ..).mp h
  have := W.several.plain _ _ he
  cases e <;> first | exact this.elim | cases h

theorem Watch.erases : ErasesOrdered x := by
  have hP := W.several.plain
  have no : ∀ {i l : Nat} {e : Ev}, x.event i = some e → ¬ (e.ReadsMem l ∨ e.WritesMem l) := fun he h => by
    have := hP _ _ he
    rename_i e
    cases e <;> first | exact this.elim | exact h.elim id id
  exact ⟨fun _ _ _ _ _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ _ _ he h => (no he h).elim,
    fun _ _ _ _ _ he _ h => (no he (.inr h)).elim, fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ he => (hP _ _ he).elim, fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim,
    fun _ _ _ _ _ _ _ _ he => (hP _ _ he).elim⟩

variable (hcf : Confines decl hw) {ρ : Nat → Nat} (hρ : Ranked code ρ)
include hcf hρ

/-- The guarantees of a single execution, for a text that declares no budget and no recovery. -/
theorem Watch.consistent {d : Option Nat} {recover : (Nat → Nat) → Bool} {atomic : Bool}
    (hb : ∀ d, decl.budget d = none) (hr : ∀ w, recover w = true) :
    Consistent x decl.channelLevel d decl.budget recover decl.outside atomic where
  wellFormed := W.several.wf
  spatial := W.spatial hcf
  temporal := W.temporal hcf
  disjoint := W.several.rt.disjoint
  raceFree := W.exec.raceFree W.several W.start
  current := W.current
  noLeak := W.noLeak
  confined := (W.confinement hcf).1
  lockDiscipline := W.locks hρ
  askProvenance _ _ _ _ _ he hc := by cases (W.cites he).symm.trans hc
  constTime _ _ _ _ _ _ _ _ _ he := (W.several.plain _ _ he).elim
  noDownFlow := W.noFlow
  cryptoHygiene := W.hygiene hcf
  erasure := W.erased
  budgetsMet d b h := by rw [hb d] at h; cases h
  required := W.required
  crashConsistent _ _ _ _ := hr _
  lockExclusive := W.several.rt.lockExclusive
  readsFrom := W.several.rt.readsFrom

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB Gabbro.Core.Goal

/-- Every guarantee of B in an execution of a text with several contexts that declares no budget, no hold limit, no
    protocol, no device and no recovery, and keeps no memory over a crash. -/
theorem Watch.guarantees {M : CodeModel} {p : String} {d : Decl} {code : Code} {hw : Hw} {dom : Ctx → Domain}
    {x : Execution} {t0 : Ctx → TCtl} {img ua : Nat → Nat} (W : Watch code (M.decl p) hw dom t0 img ua x)
    (hcf : Confines (M.decl p) hw) {ρ : Nat → Nat} (hρ : Ranked code ρ) (hr : ∀ w, d.recover w = true)
    (hd : ∀ c, (M.decl p).device c = false) (hd' : ∀ c, deviceCtx p c = false) (hdur : durableOfText p = none)
    (hb : ∀ d, (M.decl p).budget d = none) (hl : ∀ l, (M.decl p).holdLimit l = none)
    (hpr : ∀ ch, (M.decl p).protocol ch = none) : M.BGuaranteesOf p d hw x :=
  ⟨W.consistent hcf hρ hb hr, W.memory, W.stores, W.clauses, W.cleared hd, (W.confinement hcf).2,
    fun _ _ l _ _ _ h => (by cases (hl l).symm.trans h), W.releases, W.typed hcf,
    fun ch _ h => (by cases (hpr ch).symm.trans h), W.reaches hd', W.askOnce, W.spawns, W.ranks hρ, W.erases,
    hdur ▸ W.scoped, W.switches, W.faithful, W.several.rt.joinEnded,
    ⟨W.several.rt.waitsOrdered, W.several.rt.lockFifo, W.several.rt.waitBeforeAcquire, W.several.rt.waitOnce⟩,
    W.silent, W.registers hd'⟩

end Gabbro.Core.Axiomatic
