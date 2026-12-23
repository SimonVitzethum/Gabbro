module

public import Core.Trusted.Platform.S.System

/-
  Programs that declare no session keep every clause of a system on machine S (`systemKept_unlinked`), however they are
  wired: a link asks both its ends for a declared session, so a wiring that connects dual sessions has no link, no
  thread waits at one, and a program goes on alone.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Every run of the image goes on, without a crash, a fault or a glitch, to an advance of any thread that has neither
    ended nor is being stopped. -/
def GoesOn (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ tr s t th, Runs img os hw tr → SRun img os hw (SState.start os) tr s → s.threads t = some th → th.done = false →
    t ∉ s.stopping.map Prod.fst →
    ∃ tr', Runs img os hw (tr ++ tr') ∧ (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
      ∀ q r v, e.2 ≠ .glitch q r v ∧ ∀ q r v npc fl, e.2 ≠ .glitchPc q r v npc fl) ∧
      ∃ i, tr.length ≤ i ∧ AdvancesAt img os hw (tr ++ tr') i t

variable {imgs : Nat → SImage} {oss : Nat → Os} {hws : Nat → SHw} {n : Nat} {trs : Nat → STrace}
  {dlv : Nat → Nat → Option Nat}

theorem not_waitsOnS_unwired {k k' t : Nat} : ¬ WaitsOnS imgs oss hws [] trs dlv k k' t :=
  fun ⟨_, _, _, _, _, _, _, h, _⟩ => nomatch h

theorem crashAt_none {tr : STrace} {i : Nat} (h : tr[i]? = none) : crashAt tr i = false := by
  rw [crashAt, h]

theorem crashAt_mem {tr : STrace} {i : Nat} (h : ∀ e, tr[i]? = some e → e.2 ≠ .crash ∧ e.2 ≠ .crashWarm) :
    crashAt tr i = false := by
  cases hi : tr[i]? with
  | none => exact crashAt_none hi
  | some e =>
    obtain ⟨s, e⟩ := e
    obtain ⟨h1, h2⟩ := h _ hi
    rw [crashAt, hi]
    cases e <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- One program of an unlinked system goes on while the others stand. -/
theorem SysRun.goes (h : SysRun imgs oss hws n [] trs dlv) {k : Nat} (hk : k < n) {tr' : STrace}
    (hr : Runs (imgs k) (oss k) (hws k) (trs k ++ tr'))
    (hs : ∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
      ∀ q r v, e.2 ≠ .glitch q r v ∧ ∀ q r v npc fl, e.2 ≠ .glitchPc q r v npc fl) :
    SysExtends imgs oss hws n [] trs dlv (fun j => if j = k then trs k ++ tr' else trs j) dlv := by
  obtain ⟨h1, h2, -, -⟩ := h
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_, nofun, fun _ i => i, fun _ _ _ _ h _ => h, nofun⟩, fun _ _ _ h => h,
    fun j _ => ?_⟩
  · by_cases hjk : j = k
    · subst hjk
      simp only [if_pos]
      exact hr
    · simp only [if_neg hjk]
      exact h1 j hj
  · have hjk : j ≠ k := fun h : j = k => absurd hk (Nat.not_lt.mpr (h ▸ hj))
    simp only [if_neg hjk]
    exact h2 j hj
  · show trs j <+: (if j = k then _ else _) ∧ _
    by_cases hjk : j = k
    · subst hjk
      simp only [if_pos]
      refine ⟨List.prefix_append _ _, fun i s hi => ?_⟩
      have new : ∀ e, (trs j ++ tr')[i]? = some e → e ∈ tr' := fun e he => by
        rw [List.getElem?_append_right hi] at he
        exact List.mem_of_getElem? he
      exact ⟨crashAt_mem fun e he => ⟨(hs e (new e he)).1, (hs e (new e he)).2.1⟩,
        fun a v he => (hs _ (new _ he)).2.2.1 a v rfl, fun q r v he => ((hs _ (new _ he)).2.2.2 q r v).1 rfl,
        fun q r v npc fl he => ((hs _ (new _ he)).2.2.2 q r v).2 q r v npc fl rfl⟩
    · simp only [if_neg hjk]
      refine ⟨List.prefix_refl _, fun i s hi => ?_⟩
      have old : (trs j)[i]? = none := List.getElem?_eq_none hi
      exact ⟨crashAt_none old, fun _ _ h => (nomatch old.symm.trans h), fun _ _ _ h => (nomatch old.symm.trans h),
        fun _ _ _ _ _ h => (nomatch old.symm.trans h)⟩

/-- Programs without a link keep every clause of a system on machine S when each goes on alone. -/
theorem systemKept_unwired (hg : ∀ k, k < n → GoesOn (imgs k) (oss k) (hws k)) : SystemKept imgs oss hws n [] := by
  refine ⟨fun _ trs dlv h => ⟨nofun, nofun, fun _ _ k t th s hk hr ht hd hp => .inr ?_, fun _ g _ hw _ => ?_⟩,
    fun _ trs dlvs _ _ => ?_⟩
  · obtain ⟨tr', h1, h2, i, h3, h4⟩ := hg k hk (trs k) s t th (h.1 k hk) hr ht hd hp
    refine ⟨_, dlv, h.goes hk h1 h2, i, h3, ?_⟩
    simp only [if_pos]
    exact h4
  · obtain ⟨hw, p, hp, hn⟩ := hw
    rcases (hw p hp).2 with h | ⟨_, _, h⟩
    · exact (hn h).elim
    · exact (not_waitsOnS_unwired h).elim
  · rintro ⟨t₀, g, hg, -, -, h⟩
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    rcases (h p hp).2 with ⟨p', -, -, h, -⟩ | ⟨l, h, -⟩
    · obtain ⟨_, -, h⟩ := h t₀ (Nat.le_refl _)
      exact not_waitsOnS_unwired h
    · cases h

/-- Programs that declare no session keep every clause of a system on machine S, however they are wired. -/
theorem systemKept_unlinked (hs : ∀ k ch, (imgs k).decl.session ch = none)
    (hg : ∀ k, k < n → GoesOn (imgs k) (oss k) (hws k)) (w : List SLink) : SystemKept imgs oss hws n w := by
  have H := systemKept_unwired hg
  have below : CallersBelow imgs w → w = [] := fun h => List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    obtain ⟨-, _, _, _, h, -⟩ := h l hl
    exact nomatch (hs _ _).symm.trans h
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
      obtain ⟨_, _, _, _, h, -⟩ := hw.1 l hl
      exact nomatch (hs _ _).symm.trans h
    exact H.1 hw
  · obtain rfl := below hw
    exact H.2 hw

end Gabbro.Core.S
