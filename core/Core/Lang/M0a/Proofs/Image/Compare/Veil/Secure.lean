module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Seen

/-
  An image with levels tells an observer nothing above it.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr tr' : STrace} {Z : Prop}

/-- The arguments of a call as the core shows them are the same beside. -/
theorem shown_args (hio : img.io = blindContract.io) {n : Nat} {args args' : List Nat}
    (h : args' = args ∨ (n = 1 ∧ args'.length = args.length ∧ ∀ j, j ≠ 2 → args'[j]? = args[j]?)) :
    ((List.range args'.length).filterMap fun j =>
        if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0 else args'[j]?) =
      (List.range args.length).filterMap fun j =>
        if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0 else args[j]? := by
  rcases h with h | ⟨h1, h2, h3⟩
  · rw [h]
  · rw [h2]
    refine filterMap_same fun j _ => ?_
    by_cases h4 : j = 2
    · have h5 : img.io.blind = true ∧ img.io.payloadArg n = some j := by
        rw [hio, h1, h4]; exact ⟨rfl, rfl⟩
      rw [if_pos h5, if_pos h5]
    · rw [h3 j h4]

theorem Both.micro (h : Both img os hw ℓ Z hid Γ tr tr') (i time : Nat) :
    (microAt img hw ℓ tr' i time).filter SObs.kept = (microAt img hw ℓ tr i time).filter SObs.kept := by
  have hb : img.io.blind = true := by rw [h.io]; rfl
  have hb' : ∀ p : Prop, ¬ (p ∧ img.io.blind = false) := fun p a => Bool.false_ne_true (a.2.symm.trans hb)
  unfold microAt
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h3, h4⟩ <;> rw [h1, h2]
  have wait : ∀ k, e = .intr k ∨ e = .miss k → ∀ F : Nat → List Nat → SObs,
      (∀ n a a', (a' = a ∨ (n = 1 ∧ a'.length = a.length ∧ ∀ j, j ≠ 2 → a'[j]? = a[j]?)) → F n a' = F n a) →
      ((s'.threads k).elim [] fun t => [F (t.reg .rax) t.args]) =
        (s.threads k).elim [] fun t => [F (t.reg .rax) t.args] := by
    intro k he F hF
    obtain ⟨t, t', g1, g2, g3, g4⟩ := h.asks h1 h3 he
    rw [g1, g2]
    show [F _ _] = [F _ _]
    rw [← g3, hF _ _ _ g4]
  cases h4 with
  | same e a =>
    cases e with
    | call | spec | sampled | undRegRead | undFlagsRead => exact a.elim
    | exec k rip =>
      obtain ⟨t, t', ins, g1, g2, g3, g4, g5⟩ := h.line h1 h3
      dsimp only
      rw [g1, g2, g3]
      dsimp only
      rw [kept_micro, kept_micro time (ins.micro t s.mem), g5.micro (m := s.mem) (m' := s'.mem) g4]
    | intr k | miss k =>
      dsimp only
      simp only [if_neg (hb' _), if_pos hb]
      refine congrArg _ (wait k (by first | exact .inl rfl | exact .inr rfl) (fun n a => .call n
        (((List.range a.length).filterMap fun j => if img.io.blind = true ∧ img.io.payloadArg n = some j then some 0
          else a[j]?) ++ [] ++ []) time) fun n a a' ha => ?_)
      rw [shown_args h.io ha]
    | _ => rfl
  | spec k _ _ a =>
    dsimp only
    rw [kept_micro, a, ← kept_micro]
  | @call k n r r' args args' a =>
    dsimp only
    refine congrArg _ ?_
    simp only [if_neg (hb' _), if_pos hb]
    have ha : args' = args ∨ (n = 1 ∧ args'.length = args.length ∧ ∀ j, j ≠ 2 → args'[j]? = args[j]?) := by
      rcases a with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -, a1, a2, -⟩
      · exact .inl a
      · exact .inl a
      · exact .inr ⟨a, a1, a2⟩
    have hf : ∀ x, img.io.fills n x = none := fun x => by rw [h.io]; rfl
    rw [shown_args h.io ha, (a.io h.io).2.2.1, hf, hf]
    suffices hr : ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o =>
          SObs.hostRead (r.1 + o) ((s'.threads k).elim 0 fun t => t.view s'.mem (r.1 + o)) time) =
        (img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o =>
          SObs.hostRead (r.1 + o) ((s.threads k).elim 0 fun t => t.view s.mem (r.1 + o)) time by rw [hr]
    cases hr : img.io.reads n args with
    | none => rfl
    | some x =>
      show (List.range x.2).map _ ++ [] = (List.range x.2).map _ ++ []
      refine congrArg (· ++ _) (List.map_congr_left fun o ho => ?_)
      have h5 := h3.threads k
      revert h5
      cases s.threads k <;> cases s'.threads k <;> intro h5
      · rfl
      · cases h5
      · cases h5
      · cases h5 with
        | some h5 =>
          refine congrArg (fun v => SObs.hostRead _ v time) (SameMem.fold h5.buf h3.mem _ ?_).symm
          exact h.veiled.reads _ _ _ _ _ _ _ _ _ h1 hr _ (Nat.le_add_right _ _)
            (Nat.add_lt_add_left (List.mem_range.mp ho) _)
  | _ => rfl

/-- **What the observer keeps of the run beside is what it keeps of the run.** -/
theorem Both.observed (h : Both img os hw ℓ Z hid Γ tr tr') :
    (observations img hw ℓ tr').filter SObs.kept = (observations img hw ℓ tr).filter SObs.kept := by
  rw [observations_parts, observations_parts, h.pair.length, List.filter_flatMap, List.filter_flatMap]
  rw [List.flatMap_def, List.flatMap_def]
  refine congrArg List.flatten (List.map_congr_left fun i _ => ?_)
  rw [h.pair.time i]
  simp only [List.filter_append]
  rw [h.seen, h.stored, h.given, (h.drained i _).1, (h.drained i _).2, h.micro, h.outRead]

theorem filter_kept {l l' : List SObs} (h : l'.filter SObs.kept = l.filter SObs.kept) {p : SObs → Bool}
    (hp : ∀ o, p o = true → o.kept = true) : l'.filter p = l.filter p := by
  have go : ∀ l : List SObs, l.filter p = (l.filter SObs.kept).filter p := by
    intro l
    rw [List.filter_filter]
    refine List.filter_congr fun o _ => ?_
    cases h1 : p o with
    | false => rfl
    | true => rw [hp o h1]; rfl
  rw [go l', go l, h]

/-- What stands at each step of a run of an image with levels, whose runs keep them. -/
theorem Both.of_run (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) (hq : Quiet hw) {f : SState} (hr : SRun img os hw (SState.start os) tr f)
    (hv : Veiled img ℓ hid Γ tr) (hp : Paired img ℓ Z hid Γ tr tr') : Both img os hw ℓ Z hid Γ tr tr' :=
  ⟨V, hio, hp, ⟨_, _, hr⟩, run_known V ho hio hc hs hq hr (known_start V os) fun s e _ h3 _ k n args r ps h4 h5 q => by
    obtain ⟨i, h1⟩ := List.mem_iff_getElem?.mp h3
    exact (((hv.at_ h1).starts k n r args ps h4 h5).2 q).1, hv⟩

/-- Where the time of the processor is even, the observer sees the same of both, time included. -/
theorem Both.observe (h : Both img os hw ℓ Z hid Γ tr tr') (hq : Quiet hw) (he : Even img hw) :
    observe img hw ℓ tr' = observe img hw ℓ tr := by
  refine filter_kept h.observed fun o h3 => ?_
  have h4 : (!hw.sampling && (img.decl.openTiming ||
      hw.doit && (hw.fixedFreq || img.decl.openFrequency) && !hw.valPrefetch)) = true := by
    rw [hq.unsampled, show (img.decl.openTiming || hw.doit && (hw.fixedFreq || img.decl.openFrequency) &&
      !hw.valPrefetch) = true from he]
    rfl
  rw [h4] at h3
  cases o <;> first | rfl | cases h3

/-- **An image with levels tells an observer at `ℓ` nothing above it.** -/
theorem veiledSecure (ℓ : Nat) : VeiledSecure ℓ := by
  intro img c os hw hid Γ timed hio hc hs ho hq he V hv tr hr
  obtain ⟨⟨f, hr1⟩, hk⟩ := hr
  have hve := hv tr ⟨⟨f, hr1⟩, hk⟩
  have at_ : ∀ p ∈ tr, VeiledAt img ℓ hid Γ p.1 p.2 := fun p hp => by
    obtain ⟨i, h1⟩ := List.mem_iff_getElem?.mp hp
    exact hve.at_ h1
  have hg := hr1.grows hq.onward
  obtain ⟨tr', f', h1, h2⟩ := run_beside V ho hio hc hs hq (first := tr.getLast?.elim [] (·.1.hist)) hr1 at_
    (fun p hp => (hg p hp).2) (mirror_start V _) (known_start V os)
  have B : Both img os hw ℓ True hid Γ tr tr' := .of_run V ho hio hc hs hq hr1 hve h2
  have hf : ({ hw with freeTold := img.reveals } : SHw) = hw := by
    have h3 : img.reveals = hw.freeTold := by
      rw [hq.fixed]
      exact funext fun a => funext fun e => V.told a e
    rw [h3]
  refine ⟨tr', by rw [hf]; exact ⟨⟨f', h1⟩, h2.keeps hio hk⟩, ?_, B.tolds, B.zero, B.inputs, B.quiet, ?_, fun _ =>
    h2.schedule, ?_⟩
  · intro i a b h3 h4 _
    rw [B.choices] at h3
    rw [Option.some.inj (h3.symm.trans h4)]
  · rw [B.env]
    split <;> rfl
  · cases timed with
    | true => exact B.observe hq (he rfl)
    | false =>
      refine congrArg (List.map SObs.untimed) (filter_kept B.observed fun o h3 => ?_)
      cases o <;> first | rfl | cases h3

end Gabbro.Core.S
