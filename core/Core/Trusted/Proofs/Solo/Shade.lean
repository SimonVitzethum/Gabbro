module

public import Core.Trusted.Proofs.Runs.Flow.Clock.ClockFlowB

/-
  A shadow without a label (`Shade`), for either machine and every instruction: as long as no instruction reads a
  register the text has not written (`Code.WritesFirst`), a step that leaves public registers leaves such a shadow.
  Unlike `PublicShadow` it asks for no list of written registers per address and for no restricted instruction set.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The shadow follows no label, but for the registers `D` and `K` the text has not written since the start. -/
structure Shade {α : Type} (sh : Shadow α) (D K : Reg → Prop) : Prop where
  lab : ∀ r, ¬ D r → sh.lab r = 0
  cap : ∀ k, ¬ K k → sh.capLab k = 0
  take : ∀ m, sh.msgLab m = 0
  ctl : ∀ e ∈ sh.ctl, e.1 = 0
  course : sh.course = 0

variable {α : Type} {sh sh' : Shadow α} {D K : Reg → Prop} {i : Instr}

theorem Shade.start (lab capLab : Reg → Nat) :
    Shade (Shadow.start lab capLab : Shadow α) (fun _ => True) (fun _ => True) :=
  ⟨fun _ h => absurd trivial h, fun _ h => absurd trivial h, fun _ => rfl, fun _ h => (by cases h), rfl⟩

theorem Shade.congr (h : Shade sh D K) (h1 : sh'.lab = sh.lab) (h2 : sh'.capLab = sh.capLab)
    (h3 : sh'.msgLab = sh.msgLab) (h4 : sh'.ctl = sh.ctl) (h5 : sh'.course = sh.course) : Shade sh' D K :=
  ⟨h1 ▸ h.lab, h2 ▸ h.cap, h3 ▸ h.take, h4 ▸ h.ctl, h5 ▸ h.course⟩

/-- A crash starts the shadow anew. -/
theorem Shade.keepDur (sh : Shadow α) (f : Nat → Bool) (lab capLab : Reg → Nat) :
    Shade (sh.keepDur f lab capLab) (fun _ => True) (fun _ => True) :=
  (Shade.start lab capLab).congr rfl rfl rfl rfl rfl

theorem Shade.at (h : Shade sh D K) (pc : Nat) : Shade (sh.at pc) D K :=
  ⟨h.lab, h.cap, h.take, fun e he => h.ctl e (List.mem_filter.mp he).1, h.course⟩

theorem Shade.control (h : Shade sh D K) : sh.ctlLab = 0 := foldl_or_zero Prod.fst sh.ctl h.ctl

/-- An instruction that reads written registers reads no label. -/
theorem Shade.inLab (h : Shade sh D K) (hr : (∀ r ∈ i.flow.2.1, ¬ D r) ∧ ∀ k ∈ i.flow.2.2.2, ¬ K k) :
    sh.inLab i = 0 := by
  have hf : ∀ es : List Nat, (∀ e ∈ es, e = 0) → es.foldl (· ||| ·) sh.ctlLab = 0 := fun es hes => by
    rw [h.control]
    exact foldl_or_zero id es hes
  unfold Shadow.inLab
  refine or_zero (hf _ fun e he => ?_) ?_
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp he
      exact h.lab r (hr.1 r hm)
    · obtain ⟨k, hm, rfl⟩ := List.mem_map.mp he
      exact h.cap k (hr.2 k hm)
  · split
    · exact h.take _
    · exact h.take _
    · rfl

/-- An instruction that reads written registers and writes public values leaves the shadow without a label. -/
theorem Shade.step (h : Shade sh D K) (hr : (∀ r ∈ i.flow.2.1, ¬ D r) ∧ ∀ k ∈ i.flow.2.2.2, ¬ K k)
    {pc : Nat} {join : Option Nat} {post postCap : Reg → Nat} {msgAns : Reg → List α} {took : Option (Nat × Option α)}
    {words : List Nat} {freeLab : Nat} {ph : α} {phQ : Nat} (hpost : ∀ q ∈ i.flow.1, post q = 0)
    (hcap : ∀ q ∈ i.flow.2.2.1, postCap q = 0) :
    Shade (sh.step pc i join post postCap msgAns took words freeLab ph phQ) (fun r => D r ∧ r ∉ i.flow.1)
      (fun k => K k ∧ k ∉ i.flow.2.2.1) := by
  have hat := h.at pc
  have hin := hat.inLab hr
  have gen : ∀ {res : Shadow α} {z : Nat}, res.ctl = (sh.at pc).ctl →
      (∀ q, res.lab q = if q ∈ i.flow.1 then post q ||| z else (sh.at pc).lab q) →
      (∀ q, res.capLab q = if q ∈ i.flow.2.2.1 then postCap q ||| z else (sh.at pc).capLab q) →
      res.msgLab = (sh.at pc).msgLab → res.course = (sh.at pc).course → z = 0 →
      Shade res (fun r => D r ∧ r ∉ i.flow.1) (fun k => K k ∧ k ∉ i.flow.2.2.1) := by
    intro res z h1 h2 h3 h4 h5 hz
    refine ⟨fun q hq => ?_, fun q hq => ?_, h4 ▸ hat.take, h1 ▸ hat.ctl, h5 ▸ hat.course⟩
    · rw [h2 q]
      split
      · exact or_zero (hpost q (by assumption)) hz
      · exact hat.lab q fun hd => hq ⟨hd, by assumption⟩
    · rw [h3 q]
      split
      · exact or_zero (hcap q (by assumption)) hz
      · exact hat.cap q fun hd => hq ⟨hd, by assumption⟩
  have keepL : i.flow.1 = [] → ∀ q, ¬ (D q ∧ q ∉ i.flow.1) → (sh.at pc).lab q = 0 := fun h0 q hq =>
    hat.lab q fun hd => hq ⟨hd, by rw [h0]; exact List.not_mem_nil⟩
  have keepC : i.flow.2.2.1 = [] → ∀ q, ¬ (K q ∧ q ∉ i.flow.2.2.1) → (sh.at pc).capLab q = 0 := fun h0 q hq =>
    hat.cap q fun hd => hq ⟨hd, by rw [h0]; exact List.not_mem_nil⟩
  cases i with
  | branch r t =>
    refine ⟨keepL rfl, keepC rfl, hat.take, fun e he => ?_, or_zero hat.course hin⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact or_zero (hat.lab r (hr.1 r List.mem_cons_self)) (find_label_zero hat.ctl _)
    · exact hat.ctl e ((List.mem_filter.mp he).1)
  | switchDomain d => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, hat.ctl, hat.course⟩
  | take m q =>
    have hm : ∀ x, (if x = m then (sh.at pc).inLab (.take m q) ||| (sh.at pc).course
        else (sh.at pc).msgLab x) = 0 := fun x => by
      split
      · exact or_zero hin hat.course
      · exact hat.take x
    cases took with
    | none => exact ⟨keepL rfl, keepC rfl, hm, hat.ctl, hat.course⟩
    | some a => exact ⟨keepL rfl, keepC rfl, hm, hat.ctl, hat.course⟩
  | clock r =>
    refine ⟨fun q hq => ?_, keepC rfl, hat.take, hat.ctl, hat.course⟩
    change (if q = r then post q ||| (sh.at pc).inLab (.clock r) ||| (sh.at pc).course else (sh.at pc).lab q) = 0
    split
    · exact or_zero (or_zero (hpost q (List.mem_singleton.mpr (by assumption))) hin) hat.course
    · exact hat.lab q fun hd => hq ⟨hd, fun h => absurd (List.mem_singleton.mp h) (by assumption)⟩
  | store k off v order ty width auth =>
    cases words with
    | nil => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
    | cons a ws => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | swap r k off v order ty width =>
    cases words with
    | nil => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
    | cons a ws => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | _ => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin

section B

variable {x : Execution} {code : Code} {hw : Hw} {outside : Ctx → Bool} {c : Ctx} {n dm : Nat} {t t' : TCtl}

/-- Planting faults and foreign shapes changes no label. -/
theorem Shade.plantTo (n : Nat) : ∀ {sh : Shadow Nat}, Shade sh D K →
    Shade (Shadow.plantTo x code hw outside c n sh) D K := by
  unfold Shadow.plantTo
  generalize List.range n = js
  induction js with
  | nil => exact fun h => h
  | cons j js ih =>
    intro sh h
    rw [List.foldl_cons]
    refine ih ?_
    split
    · split
      · exact h.congr rfl rfl rfl rfl rfl
      · split <;> exact h.congr rfl rfl rfl rfl rfl
      · exact h.congr rfl rfl rfl rfl rfl
    · exact h

/-- Clearing words changes no label. -/
theorem Shade.clearFor {sh : Shadow Nat} (h : Shade sh D K) :
    Shade (ShadowVisits.clearFor x n dm sh i t t') D K := by
  have hc : ∀ b sz, Shade (sh.clearMem b sz) D K := fun _ _ => h.congr rfl rfl rfl rfl rfl
  cases i with
  | alloc | allocS | allocP =>
    unfold ShadowVisits.clearFor
    dsimp only
    repeat' split
    all_goals first | exact h | exact hc _ _
  | erase => exact hc _ _
  | _ => exact h

theorem Shade.clearForEv {sh : Shadow Nat} (h : Shade sh D K) {e : Ev} :
    Shade (ShadowVisits.clearForEv x n dm sh e i t t') D K := by
  unfold ShadowVisits.clearForEv
  split
  · exact h.clearFor
  · exact h.clearFor
  · exact h

/-- An instruction makes events of its context. -/
theorem _root_.Gabbro.Core.Axiomatic.Emits.own {dur : Instr → Nat} {e : Ev} (h : Emits x hw dur c n t i e t') :
    e.ctx = c ∧ e.ofHw = false := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- What the visits of a context leave are its last events. -/
theorem _root_.Gabbro.Core.Axiomatic.ShadowVisits.suffix {sh sh' : Shadow Nat} {evs rest : List (Nat × Ev)}
    (h : ShadowVisits x code hw outside c t sh evs t' sh' rest) : rest <:+ evs := by
  induction h with
  | here => exact List.suffix_refl _
  | silent _ _ _ _ _ _ _ _ ih => exact ih
  | emit _ _ _ _ _ _ _ _ ih | spec _ _ _ _ _ _ ih | tick _ _ _ ih | touch _ _ _ ih | answer _ ih | crash _ _ _ ih
  | glitch _ _ _ ih | glitchPc _ _ _ _ ih => exact ih.trans (List.suffix_cons _ _)
  | stopCrash _ _ _ _ _ _ _ _ ih =>
    exact ((ih.trans (List.suffix_cons _ _)).trans (List.suffix_append _ _)).trans (List.suffix_cons _ _)

end B

end Gabbro.Core.Axiomatic
