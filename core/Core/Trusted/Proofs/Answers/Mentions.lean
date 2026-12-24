module

public import Core.Trusted.Runs.Flow

/-
  What the answers a shadow names have in common, for any names of answers (so for A and for B): a property of all of
  them survives every instruction, whose own answers come from the shadow, from the message registers and, for a clock
  reading, from the timeline.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {α : Type} {sh : Shadow α} {i : Instr} {msgAns : Reg → List α}

/-- Every answer the shadow names has the property `P`. -/
structure Mentions (P : α → Prop) (sh : Shadow α) : Prop where
  ans : ∀ r, ∀ a ∈ sh.ans r, P a
  cap : ∀ k, ∀ a ∈ sh.capAns k, P a
  ctl : ∀ e ∈ sh.ctl, ∀ a ∈ e.2.1, P a
  mem : ∀ x, ∀ a ∈ sh.memAns x, P a
  shape : ∀ a ∈ sh.shapeAns, P a

variable {P Q : α → Prop}

theorem Mentions.mono (h : Mentions P sh) (hq : ∀ a, P a → Q a) : Mentions Q sh :=
  ⟨fun r a ha => hq a (h.ans r a ha), fun r a ha => hq a (h.cap r a ha), fun e he a ha => hq a (h.ctl e he a ha),
    fun x a ha => hq a (h.mem x a ha), fun a ha => hq a (h.shape a ha)⟩

theorem Mentions.at (h : Mentions P sh) (pc : Nat) : Mentions P (sh.at pc) :=
  ⟨h.ans, h.cap, fun e he => h.ctl e (List.mem_filter.mp he).1, h.mem, h.shape⟩

theorem Mentions.clearMem (h : Mentions P sh) (b n : Nat) : Mentions P (sh.clearMem b n) :=
  ⟨h.ans, h.cap, h.ctl, fun x a ha => by
    replace ha : a ∈ if b ≤ x ∧ x < b + n then [] else sh.memAns x := ha
    split at ha
    · cases ha
    · exact h.mem x a ha, h.shape⟩

theorem Mentions.start (lab capLab : Reg → Nat) : Mentions P (Shadow.start lab capLab : Shadow α) :=
  ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ h => (by cases h)⟩

theorem Mentions.ctlAns (h : Mentions P sh) : ∀ a ∈ sh.ctlAns, P a := fun a ha =>
  let ⟨e, he, ha⟩ := List.mem_flatMap.mp ha
  h.ctl e he a ha

theorem Mentions.inAns (h : Mentions P sh) (hm : ∀ m, ∀ a ∈ msgAns m, P a) : ∀ a ∈ sh.inAns i msgAns, P a := by
  intro a ha
  unfold Shadow.inAns at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨r, _, ha⟩ := List.mem_flatMap.mp ha
        exact h.ans r a ha
      · obtain ⟨k, _, ha⟩ := List.mem_flatMap.mp ha
        exact h.cap k a ha
    · exact h.ctlAns a ha
  · split at ha
    · exact hm _ a ha
    · exact hm _ a ha
    · cases ha

theorem Mentions.deps (h : Mentions P sh) (hm : ∀ m, ∀ a ∈ msgAns m, P a) : ∀ a ∈ sh.deps i msgAns, P a := by
  intro a ha
  rw [Shadow.deps] at ha
  split at ha
  · exact h.inAns hm a ha
  · cases ha

theorem Mentions.keepDur (h : Mentions P sh) (inDur : Nat → Bool) (lab capLab : Reg → Nat) :
    Mentions P (sh.keepDur inDur lab capLab) := by
  refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ h => (by cases h), fun x a ha => ?_,
    fun _ h => (by cases h)⟩
  replace ha : a ∈ if inDur x then sh.memAns x else [] := ha
  split at ha
  · exact h.mem x a ha
  · cases ha

theorem Mentions.shapeAnsOf (h : Mentions P sh) (hm : ∀ m, ∀ a ∈ msgAns m, P a) :
    ∀ a ∈ sh.shapeAnsOf i msgAns, P a := by
  have two : ∀ {xs : List α}, (∀ a ∈ xs, P a) → ∀ a ∈ xs ++ sh.ctlAns, P a :=
    fun h1 a ha => (List.mem_append.mp ha).elim (h1 a) (h.ctlAns a)
  unfold Shadow.shapeAnsOf
  split
  all_goals first
    | exact h.inAns hm
    | exact two (h.cap _)
    | exact two (h.ans _)
    | exact fun _ h => by cases h

/-- An instruction names no answers but those in the shadow, in the message registers and of the clock. -/
theorem Mentions.step {pc : Nat} {join : Option Nat} {post postCap : Reg → Nat} {took : Option (Nat × Option α)}
    {words : List Nat} {freeLab : Nat} {ph : α} {phQ : Nat} (h : Mentions P sh) (hm : ∀ m, ∀ a ∈ msgAns m, P a)
    (hph : ∀ r, i = .clock r → P ph) :
    Mentions P (sh.step pc i join post postCap msgAns took words freeLab ph phQ) := by
  have hat := h.at pc
  have hin : ∀ a ∈ (sh.at pc).inAns i msgAns, P a := hat.inAns hm
  have two : ∀ {xs ys : List α}, (∀ a ∈ xs, P a) → (∀ a ∈ ys, P a) → ∀ a ∈ xs ++ ys, P a :=
    fun h1 h2 a ha => (List.mem_append.mp ha).elim (h1 a) (h2 a)
  have pick : ∀ {c : Prop} [Decidable c] {xs ys : List α}, (∀ a ∈ xs, P a) → (∀ a ∈ ys, P a) →
    ∀ a ∈ if c then xs else ys, P a :=
    fun h1 h2 a ha => by
      split at ha
      · exact h1 a ha
      · exact h2 a ha
  have gen : ∀ {res : Shadow α} {xs ys zs : List α}, res.ctl = (sh.at pc).ctl →
      (∀ q, res.ans q = if q ∈ i.flow.1 then xs else (sh.at pc).ans q) →
      (∀ q, res.capAns q = if q ∈ i.flow.2.2.1 then ys else (sh.at pc).capAns q) →
      (∀ x, ∀ a ∈ res.memAns x, P a) → res.shapeAns = (sh.at pc).shapeAns ++ zs →
      (∀ a ∈ xs, P a) → (∀ a ∈ ys, P a) → (∀ a ∈ zs, P a) → Mentions P res := by
    intro res xs ys zs h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨fun r => by rw [h2]; exact pick h6 (hat.ans r), fun r => by rw [h3]; exact pick h7 (hat.cap r),
      by rw [h1]; exact hat.ctl, h4, by rw [h5]; exact two hat.shape h8⟩
  have none_ : ∀ a ∈ ([] : List α), P a := fun _ h => by cases h
  have hsh : ∀ a ∈ (sh.at pc).shapeAnsOf i msgAns, P a := hat.shapeAnsOf hm
  have hx : ∀ a ∈ (sh.at pc).inAns i msgAns ++ words.flatMap (sh.at pc).memAns, P a := two hin fun a ha => by
    obtain ⟨x, _, ha⟩ := List.mem_flatMap.mp ha
    exact hat.mem x a ha
  have nil : (sh.at pc).shapeAns = (sh.at pc).shapeAns ++ [] := (List.append_nil _).symm
  cases i with
  | branch r t =>
    refine ⟨hat.ans, hat.cap, fun e he => ?_, hat.mem, hat.shape⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hat.ans r
    · exact hat.ctl e (List.mem_filter.mp he).1
  | take m q => cases took <;> exact ⟨hat.ans, hat.cap, hat.ctl, hat.mem, hat.shape⟩
  | switchDomain d => exact ⟨fun _ => none_, fun _ => none_, hat.ctl, hat.mem, two hat.shape hsh⟩
  | clock r =>
    refine ⟨fun q => pick (fun a ha => ?_) (hat.ans q), hat.cap, hat.ctl, hat.mem, hat.shape⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hph r rfl
    · exact hin a ha
  | store =>
    cases words with
    | nil => exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil hin hin none_
    | cons a ws =>
        exact gen rfl (fun _ => rfl) (fun _ => rfl) (fun x => pick (pick hin (two hin (hat.mem x))) (hat.mem x)) nil
            hin hin none_
  | rmw op =>
    cases words with
    | nil => cases op <;> exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil hx hx none_
    | cons a ws =>
      cases op with
      | swap =>
        exact gen rfl (fun _ => rfl) (fun _ => rfl) (fun x => pick (pick hin (two hin (hat.mem x))) (hat.mem x)) nil hx
          hx none_
      | _ => exact gen rfl (fun _ => rfl) (fun _ => rfl) (fun x => pick (two hin (hat.mem x)) (hat.mem x)) nil hx hx
          none_
  | load | ctEq => exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil hx hx none_
  | alloc | allocS | allocP =>
    exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem rfl (two hin hat.shape) (two hin hat.shape) hin
  | spawn => exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil (two hin hat.shape) hin none_
  | pick => exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil hin (two hin hat.shape) none_
  | free | grant | share | quarantine | revoke | protect | preempt | stop =>
    exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem rfl hin hin hsh
  | _ => exact gen rfl (fun _ => rfl) (fun _ => rfl) hat.mem nil hin hin none_

end Gabbro.Core.Ref
