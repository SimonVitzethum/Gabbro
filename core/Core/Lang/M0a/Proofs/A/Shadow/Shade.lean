module

public import Core.Lang.M0a.Proofs.Decls.Rows
public import Core.Trusted.Proofs.Answers.Mentions

/-
  The shadow the flow and answer legs keep of the program, for the instructions of the stage and for any names of
  answers (so for A and for B): no label in it but in registers not written since the start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {α : Type} {sh : Shadow α} {D K : Reg → Prop} {i : Instr}

theorem or_zero_ {a b : Nat} (ha : a = 0) (hb : b = 0) : a ||| b = 0 := by rw [ha, hb]; rfl

theorem foldl_zero_ {β : Type} (f : β → Nat) : ∀ {es : List β}, (∀ e ∈ es, f e = 0) → es.foldl
    (fun a e => a ||| f e) 0 = 0
  | [], _ => rfl
  | e :: es, h => by
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact foldl_zero_ f fun e he => h e (List.mem_cons_of_mem _ he)

/-- A shadow without a label but in the number registers `D` and the handle registers `K`. -/
structure Shade (sh : Shadow α) (D K : Reg → Prop) : Prop where
  ctl : ∀ e ∈ sh.ctl, e.1 = 0
  lab : ∀ r, ¬ D r → sh.lab r = 0
  capLab : ∀ k, ¬ K k → sh.capLab k = 0
  msgLab : ∀ m, sh.msgLab m = 0
  course : sh.course = 0

theorem Shade.at (h : Shade sh D K) (pc : Nat) : Shade (sh.at pc) D K :=
  ⟨fun e he => h.ctl e (List.mem_filter.mp he).1, h.lab, h.capLab, h.msgLab, h.course⟩

theorem Shade.mono (h : Shade sh D K) {D' K' : Reg → Prop} (hd : ∀ r, D r → D' r) (hk : ∀ k, K k → K' k) :
    Shade sh D' K' :=
  ⟨h.ctl, fun r hr => h.lab r fun hD => hr (hd r hD), fun k hr => h.capLab k fun hK => hr (hk k hK), h.msgLab,
    h.course⟩

theorem Shade.start (lab capLab : Reg → Nat) : Shade (Shadow.start lab capLab : Shadow α)
    (fun _ => True) fun _ => True :=
  ⟨fun _ he => (by cases he), fun _ h => (h trivial).elim, fun _ h => (h trivial).elim, fun _ => rfl, rfl⟩

theorem Shade.ctlLab (h : Shade sh D K) : sh.ctlLab = 0 := foldl_zero_ Prod.fst h.ctl

/-- An instruction that reads written registers reads no label. -/
theorem Shade.inLab (h : Shade sh D K)
    (hr : (∀ r ∈ i.flow.2.1, ¬ D r) ∧ ∀ k ∈ i.flow.2.2.2, ¬ K k) : sh.inLab i = 0 := by
  unfold Shadow.inLab
  rw [h.ctlLab]
  refine or_zero_ (foldl_zero_ id fun e he => ?_) ?_
  · rcases List.mem_append.mp he with he | he
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp he
      exact h.lab r (hr.1 r hm)
    · obtain ⟨k, hm, rfl⟩ := List.mem_map.mp he
      exact h.capLab k (hr.2 k hm)
  · split
    · exact h.msgLab _
    · exact h.msgLab _
    · rfl

section step

variable {pc : Nat} {join : Option Nat} {post postCap : Reg → Nat} {msgAns : Reg →
  List α} {took : Option (Nat × Option α)}
  {words : List Nat} {freeLab : Nat} {ph : α} {phQ : Nat}

/-- An instruction of the stage keeps such a shadow, with the registers it writes written. -/
theorem Shade.step (hf : TeamForm i) (h : Shade sh D K) (hr : (∀ r ∈ i.flow.2.1, ¬ D r) ∧ ∀ k ∈ i.flow.2.2.2, ¬ K k)
    (hpost : ∀ q ∈ i.flow.1, post q = 0) (hcap : ∀ q ∈ i.flow.2.2.1, postCap q = 0) :
    Shade (sh.step pc i join post postCap msgAns took words freeLab ph phQ) (fun r => D r ∧ r ∉ i.flow.1)
      fun k => K k ∧ k ∉ i.flow.2.2.1 := by
  have hat := h.at pc
  have hin := hat.inLab hr
  have gen : ∀ {res : Shadow α} {z : Nat}, res.ctl = (sh.at pc).ctl →
      (∀ q, res.lab q = if q ∈ i.flow.1 then post q ||| z else (sh.at pc).lab q) →
      (∀ q, res.capLab q = if q ∈ i.flow.2.2.1 then postCap q ||| z else (sh.at pc).capLab q) →
      res.msgLab = (sh.at pc).msgLab → res.course = (sh.at pc).course → z = 0 →
      Shade res (fun r => D r ∧ r ∉ i.flow.1) fun k => K k ∧ k ∉ i.flow.2.2.1 := by
    intro res z h1 h2 h3 h4 h5 hz
    refine ⟨h1 ▸ hat.ctl, fun q hq => ?_, fun q hq => ?_, h4 ▸ hat.msgLab, h5 ▸ hat.course⟩
    · rw [h2 q]
      split
      · exact or_zero_ (hpost q (by assumption)) hz
      · exact hat.lab q fun hD => hq ⟨hD, by assumption⟩
    · rw [h3 q]
      split
      · exact or_zero_ (hcap q (by assumption)) hz
      · exact hat.capLab q fun hK => hq ⟨hK, by assumption⟩
  have keep : ∀ {f : Reg → Nat} {E : Reg → Prop}, (∀ r, ¬ E r → f r = 0) → ∀ r, ¬ (E r ∧ r ∉ ([] : List Reg)) →
    f r = 0 :=
    fun h r hr => h r fun hE => hr ⟨hE, List.not_mem_nil⟩
  cases i with
  | branch r t =>
    refine ⟨fun e he => ?_, keep hat.lab, keep hat.capLab, hat.msgLab, or_zero_ hat.course hin⟩
    rcases List.mem_cons.mp he with rfl | he
    · refine or_zero_ (hat.lab r (hr.1 r List.mem_cons_self)) ?_
      cases hx : (sh.at pc).ctl.find? fun e => e.2.2.2 == pc with
      | none => rfl
      | some e => exact hat.ctl e (List.mem_of_find?_eq_some hx)
    · exact hat.ctl e (List.mem_filter.mp he).1
  | take m q =>
    have hm : ∀ x, (if x = m then (sh.at pc).inLab (.take m q) ||| (sh.at pc).course else (sh.at pc).msgLab x) = 0 :=
      fun x => by
        split
        · exact or_zero_ hin hat.course
        · exact hat.msgLab x
    cases took with
    | none => exact ⟨hat.ctl, keep hat.lab, keep hat.capLab, hm, hat.course⟩
    | some a => exact ⟨hat.ctl, keep hat.lab, keep hat.capLab, hm, hat.course⟩
  | store =>
    cases words with
    | nil => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
    | cons a ws => exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | const | arith | jump | load | send | ask | msgPayload | msgPresent | stop | allocS | free | assert | spawn | join
      | mark | require | lock | unlock | share | pick | grant =>
    exact gen rfl (fun _ => rfl) (fun _ => rfl) rfl rfl hin
  | _ => exact hf.elim

/-- Only a take changes which answers were taken last. -/
theorem step_taken (hf : TeamForm i) (ht : ∀ m q, i ≠ .take m q) :
    (sh.step pc i join post postCap msgAns took words freeLab ph phQ).taken = sh.taken := by
  cases i with
  | take m q => exact (ht m q rfl).elim
  | store => cases words <;> rfl
  | const | arith | jump | branch | load | send | ask | msgPayload | msgPresent | stop | allocS | free | assert |
      spawn | join | mark | require | lock | unlock | share | pick | grant => rfl
  | _ => exact hf.elim

end step

end Gabbro.Core.Lang.M0a
