module

public import Core.Lang.M0a.Proofs.Decls.Static

/-
  What the declarations of an accepted text say item by item: the domains, the memory limit, the channels, the reach of
  the program, and that everything else is left open.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- A reading of the declarations that some line sets to `v` and no line to anything else. -/
theorem foldl_said {β : Type} {f : β → DeclLine → β} {v : β} : ∀ {l : List DeclLine} {b : β},
    (∀ d ∈ l, ∀ b, f b d = b ∨ f b d = v) → (b = v ∨ ∃ d ∈ l, ∀ b, f b d = v) → l.foldl f b = v
  | [], _, _, h => h.elim id fun ⟨_, h, _⟩ => by cases h
  | d :: l, b, hf, h => by
    rw [List.foldl_cons]
    refine foldl_said (fun e he => hf e (List.mem_cons_of_mem _ he)) ?_
    rcases h with h | ⟨e, he, h⟩
    · exact .inl ((hf d List.mem_cons_self b).elim (·.trans h) id)
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inl (h b)
      · exact .inr ⟨e, he, h⟩

variable {limit parties : Nat} {links questions : List Nat} {last : Nat} {text : String}

section headed

variable (cls : Headed limit parties links questions last text)

include cls

theorem Headed.constDuration : (Decl.ofText text).constDuration = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.noProtocol (c : Nat) : (Decl.ofText text).protocol c = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
theorem Headed.recovers (w : Nat → Nat) : (Decl.ofText text).recover w = true :=
  List.all_eq_true.mpr fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl

/-- Only domain 0 has a limit. -/
theorem Headed.limits {d n : Nat} (h : (Decl.ofText text).memLimit d = some n) : d = 0 ∧ n = limit := by
  have : ∀ x, (Decl.ofText text).memLimit d = some x → d = 0 ∧ x = limit := by
    refine foldl_or (fun o : Option Nat => ∀ x, o = some x → d = 0 ∧ x = limit) _ _ (by rintro _ ⟨⟩) fun b e he hb => ?_
    have := cls e he
    cases e with
    | memLimit d' n' =>
      dsimp only
      split
      · rintro x ⟨⟩
        rename_i hd
        exact ⟨hd.symm.trans this.1, this.2⟩
      · exact hb
    | _ => exact hb
  exact this n h

theorem Headed.channelLevel (c : Nat) : (Decl.ofText text).channelLevel c = 0 := by
  show (channelOfText text c).elim 0 Prod.snd = 0
  cases hx : channelOfText text c with
  | none => rfl
  | some x => exact cls.channel (p := x.1) (l := x.2) hx

/-- Each party stands in the domain of its number. -/
theorem Headed.domain {c : Nat} (h : DeclLine.domain c c ∈ declLines text) : domainsOfText text c = c := by
  refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h, fun b => if_pos rfl⟩)
  have := cls d hd
  cases d with
  | domain c' m =>
    dsimp only
    split
    · rename_i he
      refine .inr ?_
      rcases this with ⟨h1, h2⟩ | ⟨_, _, h2⟩
      · rw [h2, ← he, h1]
      · rw [h2, he]
    · exact .inl rfl
  | _ => exact .inl rfl

theorem Headed.reachOf (h : DeclLine.sends 0 ((List.range links.length).map (· + 1)) ∈ declLines text)
    (h' : DeclLine.asks 0 questions ∈ declLines text) :
    (Decl.ofText text).reach 0 = some ((List.range links.length).map (· + 1), questions) := by
  refine (if_pos (List.any_eq_true.mpr ⟨_, h, rfl⟩)).trans (congrArg some (congrArg₂ Prod.mk ?_ ?_))
  · refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h, fun b => rfl⟩)
    have := cls d hd
    cases d with
    | sends c' m =>
      dsimp only
      split
      · exact .inr this.2
      · exact .inl rfl
    | _ => exact .inl rfl
  · refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h', fun b => rfl⟩)
    have := cls d hd
    cases d with
    | asks c' m =>
      dsimp only
      split
      · exact .inr this.2
      · exact .inl rfl
    | _ => exact .inl rfl

theorem Headed.reaches {c : Nat} {r : List Nat × List Nat} (h : (Decl.ofText text).reach c = some r) : c = 0 := by
  by_cases h1 : (declLines text).any (fun d => match d with
      | .sends c' _ => c' == c | .asks c' _ => c' == c | _ => false) = true
  · obtain ⟨d, hd, h2⟩ := List.any_eq_true.mp h1
    have := cls d hd
    cases d with
    | sends => exact (beq_iff_eq.mp h2).symm.trans this.1
    | asks => exact (beq_iff_eq.mp h2).symm.trans this.1
    | _ => cases h2
  · cases (if_neg h1).symm.trans h

theorem Headed.declared {n p : Nat} (h : DeclLine.channel n p 0 ∈ declLines text) :
    (Decl.ofText text).channel n = some (p, 0) := by
  have hn := cls _ h
  refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h, fun b => if_pos rfl⟩)
  have := cls d hd
  cases d with
  | channel n' p' l' =>
    dsimp only
    split
    · rename_i he
      subst he
      have h1 := hn.2.2.1.symm.trans this.2.2.1
      rw [this.2.2.2, Option.some.inj h1]
      exact .inr rfl
    · exact .inl rfl
  | _ => exact .inl rfl

end headed

variable {p : Prog}

/-- The lines of the header are the declarations of the text. -/
theorem Prog.declared {l : HLine} (h : l ∈ p.headLines) : l.toDecl ∈ declLines p.text := by
  rw [show p.text = coreText (headerLines _ _ _ _) p.code from rfl, declLines_core]
  exact List.mem_map.mpr ⟨l, h, rfl⟩

section program

variable (hp : p.Ok)

include hp

/-- The program stands in domain 0. -/
theorem Prog.Ok.home : domainsOfText p.text 0 = 0 :=
  hp.headed.domain (p.declared (l := .domain 0 0) (by
    rw [Prog.headLines_eq, headerLines_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ List.mem_cons_self))))))

/-- Each outside party stands in a domain of its own. -/
theorem Prog.Ok.away {c : Nat} (hc : (Decl.ofText p.text).outside c = true) : domainsOfText p.text c = c ∧ c ≠ 0 := by
  have hl := hp.headed.outside hc
  refine ⟨hp.headed.domain (p.declared (l := .domain c c) ?_), Nat.ne_of_gt hl.1⟩
  rw [Prog.headLines_eq, headerLines_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, numbers_mem hl, List.mem_cons_of_mem _ List.mem_cons_self⟩))))

theorem Prog.Ok.reachOf : (Decl.ofText p.text).reach 0 = some (p.linkNumbers, p.questionNumbers) := by
  have h := hp.headed.reachOf
    (p.declared (l := .sends 0 _) (by rw [Prog.headLines_eq]; exact mem_head_sends.1))
    (p.declared (l := .asks 0 _) (by rw [Prog.headLines_eq]; exact mem_head_sends.2))
  rw [List.length_map] at h
  exact h

/-- Every link is a declared channel. -/
theorem Prog.Ok.channel {n : Nat} (h : n ∈ p.linkNumbers) : ((Decl.ofText p.text).channel n).isSome = true := by
  have hl := mem_numbers h
  have hi : n - 1 < (p.links.map fun l => p.partyNumber l.party).length := by rw [List.length_map]; omega
  rw [hp.headed.declared (p.declared (l := .channel n (p.links.map fun l => p.partyNumber l.party)[n - 1] 0) ?_)]
  · rfl
  · rw [Prog.headLines_eq, headerLines_eq]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(n, _), ?_,
      rfl⟩)))
    refine List.mem_iff_getElem?.mpr ⟨n - 1, List.getElem?_zip_eq_some.mpr ⟨?_, List.getElem?_eq_getElem hi⟩⟩
    rw [List.getElem?_map, List.getElem?_range hi]
    exact congrArg some (Nat.sub_add_cancel hl.1)

end program

end Gabbro.Core.Lang.M0a
