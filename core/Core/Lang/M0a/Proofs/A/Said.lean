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

variable {limit parties : Nat} {links questions es : List Nat} {text : String}

section headed

variable (cls : Headed limit parties links questions es text)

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

omit cls in
theorem one_domain {n c d d' : Nat} (h : (c = 0 ∨ parties < c ∧ c ≤ parties + n) ∧ d = 0 ∨ 1 ≤ c ∧ c ≤ parties ∧ d = c)
    (h' : (c = 0 ∨ parties < c ∧ c ≤ parties + n) ∧ d' = 0 ∨ 1 ≤ c ∧ c ≤ parties ∧ d' = c) : d = d' := by
  omega

/-- A context stands in the domain a line names. -/
theorem Headed.domain {c d : Nat} (h : DeclLine.domain c d ∈ declLines text) : domainsOfText text c = d := by
  have hn := cls _ h
  rw [domainsOfText, cls.head_self]
  refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h, fun b => if_pos rfl⟩)
  have := cls d hd
  cases d with
  | domain c' m =>
    dsimp only
    split
    · rename_i he
      refine .inr ?_
      subst he
      exact one_domain this hn
    · exact .inl rfl
  | _ => exact .inl rfl

theorem Headed.reachOf {c : Nat} (h : DeclLine.sends c ((List.range links.length).map (· + 1)) ∈ declLines text)
    (h' : DeclLine.asks c questions ∈ declLines text) :
    (Decl.ofText text).reach c = some ((List.range links.length).map (· + 1), questions) := by
  unfold Decl.ofText
  dsimp only
  rw [cls.head_self]
  refine (if_pos (List.any_eq_true.mpr ⟨_, h, beq_self_eq_true c⟩)).trans (congrArg some (congrArg₂ Prod.mk ?_ ?_))
  · refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h, fun b => if_pos rfl⟩)
    have := cls d hd
    cases d with
    | sends c' m =>
      dsimp only
      split
      · exact .inr this.2
      · exact .inl rfl
    | _ => exact .inl rfl
  · refine foldl_said (fun d hd b => ?_) (.inr ⟨_, h', fun b => if_pos rfl⟩)
    have := cls d hd
    cases d with
    | asks c' m =>
      dsimp only
      split
      · exact .inr this.2
      · exact .inl rfl
    | _ => exact .inl rfl

theorem Headed.reaches {c : Nat} {r : List Nat × List Nat} (h : (Decl.ofText text).reach c = some r) :
    c = 0 ∨ parties < c ∧ c ≤ parties + es.length := by
  unfold Decl.ofText at h
  dsimp only at h
  rw [cls.head_self] at h
  by_cases h1 : (declLines text).any (fun d => match d with
      | .sends c' _ => c' == c | .asks c' _ => c' == c | _ => false) = true
  · obtain ⟨d, hd, h2⟩ := List.any_eq_true.mp h1
    have := cls d hd
    cases d with
    | sends => exact beq_iff_eq.mp h2 ▸ this.1
    | asks => exact beq_iff_eq.mp h2 ▸ this.1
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
  rw [Prog.text, Prog.headLines_eq, declLines_core, ← Prog.headLines_eq]
  exact List.mem_map.mpr ⟨l, h, rfl⟩

section program

variable (hp : p.Ok)

include hp

omit hp in
/-- The lines of the header for a context of the program. -/
theorem Prog.context_lines {c : Nat} (hc : c ∈ p.contexts) : HLine.domain c 0 ∈ p.headLines ∧
    HLine.sends c p.linkNumbers ∈ p.headLines ∧ HLine.asks c p.questionNumbers ∈ p.headLines := by
  have hl : p.linkNumbers = (List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1) := by
    rw [List.length_map]
    rfl
  rw [Prog.headLines_eq, headerWith, hl]
  rcases p.mem_contexts.mp hc with rfl | ⟨i, b, hb, rfl⟩
  · refine ⟨List.mem_append_left _ ?_, List.mem_append_left _ mem_head_sends.1, List.mem_append_left _ mem_head_sends.2⟩
    rw [headerLines_eq]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      List.mem_cons_self)))
  · have h := crewLines_has (links := (List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1))
      (questions := p.questionNumbers) (es := p.starts) (c := p.parties.length + 1) (i := i) (by
        rw [p.starts_length]
        exact (List.getElem?_eq_some_iff.mp hb).1)
    have in' {l cs} (h : l ∈ cs) := List.mem_append_right (headerLines p.limit p.parties.length
      (p.links.map fun l => p.partyNumber l.party) p.questionNumbers) (List.mem_append_left (boundLines p.bound) h)
    exact ⟨in' h.1, in' h.2.1, in' h.2.2⟩

/-- Every context of the program stands in domain 0. -/
theorem Prog.Ok.home {c : Nat} (hc : c ∈ p.contexts) : domainsOfText p.text c = 0 :=
  hp.headed.domain (p.declared (Prog.context_lines hc).1)

/-- Each outside party stands in a domain of its own. -/
theorem Prog.Ok.away {c : Nat} (hc : (Decl.ofText p.text).outside c = true) : domainsOfText p.text c = c ∧ c ≠ 0 := by
  have hl := hp.headed.outside hc
  refine ⟨hp.headed.domain (p.declared (l := .domain c c) ?_), Nat.ne_of_gt hl.1⟩
  rw [Prog.headLines_eq, headerWith, headerLines_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, numbers_mem hl, List.mem_cons_of_mem _ List.mem_cons_self⟩))))

theorem Prog.Ok.reachOf {c : Nat} (hc : c ∈ p.contexts) :
    (Decl.ofText p.text).reach c = some (p.linkNumbers, p.questionNumbers) := by
  have hl : p.linkNumbers = (List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1) := by
    rw [List.length_map]
    rfl
  have h1 := p.declared (Prog.context_lines hc).2.1
  rw [hl] at h1 ⊢
  exact hp.headed.reachOf h1 (p.declared (Prog.context_lines hc).2.2)

/-- Only the contexts of the program have a reach. -/
theorem Prog.Ok.reaches {c : Nat} {r : List Nat × List Nat} (h : (Decl.ofText p.text).reach c = some r) :
    c ∈ p.contexts := by
  refine p.mem_contexts.mpr ((hp.headed.reaches h).imp_right fun h => ?_)
  have h : p.parties.length < c ∧ c ≤ p.parties.length + p.crew.length := by
    rw [← p.starts_length]
    exact h
  have hi : c - p.firstStarted < p.crew.length := by
    rw [Prog.firstStarted]
    omega
  exact ⟨_, _, List.getElem?_eq_getElem hi, (Nat.add_sub_cancel' (Nat.succ_le_of_lt h.1)).symm⟩

/-- Every link is a declared channel. -/
theorem Prog.Ok.channel {n : Nat} (h : n ∈ p.linkNumbers) : ((Decl.ofText p.text).channel n).isSome = true := by
  have hl := mem_numbers h
  have hi : n - 1 < (p.links.map fun l => p.partyNumber l.party).length := by rw [List.length_map]; omega
  rw [hp.headed.declared (p.declared (l := .channel n (p.links.map fun l => p.partyNumber l.party)[n - 1] 0) ?_)]
  · rfl
  · rw [Prog.headLines_eq, headerWith, headerLines_eq]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(n, _), ?_,
        rfl⟩)))
    refine List.mem_iff_getElem?.mpr ⟨n - 1, List.getElem?_zip_eq_some.mpr ⟨?_, List.getElem?_eq_getElem hi⟩⟩
    rw [List.getElem?_map, List.getElem?_range hi]
    exact congrArg some (Nat.sub_add_cancel hl.1)

end program

end Gabbro.Core.Lang.M0a
