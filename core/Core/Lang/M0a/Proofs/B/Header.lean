module

public import Core.Lang.M0a.Proofs.B.Spoken
public import Core.Lang.M0a.Proofs.Decls.Rows

/-
  What the guarantees read of the header of a program: no recovery and no protocol, the memory limit, a domain of its
  own for each party, and the reach of context 0, which holds every link and every question of the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {p : Prog}

/-- A fold that every line leaves or sets to `v`, and some line sets, ends in `v`. -/
theorem foldl_set {β : Type} {v : β} {f : β → DeclLine → β} : ∀ {l : List DeclLine} {b : β},
    (b = v ∨ ∃ d ∈ l, ∀ b, f b d = v) → (∀ d ∈ l, ∀ b, f b d = b ∨ f b d = v) → l.foldl f b = v
  | [], _, h, _ => h.resolve_right fun ⟨_, h, _⟩ => by cases h
  | d :: l, b, h, hf => by
    refine foldl_set (l := l) ?_ fun e he => hf e (List.mem_cons_of_mem _ he)
    rcases h with h | ⟨e, he, h⟩
    · exact .inl ((hf d List.mem_cons_self b).elim (fun h' => h'.trans h) id)
    · rcases List.mem_cons.mp he with rfl | he
      · exact .inl (h b)
      · exact .inr ⟨e, he, h⟩

theorem mem_declLines {l : HLine} {d : DeclLine} (h : l ∈ p.headLines) (hd : l.toDecl = d) : d ∈ declLines p.text := by
  rw [Prog.text, Prog.headLines, declLines_core]
  exact List.mem_map.mpr ⟨l, h, hd⟩

/-- The contexts and questions the header lets context 0 use. -/
theorem Prog.mem_reach : .sends 0 ((List.range p.links.length).map (· + 1)) ∈ declLines p.text ∧
    .asks 0 p.questionNumbers ∈ declLines p.text := by
  have h : ∀ l ∈ [HLine.sends 0 ((List.range (p.links.map fun l => p.partyNumber l.party).length).map (· + 1)),
      .asks 0 p.questionNumbers], l ∈ p.headLines := fun l hl => by
    rw [Prog.headLines, headerLines_eq]
    exact List.mem_append_left _ (List.mem_append_right _ hl)
  have h1 := mem_declLines (h _ List.mem_cons_self) rfl
  have h2 := mem_declLines (h _ (List.mem_cons_of_mem _ List.mem_cons_self)) rfl
  rw [List.length_map] at h1
  exact ⟨h1, h2⟩

/-- The domain line of a party. -/
theorem Prog.mem_domain {c : Nat} (h : 1 ≤ c ∧ c ≤ p.parties.length) : .domain c c ∈ declLines p.text := by
  refine mem_declLines (l := .domain c c) ?_ rfl
  rw [Prog.headLines, headerLines_eq]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨c, numbers_mem h, List.mem_cons_of_mem _ List.mem_cons_self⟩))))

section rows

variable {limit parties : Nat} {links questions cs : List Nat} {last c : Nat} {text : String}
  (cls : Headed limit parties links questions last text)
include cls

theorem Headed.recover (w : Nat → Nat) : (Decl.ofText text).recover w = true :=
  List.all_eq_true.mpr fun d hd => by
    have := cls d hd
    cases d <;> first | exact this.elim | rfl

theorem Headed.protocol (ch : Nat) : (Decl.ofText text).protocol ch = none :=
  foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl

theorem Headed.memLimit {d lim : Nat} (h : (Decl.ofText text).memLimit d = some lim) : d = 0 ∧ limit = lim := by
  have key : ∀ o, (Decl.ofText text).memLimit d = o → ∀ lim, o = some lim → d = 0 ∧ limit = lim := by
    rintro _ rfl
    refine foldl_or (fun o => ∀ lim, o = some lim → d = 0 ∧ limit = lim) _ _ (fun _ h => by cases h) ?_
    intro b e he hb lim h
    have hs := cls e he
    cases e with
    | memLimit d' m =>
      obtain ⟨rfl, rfl⟩ := hs
      dsimp only at h
      split at h
      · rename_i h'
        cases h
        exact ⟨h'.symm, rfl⟩
      · exact hb _ h
    | _ => exact hb _ h
  exact key _ rfl _ h

/-- Every party has a domain of its own. -/
theorem Headed.partyDomain (hd : ∀ c, 1 ≤ c → c ≤ parties → .domain c c ∈ declLines text)
    (h : (Decl.ofText text).outside c = true) : domainsOfText text c ≠ 0 := by
  have hc := cls.outside h
  have : domainsOfText text c = c := by
    refine foldl_set (.inr ⟨_, hd c hc.1 hc.2, fun b => if_pos rfl⟩) fun d hd b => ?_
    have hs := cls d hd
    cases d with
    | domain c' d' =>
      dsimp only
      split
      · rename_i h'
        subst h'
        rcases hs with ⟨h0, -⟩ | ⟨-, -, h⟩
        · subst h0; exact absurd hc.1 (Nat.not_succ_le_zero 0)
        · exact .inr h
      · exact .inl rfl
    | _ => exact .inl rfl
  rw [this]
  exact fun h => by rw [h] at hc; exact Nat.not_succ_le_zero 0 hc.1

/-- Only context 0 has a declared reach. -/
theorem Headed.noReach (hc : c ≠ 0) : (Decl.ofText text).reach c = none := by
  refine if_neg fun h => ?_
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  have hs := cls d hd
  cases d with
  | sends | asks => exact hc ((beq_iff_eq.mp h).symm.trans hs.1)
  | _ => cases h

/-- The reach of context 0: every link, and every question. -/
theorem Headed.reach (h1 : .sends 0 ((List.range links.length).map (· + 1)) ∈ declLines text)
    (h2 : .asks 0 questions ∈ declLines text) :
    (Decl.ofText text).reach 0 = some ((List.range links.length).map (· + 1), questions) := by
  refine (if_pos (List.any_eq_true.mpr ⟨_, h1, beq_self_eq_true 0⟩)).trans ?_
  refine congrArg some (Prod.ext ?_ ?_)
  · refine foldl_set (.inr ⟨_, h1, fun b => if_pos rfl⟩) fun d hd b => ?_
    have hs := cls d hd
    cases d with
    | sends c cs =>
      obtain ⟨rfl, rfl⟩ := hs
      exact .inr (if_pos rfl)
    | _ => exact .inl rfl
  · refine foldl_set (.inr ⟨_, h2, fun b => if_pos rfl⟩) fun d hd b => ?_
    have hs := cls d hd
    cases d with
    | asks c cs =>
      obtain ⟨rfl, rfl⟩ := hs
      exact .inr (if_pos rfl)
    | _ => exact .inl rfl

end rows

variable (hp : p.Ok)
include hp

/-- The declared reach of context 0 in the text of a program. -/
theorem Prog.Ok.reach : (Decl.ofText p.text).reach 0 =
    some ((List.range p.links.length).map (· + 1), p.questionNumbers) := by
  have h := p.mem_reach
  have hl : (p.links.map fun l => p.partyNumber l.party).length = p.links.length := List.length_map _
  rw [← hl] at h ⊢
  exact hp.headed.reach h.1 h.2

omit hp in
theorem Prog.number_mem {x : Name} (hx : x ∈ p.links.map Link.name) :
    p.number x ∈ (List.range p.links.length).map (· + 1) := by
  have hl := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, hx, beq_self_eq_true x⟩
  rw [List.length_map] at hl
  exact numbers_mem ⟨Nat.le_add_left _ _, hl⟩

variable {tr : List Exchange} {o : Outcome}

/-- What a run of an accepted program speaks on lies within the reach of context 0. -/
theorem Prog.Ok.spoken (h : p.Runs p.number tr o) {e : Exchange} (he : e ∈ tr) {c : Nat} (hc : e.speaks = some c) :
    c ∈ (List.range p.links.length).map (· + 1) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (run_speaks h e he c hc)
  exact Prog.number_mem (hp.links x hx)

/-- What a run of an accepted program asks is a question of the header. -/
theorem Prog.Ok.question (h : p.Runs p.number tr o) {q : Nat} (he : .ask q ∈ tr) : q ∈ p.questionNumbers := by
  have h1 := (run_asks h hp.places.2).subset (List.mem_filterMap.mpr ⟨_, he, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
  obtain ⟨-, ways, h2, _⟩ := hp.checked
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (asked_known h2 hx)
  obtain ⟨hl, hq⟩ := List.mem_filter.mp hl
  have hm : l.name ∈ p.links.map Link.name := List.mem_map.mpr ⟨l, hl, rfl⟩
  have hi := List.findIdx_lt_length_of_exists (p := (· == l.name)) ⟨_, hm, beq_self_eq_true l.name⟩
  have hn := beq_iff_eq.mp (List.findIdx_getElem (w := hi))
  have hi' := hi
  rw [List.length_map] at hi'
  rw [List.getElem_map] at hn
  refine List.mem_filterMap.mpr ⟨(p.number l.name, p.links[(p.links.map Link.name).findIdx (· == l.name)]),
    List.mem_of_getElem? (i := (p.links.map Link.name).findIdx (· == l.name)) ?_, ?_⟩
  · rw [List.getElem?_zip_eq_some, Prog.linkNumbers, List.getElem?_map, List.getElem?_range hi',
      List.getElem?_eq_getElem hi']
    exact ⟨rfl, rfl⟩
  · have hd : p.given.Nodup := by
      obtain ⟨h1, -⟩ := hp.checked
      obtain ⟨_, _, h1⟩ := bind_ok h1
      obtain ⟨_, h1, -⟩ := bind_ok h1
      exact decide_eq_true_eq.mp (need_ok h1)
    have hd := (List.nodup_append.mp (List.nodup_append.mp hd).1).2.1
    obtain ⟨j, hj, he⟩ := List.getElem_of_mem hl
    have hj' : j < (p.links.map Link.name).length := by rw [List.length_map]; exact hj
    have : (p.links.map Link.name).findIdx (· == l.name) = j := by
      refine (List.Nodup.getElem_inj hd (hi := hi) (hj := hj')).mp ?_
      rw [List.getElem_map, List.getElem_map, he]
      exact hn
    rw [if_pos (by simp only [this, he, hq])]

end Gabbro.Core.Lang.M0a
