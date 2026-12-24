module

public import Core.Lang.M0a.Proofs.Run.World

/-
  The handles a context was given before its start: those of the places of locks, in an order it knows. They keep their
  order behind the handles of the context's own cells; what an outside party gives comes after them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {s s' : State} {me : Ctx} {l b : Nat} {cap : Cap} {ls : List Nat} {x : Ref.Cell}

/-- The handle is that of the place of lock `l`. -/
def Opens (s : State) (l : Nat) (cap : Cap) : Prop :=
  cap.write = true ∧ ∃ x, LockPlace s l cap.loc x ∧ cap.gen = x.gen

/-- The handle is that of a cell of the context which is no place of a lock. -/
def OwnCap (s : State) (me : Ctx) (cap : Cap) : Prop :=
  cap.write = true ∧ ∃ x, Mine s cap.loc x me ∧ lockOf s cap.loc x = none ∧ cap.gen = x.gen

/-- The handles `gs` are those of the places of the locks `ls`, in this order. -/
def OpenAll (s : State) (ls : List Nat) (gs : List Cap) : Prop :=
  gs.length = ls.length ∧ ∀ (i : Nat) l c, ls[i]? = some l → gs[i]? = some c → Opens s l c

/-- Behind the handles of its own cells the context holds those of the places of the locks `ls`. -/
def Gifted (ls : List Nat) (s : State) (me : Ctx) : Prop :=
  ∃ own gs rest, s.held me = own ++ (gs ++ rest) ∧ (∀ c ∈ own, OwnCap s me c) ∧ OpenAll s ls gs

theorem Gifted.mono (h : Gifted ls s me) (h1 : ∃ l, s'.held me = s.held me ++ l)
    (h2 : ∀ c, OwnCap s me c → OwnCap s' me c) (h3 : ∀ l c, Opens s l c → Opens s' l c) : Gifted ls s' me := by
  obtain ⟨own, gs, rest, h4, h5, h6⟩ := h
  obtain ⟨m, h1⟩ := h1
  exact ⟨own, gs, rest ++ m, by rw [h1, h4, List.append_assoc, List.append_assoc], fun c hc => h2 c (h5 c hc),
    h6.1, fun i l c g1 g2 => h3 l c (h6.2 i l c g1 g2)⟩

theorem OwnCap.kept (hk : Kept s s' me) (h : OwnCap s me cap) : OwnCap s' me cap := by
  obtain ⟨h1, x, h2, h3, h4⟩ := h
  obtain ⟨h5, _, h6⟩ := hk _ _ h2
  exact ⟨h1, x, h5, h6.trans h3, h4⟩

/-- A step that changes no cell and no handle of the context, and what is done to locks. -/
theorem Gifted.same (h : Gifted ls s me) (h1 : s'.cells = s.cells) (h2 : s'.creator = s.creator)
    (h3 : s'.held me = s.held me) : Gifted ls s' me := by
  have hl : ∀ b (x : Ref.Cell), lockOf s' b x = lockOf s b x := fun b x => lockOf_eq (congrFun (congrFun h2 b) x.gen)
  refine h.mono ⟨[], by rw [h3, List.append_nil]⟩ (fun c ⟨g1, x, g2, g3, g4⟩ =>
    ⟨g1, x, ⟨by rw [h1]; exact g2.1, g2.2.1, ?_⟩,
    (hl _ _).trans g3, g4⟩) fun l c ⟨g1, x, g2, g3⟩ => ⟨g1, x, (place_same h1 h2).mpr g2, g3⟩
  have g5 := g2.2.2
  rw [owner, g3] at g5
  rw [owner, hl, g3, h2]
  exact g5

/-- The context looks for its handles while it has no cell of its own. -/
theorem Gifted.at_ (h : Gifted ls s me) (h0 : ∀ b x, ¬ Mine s b x me) {i : Nat}
    (hi : ls[i]? = some l) : ∃ cap, (s.held me)[i]? = some cap ∧ cap ∈ s.held me ∧ Opens s l cap := by
  obtain ⟨own, gs, rest, h4, h5, h6⟩ := h
  have : own = [] := by
    cases own with
    | nil => rfl
    | cons c own =>
      obtain ⟨_, x, h7, _⟩ := h5 c List.mem_cons_self
      exact absurd h7 (h0 _ _)
  subst this
  have h7 : ∃ cap, gs[i]? = some cap ∧ Opens s l cap := by
    have h7 : i < gs.length := by rw [h6.1]; exact (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, List.getElem?_eq_getElem h7, h6.2 i l _ hi (List.getElem?_eq_getElem h7)⟩
  obtain ⟨cap, h7, h8⟩ := h7
  have h9 : (s.held me)[i]? = some cap := by
    rw [h4, List.nil_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h7).1]
    exact h7
  exact ⟨cap, h9, List.mem_of_getElem? h9, h8⟩

/-- The context ends a cell of its own. -/
theorem Gifted.freed {d : Nat} {sh : Label} (h : Gifted ls s me) (hc : OwnCap s me cap) :
    Gifted ls (Step.apply s (.free me cap d sh)) me := by
  obtain ⟨own, gs, rest, h4, h5, h6⟩ := h
  obtain ⟨h1, x, h2, h3, h7⟩ := hc
  have hcell : ∀ b, b ≠ cap.loc → (Step.apply s (.free me cap d sh)).cells b = s.cells b := fun b hb => if_neg hb
  have hne : ∀ g : Cap, (∃ l, Opens s l g) → g.loc ≠ cap.loc := by
    rintro g ⟨l, _, y, g2, _⟩ he
    rw [he] at g2
    have := g2.1.symm.trans h2.1
    cases this
    exact nomatch h3.symm.trans g2.2.2
  have hgs : ∀ g ∈ gs, ∃ l, Opens s l g := by
    intro g hg
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hg
    have h8 : i < ls.length := by rw [← h6.1]; exact (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, h6.2 i _ g (List.getElem?_eq_getElem h8) hi⟩
  refine ⟨own.filter fun x => decide (x ≠ cap), gs, rest.filter fun x => decide (x ≠ cap), ?_, fun c hc => ?_, ?_⟩
  · show upd s.held me ((s.held me).filter fun x => decide (x ≠ cap)) me = _
    have hf : gs.filter (fun x => decide (x ≠ cap)) = gs := List.filter_eq_self.mpr fun g hg =>
      decide_eq_true_iff.mpr fun he => hne g (hgs g hg) (congrArg Cap.loc he)
    rw [upd, if_pos rfl, h4, List.filter_append, List.filter_append, hf]
  · obtain ⟨hc, hn⟩ := List.mem_filter.mp hc
    obtain ⟨g1, y, g2, g3, g4⟩ := h5 c hc
    have hl : c.loc ≠ cap.loc := by
      intro he
      rw [he] at g2
      have := g2.1.symm.trans h2.1
      cases this
      refine decide_eq_true_iff.mp hn ?_
      cases c
      cases cap
      cases he
      cases g1.trans h1.symm
      cases g4.trans h7.symm
      rfl
    exact ⟨g1, y, ⟨(hcell _ hl).trans g2.1, g2.2⟩, g3, g4⟩
  · refine ⟨h6.1, fun i l c h8 h9 => ?_⟩
    obtain ⟨g3, y, g4, g5⟩ := h6.2 i l c h8 h9
    exact ⟨g3, y, ⟨(hcell _ (hne _ ⟨_, g3, y, g4, g5⟩)).trans g4.1, g4.2⟩, g5⟩

/-- The context makes a cell of its own, for no lock. -/
theorem Gifted.made {n e : Nat} {sh : Label} (h : Gifted ls s me)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) :
    Gifted ls (Step.apply s (.alloc me b n 0 (kindOf 0) 0 e (fun _ => some (0, 1)) false sh)) me := by
  obtain ⟨own, gs, rest, h4, h5, h6⟩ := h
  have hcell : ∀ d x, s.cells d = some x → x.state = .live → d ≠ b := fun d x h1 h3 hd => by
    subst hd
    rw [h2 x h1] at h3
    cases h3
  refine ⟨⟨b, (s.cells b).elim 0 fun cell => cell.gen + 1, true⟩ :: own, gs, rest, ?_, fun c hc => ?_, h6.1,
    fun i l c g4 g5 =>
    let ⟨g1, x, g2, g3⟩ := h6.2 i l c g4 g5; ⟨g1, x, place_old h2 g2, g3⟩⟩
  · show upd s.held me (_ :: s.held me) me = _
    rw [upd, if_pos rfl, h4]
    rfl
  · rcases List.mem_cons.mp hc with rfl | hc
    · refine ⟨rfl, _, ⟨if_pos rfl, rfl, owner_got (.inl rfl) (if_pos rfl)⟩, if_neg fun h => h.1 rfl, rfl⟩
    · obtain ⟨g1, x, g2, g3, g4⟩ := h5 c hc
      have hd := hcell _ x g2.1 g2.2.1
      exact ⟨g1, x, ⟨(if_neg hd).trans g2.1, g2.2.1, (owner_new hd).trans g2.2.2⟩,
        (lockOf_eq (if_neg fun h => hd h.1)).trans g3, g4⟩

end Gabbro.Core.Lang.M0a
