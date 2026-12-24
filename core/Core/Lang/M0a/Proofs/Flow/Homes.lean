module

public import Core.Lang.M0a.CheckProg
public import Core.Lang.M0a.Lower
public import Core.Lang.M0a.Proofs.Flow.Tree

/-
  The variables of the checker and the registers of the translation go together: a word has a register, a living array
  a handle and a length, an answer a question. The lines for numbers and conditions read only registers of variables.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The registers of a variable are of the kind of its shape. -/
def Shape.fits : Shape → Home → Prop
  | .word .., .word _ | .arr .., .arr .. | .ans _, .ans _ | .ctx, .ctx _ | .cell _, .cell _ | .gone, _ => True
  | _, _ => False

/-- The variables of a place and their registers, one for one. -/
def Matches (vars : List Slot) (vs : Homes) : Prop :=
  List.Forall₂ (fun s v => s.name = v.1 ∧ s.shape.fits v.2) vars vs

/-- The registers of a variable, as cells. -/
def Home.cells : Home → List Cell
  | .word r => [(false, r)]
  | .arr h n => [(true, h), (false, n)]
  | .ans q => [(false, q)]
  | .ctx c => [(false, c)]
  | .cell _ => []

/-- The registers of all variables are written. -/
def Homes.In (vs : Homes) (L : List Cell) : Prop := ∀ v ∈ vs, v.2.cells ⊆ L

theorem Homes.In.mono {vs : Homes} {L M : List Cell} (h : vs.In L) (hs : L ⊆ M) : vs.In M :=
  fun v hv _ hc => hs (h v hv hc)

theorem Homes.In.cons {vs : Homes} {L : List Cell} {v : Name × Home} (h : vs.In L) (hv : v.2.cells ⊆ L) :
    Homes.In (v :: vs) L := fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ hv) (h w)

theorem Matches.find {vars : List Slot} {vs : Homes} {x : Name} {s : Slot} (h : Matches vars vs)
    (hs : findSlot vars x = some s) : ∃ o, vs.find x = some o ∧ s.shape.fits o ∧ ∀ L, vs.In L → o.cells ⊆ L := by
  induction h with
  | nil => cases hs
  | @cons t v ts us hv _ ih =>
    rw [findSlot, List.find?_cons] at hs
    by_cases hn : t.name == x
    · rw [hn] at hs
      cases hs
      refine ⟨v.2, ?_, hv.2, fun L hL => hL v List.mem_cons_self⟩
      rw [Homes.find, List.find?_cons, ← hv.1, hn]
      rfl
    · rw [Bool.not_eq_true] at hn
      rw [hn] at hs
      obtain ⟨o, h1, h2, h3⟩ := ih hs
      refine ⟨o, ?_, h2, fun L hL => h3 L fun w hw => hL w (List.mem_cons_of_mem _ hw)⟩
      rw [Homes.find, List.find?_cons, ← hv.1, hn]
      exact h1

section vars

variable {vars : List Slot} {vs : Homes} {x : Name} {n : Name} {t : Term}

theorem Matches.word {mu : Bool} {ty : Ty} (h : Matches vars vs) (hs : findSlot vars x = some ⟨n, .word mu ty, t⟩) :
    vs.find x = some (.word (vs.word x)) ∧ ∀ L, vs.In L → (false, vs.word x) ∈ L := by
  obtain ⟨o, h1, h2, h3⟩ := h.find hs
  cases o with
  | word r =>
    rw [show vs.word x = r by rw [Homes.word, h1]]
    exact ⟨h1, fun L hL => h3 L hL List.mem_cons_self⟩
  | _ => cases h2

theorem Matches.arr {mu : Bool} {m : Nat} (h : Matches vars vs) (hs : findSlot vars x = some ⟨n, .arr mu m, t⟩) :
    vs.find x = some (.arr (vs.handle x) (vs.len x)) ∧
      ∀ L, vs.In L → (true, vs.handle x) ∈ L ∧ (false, vs.len x) ∈ L := by
  obtain ⟨o, h1, h2, h3⟩ := h.find hs
  cases o with
  | arr r l =>
    rw [show vs.handle x = r by rw [Homes.handle, h1], show vs.len x = l by rw [Homes.len, h1]]
    exact ⟨h1, fun L hL => ⟨h3 L hL List.mem_cons_self, h3 L hL (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩
  | _ => cases h2

theorem Matches.ans {q : Name} (h : Matches vars vs) (hs : findSlot vars x = some ⟨n, .ans q, t⟩) :
    vs.find x = some (.ans (vs.quest x)) ∧ ∀ L, vs.In L → (false, vs.quest x) ∈ L := by
  obtain ⟨o, h1, h2, h3⟩ := h.find hs
  cases o with
  | ans r =>
    rw [show vs.quest x = r by rw [Homes.quest, h1]]
    exact ⟨h1, fun L hL => h3 L hL List.mem_cons_self⟩
  | _ => cases h2

/-- A change that keeps names, and keeps shapes or uses the variable up. -/
theorem Matches.ctx (h : Matches vars vs) (hs : findSlot vars x = some ⟨n, .ctx, t⟩) :
    vs.find x = some (.ctx (vs.context x)) ∧ ∀ L, vs.In L → (false, vs.context x) ∈ L := by
  obtain ⟨o, h1, h2, h3⟩ := h.find hs
  cases o with
  | ctx r =>
    rw [show vs.context x = r by rw [Homes.context, h1]]
    exact ⟨h1, fun L hL => h3 L hL List.mem_cons_self⟩
  | _ => cases h2

theorem Matches.update {u : Slot → Slot} (h : Matches vars vs)
    (hu : ∀ s, (u s).name = s.name ∧ ((u s).shape = s.shape ∨ (u s).shape = .gone)) : Matches (updateSlot vars x u)
      vs := by
  induction h with
  | nil => exact .nil
  | @cons s v ts us hv _ ih =>
    refine .cons ?_ ih
    show (if s.name == x then u s else s).name = v.1 ∧ (if s.name == x then u s else s).shape.fits v.2
    split
    · refine ⟨(hu s).1.trans hv.1, ?_⟩
      rcases (hu s).2 with h | h
      · rw [h]
        exact hv.2
      · rw [h]
        trivial
    · exact hv

theorem Matches.gone (h : Matches vars vs) : Matches (goneSlot vars x) vs := h.update fun _ => ⟨rfl, .inr rfl⟩

theorem Matches.renumber (h : Matches vars vs) : ∀ n, Matches (renumber n vars) vs := by
  induction h with
  | nil => exact fun _ => .nil
  | cons hv _ ih => exact fun n => .cons hv (ih (n + 1))

theorem Matches.forget (xs : List Name) (f : Facts) (h : Matches vars vs) : Matches (forget xs vars f).1 vs := by
  induction h with
  | nil => exact .nil
  | cons hv _ ih =>
    rw [M0a.forget]
    dsimp only
    split
    · exact .cons hv ih
    · exact .cons hv ih

theorem Matches.length (h : Matches vars vs) : vars.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

theorem Matches.drop : ∀ {us : Homes} {vars : List Slot}, Matches vars (us ++ vs) → Matches (vars.drop us.length) vs
  | [], _, h => h
  | _ :: us, _ :: ss, .cons _ h => Matches.drop (us := us) (vars := ss) h

/-- What is left of the variables where a block ends. -/
theorem Matches.leave {us : Homes} {q : Place} (h : Matches q.vars (us ++ vs)) {q' : Place} {n : Nat}
    (hn : n = vs.length) (hl : q.leave n = .ok q') : Matches q'.vars vs := by
  obtain ⟨_, _, hl⟩ := bind_ok hl
  cases hl
  have := h.drop
  rwa [show us.length = q.vars.length - n by
    rw [h.length, List.length_append, hn, Nat.add_sub_cancel]] at this

theorem livingArray_ok {g : Decls} {r : Bool × Term} (h : livingArray g vars x = .ok r) :
    ∃ n m, findSlot vars x = some ⟨n, .arr r.1 m, r.2⟩ := by
  rw [livingArray] at h
  split at h
  · rename_i hs
    cases h
    exact ⟨_, _, hs⟩
  · cases h
  · cases h

theorem changeable_ok {g : Decls} {ty : Ty} (h : changeable g vars x = .ok ty) :
    ∃ n t, findSlot vars x = some ⟨n, .word true ty, t⟩ := by
  rw [changeable] at h
  split at h
  · rename_i hs
    cases h
    exact ⟨_, _, hs⟩
  · cases h
  · cases h

end vars

section numbers

variable {g : Decls} {vars : List Slot} {vs : Homes} {L : List Cell} (hm : Matches vars vs) (hv : vs.In L)

/-- The expression reads only written registers. -/
def KExpr.Fed (e : KExpr) (L : List Cell) : Prop := ∀ x ∈ e.regs, (false, x) ∈ L

theorem KExpr.Fed.mono {e : KExpr} {M : List Cell} (h : e.Fed L) (hs : L ⊆ M) : e.Fed M := fun x hx => hs (h x hx)

theorem KExpr.Fed.bin {o : ArithOp} {a b : KExpr} (ha : a.Fed L) (hb : b.Fed L) : (KExpr.bin o a b).Fed L :=
  fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

theorem KExpr.Fed.lit {n : Nat} : (KExpr.lit n).Fed L := fun _ hx => by cases hx

theorem KExpr.Fed.reg {r : Nat} (h : (false, r) ∈ L) : (KExpr.reg r).Fed L :=
  fun x hx => by rw [List.mem_singleton.mp hx]; exact h

theorem KExpr.Fed.isZero {e : KExpr} (h : e.Fed L) : e.isZero.Fed L := h.bin .lit

include hm hv

theorem num_fed (e : Num) : ∀ {o}, e.ty g vars = .ok o → (e.low vs).Fed L := by
  induction e with
  | lit n => exact fun _ => .lit
  | var x =>
    intro o h
    rw [Num.ty] at h
    split at h
    · rename_i hs
      exact .reg ((hm.word hs).2 L hv)
    · cases h
  | len a =>
    intro o h
    rw [Num.ty] at h
    split at h
    · rename_i hs
      exact .reg ((hm.arr hs).2 L hv).2
    · cases h
    · cases h
  | paren e ih => exact ih
  | cast e t ih =>
    intro o h
    obtain ⟨_, h, _⟩ := bind_ok h
    exact ih h
  | bin o a b iha ihb =>
    intro _ h
    obtain ⟨_, ha, h⟩ := bind_ok h
    obtain ⟨_, hb, h⟩ := bind_ok h
    exact (iha ha).bin (ihb hb)

theorem asked_fed {e : Num} {t : Ty} {u : Unit} (h : e.asked g vars t = .ok u) : (e.low vs).Fed L := by
  obtain ⟨_, h, _⟩ := bind_ok h
  exact num_fed hm hv e h

theorem letTy_fed {e : Num} {t : Option Ty} {u : Ty} (h : letTy g vars e t = .ok u) : (e.low vs).Fed L := by
  cases t with
  | some t =>
    obtain ⟨_, h, _⟩ := bind_ok h
    exact asked_fed hm hv h
  | none =>
    obtain ⟨_, h, _⟩ := bind_ok h
    exact num_fed hm hv e h

theorem indexOk_fed {e : Num} {l : Term} {f f' : Facts} (h : indexOk g vars l e f = .ok f') : (e.low vs).Fed L := by
  obtain ⟨_, h, _⟩ := bind_ok h
  exact num_fed hm hv e h

theorem cmp_fed {c : Cmp} {u : Unit} (h : c.ty g vars = .ok u) : (c.low vs).Fed L := by
  obtain ⟨_, ha, h⟩ := bind_ok h
  obtain ⟨_, hb, _⟩ := bind_ok h
  have ha := num_fed hm hv _ ha
  have hb := num_fed hm hv _ hb
  obtain ⟨o, a, b⟩ := c
  cases o
  · exact ha.bin hb
  · exact (ha.bin hb).isZero
  · exact ha.bin hb
  · exact (hb.bin ha).isZero
  · exact hb.bin ha
  · exact (ha.bin hb).isZero

/-- Every comparison of the condition reads only written registers. -/
theorem cond_fed {c : Cond} {u : Unit} (h : c.ty g vars = .ok u) : ∀ d ∈ c.all, (d.low vs).Fed L :=
  fun d hd => cmp_fed hm hv (forM_ok h d hd)

omit hm hv in
theorem measure_fed {m : Num} : (m.low vs).Fed L →
    (m.measure.1.low vs).Fed L ∧ ∀ b, m.measure.2 = some b → (b.low vs).Fed L := by
  fun_induction Num.measure m with
  | case1 e ih => exact ih
  | case2 e t ih => exact ih
  | case3 a b =>
    exact fun h => ⟨fun x hx => h x (List.mem_append_left _ hx), fun c hc x hx => by
      cases hc
      exact h x (List.mem_append_right _ hx)⟩
  | case4 e => exact fun h => ⟨h, fun _ hb => by cases hb⟩

end numbers

end Gabbro.Core.Lang.M0a
