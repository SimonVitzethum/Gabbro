module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Slots
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech

/-
  What a step of a thread shows of its exchanges (`Cast.Heard`): where it takes a lock and gives it back, hands a place
  over, gives it back, and starts a context. The other exchanges of a step are none of these (`Loud`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- The word of the place of lock `l`, as a region. -/
def Cast.seat (Z : Cast) (l : Nat) : Nat × Nat := (Z.latch (.cell l), 1)

/-- What the lines of the contexts do with the places of the locks they hand over: only context `0` hands them, each to
    a context it started while it held the gate, and that one was to get it, takes the gate first, and gave back at its
    end what it got. Where context `0` ends and the gate is open, it handed over what it was to hand over. -/
structure Cast.Gives (Z : Cast) : Prop where
  home : ∀ {c}, Z.mem c → ∀ l, (Z.yard c).home l = Z.latch (.cell l)
  main : Z.gifts 0 = []
  seat : ∀ {c}, Z.mem c → ∀ l ∈ Z.gifts c, l ∈ Z.locks ∧ (Z.img 0).cell l = some (Z.latch (.cell l))
  hands : ∀ {c t l x on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.share l x) on) S →
    c = 0 ∧ Z.mem (S.num x) ∧ l ∈ Z.gifts (S.num x) ∧ Enclosed t (S.num x) ∧ S.key l = true
  back : ∀ {c t l x on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.grant l x) on) S →
    c ≠ 0 ∧ S.num x = 0 ∧ l ∈ Z.gifts c
  gate : ∀ {c t e}, Z.mem c → Z.gifts c ≠ [] → Lines (Z.regs c) (Z.tree c) t e → t = [] ∨ ∃ w t', t = .lock 0 w :: t'
  stop : ∀ {c t S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t .stop S → (∀ l ∈ Z.gifts c, .back l ∈ t) ∧
    (¬ Gated t → ∀ x ∈ startsOf t, ∀ l ∈ Z.gifts x, .hand l x ∈ t)

/-- The exchanges a step of the trace shows. -/
def Loud : Exchange → Prop
  | .lock .. | .unlock .. | .hand .. | .back _ | .start _ true => True
  | _ => False

theorem starts_dull {y : List Exchange} (h : ∀ x ∈ y, ¬ Loud x) : startsOf y = [] :=
  List.filterMap_eq_nil_iff.mpr fun x hx => by
    cases x with
    | start c b =>
      cases b with
      | true => exact absurd trivial (h _ hx)
      | false => rfl
    | _ => rfl

theorem deed_dull (d : Option Deed) : ∀ x ∈ exOf d, ¬ Loud x := fun x hx h => by
  cases d with
  | none => cases hx
  | some d => cases d <;> first | cases hx; done | (cases List.mem_singleton.mp hx; exact h)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {g g' : Tale} {i j k n : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {tr : S.STrace}
  {x : List Exchange} {v : Mid}

/-- Steps nobody sees tell nothing the trace would show. -/
theorem Cast.Tells.dull (h : Z.Tells g x) (hu : Relation.ReflTransGen Hush g.line v) :
    ∃ y, (∀ e ∈ y, ¬ Loud e) ∧ Z.Tells { g with line := v } (x ++ y) := by
  induction hu with
  | refl => exact ⟨[], nofun, by rw [List.append_nil]; exact h⟩
  | tail _ hs ih =>
    obtain ⟨y, h1, h2⟩ := ih
    cases hs with
    | @quiet _ _ d hs _ =>
      refine ⟨y ++ exOf d, fun e he => (List.mem_append.mp he).elim (h1 e) (deed_dull d e), fun hv => ?_⟩
      rw [← List.append_assoc]
      exact hs.told (h2 (hs.source)) hv
    | pick hd =>
      obtain ⟨rfl, _⟩ := pick_same hd
      refine ⟨y ++ [], by rw [List.append_nil]; exact h1, fun _ => ?_⟩
      rw [← List.append_assoc]
      exact (h2 rfl).act (.more hd)

/-- What the mark `o`, of a step from the tale `g` to `g'`, shows of an exchange. -/
def Cast.Shown (Z : Cast) (o : Option S.SOpV) (g g' : Tale) : Exchange → Prop
  | .lock l _ => ∃ r, o = some (.acquire l r)
  | .unlock l _ => o = some (.release l)
  | .hand l c => o = some (.give c (S.word (8 * Z.latch (.cell l))) true true) ∧ Z.Hand g (Z.seat l)
  | .back l => o = some (.give 0 (S.word (8 * Z.latch (.cell l))) false true)
  | .start c true => g'.kids = g.kids ++ [c]
  | _ => True

theorem Cast.shown_dull {o : Option S.SOpV} {e : Exchange} (h : ¬ Loud e) : Z.Shown o g g' e := by
  cases e with
  | start c b =>
    cases b with
    | true => exact absurd trivial h
    | false => trivial
  | lock | unlock | hand | back => exact absurd trivial h
  | _ => trivial

/-- An instruction shows its exchanges, and leaves no lock unheard. -/
theorem Cast.Acts.heard (O : Z.Ok img os hw Q) (G : Z.Gives) (hc : Z.mem g.ctx) (ha : Z.Acts img Q μ ν o g g')
    (h : Z.Tells g x) : ∃ y, Z.Tells g' (x ++ y) ∧ g'.kids = g.kids ++ startsOf y ∧
      (∀ e ∈ y, Z.Shown ((img.ann μ.t.rip).map (·.read μ.t)) g g' e) ∧
        ∀ l, img.ann μ.t.rip = some (.release l) → ∃ w, .unlock l w ∈ y := by
  have quiet : ∀ {y g'}, g'.kids = g.kids → (∀ e ∈ y, ¬ Loud e) → Z.Tells g' (x ++ y) →
      (∀ l, img.ann μ.t.rip ≠ some (.release l)) → ∃ y, Z.Tells g' (x ++ y) ∧ g'.kids = g.kids ++ startsOf y ∧
        (∀ e ∈ y, Z.Shown ((img.ann μ.t.rip).map (·.read μ.t)) g g' e) ∧
          ∀ l, img.ann μ.t.rip = some (.release l) → ∃ w, .unlock l w ∈ y := fun {y g'} h1 h2 h3 h4 =>
    ⟨y, h3, by rw [starts_dull h2, List.append_nil]; exact h1, fun e he => Cast.shown_dull (h2 e he),
      fun l h5 => absurd h5 (h4 l)⟩
  have ask : ∀ {m n a}, Asks img μ m n a → (∀ l, m ≠ some (.release l)) → ∀ l, img.ann μ.t.rip ≠ some (.release l) :=
    fun h1 h2 l h3 => h2 l (h1.ann.symm.trans h3)
  have mark : ∀ {q}, Bears img μ q → (∀ l, q ≠ .release l) → ∀ l, img.ann μ.t.rip ≠ some (.release l) :=
    fun h1 h2 l h3 => h2 l (Option.some.inj (h1.ann.symm.trans h3))
  cases ha with
  | held h1 _ hu | drop h1 _ _ hu =>
    exact quiet rfl (deed_dull _) (fun hv => hu.told (h hu.source) hv) (mark h1 nofun)
  | map h1 _ hu | noRoom h1 _ hu | send h1 _ _ _ _ hu | look h1 _ hu | miss h1 _ hu | wait h1 hu | intr h1 hu
    | exit h1 _ _ _ hu => exact quiet rfl (deed_dull _) (fun hv => hu.told (h hu.source) hv) (ask h1 nofun)
  | given h1 | enter h1 | leave h1 | lent h1 =>
    exact quiet (y := []) rfl nofun (by rw [List.append_nil]; exact h) (mark h1 nofun)
  | unmap h1 => exact quiet (y := []) rfl nofun (by rw [List.append_nil]; exact h) (ask h1 nofun)
  | lock _ h1 hd =>
    refine ⟨_, fun _ => (h rfl).act (.more hd), (List.append_nil _).symm, fun e he => ?_, fun l h2 => ?_⟩
    · cases List.mem_singleton.mp he
      exact ⟨_, by rw [h1.ann]; rfl⟩
    · cases h1.ann.symm.trans h2
  | unlock _ h1 hd =>
    refine ⟨_, fun _ => (h rfl).act (.more hd), (List.append_nil _).symm, fun e he => ?_, fun l h2 => ?_⟩
    · cases List.mem_singleton.mp he
      show Option.map _ _ = _
      rw [h1.ann]
      rfl
    · cases h1.ann.symm.trans h2
      exact ⟨_, .head _⟩
  | started _ _ _ h1 =>
    refine ⟨_, fun _ => (h rfl).act (.more .started), rfl, fun e he => ?_, fun l h2 => ?_⟩
    · cases List.mem_singleton.mp he
      rfl
    · cases h1.ann.symm.trans h2
  | refused _ _ _ h1 =>
    exact quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h)
      (fun _ => (h rfl).act (.more .notStarted)) (ask h1 nofun)
  | joined _ _ _ h1 =>
    exact quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h) (fun _ => (h rfl).act (.more .join))
      (ask h1 nofun)
  | @noted c J u v p o h1 h2 h3 =>
    cases h3 with
    | more hd hx =>
      have h4 := (h rfl).here
      have h5 := (h rfl).act (.more hd)
      cases hx with
      | mark | require =>
        exact quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h) (fun _ => h5) (mark h1 nofun)
      | place =>
        exact quiet rfl (fun e he h => by cases List.mem_singleton.mp he; exact h) (fun _ => h5) (mark h1 nofun)
      | @share a x t b y h6 h7 h8 =>
        obtain ⟨rfl, _, h9, _, h10⟩ := G.hands hc h4
        refine ⟨_, fun _ => h5, (List.append_nil _).symm, fun e he => ?_, fun l h11 => ?_⟩
        · cases List.mem_singleton.mp he
          cases h6.symm.trans (O.yard 0 hc)
          rw [G.home hc, h2] at h7
          rw [h2] at h8
          refine ⟨?_, .inr (.inr ⟨rfl, rfl, a, (G.seat (G.hands hc h4).2.1 a h9).2, h10⟩)⟩
          rw [h1.ann, ← h7, ← h8]
          rfl
        · cases h1.ann.symm.trans h11
      | @grant a x t b y h6 h7 h8 =>
        obtain ⟨_, h9, _⟩ := G.back hc h4
        refine ⟨_, fun _ => h5, (List.append_nil _).symm, fun e he => ?_, fun l h11 => ?_⟩
        · cases List.mem_singleton.mp he
          cases h6.symm.trans (O.yard _ hc)
          rw [G.home hc, h2] at h7
          rw [h2, h9] at h8
          show Option.map _ _ = _
          rw [h1.ann, ← h7, ← h8]
          rfl
        · cases h1.ann.symm.trans h11
    | free _ hr _ =>
      exact quiet (y := []) rfl nofun (fun _ => (h rfl).act (.free hr)) (mark h1 nofun)

/-- What a step of thread `k` from `s` to `s'`, with the tales `γ` and `γ'`, shows of an exchange. -/
def Cast.Heard (Z : Cast) (o : Option S.SOpV) (γ γ' : Nat → Tale) (s s' : S.SState) (k : Nat) : Exchange → Prop
  | .start c true => ∃ j u, s.threads j = none ∧ s'.threads j = some u ∧ γ' j = Z.start c
  | x => Z.Shown o (γ k) (γ' k) x

theorem Cast.heard_dull {o : Option S.SOpV} {e : Exchange} (h : ¬ Loud e) : Z.Heard o γ γ' s s' k e := by
  cases e with
  | start c b =>
    cases b with
    | true => exact absurd trivial h
    | false => trivial
  | lock | unlock | hand | back => exact absurd trivial h
  | _ => trivial

/-- **A step of a thread shows its exchanges**, and no lock is left unheard. -/
theorem Cast.Turn.heard (O : Z.Ok img os hw Q) (G : Z.Gives) (N : Z.Racked) (hf : Few s) (hc : Z.mem (γ k).ctx)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e)) (ht : Z.Tells (γ k) x) :
    ∃ y, Z.Tells (γ' k) (x ++ y) ∧ (γ' k).kids = (γ k).kids ++ startsOf y ∧
      (∀ e ∈ y, Z.Heard (tr.op img n) γ γ' s s' k e) ∧ ∀ l, tr.op img n = some (.release l) → ∃ w, .unlock l w ∈ y := by
  have hop : tr.op img n = (img.ann μ.t.rip).map (·.read μ.t) := by
    rw [S.Ledger.op_read hq T.stepped.step T.stepped.before T.stepped.how, T.sees]
    show Option.map _ (img.ann t.rip) = Option.map _ (img.ann t.rip)
    exact congrFun (congrArg _ (funext fun o => by cases o <;> rfl)) _
  rw [hop]
  rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
  · obtain ⟨y, h1, h2⟩ := ht.dull hv
    obtain ⟨z, h3, h4, h5, h6⟩ := Cast.Acts.heard (g := { γ k with line := v }) O G hc ha h2
    refine ⟨y ++ z, by rw [← List.append_assoc]; exact h3, by rw [startsOf_append, starts_dull h1]; exact h4,
      fun e he => ?_, fun l h => (h6 l ?_).imp fun _ => List.mem_append_right _⟩
    · rcases List.mem_append.mp he with he | he
      · exact Cast.heard_dull (h1 e he)
      · have h7 := h5 e he
        cases e with
        | start c b =>
          cases b with
          | false => trivial
          | true =>
            have h7 : (γ' k).kids = (γ k).kids ++ [c] := h7
            rcases T.kids O hf with ⟨h8, _⟩ | ⟨c', j, u, h8, _, _, _, _, h9, h10, _, _, h11, _⟩
            · have := congrArg List.length (h8.symm.trans h7)
              rw [List.length_append] at this
              exact absurd this (Nat.ne_of_lt (Nat.lt_succ_self _))
            · cases List.append_cancel_left (h8.symm.trans h7)
              exact ⟨j, u, h9, h10, h11⟩
        | hand l c => exact ⟨h7.1, (Cast.Hand.hush N hc ht hv _).mp h7.2⟩
        | _ => exact h7
    · obtain ⟨op, h8, h9⟩ := Option.map_eq_some_iff.mp h
      cases op <;> cases h9
      exact h8
  · rw [h2]
    refine ⟨[], by rw [List.append_nil]; exact ht, (List.append_nil _).symm, nofun, fun l h => ?_⟩
    rw [h1.1.1] at h
    cases h

end Gabbro.Core.Lang.M0a.OnS
