module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Answers
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Strides
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Script

/-
  A thread on its way to a line (`Nears`), while the other ones stand still: it stays on the way until an instruction is
  that line, or the call that ends it (`Nears.strides`), and it is ripe where the script lets the line come next
  (`Nears.ripe`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Rated Tagged Up Ripe Refusing Few howOf norm Shifts)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {V V' : Nat → Sight} {B B' : Book} {k c N b : Nat} {d : Due} {o : How} {ν : Sight}
  {t t' : S.Thread} {tr tr₁ : S.STrace} {X : Posture} {L : Nat → Mid} {u v w : Mid} {E : List Shown}
  {K : Nat → List (Nat × Nat)} {ev : List Exchange} {plan : Nat → Bool} {P₀ : Prop}

/-- The lines behind `u` that show nothing end at the line that shows something. -/
theorem shut_end (h : Relation.ReflTransGen Hush u v) (hv : Shut v) (h' : Relation.ReflTransGen Hush u w) :
    Relation.ReflTransGen Hush w v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, h1, _⟩
    · exact .refl
    · exact absurd h1 (hv x)
  | head h1 h2 ih =>
    rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, h3, h4⟩
    · exact .head h1 h2
    · cases h1.same h3
      exact ih h4

/-- Of two lines behind one, one is behind the other. -/
theorem Hush.both (h : Relation.ReflTransGen Hush u v) (h' : Relation.ReflTransGen Hush u w) :
    Relation.ReflTransGen Hush v w ∨ Relation.ReflTransGen Hush w v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inl h'
  | head h1 h2 ih =>
    rcases Relation.ReflTransGen.cases_head h' with rfl | ⟨x, h3, h4⟩
    · exact .inr (.head h1 h2)
    · cases h1.same h3
      exact ih h4

/-- Thread `k` of context `c` is on its way to the line the script has it at, which exchanges `ev`; every other thread
    stands still. -/
structure Nears (Z : Cast) (img : S.SImage) (os : S.Os) (ev : List Exchange) (c k : Nat) (X : Posture) (L : Nat → Mid)
    (E : List Shown) (K : Nat → List (Nat × Nat)) (N : Nat) (tr : S.STrace) (γ : Nat → Tale) (V : Nat → Sight)
    (B : Book) (s : S.SState) : Prop where
  mate : Mate Z img os tr γ V B s X L E K N
  up : Up s k
  ctx : (γ k).ctx = c
  due : Eased (γ k).due ∨ (γ k).due = .granted ∧ grants ev = true
  calm : ∀ j, j ≠ k → Calm γ V s j

/-- The step of thread `k`, with the books around it. -/
structure Veers (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (Q : Sites) (tr : S.STrace) (s : S.SState)
    (e : S.SEv) (s' : S.SState) (γ γ' : Nat → Tale) (V V' : Nat → Sight) (B B' : Book) (k : Nat) (o : How) (ν : Sight)
    (t t' : S.Thread) (tr₁ : S.STrace) : Prop where
  turn : Z.Turn img os hw Q s e s' γ γ' k o (V k) ν t t'
  book : Booking tr₁ img os Q tr.length B s e B' s' k o (V k) ν t t'
  sees : o ≠ .gone → ν = V' k ∧ Shifts img (V k) ν
  keep : ∀ j, j ≠ k → Up s j → V' j = V j
  fresh : ∀ j, j ≠ k → s.threads j = none → Up s' j → ∀ l, (V' j).stand l = .out

/-- The step is one of no thread, or of the one it says. -/
theorem Strides.of (h : Strides Z img os hw Q tr s e s' γ γ' V V' B B')
    (hk : (∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) :
    (howOf os e = none ∧ γ' = γ ∧ (∀ j, Up s' j → V' j = V j) ∧ (∀ k a, e ≠ .flush k a) ∧ ∃ tr₁ : S.STrace,
      tr₁[tr.length]? = some (s, e) ∧ S.Ledger.World tr₁ img Q tr.length B s ∧ S.Ledger.Ordered tr₁ img Q tr.length B ∧
        S.Ledger.Act tr₁ img os Q tr.length B s e s' B') ∨
      ∃ o ν t t' tr₁, Veers Z img os hw Q tr s e s' γ γ' V V' B B' k o ν t t' tr₁ := by
  cases h with
  | @idle tr₁ h1 h2 h3 h4 h5 h6 h7 h8 => exact .inl ⟨h1, h2, h3, h8, tr₁, h4, h5, h6, h7⟩
  | @step tr₁ k' o ν t t' h1 h2 h3 h4 h5 =>
    have h6 : k' = k := by
      rcases hk with ⟨p, rfl⟩ | ⟨w, h6⟩
      · cases h1.stepped.how
      · exact congrArg Prod.fst (Option.some.inj (h1.stepped.how.symm.trans h6))
    subst h6
    exact .inr ⟨o, ν, t, t', tr₁, h1, h2, h3, h4, h5⟩

/-- The line the thread told comes to the one it is on its way to. -/
theorem Nears.line (C : Nears Z img os ev c k X L E K N tr γ V B s) (hu : Relation.ReflTransGen Hush (L c) u)
    (hs : Shut u) : Relation.ReflTransGen Hush (γ k).line u := by
  obtain ⟨t, h1, h2⟩ := C.up
  obtain ⟨w, h3, h4⟩ := C.mate.meets k t h1 h2
  rw [C.ctx] at h4
  exact h3.trans (shut_end hu hs h4)

/-- The rooms the threads told are those of the lines. -/
theorem Nears.rooms (C : Nears Z img os ev c k X L E K N tr γ V B s) {j : Nat} (hj : s.threads j = some t)
    (hd : t.done = false) : (γ j).rooms = (L (γ j).ctx).rooms := by
  obtain ⟨w, h3, h4⟩ := C.mate.meets j t hj hd
  have h5 : (γ j).due.rooms (γ j).line.rooms = (γ j).line.rooms := by
    by_cases h : j = k
    · subst h
      rcases C.due with h | ⟨h, _⟩
      · exact h.rooms _
      · rw [h]
        rfl
    · exact (C.calm j h t hj).1.rooms _
  exact h5.trans ((hushes_rooms h3).symm.trans (hushes_rooms h4))

/-- A place apart from the rooms of the lines, and from what was loaded, is free. -/
theorem Nears.apart (C : Nears Z img os ev c k X L E K N tr γ V B s) {m : Nat}
    (h1 : ∀ q ∈ os.loaded, 8 * b + 8 * m ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b)
    (h2 : ∀ d, X.live d = true → ∀ r ∈ (L d).rooms, b + m ≤ r.1 ∨ r.1 + r.2 ≤ b) :
    ∀ q ∈ s.mapped, 8 * b + 8 * m ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b := fun q hq => by
  rcases C.mate.filled.room q hq with h3 | ⟨j, t, r, h3, h4, h5, rfl⟩
  · exact h1 q h3
  · rw [C.rooms h3 h4] at h5
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact (h2 _ (C.mate.live j t h3) r h5).imp (Nat.mul_le_mul_left 8) (Nat.mul_le_mul_left 8)

/-- An instruction that leaves the script where it is leaves the thread on its way. -/
theorem Nears.paces (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (C : Nears Z img os ev c k X L E K N tr γ V B s)
    (A : Veers Z img os hw Q tr s e s' γ γ' V V' B B' k o ν t t' tr₁) (hP : Picks plan N b P₀ ev e)
    (h : Paces img os hw u (V k) ν o (γ k).ctx (γ k).kids (γ k).due (γ' k))
    (hL : ∃ w, Relation.ReflTransGen Hush u w ∧ Relation.ReflTransGen Hush (L c) w) (ho : (L c).over = false) :
    Nears Z img os ev c k X L E K N (tr ++ [(s, e)]) γ' V' B' s' := by
  obtain ⟨p1, p2⟩ := hP.calls O.host A.turn
  have h0 := C.ctx
  have h1 := C.mate.turn O hf hap hl A.turn A.book A.sees A.keep A.fresh
    (Moves.paces A.turn C.mate.count C.mate.alike h (h0 ▸ hL) (h0 ▸ ho) p1)
  rw [List.append_nil, List.append_nil, show upd K (γ k).ctx (K (γ k).ctx) = K from
    funext fun x => by
      by_cases hx : x = (γ k).ctx
      · subst hx; exact if_pos rfl
      · exact if_neg hx] at h1
  have h2 : o ≠ .gone := by rw [h.on]; exact nofun
  refine ⟨h1, ⟨t', A.turn.stepped.behind, Bool.eq_false_iff.mpr fun h => h2 (A.turn.done.mp h)⟩, h.ctx.trans h0, ?_,
    fun j hj => (C.calm j hj).others A.turn A.keep A.fresh hj⟩
  rcases h.due with h3 | h3 | h3 | ⟨h3, a, h4, h5⟩
  · exact .inl (.inl h3)
  · exact .inl (.inr (.inr h3))
  · rw [h3]
    exact C.due
  · exact .inr ⟨h3, (p2 a h4).mp h5⟩

/-- **The thread stays on its way, or its instruction is the line `u`**, or the call that ends it. -/
theorem Nears.strides (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (C : Nears Z img os ev c k X L E K N tr γ V B s)
    (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e)
    (h : Strides Z img os hw Q tr s e s' γ γ' V V' B B')
    (hk : (∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) (hP : Picks plan N b P₀ ev e)
    (hu : Relation.ReflTransGen Hush (L c) u) (hs' : Shut u) (ho : (L c).over = false) :
    Nears Z img os ev c k X L E K N (tr ++ [(s, e)]) γ' V' B' s' ∨ ∃ o ν t t' tr₁,
      Veers Z img os hw Q tr s e s' γ γ' V V' B B' k o ν t t' tr₁ ∧
        Z.Acts img Q (V k) ν o ⟨(γ k).ctx, (γ k).kids, u, (γ k).due⟩ (γ' k) ∧ u.over = false ∨
      Veers Z img os hw Q tr s e s' γ γ' V V' B B' k o ν t t' tr₁ ∧
        o = .gone ∧ γ' k = ⟨(γ k).ctx, (γ k).kids, u, (γ k).due⟩ ∧ u.over = true ∧
          Reveals img os hw (V k) ν o (γ k).ctx [] [] ∧ Asks img (V k) none 4 0 := by
  rcases h.of hk with ⟨h1, rfl, h3, h4, tr₁, h5, h6, h7, h8⟩ | ⟨o, ν, t, t', tr₁, A⟩
  · obtain ⟨_, _, a3⟩ := idle_step hs he h1 h4
    have back : ∀ {j u'}, s'.threads j = some u' → ∃ u, s.threads j = some u ∧ norm u' = norm u := idle_back a3
    refine .inl ⟨C.mate.idle O hs he h1 h3 h5 h6 h7 h8 h4, ?_, C.ctx, C.due, fun j hj => (C.calm j hj).idle h3 back⟩
    obtain ⟨t, b1, b2⟩ := C.up
    obtain ⟨t', b3, _, b4⟩ := S.Ledger.calm_thread hs he.calm b1
    obtain ⟨t₀, b5, b6⟩ := back b3
    cases b1.symm.trans b5
    exact ⟨t', b3, (congrArg S.Thread.done b6).trans b2⟩
  · have h1 := C.line hu hs'
    have pace : ∀ {u'}, Paces img os hw u' (V k) ν o (γ k).ctx (γ k).kids (γ k).due (γ' k) →
        (∃ w, Relation.ReflTransGen Hush u' w ∧ Relation.ReflTransGen Hush (L c) w) →
        Nears Z img os ev c k X L E K N (tr ++ [(s, e)]) γ' V' B' s' := fun h2 h3 =>
      C.paces O hf hap hl A hP h2 h3 ho
    rcases A.turn.tale with ⟨v, h2, h3⟩ | ⟨h2, h3, h4⟩
    · rcases h3.paces O.host hs' (shut_end h1 hs' h2) with h4 | ⟨rfl, h4⟩ | ⟨h4, h5, h6, _, _, h7, h8⟩
      · exact .inl (pace h4 ⟨u, .refl, hu⟩)
      · exact .inr ⟨o, ν, t, t', tr₁, .inl ⟨A, h3, h4⟩⟩
      · exact .inr ⟨o, ν, t, t', tr₁, .inr ⟨A, h4, h5, h6, h7, h8⟩⟩
    · refine .inl (pace (u' := (γ k).line) ?_ ⟨u, h1, hu⟩)
      rw [h3, h4]
      exact .rests h2.1

/-- The script lets the line `u` of context `c` come next. -/
structure Free (X : Posture) (c : Nat) (u : Mid) : Prop where
  lock : ∀ {R B L l n on k K}, u = ⟨R, B, L, .atom (.more (.lock l n) on) k, K, false⟩ → ∀ d, d ≠ c →
    X.live d = true → (X.lines d).over = false → (X.lines d).regs.mine l = none
  join : ∀ {R B L x on k K}, u = ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ → (X.lines (R.num x)).over = true

/-- **The thread is ripe**, where the script lets its line come next. -/
theorem Nears.ripe {T : Rates Tale} {D : Nat → Deal} (hO : Refusing os)
    (H : Tagged img os hw Q (Z.trail img os Q) Tale.ctx) (C : Nears Z img os ev c k X L E K N tr T.tale V B s)
    (h : Rated tr img os hw Q (Z.trail img os Q) Tale.ctx T V D B s) (hu : Relation.ReflTransGen Hush (L c) u)
    (hs : Shut u) (hF : Free X c u) : Ripe img os Q T s V k := by
  refine ripe_at hO H h C.up (fun _ => C.line hu hs) hs (fun {R B L₀ l n on k' K'} he j ⟨t, h1, h2⟩ hj => ?_)
    fun {R B L₀ x on k' K'} he j t h1 h2 => ?_
  · have h3 : (T.tale j).ctx ≠ c := fun h3 => by
      obtain ⟨t', h4, _⟩ := C.up
      exact hj (C.mate.one j k t t' h1 h4 (h3.trans C.ctx.symm))
    have h4 := C.mate.alike (T.tale j).ctx
    have h5 := hF.lock he _ h3 (C.mate.live j t h1) (by rw [h4.over, ← C.mate.over j t h1, h2])
    obtain ⟨w, h6, h7⟩ := C.mate.meets j t h1 h2
    have h8 : (T.tale j).line.regs.mine l = none := by
      rw [← hushes_mine h6, hushes_mine h7, ← h4.regs]
      exact h5
    exact ((C.calm j hj t h1).2 h2 l).resolve_right fun h9 => (C.mate.tied j ⟨t, h1, h2⟩ l).mp h9 h8
  · have h3 : (T.tale j).ctx = R.num x := Option.some.inj ((C.mate.mem j t h1).2.symm.trans h2)
    rw [C.mate.over j t h1, h3, ← (C.mate.alike _).over]
    exact hF.join he

end Gabbro.Core.Lang.M0a.OnS.Forward
