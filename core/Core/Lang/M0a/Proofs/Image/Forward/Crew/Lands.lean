module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Nears

/-
  A thread that has come to its line does it: the script goes on by that line (`Nears.lands`), or the thread ends with
  its context (`Nears.ends`). Where a mark or a room is due behind the line (`Owes`), the instructions behind it settle
  that and leave the script where it is (`Owes.strides`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Rated Tagged Up Ripe Refusing Few howOf norm Shifts)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {V V' : Nat → Sight} {B B' : Book} {k c l r N b : Nat} {d : Due} {o : How} {σ τ ν : Sight}
  {t t' : S.Thread} {tr tr₁ : S.STrace} {X : Posture} {L : Nat → Mid} {u v w : Mid} {E : List Shown} {g g' : Tale}
  {K : Nat → List (Nat × Nat)} {ev : List Exchange} {plan : Nat → Bool} {P₀ : Prop} {R W : Regs} {B₀ : Nat → Nat}
  {L₀ : List (Nat × Nat)} {a : Atom} {kk : KCode} {Ks : List KCode}

/-- All threads stand still where the script has them. -/
structure Stands (Z : Cast) (img : S.SImage) (os : S.Os) (X : Posture) (L : Nat → Mid) (E : List Shown)
    (K : Nat → List (Nat × Nat)) (N : Nat) (tr : S.STrace) (γ : Nat → Tale) (V : Nat → Sight) (B : Book)
    (s : S.SState) : Prop where
  mate : Mate Z img os tr γ V B s X L E K N
  calm : ∀ j, Calm γ V s j

/-- Thread `k` did a line, behind which the mark of a room is due, or the call that gives one back. -/
structure Owes (Z : Cast) (img : S.SImage) (os : S.Os) (k : Nat) (X : Posture) (L : Nat → Mid) (E : List Shown)
    (K : Nat → List (Nat × Nat)) (N : Nat) (tr : S.STrace) (γ : Nat → Tale) (V : Nat → Sight) (B : Book)
    (s : S.SState) : Prop where
  mate : Mate Z img os tr γ V B s X L E K N
  up : Up s k
  due : (∃ b n, (γ k).due = .room b n) ∨ ∃ b n, (γ k).due = .gone b n
  calm : ∀ j, j ≠ k → Calm γ V s j

/-- A take of a lock is one of the locks of the program, at its rank. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.site (ha : Z.Acts img Q σ τ o g g')
    (h : img.ann σ.t.rip = some (.acquire l r)) : l ∈ Z.locks ∧ r = Q.rank l := by
  cases ha with
  | lock h0 h1 => cases h1.ann.symm.trans h; exact ⟨h0, rfl⟩
  | noted h1 _ h2 => exact absurd (Option.some.inj (h1.ann.symm.trans h)) h2.no_acquire
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | unlock _ h1 => cases h1.ann.symm.trans h
  | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1 | exit h1 =>
    cases h1.ann.symm.trans h
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => cases h1.ann.symm.trans h

/-- **The thread does its line**, and the script goes on by it. -/
theorem Nears.lands (O : Z.Ok img os hw Q) (hw' : ∀ c, ¬ (Z.img c).waits) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (C : Nears Z img os ev c k X L E K N tr γ V B s)
    (A : Veers Z img os hw Q tr s e s' γ γ' V V' B B' k o ν t t' tr₁)
    (hP : Picks plan N b (∃ x y z, a = .allocS x y z) ev e) (hu : L c = ⟨R, B₀, L₀, .atom a kk, Ks, false⟩)
    (ha : Z.Acts img Q (V k) ν o ⟨(γ k).ctx, (γ k).kids, L c, (γ k).due⟩ (γ' k)) (hs : Shut (L c))
    (hd : a.Does R ev W) (hn : a ≠ .stop) (hF : X.Free c ev) (hp : ∀ x, tried ev = [x] → plan N = x)
    (hb : ∀ m, ev = [.room m true] → (∃ x y z, a = .allocS x y z) → Maps b m) :
    Nears Z img os ev c k X L E K N (tr ++ [(s, e)]) γ' V' B' s' ∨ ∃ B₁ L₁, Stored (Z.img c) b (L c)
      ⟨W, B₁, L₁, kk, Ks, false⟩ ∧
      (Stands Z img os (X.next c ev (bare W kk Ks)) (upd L c ⟨W, B₁, L₁, kk, Ks, false⟩) (E ++ saidBy c ev)
          (upd K c (K c ++ toldBy R a ev)) (N + (tried ev).length) (tr ++ [(s, e)]) γ' V' B' s' ∨
        Owes Z img os k (X.next c ev (bare W kk Ks)) (upd L c ⟨W, B₁, L₁, kk, Ks, false⟩) (E ++ saidBy c ev)
          (upd K c (K c ++ toldBy R a ev)) (N + (tried ev).length) (tr ++ [(s, e)]) γ' V' B' s') := by
  have h0 := C.ctx
  subst h0
  have H := O.host
  have p1 := (hP.calls H A.turn).1
  have hu' := hu
  rw [hu] at ha hs
  have hA := hP.answers H (hw' _) A.turn ha hd hp
  have grant : (γ k).due = .granted → grants ev = true := fun h => by
    rcases C.due with h1 | h1
    · rw [h] at h1
      rcases h1 with h1 | h1 | h1 <;> cases h1
    · exact h1.2
  have find : ∀ l n w w', ev = [.lock l w] → Bears img (V k) (.acquire l n) → R.Finds l w' →
      (∀ x ∈ w', S.wordOf ν.val (Z.latch (.cell l)) = x) → w' = w := by
    intro l n w w' h1 h2 h3 h4
    subst h1
    obtain ⟨h5, rfl⟩ := ha.site h2.ann
    obtain ⟨h6, h7⟩ := A.book.takes A.turn.stepped A.turn.sees h2
    have h8 : R.Finds l w := by
      cases hd with
      | more hd => cases hd with | lock _ _ h => exact h
    cases w with
    | none =>
      cases w' with
      | none => rfl
      | some x => cases h8.1.trans h3.1.symm
    | some x =>
      cases w' with
      | none => cases h8.1.trans h3.1.symm
      | some y =>
        rw [← h4 y rfl, h7 _ fun a ha => (O.latched.keeps l a).mpr ⟨h5, ha⟩]
        exact congrArg some (C.mate.left l x h6 (hF.2 x rfl)).2
  rcases ha.wished H (hw' _) hd hn hb find grant hA hs with h | h
  · refine .inl (C.paces O hf hap hl A hP h ?_ ?_)
    · rw [hu]
      exact ⟨_, .refl, .refl⟩
    · rw [hu]
  · obtain ⟨B₁, L₁, h1, h2, h3⟩ := Moves.wished (X := X) (L := L) H A.turn C.mate.count h p1
    refine .inr ⟨B₁, L₁, hu ▸ h2, ?_⟩
    have h4 := C.mate.turn O hf hap hl A.turn A.book A.sees A.keep A.fresh h3
    have h5 : ∀ j, j ≠ k → Calm γ' V' s' j := fun j hj => (C.calm j hj).others A.turn A.keep A.fresh hj
    have h6 : o ≠ .gone := by rcases h.on with h | h <;> rw [h] <;> exact nofun
    have h7 : Up s' k := ⟨t', A.turn.stepped.behind, Bool.eq_false_iff.mpr fun h => h6 (A.turn.done.mp h)⟩
    rcases h.due with h8 | h8 | h8
    · refine .inl ⟨h4, fun j => ?_⟩
      by_cases hj : j = k
      · subst hj
        exact .here A.turn A.sees ha (.inl h8)
      · exact h5 j hj
    · exact .inr ⟨h4, h7, .inl h8, h5⟩
    · exact .inr ⟨h4, h7, .inr h8, h5⟩

/-- **The thread ends**, and its context with it. -/
theorem Nears.ends (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (C : Nears Z img os ev c k X L E K N tr γ V B s)
    (A : Veers Z img os hw Q tr s e s' γ γ' V V' B B' k .gone ν t t' tr₁)
    (h : γ' k = ⟨(γ k).ctx, (γ k).kids, ⟨R, B₀, L₀, kk, Ks, true⟩, (γ k).due⟩) (h1 : Asks img (V k) none 4 0)
    (h2 : Reveals img os hw (V k) ν .gone (γ k).ctx [] []) (h3 : (γ k).due ≠ .granted) :
    Stands Z img os { X with lines := upd X.lines c (bare R kk Ks true) } (upd L c ⟨R, B₀, L₀, kk, Ks, true⟩) E K N
      (tr ++ [(s, e)]) γ' V' B' s' := by
  have h0 := C.ctx
  subst h0
  have h4 := C.mate.turn O hf hap hl A.turn A.book A.sees A.keep A.fresh
    (Moves.gone (X := X) (L := L) A.turn C.mate.count h h1 h2)
  rw [List.append_nil, List.append_nil, show upd K (γ k).ctx (K (γ k).ctx) = K from
    funext fun x => by
      by_cases hx : x = (γ k).ctx
      · subst hx; exact if_pos rfl
      · exact if_neg hx] at h4
  refine ⟨h4, fun j => ?_⟩
  by_cases hj : j = k
  · subst hj
    intro u hu
    cases hu.symm.trans A.turn.stepped.behind
    refine ⟨?_, fun h5 => by cases h5.symm.trans (A.turn.done.mpr rfl)⟩
    rw [h]
    exact C.due.resolve_right fun h => h3 h.1
  · exact (C.calm j hj).others A.turn A.keep A.fresh hj

/-- An instruction where a room is due is no line. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.settles {J : List Nat} (H : Hosted img os hw)
    (ha : Z.Acts img Q σ τ o ⟨c, J, v, d⟩ g') (hd : (∃ b n, d = .room b n) ∨ ∃ b n, d = .gone b n) :
    Paces img os hw v σ τ o c J d g' ∧ (g'.due = .no ∨ g'.due = d) := by
  rcases hd with ⟨b, n, rfl⟩ | ⟨b, n, rfl⟩
  · cases ha with
    | given h1 h2 h3 => exact ⟨.bears h1 nofun .refl (by rw [room_read h3]; rfl) (.inl rfl), .inl rfl⟩
    | lent h1 => exact ⟨.bears h1 nofun .refl rfl (.inr (.inr rfl)), .inr rfl⟩
    | noted _ _ _ h1 => exact absurd h1.symm (dueAt_room _ _)
    | exit _ h1 => rcases h1 with h1 | ⟨h1, _⟩ <;> cases h1
  · cases ha with
    | unmap h1 => exact ⟨.asks H h1 (.inr (.inl rfl)) .refl rfl (.inl rfl), .inl rfl⟩
    | lent h1 => exact ⟨.bears h1 nofun .refl rfl (.inr (.inr rfl)), .inr rfl⟩
    | noted _ _ _ h1 => exact absurd h1.symm (dueAt_gone _ _)
    | exit _ h1 => rcases h1 with h1 | ⟨h1, _⟩ <;> cases h1

/-- **What is due is settled**: the thread goes on where the script has it. -/
theorem Owes.strides (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os)
    (hl : ∀ args, os.leavesMapped 10 args = false) (C : Owes Z img os k X L E K N tr γ V B s)
    (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e)
    (h : Strides Z img os hw Q tr s e s' γ γ' V V' B B')
    (hk : (∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) (hP : Picks plan N b P₀ ev e) :
    Owes Z img os k X L E K N (tr ++ [(s, e)]) γ' V' B' s' ∨
      Stands Z img os X L E K N (tr ++ [(s, e)]) γ' V' B' s' := by
  rcases h.of hk with ⟨h1, rfl, h3, h4, tr₁, h5, h6, h7, h8⟩ | ⟨o, ν, t, t', tr₁, A⟩
  · obtain ⟨_, _, a3⟩ := idle_step hs he h1 h4
    have back : ∀ {j u'}, s'.threads j = some u' → ∃ u, s.threads j = some u ∧ norm u' = norm u := idle_back a3
    refine .inl ⟨C.mate.idle O hs he h1 h3 h5 h6 h7 h8 h4, ?_, C.due, fun j hj => (C.calm j hj).idle h3 back⟩
    obtain ⟨t, b1, b2⟩ := C.up
    obtain ⟨t', b3, _, b4⟩ := S.Ledger.calm_thread hs he.calm b1
    obtain ⟨t₀, b5, b6⟩ := back b3
    cases b1.symm.trans b5
    exact ⟨t', b3, (congrArg S.Thread.done b6).trans b2⟩
  · have old := A.turn.stepped.before
    have pace : ∀ {u}, Paces img os hw u (V k) ν o (γ k).ctx (γ k).kids (γ k).due (γ' k) →
        Relation.ReflTransGen Hush (γ k).line u →
        Mate Z img os (tr ++ [(s, e)]) γ' V' B' s' X L E K N ∧ Up s' k := fun {u} h h9 => by
      obtain ⟨w, h2, h3⟩ := C.mate.meets k t old A.turn.runs
      have h10 : ∃ w, Relation.ReflTransGen Hush u w ∧ Relation.ReflTransGen Hush (L (γ k).ctx) w := by
        rcases Hush.both h9 h2 with h4 | h4
        · exact ⟨w, h4, h3⟩
        · exact ⟨u, .refl, h3.trans h4⟩
      have h1 := C.mate.turn O hf hap hl A.turn A.book A.sees A.keep A.fresh
        (Moves.paces A.turn C.mate.count C.mate.alike h h10 ((C.mate.over k t old).symm.trans A.turn.runs)
          (hP.calls O.host A.turn).1)
      rw [List.append_nil, List.append_nil, show upd K (γ k).ctx (K (γ k).ctx) = K from
        funext fun x => by
          by_cases hx : x = (γ k).ctx
          · subst hx; exact if_pos rfl
          · exact if_neg hx] at h1
      have h2 : o ≠ .gone := by rw [h.on]; exact nofun
      exact ⟨h1, t', A.turn.stepped.behind, Bool.eq_false_iff.mpr fun h => h2 (A.turn.done.mp h)⟩
    have calm : ∀ j, j ≠ k → Calm γ' V' s' j := fun j hj => (C.calm j hj).others A.turn A.keep A.fresh hj
    rcases A.turn.tale with ⟨v, h2, h3⟩ | ⟨h2, h3, h4⟩
    · obtain ⟨h4, h5⟩ := h3.settles O.host C.due
      obtain ⟨h6, h7⟩ := pace h4 h2
      rcases h5 with h5 | h5
      · refine .inr ⟨h6, fun j => ?_⟩
        by_cases hj : j = k
        · subst hj
          exact .here A.turn A.sees h3 (.inl h5)
        · exact calm j hj
      · exact .inl ⟨h6, h7, by rw [h5]; exact C.due, calm⟩
    · have h5 : Paces img os hw (γ k).line (V k) ν o (γ k).ctx (γ k).kids (γ k).due (γ' k) := by
        rw [h3, h4]
        exact .rests h2.1
      obtain ⟨h6, h7⟩ := pace h5 .refl
      exact .inl ⟨h6, h7, by rw [h4]; exact C.due, calm⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
