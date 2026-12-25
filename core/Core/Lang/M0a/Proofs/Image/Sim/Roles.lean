module

public import Core.Lang.M0a.Proofs.Image.Inside

/-
  Every register of the text has one role: it holds numbers, the size of a cell, the handle of a cell, or an answer. So
  the registers that hold different kinds of values can share the registers of the processor. The registers of a wait
  are loose: machine S cannot tell a signal from the answer `2 ^ 64 - 4`, so between the lines of a wait it holds other
  values there than machine A, and only the line before says what they are worth.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

inductive Role where
  | num | size | hand | msg | loose

/-- What the line before leaves for this one: nothing, the size of a cell to be allocated, or whether an answer came; in
    a wait, the question, the answer, its word `y`, or that with whether it came, `h`. -/
inductive Owed where
  | no
  | size (w : Nat)
  | took (m : Nat)
  | asks (m : Nat)
  | waits (m : Nat)
  | reads (m y : Nat)
  | got (h y : Nat)

variable {Q Q' : Nat → Role → Prop} {X X' : KExpr → Prop}

/-- The roles of the registers of an instruction line, with what it takes from the line before it and leaves for the
    next. The register of a handle is that after the register of its size. -/
def Fit1 (Q : Nat → Role → Prop) (o : Owed) : Atom → Owed → Prop
  | .load x _ i, o' => o = .no ∧ o' = .no ∧ Q x .num ∧ Q i .num
  | .store _ i v, o' => o = .no ∧ o' = .no ∧ Q i .num ∧ Q v .num
  | .allocS a s w, o' => o = .size w ∧ o' = .no ∧ a = w + 1 ∧ Q a .hand ∧ Q s .num
  | .free _, o' | .stop, o' => o = .no ∧ o' = .no
  | .send z v _, o' => o = .no ∧ o' = .no ∧ Q z .num ∧ Q v .num
  | .ask z, o' | .assert z, o' => o = .no ∧ o' = .no ∧ Q z .num
  | .take m p, o' => o = .no ∧ o' = .took m ∧ Q m .msg ∧ Q p .num ∨ o = .asks m ∧ o' = .waits m ∧ m = p ∧ Q m .loose
  | .present h m, o' => o = .took m ∧ o' = .no ∧ Q h .num ∨ ∃ y, o = .reads m y ∧ o' = .got h y ∧ h ≠ y ∧ Q h .loose
  | .more x _, o' => o = .no ∧ o' = .no ∧ match x with
    | .spawn s c _ => Q s .num ∧ Q c .num
    | .join c | .share _ c | .grant _ c => Q c .num
    | .mark _ | .require _ | .lock _ _ | .unlock _ | .pick _ _ => True
    | .allocL _ s _ _ _ _ => Q s .num
    | _ => False
  | .payload x m, o' => o = .no ∧ o' = .no ∧ Q x .num ∧ Q m .msg ∨
    o = .waits m ∧ o' = .reads m x ∧ x ≠ m ∧ Q x .loose ∧ Q m .loose

/-- Every line uses its registers in their roles, where `Q r ρ` says that `r` has the role `ρ`, and `X` is what holds of
    every expression. -/
def Typed (Q : Nat → Role → Prop) (X : KExpr → Prop) : Owed → KCode → Prop
  | o, .done => o = .no
  | o, .set r e k =>
    (o = .no ∧ X e ∧ ∃ o', (o' = .no ∧ Q r .num ∨ o' = .size r ∧ Q r .size ∨ o' = .asks r ∧ Q r .loose) ∧
      Typed Q X o' k) ∨
    ∃ h y, o = .got h y ∧ e = .answer h y ∧ Q h .loose ∧ Q y .loose ∧ Q r .num ∧ Typed Q X .no k
  | o, .atom a k => ∃ o', Fit1 Q o a o' ∧ Typed Q X o' k
  | o, .cond r x k | o, .loop r x k => o = .no ∧ Q r .num ∧ Typed Q X .no x ∧ Typed Q X .no k
  | o, .alt r x e k => o = .no ∧ Q r .num ∧ Typed Q X .no x ∧ Typed Q X .no e ∧ Typed Q X .no k

theorem Fit1.mono {N : Nat} {o o' : Owed} {a : Atom} (hq : ∀ r, r < N → ∀ ρ, ρ ≠ .hand → Q r ρ → Q' r ρ)
    (hh : ∀ c s w, a = .allocS c s w → c < N → c = w + 1 → Q c .hand → Q' c .hand)
    (hi : ∀ r ∈ a.writes ++ a.reads, r < N)
    (h : Fit1 Q o a o') : Fit1 Q' o a o' := by
  have hw : ∀ r ∈ a.writes, ∀ ρ, ρ ≠ .hand → Q r ρ → Q' r ρ := fun r hr => hq r (hi r (List.mem_append_left _ hr))
  have hr : ∀ r ∈ a.reads, ∀ ρ, ρ ≠ .hand → Q r ρ → Q' r ρ := fun r hr => hq r (hi r (List.mem_append_right _ hr))
  cases a with
  | more x on =>
    refine ⟨h.1, h.2.1, ?_⟩
    have h := h.2.2
    cases x with
    | spawn s c d =>
      exact ⟨hw _ List.mem_cons_self _ nofun h.1, hr _ List.mem_cons_self _ nofun h.2⟩
    | join c => exact hr _ List.mem_cons_self _ nofun h
    | share a c | grant a c => exact hr _ (List.mem_cons_of_mem _ List.mem_cons_self) _ nofun h
    | mark | require | lock | unlock | pick => trivial
    | allocL a s =>
      show Q' s .num
      exact hw s (List.mem_cons_of_mem _ List.mem_cons_self) .num nofun h
    | _ => exact h.elim
  | load =>
    exact ⟨h.1, h.2.1, hw _ List.mem_cons_self _ nofun h.2.2.1,
      hr _ (List.mem_cons_of_mem _ List.mem_cons_self) _ nofun h.2.2.2⟩
  | store =>
    exact ⟨h.1, h.2.1, hr _ (List.mem_cons_of_mem _ List.mem_cons_self) _ nofun h.2.2.1,
      hr _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) _ nofun h.2.2.2⟩
  | allocS =>
    exact ⟨h.1, h.2.1, h.2.2.1, hh _ _ _ rfl (hi _ (List.mem_append_left _ List.mem_cons_self)) h.2.2.1 h.2.2.2.1,
      hw _ (List.mem_cons_of_mem _ List.mem_cons_self) _ nofun h.2.2.2.2⟩
  | free | stop => exact h
  | send =>
    exact ⟨h.1, h.2.1, hr _ List.mem_cons_self _ nofun h.2.2.1,
      hr _ (List.mem_cons_of_mem _ List.mem_cons_self) _ nofun h.2.2.2⟩
  | ask | assert => exact ⟨h.1, h.2.1, hr _ List.mem_cons_self _ nofun h.2.2⟩
  | take =>
    exact h.imp (fun h => ⟨h.1, h.2.1, hw _ List.mem_cons_self _ nofun h.2.2.1,
      hr _ List.mem_cons_self _ nofun h.2.2.2⟩) fun h => ⟨h.1, h.2.1, h.2.2.1, hw _ List.mem_cons_self _ nofun h.2.2.2⟩
  | present =>
    exact h.imp (fun h => ⟨h.1, h.2.1, hw _ List.mem_cons_self _ nofun h.2.2⟩)
      fun ⟨y, h⟩ => ⟨y, h.1, h.2.1, h.2.2.1, hw _ List.mem_cons_self _ nofun h.2.2.2⟩
  | payload =>
    exact h.imp (fun h => ⟨h.1, h.2.1, hw _ List.mem_cons_self _ nofun h.2.2.1,
      hr _ List.mem_cons_self _ nofun h.2.2.2⟩) fun h => ⟨h.1, h.2.1, h.2.2.1,
        hw _ List.mem_cons_self _ nofun h.2.2.2.1, hr _ List.mem_cons_self _ nofun h.2.2.2.2⟩

theorem answer_regs {r h y : Nat} : r ∈ (KExpr.answer h y).regs ↔ r = h ∨ r = y := by
  simp only [KExpr.answer, KExpr.regs, List.append_nil, List.mem_append, List.mem_singleton]

/-- The roles may be told by another predicate that holds wherever the lines need it. -/
theorem Typed.mono {N : Nat} (hq : ∀ r, r < N → ∀ ρ, ρ ≠ .hand → Q r ρ → Q' r ρ) : ∀ {k : KCode} {o : Owed},
    (∀ r e, KLine.set r e ∈ k.lines → (∀ x ∈ e.regs, x < N) → X e → X' e) →
    (∀ a s w, KLine.atom (.allocS a s w) ∈ k.lines → a < N → a = w + 1 → Q a .hand → Q' a .hand) →
    k.Inside N → Typed Q X o k → Typed Q' X' o k
  | .done, _, _, _, _, h => h
  | .set r e k, _, hx, hh, hi, h => by
    have go : ∀ {o'}, Typed Q X o' k → Typed Q' X' o' k := fun h4 =>
      h4.mono hq (fun r e hl => hx r e (List.mem_cons_of_mem _ hl))
        (fun a s w hl => hh a s w (List.mem_cons_of_mem _ hl)) hi.2.2
    rcases h with ⟨h1, h2, o', h3, h4⟩ | ⟨h, y, h1, rfl, h2, h3, h4, h5⟩
    · exact .inl ⟨h1, hx r e List.mem_cons_self hi.2.1 h2, o', h3.imp (fun h => ⟨h.1, hq r hi.1 _ nofun h.2⟩)
        (Or.imp (fun h => ⟨h.1, hq r hi.1 _ nofun h.2⟩) fun h => ⟨h.1, hq r hi.1 _ nofun h.2⟩), go h4⟩
    · exact .inr ⟨h, y, h1, rfl, hq h (hi.2.1 _ (answer_regs.mpr (.inl rfl))) _ nofun h2,
        hq y (hi.2.1 _ (answer_regs.mpr (.inr rfl))) _ nofun h3, hq r hi.1 _ nofun h4, go h5⟩
  | .atom a k, _, hx, hh, hi, h => by
    obtain ⟨o', h1, h2⟩ := h
    exact ⟨o', h1.mono hq (fun c s w he => hh c s w (by rw [he]; exact List.mem_cons_self)) hi.1,
      h2.mono hq (fun r e hl => hx r e (List.mem_cons_of_mem _ hl))
        (fun a s w hl => hh a s w (List.mem_cons_of_mem _ hl)) hi.2⟩
  | .cond r x k, _, hx, hh, hi, h | .loop r x k, _, hx, hh, hi, h => by
    have l1 : ∀ l ∈ x.lines, ∀ y, l ∈ y :: x.lines ++ KLine.endL :: k.lines := fun l hl _ =>
      List.mem_append_left _ (List.mem_cons_of_mem _ hl)
    have l2 : ∀ l ∈ k.lines, ∀ y, l ∈ y :: x.lines ++ KLine.endL :: k.lines := fun l hl _ =>
      List.mem_append_right _ (List.mem_cons_of_mem _ hl)
    exact ⟨h.1, hq r hi.1 _ nofun h.2.1,
      h.2.2.1.mono hq (fun r e hl => hx r e (l1 _ hl _)) (fun a s w hl => hh a s w (l1 _ hl _)) hi.2.1,
      h.2.2.2.mono hq (fun r e hl => hx r e (l2 _ hl _)) (fun a s w hl => hh a s w (l2 _ hl _)) hi.2.2⟩
  | .alt r x e k, _, hx, hh, hi, h => by
    have l1 : ∀ l ∈ x.lines,
       
       
        l ∈ KLine.ifL r :: x.lines ++ KLine.elseL :: (e.lines ++ KLine.endL :: k.lines) := fun l hl =>
      List.mem_append_left _ (List.mem_cons_of_mem _ hl)
    have l2 : ∀ l ∈ e.lines,
       
       
        l ∈ KLine.ifL r :: x.lines ++ KLine.elseL :: (e.lines ++ KLine.endL :: k.lines) := fun l hl =>
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hl))
    have l3 : ∀ l ∈ k.lines,
       
       
        l ∈ KLine.ifL r :: x.lines ++ KLine.elseL :: (e.lines ++ KLine.endL :: k.lines) := fun l hl =>
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hl)))
    exact ⟨h.1, hq r hi.1 _ nofun h.2.1,
      h.2.2.1.mono hq (fun r e hl => hx r e (l1 _ hl)) (fun a s w hl => hh a s w (l1 _ hl)) hi.2.1,
      h.2.2.2.1.mono hq (fun r e hl => hx r e (l2 _ hl)) (fun a s w hl => hh a s w (l2 _ hl)) hi.2.2.1,
      h.2.2.2.2.mono hq (fun r e hl => hx r e (l3 _ hl)) (fun a s w hl => hh a s w (l3 _ hl)) hi.2.2.2⟩

theorem Typed.app {t : KCode} (ht : Typed Q X .no t) : ∀ {k : KCode} {o : Owed}, Typed Q X o k → Typed Q X o (k.app t)
  | .done, _, h => (show _ = Owed.no from h) ▸ ht
  | .set _ _ _, _, .inl ⟨h1, h2, o', h3, h4⟩ => .inl ⟨h1, h2, o', h3, ht.app h4⟩
  | .set _ _ _, _, .inr ⟨h, y, h1, h2, h3, h4, h5, h6⟩ => .inr ⟨h, y, h1, h2, h3, h4, h5, ht.app h6⟩
  | .atom _ _, _, ⟨o', h1, h2⟩ => ⟨o', h1, ht.app h2⟩
  | .cond _ _ _, _, ⟨h1, h2, h3, h4⟩ | .loop _ _ _, _, ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, ht.app h4⟩
  | .alt _ _ _ _, _, ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, ht.app h5⟩

/-- The register of the size of a cell is that before its handle, in every allocation. -/
theorem Typed.sizes : ∀ {k : KCode} {o : Owed}, Typed Q X o k →
    ∀ a s w, KLine.atom (.allocS a s w) ∈ k.lines → a = w + 1
  | .done, _, _, _, _, _, h => absurd h List.not_mem_nil
  | .set _ _ _, _, .inl ⟨_, _, _, _, h⟩, a, s, w, hl | .set _ _ _, _, .inr ⟨_, _, _, _, _, _, _, h⟩, a, s, w, hl =>
    h.sizes a s w ((List.mem_cons.mp hl).resolve_left nofun)
  | .atom _ _, _, ⟨_, h1, h2⟩, a, s, w, hl => by
    rcases List.mem_cons.mp hl with h | h
    · cases h; exact h1.2.2.1
    · exact h2.sizes a s w h
  | .cond _ _ _, _, ⟨_, _, h1, h2⟩, a, s, w, hl | .loop _ _ _, _, ⟨_, _, h1, h2⟩, a, s, w, hl => by
    rcases List.mem_append.mp hl with h | h
    · exact h1.sizes a s w ((List.mem_cons.mp h).resolve_left nofun)
    · exact h2.sizes a s w ((List.mem_cons.mp h).resolve_left nofun)
  | .alt _ _ _ _, _, ⟨_, _, h1, h2, h3⟩, a, s, w, hl => by
    rcases List.mem_append.mp hl with h | h
    · exact h1.sizes a s w ((List.mem_cons.mp h).resolve_left nofun)
    · rcases List.mem_append.mp ((List.mem_cons.mp h).resolve_left nofun) with h | h
      · exact h2.sizes a s w h
      · exact h3.sizes a s w ((List.mem_cons.mp h).resolve_left nofun)

/-- Lines without a loose register wait for no answer. -/
theorem Typed.awake (hn : ∀ r, ¬ Q r .loose) (hu : ∀ r, Q r .msg → ¬ Q r .num) : ∀ {k : KCode} {o : Owed},
    Typed Q X o k → ∀ m, KLine.atom (.take m m) ∉ k.lines
  | .done, _, _, _, h => absurd h List.not_mem_nil
  | .set _ _ _, _, .inl ⟨_, _, _, _, h⟩, m, hl | .set _ _ _, _, .inr ⟨_, _, _, _, _, _, _, h⟩, m, hl =>
    h.awake hn hu m ((List.mem_cons.mp hl).resolve_left nofun)
  | .atom _ _, _, ⟨_, h1, h2⟩, m, hl => by
    rcases List.mem_cons.mp hl with h | h
    · cases h
      rcases h1 with ⟨_, _, h3, h4⟩ | ⟨_, _, _, h3⟩
      · exact hu _ h3 h4
      · exact hn _ h3
    · exact h2.awake hn hu m h
  | .cond _ _ _, _, ⟨_, _, h1, h2⟩, m, hl | .loop _ _ _, _, ⟨_, _, h1, h2⟩, m, hl => by
    rcases List.mem_append.mp hl with h | h
    · exact h1.awake hn hu m ((List.mem_cons.mp h).resolve_left nofun)
    · exact h2.awake hn hu m ((List.mem_cons.mp h).resolve_left nofun)
  | .alt _ _ _ _, _, ⟨_, _, h1, h2, h3⟩, m, hl => by
    rcases List.mem_append.mp hl with h | h
    · exact h1.awake hn hu m ((List.mem_cons.mp h).resolve_left nofun)
    · rcases List.mem_append.mp ((List.mem_cons.mp h).resolve_left nofun) with h | h
      · exact h2.awake hn hu m h
      · exact h3.awake hn hu m ((List.mem_cons.mp h).resolve_left nofun)

end Gabbro.Core.Lang.M0a.OnS
