module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Shows

/-
  What a step does to the queue of one lock (`Act.rings`): the first in it takes the lock, or gives it back, or the lock
  is held as before; and what the place of the lock holds then.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {b j k l n r start : Nat}
  {s s' : SState} {t t' : Thread} {e : SEv} {x : SOpV} {i : SInstr} {mem mem' : Bytes}

/-- The operation of a step of a thread is the mark at which it stands. -/
theorem op_read {w : How} (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (ht : s.threads k = some t)
    (he : howOf os e = some (k, w)) : tr.op img n = (img.ann t.rip).map fun o => o.read t := by
  have hk : ∀ {j v}, some (j, v) = some (k, w) → j = k := fun h => congrArg Prod.fst (Option.some.inj h)
  have call : (s.threads k).bind (fun t => (img.ann t.rip).map fun o => o.read t) =
      (img.ann t.rip).map fun o => o.read t := by
    rw [ht]
    rfl
  rw [STrace.op, hn]
  cases hs with
  | exec h1 =>
    cases hk he
    cases ht.symm.trans h1
    show (img.ann t.rip).bind (fun o => (s.threads k).map fun t => o.read t) = _
    rw [ht]
    exact Option.map_eq_bind.symm
  | call h1 => cases hk he; exact call
  | intr h1 => cases hk he; exact call
  | miss h1 => cases hk he; exact call
  | _ => cases he

theorem ev_how {w : How} (h : howOf os e = some (k, w)) : evOf e = some k := by
  cases e <;> first | (cases h; rfl) | cases h

theorem op_idle (hn : tr[n]? = some (s, e)) (h : howOf os e = none) : tr.op img n = none := by
  rw [STrace.op, hn]
  cases e <;> first | rfl | cases h

/-- The first in the queue of the lock takes it at this step. -/
structure Gets (tr : STrace) (img : SImage) (os : Os) (W : Sites) (n : Nat) (B B' : Book) (s : SState) (e : SEv)
    (l j : Nat) : Prop where
  op : tr.op img n = some (.acquire l (W.rank l))
  ev : evOf e = some j
  first : (B.ring l).First j
  free : (B.ring l).held = false
  still : (B'.ring l).First j
  held : (B'.ring l).held = true
  own : ∀ b, W.keeps l b → B'.own b = some j
  plain : Plain tr img B n
  local_ : Free img os s e

/-- Who holds the lock gives it back at this step. -/
structure Gives (tr : STrace) (img : SImage) (W : Sites) (n : Nat) (B B' : Book) (s : SState) (e : SEv) (l j : Nat) :
    Prop where
  op : tr.op img n = some (.release l)
  ev : evOf e = some j
  first : (B.ring l).First j
  held : (B.ring l).held = true
  free : (B'.ring l).held = false
  own : ∀ b, W.keeps l b → B.own b = some j
  empty : bufOf s j = []

/-- **What a step does to the queue of a lock.** -/
theorem Act.rings (h : Act tr img os W n B s e s' B') (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s')
    (hcr : e ≠ .crash) (l : Nat) : (∃ j, Gets tr img os W n B B' s e l j) ∨ (∃ j, Gives tr img W n B B' s e l j) ∨
      ((∀ r, tr.op img n ≠ some (.acquire l r)) ∧ tr.op img n ≠ some (.release l)) ∧
        (∀ j, (B.ring l).First j → (B'.ring l).First j) ∧ (B'.ring l).held = (B.ring l).held := by
  have hc := h.calm hcr
  have same : ∀ {g : Ring}, B'.ring l = g → g = B.ring l → (∀ j, (B.ring l).First j → (B'.ring l).First j) ∧
      (B'.ring l).held = (B.ring l).held := fun h1 h2 => by
    rw [h1, h2]
    exact ⟨fun _ h => h, rfl⟩
  cases h with
  | @enter l' j rip o d t he' _ _ _ _ _ _ h0 =>
    refine .inr (.inr ⟨S.Ledger.no_lock h0 l, ?_⟩)
    by_cases hll : l = l'
    · subst hll
      rw [turn_same]
      exact ⟨fun k ⟨r, h⟩ => ⟨r ++ [j], congrArg (· ++ [j]) h⟩, rfl⟩
    · exact same (turn_other hll) rfl
  | @take l' j h1 h2 h3 h4 h5 h6 h7 h8 =>
    by_cases hll : l = l'
    · subst hll
      refine .inl ⟨j, h6, evOf_actor hn hc (actor_thread h5), h7, h8, ?_, ?_, fun b hb => handed_in hb, h4, h3⟩
      · rw [turn_same]
        exact h7
      · rw [turn_same]
    · exact .inr (.inr ⟨by rw [h6]; exact ⟨fun r h => hll (by cases h; rfl), nofun⟩, same (turn_other hll) rfl⟩)
  | @leave l' j rip o d t he' h1 h2 h3 h4 h5 h6 h7 h8 =>
    by_cases hll : l = l'
    · subst hll
      refine .inr (.inl ⟨j, h5, by rw [he']; rfl, h6, h7, ?_, h8, (bufOf_some h2).trans (step_xadd (he' ▸ hs) h1 h2).1⟩)
      rw [turn_same]
    · exact .inr (.inr ⟨by rw [h5]; exact ⟨nofun, fun h => hll (by cases h; rfl)⟩, same (turn_other hll) rfl⟩)
  | crash h1 => exact absurd h1 hcr
  | drain h1 =>
    subst h1
    exact .inr (.inr ⟨by rw [op_drain hn]; exact ⟨nofun, nofun⟩, fun _ h => h, rfl⟩)
  | join _ _ _ _ _ h1 => exact .inr (.inr ⟨by rw [h1]; exact ⟨nofun, nofun⟩, fun _ h => h, rfl⟩)
  | run _ _ _ _ h0 => exact .inr (.inr ⟨h0 l, fun _ h => h, rfl⟩)
  | look _ _ _ _ _ _ _ h0 => exact .inr (.inr ⟨S.Ledger.no_lock h0 l, fun _ h => h, rfl⟩)
  | start P _ _ _ _ h0 => exact .inr (.inr ⟨h0 l, fun _ h => h, rfl⟩)
  | finish _ _ _ _ _ h0 => exact .inr (.inr ⟨h0 l, fun _ h => h, rfl⟩)
  | gain _ _ _ _ _ h0 => exact .inr (.inr ⟨h0 l, fun _ h => h, rfl⟩)
  | lose _ _ _ _ _ _ _ h0 => exact .inr (.inr ⟨h0 l, fun _ h => h, rfl⟩)

/-- What an instruction that is no locked one shows its thread at a byte it does not store to. -/
theorem exec_view (h : Exec hw start mem t i t' mem') (hl : ∀ l o r, i ≠ .locked l o r)
    (hb : ∀ o c, i = .store o c → ¬ (t.addr o ≤ b ∧ b < t.addr o + 8)) : t'.view mem' b = t.view mem b := by
  cases h with
  | store o c =>
    show ((t.buf ++ [(⟨t.addr o, bytesOf (t.reg c)⟩ : Pending)]).foldl
      (fun (m : Bytes) (p : Pending) => p.apply m) mem) b = _
    rw [List.foldl_append]
    refine apply_apart ?_
    show ¬ (_ ∧ b < _ + (bytesOf (t.reg c)).length)
    rw [show (bytesOf (t.reg c)).length = 8 by rw [bytesOf, List.length_map, List.length_range]]
    exact hb o c rfl
  | locked l o c => exact absurd rfl (hl l o c)
  | _ => rfl

/-- **Who takes a lock finds in its place what lies in memory.** -/
theorem Gets.view {rip : Nat} (h : Gets tr img os W n B B' s e l j) (ho : Ordered tr img W n B)
    (hw' : World tr img W n B s) (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (he : e = .exec j rip)
    (ht : s'.threads j = some t') (hk : W.keeps l b) : t'.view s'.mem b = s.mem b := by
  subst he
  have h0 : B.own b = none := ((ho.ring l).free b hk h.free).1
  have hf := h.local_
  cases hs with
  | @exec _ t _ i _ h1 _ _ h4 _ h6 =>
    cases (if_pos rfl).symm.trans ht
    refine (exec_view h6 (fun q o r h7 => hf q o r (h4.trans (congrArg some h7))) fun o c h7 h8 => ?_).trans ?_
    · subst h7
      obtain ⟨y, a1, a2, a3⟩ := puts_hits (tr := tr) (img := img) (k := j) (m := n) (b := b)
        (p := ⟨t.addr o, bytesOf (t.reg c)⟩) ⟨_, _, _, _, _, hn, h4, h1, rfl⟩ h8.1 (by
          show b < _ + (bytesOf (t.reg c)).length
          rw [show (bytesOf (t.reg c)).length = 8 by rw [bytesOf, List.length_map, List.length_range]]
          exact h8.2)
      cases h0.symm.trans ((h.plain y a1).2.2 b a2 a3)
    · refine fold_apart fun p hp => hw'.apart ho h0 j p ?_
      rw [bufOf_some h1]
      exact hp

/-- What lies in the place of a lock stays where it is given back. -/
theorem Gives.stays (h : Gives tr img W n B B' s e l j) (ha : Act tr img os W n B s e s' B')
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) (hk : W.keeps l b) : s'.mem b = s.mem b :=
  ha.fixes hs hcr (fun l' w h1 => W.keeps_word l l' w b hk h1) (fun i p h1 hp => by
    cases h.ev.symm.trans h1
    rw [h.empty] at hp
    cases hp) (.inr ⟨l, .inr hk⟩)

end Gabbro.Core.S.Ledger
