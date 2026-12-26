module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Lines
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Stage

/-
  A line that shows something, done on machine S as machine A did it (`Cast.Acts.wished`): where the host answers as it
  answered there (`Answers`), the instruction that is this line shows and marks what machine A shows and marks, and
  leaves the registers it leaves.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- Whether the outside granted what was asked. -/
def grants : List Exchange → Bool
  | [.room _ g] | [.start _ g] => g
  | _ => false

/-- What an instruction line of context `c` exchanges with the outside. -/
def saidBy (c : Nat) : List Exchange → List Shown
  | [.send l v] => [(c, true, l, l, v, [])]
  | [.look q (some w)] => [(c, false, 0, q, w, [])]
  | _ => []

/-- What an instruction line marks. -/
def toldBy (R : Regs) : Atom → List Exchange → List (Nat × Nat)
  | .allocS .., [.room n true] => [roomMark n]
  | .free _, _ => [(1, 1)]
  | .assert _, _ => [(7, 1)]
  | .more (.allocL _ _ _ _ _ p) _, [.room n true] =>
    [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair n (Nat.pair p (slotCode (List.replicate n true))))))]
  | .more (.lock l n) _, _ => [(4, Nat.pair l n)]
  | .more (.unlock l) _, _ => [(5, l)]
  | .more (.mark n) _, _ => [(8, n)]
  | .more (.require n) _, _ => [(9, n)]
  | .more (.join c) _, _ => [(12, R.num c)]
  | .more (.share _ c) _, _ => [(3, Nat.pair (R.num c) 1)]
  | .more (.grant _ c) _, _ => [(2, Nat.pair (R.num c) 1)]
  | _, _ => []

/-- The host answers the call at `σ` as the exchanges `ev` say: a new room lies at word `b`, the memory of a place is
    there, a look finds the word, and a start succeeds. -/
structure Answers (img : S.SImage) (b : Nat) (ev : List Exchange) (σ τ : Sight) (o : How) : Prop where
  room : ∀ {n}, Asks img σ none 2 (8 * n) → n ≤ mapWords → τ.t.reg .rax = if grants ev = true then 8 * b else 0
  place : ∀ {a}, Asks img σ none commitCall a → (τ.t.reg .rax = committed ↔ grants ev = true)
  look : ∀ {q p}, Asks img σ none 9 q → ev = [.look p none] → o = .miss
  hear : ∀ {q p w}, Asks img σ none 9 q → ev = [.look p (some w)] → o = .on ∧ τ.t.reg .rax = w
  start : ∀ {a}, Asks img σ none 3 a → (τ.t.reg .rax = 2 ^ 64 - 1 ↔ grants ev = false)

/-- The rooms behind a line: those before it, where it is the place of a lock that is given up, or what a step of the
    lines makes of them. -/
def Stored (I : Img) (b : Nat) (u v : Mid) : Prop :=
  (v.base = u.base ∧ v.rooms = u.rooms ∧ (∀ a k, u.now = .atom (.free a) k → I.cell a ≠ none) ∧
    ∀ a s w k, u.now = .atom (.allocS a s w) k → v.regs.arr a = none) ∨
  ∃ e, u.Step (some e) v ∧ (∀ b' n, e = .room b' n → b' = b) ∧ ∀ b' n, e = .drop b' n → (b', n) ∈ u.rooms

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {c b : Nat} {J : List Nat} {d : Due}
  {σ τ : Sight} {o : How} {g' : Tale} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a : Atom} {k : KCode}
  {K : List KCode} {ev : List Exchange}

/-- What lies in the places of the locks after the exchanges `ev`: who leaves nothing knows of no place. -/
def shelve (S : Shelf) : List Exchange → Shelf
  | [.unlock l w] => ⟨S.holder, upd S.left l w⟩
  | _ => S

/-- Whether a thread is started, or its start refused. -/
def tries : List Exchange → Bool
  | [.start _ _] => true
  | _ => false

/-- The instruction is the line at `u`, and leaves the registers `V` before the lines `k`. -/
structure Wished (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (b : Nat) (σ τ : Sight) (o : How) (c : Nat)
    (J : List Nat) (d : Due) (R : Regs) (B : Nat → Nat) (L : List (Nat × Nat)) (a : Atom) (k : KCode) (K : List KCode)
    (ev : List Exchange) (V : Regs) (g' : Tale) : Prop where
  on : o = .on ∨ o = .miss
  ctx : g'.ctx = c
  kids : g'.kids = J ++ startsOf ev
  line : ∃ B' L', g'.line = ⟨V, B', L', k, K, false⟩ ∧
    Stored (Z.img c) b ⟨R, B, L, .atom a k, K, false⟩ ⟨V, B', L', k, K, false⟩
  due : g'.due = .no ∨ (∃ b n, g'.due = .room b n) ∨ ∃ b n, g'.due = .gone b n
  marks : ∃ mk, Reveals img os hw σ τ o c (saidBy c ev) mk ∧ mk ++ owe g'.due = owe d ++ toldBy R a ev
  left : ∀ S, Passes Z img σ S (shelve S ev)
  calls : (img.code σ.t.rip = some .syscall ∧ σ.t.reg .rax = 3) ↔ tries ev = true

theorem Passes.same {S : Shelf} (h : ∀ l, img.ann σ.t.rip ≠ some (.release l)) : Passes Z img σ S S :=
  fun l _ hv => ⟨fun h1 => absurd h1 (h l), fun _ => hv⟩

/-- A line one mark shows. -/
theorem Wished.bears {m : S.SOp} {d' : Due} {B' : Nat → Nat} {L' : List (Nat × Nat)} (h : Bears img σ m)
    (hm : ∀ l, m ≠ .release l) (h1 : Stored (Z.img c) b ⟨R, B, L, .atom a k, K, false⟩ ⟨V, B', L', k, K, false⟩)
    (h2 : (sMarkOf (m.read σ.t)).toList ++ owe d' = owe d ++ toldBy R a ev)
    (h3 : d' = .no ∨ (∃ b n, d' = .room b n) ∨ ∃ b n, d' = .gone b n) (h4 : saidBy c ev = [])
    (h5 : ∀ S, shelve S ev = S) (h6 : tries ev = false) (h7 : startsOf ev = []) :
    Wished Z img os hw b σ τ .on c J d R B L a k K ev V ⟨c, J, ⟨V, B', L', k, K, false⟩, d'⟩ where
  on := .inl rfl
  ctx := rfl
  kids := by rw [h7, List.append_nil]
  line := ⟨B', L', rfl, h1⟩
  due := h3
  marks := ⟨_, by rw [h4]; exact h.reveals, h2⟩
  left S := by rw [h5]; exact Passes.same fun l h' => hm l (Option.some.inj (h.ann.symm.trans h'))
  calls := ⟨fun h' => absurd h'.1 h.code, fun h' => nomatch h6.symm.trans h'⟩

/-- A line that is a call. -/
theorem Wished.asks {n q : Nat} {m : Option S.SOp} {d' : Due} {J' : List Nat} {B' : Nat → Nat} {L' : List (Nat × Nat)}
    {mk : List (Nat × Nat)} (h : Asks img σ m n q) (hm : ∀ l, m ≠ some (.release l)) (ho : o = .on ∨ o = .miss)
    (hr : Reveals img os hw σ τ o c (saidBy c ev) mk)
    (h1 : Stored (Z.img c) b ⟨R, B, L, .atom a k, K, false⟩ ⟨V, B', L', k, K, false⟩)
    (h2 : mk ++ owe d' = owe d ++ toldBy R a ev)
    (h3 : d' = .no ∨ (∃ b n, d' = .room b n) ∨ ∃ b n, d' = .gone b n)
    (h5 : ∀ S, shelve S ev = S) (h6 : n = 3 ↔ tries ev = true) (h7 : J' = J ++ startsOf ev) :
    Wished Z img os hw b σ τ o c J d R B L a k K ev V ⟨c, J', ⟨V, B', L', k, K, false⟩, d'⟩ where
  on := ho
  ctx := rfl
  kids := h7
  line := ⟨B', L', rfl, h1⟩
  due := h3
  marks := ⟨_, hr, h2⟩
  left S := by rw [h5]; exact Passes.same fun l h' => hm l (h.ann.symm.trans h')
  calls := ⟨fun h' => h6.mp (h.num.symm.trans h'.2), fun h' => ⟨h.code, h.num.trans (h6.mpr h')⟩⟩

/-- **The instruction that is the line machine A does** does what it does there. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.wished (H : Hosted img os hw) (hn : ¬ (Z.img c).waits)
    (hd : a.Does R ev V) (hs : a ≠ .stop) (hb : ∀ n, ev = [.room n true] → (∃ x y z, a = .allocS x y z) → Maps b n)
    (hl : ∀ l n w w', ev = [.lock l w] → Bears img σ (.acquire l n) → R.Finds l w' →
      (∀ x ∈ w', S.wordOf τ.val (Z.latch (.cell l)) = x) → w' = w)
    (hg : d = .granted → grants ev = true) (hA : Answers img b ev σ τ o)
    (ha : Z.Acts img Q σ τ o ⟨c, J, ⟨R, B, L, .atom a k, K, false⟩, d⟩ g')
    (hq : ∀ v, ¬ Hush ⟨R, B, L, .atom a k, K, false⟩ v) :
    Paces img os hw ⟨R, B, L, .atom a k, K, false⟩ σ τ o c J d g' ∨
      Wished Z img os hw b σ τ o c J d R B L a k K ev V g' := by
  have nil : J = J ++ [] := (List.append_nil J).symm
  have maps0 : ∀ {b n}, Maps b n → 8 * b ≠ 0 := fun h h0 => by
    have h1 : 0 < ownWord := Nat.two_pow_pos 29
    have h2 := Nat.lt_of_lt_of_le h1 h.1
    exact Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos 7) h2) h0
  cases ha with
  | @held _ _ _ v r h1 h2 h3 =>
    cases h3 with
    | held =>
      cases hd with
      | assert =>
        refine .inr (.bears h1 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) ?_ (.inl rfl) rfl (fun _ => rfl) rfl rfl)
        rw [show sMarkOf ((Gabbro.Core.S.SOp.clause r).read σ.t) = some (7, 1) from
          congrArg (fun x : Bool => some (7, if x then 1 else 0)) (decide_eq_true h2)]
        rfl
  | drop h1 h2 h3 h4 h5 =>
    have h6 := h4
    cases h4 with
    | drop h7 =>
      cases hd with
      | free h8 =>
        exact .inr (.bears h1 nofun (.inr ⟨_, h6, nofun, fun _ _ he => by cases he; exact h3⟩) rfl
          (.inr (.inr ⟨_, _, rfl⟩)) rfl (fun _ => rfl) rfl rfl)
  | given h1 h2 h3 => exact .inl (.bears h1 nofun .refl (by rw [room_read h3]; rfl) (.inl rfl))
  | @enter _ _ _ r l h1 =>
    refine .inl (.bears h1 nofun .refl ?_ (.inl rfl))
    rw [show sMarkOf ((Gabbro.Core.S.SOp.alloc r l 0 Gabbro.Core.S.privateKind 0).read σ.t) = none from if_pos rfl]
    rfl
  | leave h1 => exact .inl (.bears h1 nofun .refl rfl (.inr (.inl rfl)))
  | lent h1 => exact .inl (.bears h1 nofun .refl rfl (.inr (.inr rfl)))
  | unmap h1 => exact .inl (.asks H h1 (.inr (.inl rfl)) .refl rfl (.inl rfl))
  | asked h1 h2 => exact .inl (.asks H h1 (.inr (.inr rfl)) .refl rfl (.inr ⟨rfl, rfl, h2⟩))
  | wait _ _ h1 | intr _ _ h1 => exact absurd h1 hn
  | exit _ _ _ _ h1 h2 =>
    cases h1 with
    | stop => exact absurd rfl hs
    | _ => cases h2
  | @map _ _ _ v b' n h1 h2 h3 h4 =>
    have h5 := h3
    cases h3 with
    | room h6 h7 h8 =>
      have h9 := hA.room h1 (Nat.le_trans (Nat.le_add_left _ _) h8.2.2)
      rw [h4] at h9
      cases hd with
      | granted =>
        have h10 : b' = b := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (h9.trans (if_pos rfl))
        subst h10
        exact .inr (.asks h1 nofun (.inl rfl) (h1.plain H (.inl rfl))
          (.inr ⟨_, h5, fun _ _ he => by cases he; rfl, nofun⟩) rfl (.inr (.inl ⟨_, _, rfl⟩)) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
      | refused => exact absurd (h9.trans (if_neg nofun)) (maps0 h8)
  | @noRoom _ _ _ v n h1 h2 h3 h4 =>
    have h5 := h3
    cases h3 with
    | noRoom h6 =>
      by_cases h7 : mapWords < R.num ‹_›
      · exact absurd (.quiet h5 h7) (hq _)
      have h9 := hA.room h1 (Nat.le_of_not_lt h7)
      cases hd with
      | granted => exact absurd (hb _ rfl ⟨_, _, _, rfl⟩) (h4 b (h9.trans (if_pos rfl)))
      | refused =>
        exact .inr (.asks h1 nofun (.inl rfl) (h1.plain H (.inl rfl))
          (.inl ⟨rfl, rfl, nofun, fun _ _ _ _ he => by cases he; exact if_pos rfl⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
  | denied h1 h2 h3 =>
    cases h3 with
    | place h4 h5 =>
      cases hd with
      | more hd =>
        cases hd with
        | placed => exact absurd ((hA.place h1).mpr rfl) h2
        | notPlaced =>
          cases h5
          exact .inr (.asks h1 nofun (.inl rfl) (h1.plain H (.inr (.inr (.inr (.inr rfl)))))
            (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
  | send h1 h2 h3 h4 h5 h6 =>
    cases h6 with
    | send h7 =>
      cases hd with
      | send h8 => exact .inr (.asks h1 nofun (.inl rfl) (h1.sends H h2 h3 h5)
          (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
  | @look _ _ _ v q h1 h2 h3 =>
    cases h3 with
    | take h4 =>
      cases hd with
      | @take _ _ w h5 =>
        cases w with
        | none => exact nomatch hA.look h1 rfl
        | some w =>
          have h6 := (hA.hear h1 rfl).2
          subst h6
          exact .inr (.asks h1 nofun (.inl rfl)
            (h1.hears H (.inr ⟨rfl, h2⟩)) (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
  | @miss _ _ _ v q h1 h2 h3 =>
    cases h3 with
    | take h4 =>
      cases hd with
      | @take _ _ w h5 =>
        cases w with
        | some w => exact nomatch (hA.hear h1 rfl).1
        | none => exact .inr (.asks h1 nofun (.inr rfl) (h1.quiet H (.inl rfl))
            (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
  | @lock _ _ _ _ _ _ l w on _ _ h1 h2 h3 h4 =>
    cases hd with
    | more hd =>
      cases hd with
      | lock h5 h6 h7 =>
        cases h3 with
        | lock _ _ h8 =>
          cases hl l _ _ _ rfl h2 h8 h4
          exact .inr (.bears h2 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) rfl (fun _ => rfl) rfl rfl)
  | @unlock _ _ _ _ _ _ l w on _ _ h1 h2 h3 h4 =>
    cases hd with
    | more hd =>
      cases hd with
      | @unlock _ w' h5 h6 =>
        cases h3 with
        | unlock h7 h8 =>
          have h9 : w = w' := by
            cases w <;> cases w'
            · rfl
            · cases h8.symm.trans h6.1
            · cases h6.symm.trans h8.1
            · cases h8.2.symm.trans h6.2
              rfl
          subst h9
          refine .inr ⟨.inl rfl, rfl, nil, ⟨_, _, rfl, .inl ⟨rfl, rfl, nofun, nofun⟩⟩, .inl rfl, ⟨_, h2.reveals, rfl⟩,
            fun S m x hx =>
            ⟨fun h9 => ?_, fun h9 => ?_⟩, ⟨fun h9 => absurd h9.1 h2.code, nofun⟩⟩
          · cases h2.ann.symm.trans h9
            exact ⟨h1, h4 x ((if_pos rfl).symm.trans hx)⟩
          · exact (if_neg fun h10 : m = _ => h9 (h10 ▸ h2.ann)).symm.trans hx
  | started h1 h2 h3 h4 h5 =>
    cases hd with
    | more hd =>
      cases hd with
      | started => exact .inr (.asks h4 nofun (.inl rfl) (h4.plain H (.inr (.inl rfl)))
            (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_true rfl rfl) rfl)
      | notStarted => exact absurd ((hA.start h4).mpr rfl) (Nat.ne_of_lt h5)
  | refused h1 h2 h3 h4 h5 =>
    cases hd with
    | more hd =>
      cases hd with
      | started => exact nomatch (hA.start h4).mp h5
      | notStarted =>
        exact .inr (.asks h4 nofun (.inl rfl) (h4.plain H (.inr (.inl rfl)))
            (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) (fun _ => rfl)
            (iff_of_true rfl rfl) nil)
  | joined h1 h2 h3 h4 h5 =>
    cases hd with
    | more hd =>
      cases hd with
      | join =>
        refine .inr (.asks h4 nofun (.inl rfl) (h4.plain H (.inr (.inr (.inr (.inl rfl)))))
          (.inl ⟨rfl, rfl, nofun, nofun⟩) ?_ (.inl rfl) (fun _ => rfl)
            (iff_of_false nofun nofun) nil)
        rw [show ((some (Gabbro.Core.S.SOp.join .rcx)).map fun o => o.read σ.t).bind sMarkOf = some (12, R.num _) from
          congrArg (fun x => some (12, x)) h5]
        rfl
  | @noted _ _ _ v _ p q h1 h2 h3 h4 =>
    subst h4
    cases h3 with
    | free h5 h6 h7 =>
      cases hd with
      | free h8 =>
        exact .inr (.bears h1 nofun (.inl ⟨rfl, rfl, fun _ _ he => by cases he; rw [h5]; exact nofun, nofun⟩)
          rfl (.inl rfl) rfl
          (fun _ => rfl) rfl rfl)
    | more h5 h6 =>
      cases hd with
      | more hd =>
        cases h6 with
        | mark | require =>
          cases hd
          cases h5
          exact .inr (.bears h1 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) rfl (.inl rfl) rfl (fun _ => rfl) rfl rfl)
        | share h7 h8 h9 =>
          cases hd
          cases h5
          refine .inr (.bears h1 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) ?_ (.inl rfl) rfl (fun _ => rfl) rfl rfl)
          rw [h2] at h9
          show [(3, Nat.pair (σ.t.reg _) 1)] = _
          rw [h9]
          rfl
        | grant h7 h8 h9 =>
          cases hd
          cases h5
          refine .inr (.bears h1 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) ?_ (.inl rfl) rfl (fun _ => rfl) rfl rfl)
          rw [h2] at h9
          show [(2, Nat.pair (σ.t.reg _) 1)] = _
          rw [h9]
          rfl
        | place h7 h8 h9 =>
          cases hd with
          | notPlaced => exact nomatch hg rfl
          | placed =>
            cases h5
            refine .inr (.bears h1 nofun (.inl ⟨rfl, rfl, nofun, nofun⟩) ?_ (.inl rfl) rfl (fun _ => rfl) rfl rfl)
            rw [h2] at h9
            rw [room_read (k := 1) h9]
            rfl

end Gabbro.Core.Lang.M0a.OnS.Forward
