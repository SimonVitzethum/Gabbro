module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Slots
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech

/-
  What the lines of the contexts do with the places of locks (`Cast.Gives`), and what the registers of a context say of
  them after its exchanges (`Cast.Keyed`): a started context names only places it was given, took the gate before it
  named one, and names none it gave back.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The word of the place of lock `l`, as a region. -/
def Cast.seat (Z : Cast) (l : Nat) : Nat × Nat := (Z.latch (.cell l), 1)

/-- What the lines of the contexts do with the places of the locks they hand over: only context `0` hands them, each to
    a context it started while it held the gate, and that one was to get it, takes the gate first, and gave back at its
    end what it got. Where context `0` gives the gate back or ends and it is open, it handed over what it was to hand
    over. It makes each place once, under its lock, and ends it when it has waited for every context it started. -/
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
  gated : ∀ {c t s x d on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.spawn s x d) on) S →
    Z.gifts (S.num x) ≠ [] → Gated t
  handed : ∀ {c t on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.unlock 0) on) S →
    ∀ x ∈ startsOf t, ∀ l ∈ Z.gifts x, .hand l x ∈ t
  closes : ∀ {c t a S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.free a) S → S.key a = true →
    ∀ x ∈ startsOf t, .wait x ∈ t
  picks : ∀ {c t l i on S}, Z.mem c → Z.gifts c ≠ [] → Spot (Z.regs c) (Z.tree c) t (.more (.pick l i) on) S → t ≠ []
  once : ∀ {c t a s w l m n on S}, Z.mem c → Spot (Z.regs c) (Z.tree c) t (.more (.allocL a s w l m n) on) S →
    ∃ v t', t = t' ++ [.lock a v] ∧ ∀ v, .lock a v ∉ t'

/-- What the registers `R` of context `c` say of the places of locks after its exchanges `x`. -/
structure Cast.Keyed (Z : Cast) (c : Nat) (x : List Exchange) (R : Regs) : Prop where
  names : R.Shelved fun a => (Z.img c).cell a ≠ none
  given : c ≠ 0 → (∀ l ∈ R.given, l ∈ Z.gifts c) ∧ ∀ l, .back l ∈ x → R.given = []
  mine : c ≠ 0 → ∀ l, R.key l = true → l ∈ Z.gifts c ∧ .back l ∉ x ∧ ∃ v t, x = .lock 0 v :: t

variable {Z : Cast} {c : Nat} {x ev : List Exchange} {R S : Regs} {a : Atom} {u v : Mid} {g : Tale}

theorem Cast.keyed_start (Z : Cast) (c : Nat) : Z.Keyed c [] (Z.regs c) :=
  ⟨fun a _ h => absurd ((Regs.begin_new _).bare a) h, fun _ => ⟨fun _ h => h, nofun⟩,
    fun _ l h => nomatch ((Regs.begin_new _).key l).symm.trans h⟩

/-- Steps that name no new place and give none back. -/
theorem Cast.Keyed.on (h : Z.Keyed c x R) (h1 : S.Shelved fun a => (Z.img c).cell a ≠ none) (h2 : S.given = R.given)
    (h3 : ∀ l, S.key l = true → R.key l = true) (h4 : ∀ l, .back l ∉ ev) : Z.Keyed c (x ++ ev) S := by
  refine ⟨h1, fun h0 => ⟨fun l hl => (h.given h0).1 l (h2 ▸ hl), fun l hl => ?_⟩, fun h0 l hl => ?_⟩
  · exact h2.trans ((h.given h0).2 l ((List.mem_append.mp hl).resolve_right (h4 l)))
  · obtain ⟨h5, h6, v, t, rfl⟩ := h.mine h0 l (h3 l hl)
    exact ⟨h5, fun hm => (List.mem_append.mp hm).elim h6 (h4 l), v, t ++ ev, rfl⟩

theorem Cast.Keyed.set (h : Z.Keyed c x R) (r w : Nat) : Z.Keyed c x (R.set r w) := ⟨h.names, h.given, h.mine⟩

/-- Where an array ends, its register names no place. -/
theorem key_less {b l : Nat} (h : (R.setArr b none).key l = true) : R.key l = true := by
  replace h : (if (R.arr b).isSome = true then upd R.key b false else R.key) l = true := h
  split at h
  · rw [upd] at h
    split at h
    · cases h
    · exact h
  · exact h

/-- **What the registers say of the places holds on** after a line, with its exchanges. -/
theorem Cast.Keyed.act (N : Z.Racked) (G : Z.Gives) (hc : Z.mem c) (h : Z.Keyed c x R)
    (hs : Spot (Z.regs c) (Z.tree c) x a R) (hd : a.Does R ev S) : Z.Keyed c (x ++ ev) S := by
  have h1 : S.Shelved fun a => (Z.img c).cell a ≠ none := by
    have h0 : a.Clears fun a => (Z.img c).cell a ≠ none := by
      cases a with
      | allocS b s w => exact fun hb => hb (N.room hc hs)
      | _ => trivial
    exact carried_shelved.1 h0 hd h.names
  have one : ∀ {e : Exchange}, (∀ l, e ≠ .back l) → ∀ l, .back l ∉ [e] := fun he l hl =>
    he l (List.mem_singleton.mp hl).symm
  cases hd with
  | load => exact h.on h1 rfl (fun _ => id) fun _ => List.not_mem_nil
  | store => exact h.on h1 rfl (fun _ => id) fun _ => List.not_mem_nil
  | granted => exact h.on h1 rfl (fun _ => id) (one nofun)
  | refused => exact h.on h1 rfl (fun _ => key_less) (one nofun)
  | free => exact h.on h1 rfl (fun _ => key_less) fun _ => List.not_mem_nil
  | send => exact h.on h1 rfl (fun _ => id) (one nofun)
  | ask => exact h.on h1 rfl (fun _ => id) (one nofun)
  | take => exact h.on h1 rfl (fun _ => id) (one nofun)
  | present => exact h.on h1 rfl (fun _ => id) fun _ => List.not_mem_nil
  | payload => exact h.on h1 rfl (fun _ => id) fun _ => List.not_mem_nil
  | assert => exact h.on h1 rfl (fun _ => id) fun _ => List.not_mem_nil
  | more hd =>
    cases hd with
    | placed | notPlaced => exact ⟨h1, fun h0 => absurd (N.place hc hs) h0, fun h0 => absurd (N.place hc hs) h0⟩
    | @pick l i h2 h3 h4 =>
      rw [List.append_nil]
      refine ⟨h1, h.given, fun h0 b hb => ?_⟩
      replace hb : upd R.key l true b = true := hb
      rw [upd] at hb
      split at hb
      · rename_i he
        subst he
        have h5 := List.mem_of_getElem? h2
        have h6 := (h.given h0).1 _ h5
        have h7 : Z.gifts c ≠ [] := fun hn => by
          rw [hn] at h6
          cases h6
        refine ⟨h6, fun hm => ?_, ?_⟩
        · rw [(h.given h0).2 _ hm] at h5
          cases h5
        · have h8 := hs.cut (.more (.pick h2 h3 h4))
          rw [List.append_nil] at h8
          exact (G.gate hc h7 h8).resolve_left (G.picks hc h7 hs)
      · exact h.mine h0 b hb
    | @give l d h2 h3 h4 =>
      refine ⟨h1, fun _ => ⟨nofun, fun _ _ => rfl⟩, fun h0 b hb => ?_⟩
      replace hb : upd R.key l false b = true := hb
      rw [upd] at hb
      split at hb
      · cases hb
      · rename_i he
        obtain ⟨h5, h6, v, t, rfl⟩ := h.mine h0 b hb
        refine ⟨h5, fun hm => (List.mem_append.mp hm).elim h6 fun hm => ?_, v, t ++ [.back l], rfl⟩
        cases List.mem_singleton.mp hm
        exact he rfl
    | _ => exact h.on h1 rfl (fun _ => id) (one nofun)

/-- A step of the lines keeps what the registers say of the places. -/
theorem Cast.Keyed.step {d : Option Deed} (N : Z.Racked) (G : Z.Gives) (hc : Z.mem c) (h : Z.Keyed c x u.regs)
    (hf : Obeys (Spot (Z.regs c) (Z.tree c)) u.rest x u.regs u.now) (hs : u.Step d v) :
    Z.Keyed c (x ++ exOf d) v.regs := by
  have nil : x ++ exOf none = x := List.append_nil x
  cases hs with
  | load h1 h2 => exact h.act N G hc hf.here (.load h1 h2)
  | store h1 h2 => exact h.act N G hc hf.here (.store h1 h2)
  | room h1 _ _ => exact h.act N G hc hf.here (.granted h1)
  | noRoom h1 => exact h.act N G hc hf.here (.refused h1)
  | drop h1 => exact h.act N G hc hf.here (.free h1)
  | send h1 => exact h.act N G hc hf.here (.send h1)
  | ask => exact h.act N G hc hf.here .ask
  | take h1 => exact h.act N G hc hf.here (.take h1)
  | present => exact h.act N G hc hf.here .present
  | payload => exact h.act N G hc hf.here .payload
  | held h1 => exact h.act N G hc hf.here (.assert h1)
  | set => rw [nil]; exact h.set _ _
  | _ => rw [nil]; exact h

end Gabbro.Core.Lang.M0a.OnS
