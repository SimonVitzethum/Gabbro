module

public import Core.Lang.M0a.Image.Shape
public import Core.Lang.M0a.Proofs.B.Spot

/-
  The lines of a tree one after the other: a state holds the line it comes to and what stands behind the blocks it is
  in, the registers of the text, and the rooms the program has with their places. Both machines follow these steps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.Ref

/-- A program between two lines: the registers, the place of the room of each handle, the rooms not given back (place
    and size in words), the lines from here to the end of the block, and those behind the blocks around it. -/
structure Mid where
  regs : Regs
  base : Nat → Nat
  rooms : List (Nat × Nat)
  now : KCode
  rest : List KCode
  over : Bool := false

/-- What a line does that the machines show. -/
inductive Deed where
  | room (b n : Nat)
  | noRoom (n : Nat)
  | drop (b n : Nat)
  | send (c v : Nat)
  | ask (q : Nat)
  | look (q : Nat) (w : Option Nat)
  | held

/-- Two rooms without a common word. -/
def Off (c d : Nat × Nat) : Prop := c.1 + c.2 ≤ d.1 ∨ d.1 + d.2 ≤ c.1

/-- The first word of private memory. -/
def ownWord : Nat := 2 ^ 29

/-- The contract maps `n` words at word `b`. -/
def Maps (b n : Nat) : Prop := ownWord ≤ b ∧ b % 512 = 0 ∧ b + n ≤ mapWords

/-- One line, or the step from the end of a block to what stands behind it. -/
inductive Mid.Step : Mid → Option Deed → Mid → Prop where
  | pop {R B L k K} : Mid.Step ⟨R, B, L, .done, k :: K, false⟩ none ⟨R, B, L, k, K, false⟩
  | set {R B L r e k K} : Mid.Step ⟨R, B, L, .set r e k, K, false⟩ none ⟨R.set r (e.val R), B, L, k, K, false⟩
  | load {R B L x a i k K w} {ws : List Nat} : R.arr a = some ws → ws[R.num i]? = some w →
      Mid.Step ⟨R, B, L, .atom (.load x a i) k, K, false⟩ none ⟨R.set x w, B, L, k, K, false⟩
  | store {R B L a i v k K} {ws : List Nat} : R.arr a = some ws → R.num i < ws.length →
      Mid.Step ⟨R, B, L, .atom (.store a i v) k, K, false⟩ none
        ⟨R.setArr a (some (ws.set (R.num i) (R.num v))), B, L, k, K, false⟩
  | room {R B L a s w k K b} : R.num w ≠ 0 → (∀ c ∈ L, Off (b, R.num w) c) → Maps b (R.num w) →
      Mid.Step ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ (some (.room b (R.num w)))
        ⟨(R.setArr a (some (List.replicate (R.num w) 0))).set s 1, upd B a b, (b, R.num w) :: L, k, K, false⟩
  | noRoom {R B L a s w k K} : R.num w ≠ 0 →
      Mid.Step ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ (some (.noRoom (R.num w)))
        ⟨(R.setArr a none).set s 0, B, L, k, K, false⟩
  | drop {R B L a k K} {ws : List Nat} : R.arr a = some ws →
      Mid.Step ⟨R, B, L, .atom (.free a) k, K, false⟩ (some (.drop (B a) ws.length))
        ⟨R.setArr a none, B, L.erase (B a, ws.length), k, K, false⟩
  | send {R B L z v c k K} : R.num z = c →
      Mid.Step ⟨R, B, L, .atom (.send z v c) k, K, false⟩ (some (.send c (R.num v))) ⟨R, B, L, k, K, false⟩
  | ask {R B L z k K} :
      Mid.Step ⟨R, B, L, .atom (.ask z) k, K, false⟩ (some (.ask (R.num z))) ⟨R, B, L, k, K, false⟩
  | take {R B L m p k K} {w : Option Nat} : (∀ x ∈ w, x < wordBound) →
      Mid.Step ⟨R, B, L, .atom (.take m p) k, K, false⟩ (some (.look (R.num p) w)) ⟨R.setMsg m w, B, L, k, K, false⟩
  | present {R B L h m k K} : Mid.Step ⟨R, B, L, .atom (.present h m) k, K, false⟩ none
      ⟨R.set h (if (R.msg m).isSome then 1 else 0), B, L, k, K, false⟩
  | payload {R B L x m k K} : Mid.Step ⟨R, B, L, .atom (.payload x m) k, K, false⟩ none
      ⟨R.set x ((R.msg m).getD 0), B, L, k, K, false⟩
  | held {R B L r k K} : R.num r ≠ 0 →
      Mid.Step ⟨R, B, L, .atom (.assert r) k, K, false⟩ (some .held) ⟨R, B, L, k, K, false⟩
  | stop {R B L k K} : Mid.Step ⟨R, B, L, .atom .stop k, K, false⟩ none ⟨R, B, L, k, K, true⟩
  | skip {R B L r x k K} : R.num r = 0 → Mid.Step ⟨R, B, L, .cond r x k, K, false⟩ none ⟨R, B, L, k, K, false⟩
  | enter {R B L r x k K} : R.num r ≠ 0 → Mid.Step ⟨R, B, L, .cond r x k, K, false⟩ none ⟨R, B, L, x, k :: K, false⟩
  | other {R B L r x e k K} : R.num r = 0 →
      Mid.Step ⟨R, B, L, .alt r x e k, K, false⟩ none ⟨R, B, L, e, k :: K, false⟩
  | one {R B L r x e k K} : R.num r ≠ 0 →
      Mid.Step ⟨R, B, L, .alt r x e k, K, false⟩ none ⟨R, B, L, x, k :: K, false⟩
  | leave {R B L r x k K} : R.num r = 0 → Mid.Step ⟨R, B, L, .loop r x k, K, false⟩ none ⟨R, B, L, k, K, false⟩
  | again {R B L r x k K} : R.num r ≠ 0 →
      Mid.Step ⟨R, B, L, .loop r x k, K, false⟩ none ⟨R, B, L, x, .loop r x k :: K, false⟩

/-- `G` holds at every line a run of the lines `k` and of those behind them comes to. -/
def FineOn (G : Atom → Regs → Prop) : List KCode → Regs → KCode → Prop
  | [], R, k => Fine G (fun _ => True) R k
  | m :: K, R, k => Fine G (fun S => FineOn G K S m) R k

variable {G : Atom → Regs → Prop} {E : Regs → Prop}

theorem FineOn.one {R : Regs} {k : KCode} {K : List KCode} (h : FineOn G K R k) : ∃ E, Fine G E R k := by
  cases K <;> exact ⟨_, h⟩

/-- The line the program comes to. -/
theorem FineOn.here {R : Regs} {a : Atom} {k : KCode} {K : List KCode} (h : FineOn G K R (.atom a k)) : G a R :=
  let ⟨_, h⟩ := h.one
  h.at_ (.here _ _ _)

/-- Lines before the rest of a block. -/
theorem FineOn.past {R S : Regs} {k m : KCode} {K : List KCode} (h : FineOn G K R m)
    (hf : ∀ E, Fine G E R m → Fine G E S k) : FineOn G K S k := by
  cases K <;> exact hf _ h

/-- A block and the lines behind it. -/
theorem FineOn.into {R : Regs} {x k m : KCode} {K : List KCode} (h : FineOn G K R m)
    (hf : ∀ E, Fine G E R m → Fine G (fun S => Fine G E S k) R x) : FineOn G (k :: K) R x := by
  cases K <;> exact hf _ h

/-- What holds of the lines before a step holds of those after it. -/
theorem Mid.Step.fine {u v : Mid} {d : Option Deed} (h : u.Step d v) (hf : FineOn G u.rest u.regs u.now) :
    v.over = false → FineOn G v.rest v.regs v.now := by
  have act : ∀ {R S : Regs} {a : Atom} {k : KCode} {K : List KCode} {ev : List Exchange}, a.Does R ev S →
      FineOn G K R (.atom a k) → FineOn G K S k := fun hd h =>
    h.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩
  intro hv
  cases h with
  | pop => exact Fine.fin hf (.done _)
  | set => exact hf.past fun _ h => ⟨fun hl => h.at_ (.set hl), fun hl => h.fin (.set hl)⟩
  | load h1 h2 => exact act (.load h1 h2) hf
  | store h1 h2 => exact act (.store h1 h2) hf
  | room h1 _ _ => exact act (.granted h1) hf
  | noRoom h1 => exact act (.refused h1) hf
  | drop h1 => exact act (.free h1) hf
  | send h1 => exact act (.send h1) hf
  | ask => exact act .ask hf
  | take h1 => exact act (.take h1) hf
  | present => exact act .present hf
  | payload => exact act .payload hf
  | held h1 => exact act (.assert h1) hf
  | stop => cases hv
  | skip h =>
    exact hf.past fun _ hf => ⟨fun hl => hf.at_ (.condPast (tr := []) (by rw [if_pos h]; exact .done _) hl),
      fun hl => hf.fin (.cond (tr := []) (by rw [if_pos h]; exact .done _) hl)⟩
  | enter h =>
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.condIn (by rw [if_neg h]; exact hl)),
      fun h1 => ⟨fun hl => hf.at_ (.condPast (by rw [if_neg h]; exact h1) hl),
        fun hl => hf.fin (.cond (by rw [if_neg h]; exact h1) hl)⟩⟩
  | other h =>
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.altIn (by rw [if_pos h]; exact hl)),
      fun h1 => ⟨fun hl => hf.at_ (.altPast (by rw [if_pos h]; exact h1) hl),
        fun hl => hf.fin (.alt (by rw [if_pos h]; exact h1) hl)⟩⟩
  | one h =>
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.altIn (by rw [if_neg h]; exact hl)),
      fun h1 => ⟨fun hl => hf.at_ (.altPast (by rw [if_neg h]; exact h1) hl),
        fun hl => hf.fin (.alt (by rw [if_neg h]; exact h1) hl)⟩⟩
  | leave h => exact hf.past fun _ hf => ⟨fun hl => hf.at_ (.loopPast h hl), fun hl => hf.fin (.loopEnd h hl)⟩
  | again h =>
    exact hf.into fun _ hf => ⟨fun hl => hf.at_ (.loopIn h hl), fun h1 => ⟨fun hl => hf.at_ (.loopPass h h1 hl),
      fun hl => hf.fin (.loopPass h h1 hl)⟩⟩

end Gabbro.Core.Lang.M0a.OnS
