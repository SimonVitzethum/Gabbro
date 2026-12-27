module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Meet

/-
  Whether a lane fits an image is a computation over its code (`Lane.test`, `Lane.Fit.of_test`), and so is where its
  calls stand (`Lane.callTest`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The store sets the byte `b` to `2`. -/
def lightsTest (p : S.Pending) (b : Nat) : Bool :=
  p.addr.ble b && (b.blt (p.addr + p.bytes.length) && (p.bytes.getD (b - p.addr) 0 % 256).beq 2)

/-- The store touches none of the `n` bytes from `b` on. -/
def awayTest (p : S.Pending) (b n : Nat) : Bool := (p.addr + p.bytes.length).ble b || (b + n).ble p.addr

/-- The store at instruction `a`, if one stands there. -/
def Lane.storeTest (L : Lane) (a : Nat) : Bool := match L.code[a]?, L.know a with
  | some (.store o r), some K => match regWord K.regs o.base, regWord K.regs r with
    | some v, some w =>
      let p : S.Pending := ⟨S.word (v + o.disp), S.bytesOf w⟩
      (lightsTest p L.own || !a.beq L.hot && awayTest p L.own 1) && awayTest p L.aim 8
    | _, _ => false
  | _, _ => true

/-- The loads of the code stand at `look`. -/
def Lane.loadTest (L : Lane) (a : Nat) : Bool := match L.code[a]? with
  | some (.load _ _) => a.beq L.look
  | _ => true

def isStore : Option S.SInstr → Bool
  | some (.store _ _) => true
  | _ => false

def isCall : Option S.SInstr → Bool
  | some .syscall => true
  | _ => false

/-- Before its end the lane calls at `c` alone, if anywhere. -/
def Lane.callTest (L : Lane) (c : Option Nat) : Bool :=
  (List.range L.last).all fun a => !isCall L.code[a]? || c == some a

/-- What is known at the end of the lane, and the call it ends with. -/
def Lane.endTest (L : Lane) : Bool := match L.know L.last with
  | some K => regWord K.regs .rax == some 4
  | none => false

def Lane.test (L : Lane) : Bool :=
  L.endTest && L.last.ble L.code.length && (List.range L.last).all L.storeTest &&
    (List.range L.code.length).all L.loadTest && (L.hot.blt L.dry && L.dry.blt L.look && L.look.blt L.last) &&
    (isStore L.code[L.hot]? && isStore L.code[L.dry]?) && isCall L.code[L.last]? && !L.aim.beq 0

theorem lights_of {p : S.Pending} {b : Nat} (h : lightsTest p b = true) : Lights p b := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
  exact fun m => (if_pos ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩).trans (Nat.eq_of_beq_eq_true h3)

theorem away_of {p : S.Pending} {b n x : Nat} (h : awayTest p b n = true) (hx : x < n) : ¬ OnS.Covers p (b + x) := by
  rintro ⟨h1, h2⟩
  rcases Bool.or_eq_true_iff.mp h with h | h
  · have := Nat.le_of_ble_eq_true h
    omega
  · have := Nat.le_of_ble_eq_true h
    omega

theorem store_of {o : Option S.SInstr} (h : isStore o = true) : ∃ a r, o = some (S.SInstr.store a r) := by
  unfold isStore at h
  split at h
  · exact ⟨_, _, rfl⟩
  · cases h

theorem call_of {o : Option S.SInstr} (h : isCall o = true) : o = some .syscall := by
  unfold isCall at h
  split at h
  · rfl
  · cases h

theorem Lane.calls_of {L : Lane} {c : Option Nat} (h : L.callTest c = true) {a : Nat} (ha : a < L.last)
    (hs : L.code[a]? = some .syscall) : c = some a := by
  have h := List.all_eq_true.mp h a (List.mem_range.mpr ha)
  rw [hs] at h
  exact beq_iff_eq.mp h

theorem Lane.Fit.of_test {L : Lane} {img : S.SImage} (h : L.test = true)
    (hc : ∀ a i, L.code[a]? = some i → img.code (L.base + a) = some i) : L.Fit img := by
  obtain ⟨h, h8⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h5, h53⟩ := Bool.and_eq_true_iff.mp h5
  obtain ⟨h51, h52⟩ := Bool.and_eq_true_iff.mp h5
  have h2 := Nat.le_of_ble_eq_true h2
  have he : ∃ K, L.know L.last = some K ∧ regWord K.regs .rax = some 4 := by
    unfold Lane.endTest at h1
    split at h1
    · exact ⟨_, ‹_›, beq_iff_eq.mp h1⟩
    · cases h1
  refine ⟨hc, fun a ha => ?_, fun a o r K ha hs hk => ?_,
    ⟨Nat.le_of_ble_eq_true h51, Nat.le_of_ble_eq_true h52, Nat.le_of_ble_eq_true h53⟩,
    store_of (Bool.and_eq_true_iff.mp h6).1, store_of (Bool.and_eq_true_iff.mp h6).2, fun a d o hl => ?_,
    ⟨call_of h7, he⟩, fun h0 => ?_⟩
  · obtain ⟨K, hK, -⟩ := he
    exact Lore.after_some (show (L.know L.last).isSome = true by rw [hK]; rfl) ha h2
  · have h := List.all_eq_true.mp h3 a (List.mem_range.mpr ha)
    unfold Lane.storeTest at h
    rw [hs, hk] at h
    dsimp only at h
    split at h
    · rename_i v w hv hw
      obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨v, w, hv, hw, ⟨?_, fun x hx => away_of h' hx⟩, ?_⟩
      · rcases Bool.or_eq_true_iff.mp h with h | h
        · exact .inl (lights_of h)
        · exact .inr (away_of (x := 0) (Bool.and_eq_true_iff.mp h).2 Nat.one_pos)
      · rintro rfl
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact lights_of h
        · have h := (Bool.and_eq_true_iff.mp h).1
          rw [Nat.beq_refl] at h
          cases h
    · cases h
  · have h := List.all_eq_true.mp h4 a (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hl).1)
    unfold Lane.loadTest at h
    rw [hl] at h
    exact Nat.eq_of_beq_eq_true h
  · rw [h0] at h8
    cases h8

end Gabbro.Core.Lang.M0a
