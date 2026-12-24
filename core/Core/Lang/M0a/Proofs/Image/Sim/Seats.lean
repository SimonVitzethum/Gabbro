module

public import Core.Lang.M0a.Proofs.Image.Sim.Moves
public import Core.Lang.M0a.Proofs.Place.Closed

/-
  Where the registers of the text are kept, and the instructions that read and write them there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core

variable {I : Img} {T : Mid → Due → Pt → Prop} {u : Mid} {p q : Pt} {t r r' v : Nat}

/-- What register `r` of the text holds. -/
def seat (p : Pt) (r : Nat) : Nat :=
  match cellOf r with
  | .reg g => p.reg g
  | .slot i => S.wordOf p.view (p.reg .rbp / 8 + i)

/-- `v` is put into register `r` of the text. -/
def Pt.put (p : Pt) (r v : Nat) : Pt :=
  match cellOf r with
  | .reg g => p.set g v
  | .slot i => { p with view := S.storeWord p.view (p.reg .rbp / 8 + i) v }

/-- The registers free between two forms. -/
def scratch : S.GReg → Bool
  | .rax | .rcx | .rdx | .rsi | .rdi | .r11 => true
  | _ => false

/-- The registers that never change behind the first instructions, and private memory within reach. -/
structure Fixed (I : Img) (p : Pt) : Prop where
  base : p.reg .rbp = 8 * I.base
  zero8 : p.reg .r8 = 0
  zero9 : p.reg .r9 = 0
  zero10 : p.reg .r10 = 0
  small : I.base + I.own ≤ I.top ∧ I.top ≤ mapWords

/-- The register of the text has a place. -/
def Placed (I : Img) (r : Nat) : Prop := ∀ i, cellOf r = .slot i → i < I.own

/-- What the instructions between two forms leave alone: every register but the free ones, and every word but the
    private ones from the `t`-th on. -/
structure Frame (I : Img) (t : Nat) (p q : Pt) : Prop where
  reg : ∀ g, scratch g = false → q.reg g = p.reg g
  word : ∀ l, l < p.reg .rbp / 8 + t ∨ I.base + I.own ≤ l → S.wordOf q.view l = S.wordOf p.view l
  mapped : q.mapped = p.mapped

theorem Frame.refl (I : Img) (t : Nat) (p : Pt) : Frame I t p p := ⟨fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem Frame.trans {s : Pt} (h : Frame I t p q) (h' : Frame I t q s) : Frame I t p s :=
  ⟨fun g hg => (h'.reg g hg).trans (h.reg g hg), fun l hl => (h'.word l (by rw [h.reg _ rfl]; exact hl)).trans
      (h.word l hl),
    h'.mapped.trans h.mapped⟩

theorem Frame.mono {t' : Nat} (h : Frame I t' p q) (ht : t ≤ t') : Frame I t p q :=
  ⟨h.reg, fun l hl => h.word l (hl.imp (fun hl => Nat.lt_of_lt_of_le hl (Nat.add_le_add_left ht _)) id), h.mapped⟩

/-- Nothing but free registers and flags changed. -/
theorem Frame.of (h1 : ∀ g, scratch g = false → q.reg g = p.reg g) (h2 : q.view = p.view) (h3 : q.mapped = p.mapped) :
    Frame I t p q := ⟨h1, fun _ _ => by rw [h2], h3⟩

theorem frame_set {g : S.GReg} (hg : scratch g = true) (v : Nat) : Frame I t p (p.set g v) :=
  .of (fun h hh => if_neg fun he => by rw [he, hg] at hh; cases hh) rfl rfl

theorem Fixed.frame (h : Fixed I p) (hf : Frame I t p q) : Fixed I q :=
  ⟨(hf.reg _ rfl).trans h.base, (hf.reg _ rfl).trans h.zero8, (hf.reg _ rfl).trans h.zero9,
    (hf.reg _ rfl).trans h.zero10, h.small⟩

theorem cellOf_reg {g : S.GReg} (h : cellOf r = .reg g) :
    scratch g = false ∧ g ≠ .rbp ∧ g ≠ .r8 ∧ g ≠ .r9 ∧ g ≠ .r10 := by
  rcases r with _ | _ | _ | _ | _ | r <;> cases h <;> exact ⟨rfl, nofun, nofun, nofun, nofun⟩

/-- Each register of the text has a place of its own. -/
theorem cellOf_inj (h : cellOf r = cellOf r') : r = r' := by
  rcases r with _ | _ | _ | _ | _ | r <;> rcases r' with _ | _ | _ | _ | _ | r' <;> cases h <;> rfl

theorem Frame.seat (hf : Frame I t p q) (hr : ∀ i, cellOf r = .slot i → i < t) : seat q r = seat p r := by
  rw [OnS.seat, OnS.seat]
  cases h : cellOf r with
  | reg g => exact hf.reg g (cellOf_reg h).1
  | slot i =>
    show S.wordOf q.view (q.reg .rbp / 8 + i) = _
    rw [hf.reg _ rfl]
    exact hf.word _ (.inl (Nat.add_lt_add_left (hr i h) _))

theorem seat_put (hv : v < 2 ^ 64) : seat (p.put r v) r = v := by
  rw [seat, Pt.put]
  cases cellOf r with
  | reg g => exact (if_pos rfl).trans (Nat.mod_eq_of_lt hv)
  | slot i => exact S.wordOf_store hv

theorem seat_other (h : r' ≠ r) : seat (p.put r v) r' = seat p r' := by
  rw [seat, seat, Pt.put]
  cases h1 : cellOf r with
  | reg g =>
    cases h2 : cellOf r' with
    | reg g' => exact if_neg fun he => h (cellOf_inj (by rw [h1, h2, he]))
    | slot i =>
      show S.wordOf p.view ((if S.GReg.rbp = g then S.word v else p.reg .rbp) / 8 + i) = _
      rw [if_neg (cellOf_reg h1).2.1.symm]
  | slot i =>
    cases h2 : cellOf r' with
    | reg g => rfl
    | slot j => exact S.wordOf_other fun he => h (cellOf_inj (by rw [h1, h2, Nat.add_left_cancel he]))

/-- The first word of private memory. -/
theorem Fixed.first (h : Fixed I p) : p.reg .rbp / 8 = I.base := by
  rw [h.base]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos 7)

theorem Fixed.put (h : Fixed I p) (r v : Nat) : Fixed I (p.put r v) := by
  rw [Pt.put]
  cases h1 : cellOf r with
  | reg g =>
    obtain ⟨_, h2, h3, h4, h5⟩ := cellOf_reg h1
    exact ⟨(if_neg h2.symm).trans h.base, (if_neg h3.symm).trans h.zero8, (if_neg h4.symm).trans h.zero9,
      (if_neg h5.symm).trans h.zero10, h.small⟩
  | slot i => exact ⟨h.base, h.zero8, h.zero9, h.zero10, h.small⟩

/-- The words of the rooms stay where a register of the text is written. -/
theorem word_put (h : Fixed I p) (hr : Placed I r) {l : Nat} (hl : l < I.base ∨ I.base + I.own ≤ l) :
    S.wordOf (p.put r v).view l = S.wordOf p.view l := by
  rw [Pt.put]
  cases h1 : cellOf r with
  | reg g => rfl
  | slot i =>
    refine S.wordOf_other fun he => ?_
    rw [he, h.first] at hl
    exact hl.elim (Nat.not_lt.mpr (Nat.le_add_right _ _)) (Nat.not_le.mpr (Nat.add_lt_add_left (hr i h1) _))

theorem put_reg {g : S.GReg} (hg : scratch g = true) : (p.put r v).reg g = p.reg g := by
  rw [Pt.put]
  cases h1 : cellOf r with
  | reg h => exact if_neg fun he => by rw [he, (cellOf_reg h1).1] at hg; cases hg
  | slot i => rfl

theorem put_mapped : (p.put r v).mapped = p.mapped := by rw [Pt.put]; split <;> rfl
theorem put_rip : (p.put r v).rip = p.rip := by rw [Pt.put]; split <;> rfl

theorem slot_addr (h : Fixed I p) {i : Nat} (hi : i < I.own) : p.addr (slotMem i) = 8 * (I.base + i) := by
  show S.word (p.reg .rbp + 8 * i) = _
  rw [h.base, ← Nat.mul_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _)
    (Nat.le_trans h.small.1 h.small.2)) (Nat.succ_pos 7)) (Nat.le_of_ble_eq_true rfl))

theorem slot_reaches (h : Fixed I p) {i : Nat} (hi : i < I.own) : Reaches I u .no (p.addr (slotMem i)) :=
  ⟨rfl, .inl ⟨_, slot_addr h hi, _, List.mem_cons_self, Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩⟩

/-- A register of the text into a register of the machine. -/
theorem get_leads {g : S.GReg} (h : Fixed I p) (hr : Placed I r) (hc : I.code p.rip = some (getI g r, none))
    (hl : Leads I T u .no (p.set g (seat p r)).next) : Leads I T u .no p := by
  rw [getI] at hc
  rw [seat] at hl
  cases h1 : cellOf r with
  | reg g' =>
    rw [h1] at hc hl
    exact .take (.go hc rfl trivial fun _ => hl)
  | slot i =>
    rw [h1] at hc hl
    refine .take (.go hc rfl (slot_reaches h (hr i h1)) fun _ => ?_)
    show Leads I T u .no (p.set g (S.read64 p.view (p.addr (slotMem i)))).next
    rw [slot_addr h (hr i h1)]
    rw [show p.reg .rbp / 8 = I.base from h.first] at hl
    exact hl

/-- A register of the machine into a register of the text. -/
theorem put_leads {g : S.GReg} (h : Fixed I p) (hr : Placed I r) (hc : I.code p.rip = some (putI r g, none))
    (hl : Leads I T u .no (p.put r (p.reg g)).next) : Leads I T u .no p := by
  rw [putI] at hc
  rw [Pt.put] at hl
  cases h1 : cellOf r with
  | reg g' =>
    rw [h1] at hc hl
    exact .take (.go hc rfl trivial fun _ => hl)
  | slot i =>
    rw [h1] at hc hl
    refine .take (.go hc rfl (slot_reaches h (hr i h1)) fun _ => ?_)
    show Leads I T u .no { p.next with view := S.Pending.apply ⟨p.addr (slotMem i), S.bytesOf (p.reg g)⟩ p.view }
    rw [slot_addr h (hr i h1)]
    rw [show p.reg .rbp / 8 = I.base from h.first] at hl
    exact hl

end Gabbro.Core.Lang.M0a.OnS
