module

public import Core.Lang.M0a.Proofs.Image.Sim.Eval
public import Core.Lang.M0a.Proofs.Image.Sim.Roles

/-
  What the thread holds of the registers and rooms of a program between two lines, and that each change of a register
  or a word keeps it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- How the image `I` keeps the registers of the text: how many there are, their roles, the first word of private
    memory for expressions, and how deep these are. -/
structure Plan (I : Img) where
  regs : Nat
  role : Nat → Role
  tmp : Nat
  deep : Nat
  fits : ∀ r, r < regs → ∀ i, cellOf r = .slot i → i < tmp
  room : tmp + deep ≤ I.own
  waits : ∀ r, r < regs → role r = .loose → I.waits ∧ 3 ≤ deep
  cells : ∀ a c, I.cell a = some c → role a ≠ .hand ∧ ownWord ≤ c ∧ c < I.top ∧ (c < I.base ∨ I.base + I.own ≤ c)
  split : ∀ a b c, I.cell a = some c → I.cell b = some c → a = b

variable {I : Img} {P : Plan I}

/-- Register `r` has the role `ρ`. -/
def Plan.Is (P : Plan I) (r : Nat) (ρ : Role) : Prop := r < P.regs ∧ P.role r = ρ ∧ (ρ = .hand → I.size r + 1 = r)

/-- What holds of the expressions of the text. -/
def Plan.Reads (P : Plan I) (e : KExpr) : Prop := (∀ r ∈ e.regs, P.Is r .num) ∧ e.depth ≤ P.deep

/-- The room of the living handle `a` with the words `ws`. -/
structure Cell (P : Plan I) (B : Nat → Nat) (L : List (Nat × Nat)) (p : Pt) (a : Nat) (ws : List Nat) : Prop where
  is : P.Is a .hand
  size : P.Is (I.size a) .size
  at_ : seat p a = 8 * B a
  len : seat p (I.size a) = ws.length
  room : (B a, ws.length) ∈ L
  words : ∀ i w, ws[i]? = some w → S.wordOf p.view (B a + i) = w

/-- The places of the locks the registers `R` hold: each has its word, and holds what `R` says. -/
structure Places (I : Img) (R : Regs) (p : Pt) : Prop where
  word : ∀ a ws c, R.arr a = some ws → I.cell a = some c → R.mine a ≠ none ∧ ∃ w, ws = [w] ∧ S.wordOf p.view c = w
  known : ∀ a, R.mine a ≠ none → a ≠ 0 → ∃ c, I.cell a = some c
  named : ∀ a, I.cell a ≠ none → R.arr a ≠ none → R.key a = true

/-- The thread `p` holds the registers `R`, whose handles have their rooms at `B`, and the rooms `L`. -/
structure Holds (P : Plan I) (R : Regs) (B : Nat → Nat) (L : List (Nat × Nat)) (p : Pt) : Prop where
  fixed : Fixed I p
  words : R.Words
  num : ∀ r, P.Is r .num → seat p r = R.num r
  msg : ∀ m, P.Is m .msg → seat p m = (R.msg m).getD 0
  cell : ∀ a ws, I.cell a = none → R.arr a = some ws → Cell P B L p a ws
  apart : ∀ a b ws vs, I.cell a = none → I.cell b = none → R.arr a = some ws → R.arr b = some vs → B a = B b → a = b
  live : ∀ c ∈ L, ∃ a ws, I.cell a = none ∧ R.arr a = some ws ∧ c = (B a, ws.length)
  off : L.Pairwise Off
  rooms : ∀ c ∈ L, 0 < c.2 ∧ I.top ≤ c.1 ∧ c.1 + c.2 ≤ mapWords ∧ (8 * c.1, 8 * c.2) ∈ p.mapped
  own : ownWord < I.top → ∃ n, 8 * I.top ≤ 8 * ownWord + n ∧ (8 * ownWord, n) ∈ p.mapped
  places : Places I R p

variable {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {p q : Pt} {r a m v : Nat} {ws : List Nat} {ρ : Role}

theorem Plan.Is.placed (h : P.Is r ρ) : Placed I r :=
  fun i hi => Nat.lt_of_lt_of_le (P.fits r h.1 i hi) (Nat.le_trans (Nat.le_add_right _ _) P.room)

theorem Plan.Is.ne {ρ' : Role} (h : P.Is r ρ) (h' : P.Is a ρ') (hn : ρ ≠ ρ') : r ≠ a :=
  fun he => hn (h.2.1.symm.trans (he ▸ h'.2.1))

/-- The register of a handle names no place. -/
theorem Plan.Is.bare (h : P.Is a .hand) : I.cell a = none := by
  cases hc : I.cell a with
  | none => rfl
  | some c => exact absurd h.2.1 (P.cells a c hc).1

/-- The places hold the same where their words are the same and no lock came or went. -/
theorem Places.same {V : Regs} (h : Places I R p) (hm : V.mine = R.mine)
    (ha : ∀ a ws c, I.cell a = some c → V.arr a = some ws → R.arr a = some ws)
    (hw : ∀ a ws c, I.cell a = some c → R.arr a = some ws → S.wordOf q.view c = S.wordOf p.view c)
    (hk : ∀ a, V.arr a ≠ none → R.key a = true → V.key a = true := by exact fun _ _ h => h) : Places I V q := by
  refine ⟨fun a ws c h1 h2 => ?_, fun a h1 => h.known a (hm ▸ h1), fun a h1 h2 => ?_⟩
  swap
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨ws, hs⟩ := Option.ne_none_iff_exists'.mp h2
    exact hk a h2 (h.named a h1 (by rw [ha a ws c hc hs]; exact nofun))
  obtain ⟨h3, w, h4, h5⟩ := h.word a ws c (ha a ws c h2 h1) h2
  exact ⟨hm ▸ h3, w, h4, (hw a ws c h2 (ha a ws c h2 h1)).trans h5⟩

theorem Places.word_mine (h : Places I R p) (hc : I.cell a ≠ none) (ha : R.arr a = some ws) : R.mine a ≠ none :=
  let ⟨_, hx⟩ := Option.ne_none_iff_exists'.mp hc
  (h.word a ws _ ha hx).1

/-- An expression finds its registers. -/
theorem Holds.kept (h : Holds P R B L p) {e : KExpr} (he : P.Reads e) : Kept p R P.tmp e :=
  fun r hr => ⟨P.fits r (he.1 r hr).1, h.num r (he.1 r hr)⟩

/-- A word of a room lies behind private memory. -/
theorem Holds.behind (h : Holds P R B L p) {c : Nat × Nat} (hc : c ∈ L) {l : Nat} (hl : c.1 ≤ l) :
    I.base + I.own ≤ l := Nat.le_trans h.fixed.small.1 (Nat.le_trans (h.rooms c hc).2.1 hl)

theorem Off.symm {c d : Nat × Nat} (h : Off c d) : Off d c := Or.symm h

/-- Two rooms of a list are the same or have no common word. -/
theorem off_of {c d : Nat × Nat} : ∀ {L : List (Nat × Nat)}, L.Pairwise Off → c ∈ L → d ∈ L → c ≠ d → Off c d
  | [], _, hc, _, _ => absurd hc List.not_mem_nil
  | x :: L, h, hc, hd, hn => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hc with hx | hc'
    · rcases List.mem_cons.mp hd with hy | hd'
      · exact absurd (hx.trans hy.symm) hn
      · exact hx ▸ h1 d hd'
    · rcases List.mem_cons.mp hd with hy | hd'
      · exact hy ▸ (h1 c hc').symm
      · exact off_of h2 hc' hd' hn

theorem Holds.others (h : Holds P R B L p) {c d : Nat × Nat} (hc : c ∈ L) (hd : d ∈ L) (hn : c ≠ d) : Off c d :=
  off_of h.off hc hd hn

/-- Free registers, flags and the words of an expression do not matter. -/
theorem Holds.frame (h : Holds P R B L p) (hf : Frame I P.tmp p q) : Holds P R B L q := by
  have hs : ∀ {r ρ}, P.Is r ρ → seat q r = seat p r := fun hr => hf.seat (P.fits _ hr.1)
  refine ⟨h.fixed.frame hf, h.words, fun r hr => (hs hr).trans (h.num r hr), fun m hm => (hs hm).trans (h.msg m hm),
    fun a ws hb ha => ?_, h.apart, h.live, h.off, fun c hc => ?_, fun hn => ?_, h.places.same rfl (fun _ _ _ _ => id)
      fun a ws c h1 _ => hf.word _ ((P.cells a c h1).2.2.2.imp (fun h2 => ?_) id)⟩
  · have hc := h.cell a ws hb ha
    refine ⟨hc.is, hc.size, (hs hc.is).trans hc.at_, (hs hc.size).trans hc.len, hc.room, fun i w hi => ?_⟩
    rw [hf.word _ (.inr (h.behind hc.room (Nat.le_add_right _ _)))]
    exact hc.words i w hi
  · rw [hf.mapped]; exact h.rooms c hc
  · rw [hf.mapped]; exact h.own hn
  · rw [h.fixed.first]; exact Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)

/-- Another instruction address. -/
theorem frame_next {t : Nat} : Frame I t p p.next := .of (fun _ _ => rfl) rfl rfl

/-- A register of the text that is no part of a living array gets a value. -/
theorem Holds.put (h : Holds P R B L p) {S : Regs} (hr : P.Is r ρ) (hv : v < 2 ^ 64) (hS : S.Words) (ha : S.arr = R.arr)
    (hi : S.mine = R.mine) (hn : ∀ x, P.Is x .num → S.num x = if x = r then v else R.num x)
    (hm : ∀ x, P.Is x .msg → (S.msg x).getD 0 = if x = r then v else (R.msg x).getD 0)
    (hc : ∀ a ws, I.cell a = none → R.arr a = some ws → a ≠ r ∧ I.size a ≠ r) (hk : S.key = R.key := by rfl) :
    Holds P S B L (p.put r v) := by
  have hs : ∀ x, seat (p.put r v) x = if x = r then v else seat p x := fun x => by
    split
    · rename_i he; rw [he]; exact seat_put hv
    · rename_i he; exact seat_other he
  refine ⟨h.fixed.put r v, hS, fun x hx => ?_, fun x hx => ?_, fun a ws hb hw => ?_, ?_, ?_, h.off, fun c hc => ?_,
    fun hn => ?_, h.places.same hi (fun a ws c _ h1 => ha ▸ h1) (fun a ws c h1 _ =>
      word_put h.fixed hr.placed (P.cells a c h1).2.2.2) fun a _ h1 => hk ▸ h1⟩
  · rw [hs, hn x hx, h.num x hx]
  · rw [hs, hm x hx, h.msg x hx]
  · rw [ha] at hw
    have hl := h.cell a ws hb hw
    obtain ⟨h1, h2⟩ := hc a ws hb hw
    refine ⟨hl.is, hl.size, ?_, ?_, hl.room, fun i w hi => ?_⟩
    · rw [hs, if_neg h1]; exact hl.at_
    · rw [hs, if_neg h2]; exact hl.len
    · rw [word_put h.fixed hr.placed (.inr (h.behind hl.room (Nat.le_add_right _ _)))]
      exact hl.words i w hi
  · rw [ha]; exact h.apart
  · rw [ha]; exact h.live
  · rw [put_mapped]; exact h.rooms c hc
  · rw [put_mapped]; exact h.own hn

theorem Holds.setNum (h : Holds P R B L p) (hr : P.Is r .num) (hv : v < 2 ^ 64) :
    Holds P (R.set r v) B L (p.put r v) :=
  h.put hr hv (h.words.set r v) rfl rfl (fun x _ => by
    by_cases hx : x = r
    · rw [if_pos hx, hx]; exact set_val r hv
    · rw [if_neg hx]; exact set_num_ne R v hx) (fun x hx => (if_neg (hx.ne hr nofun)).symm)
    fun a ws hb ha => ⟨(h.cell a ws hb ha).is.ne hr nofun, (h.cell a ws hb ha).size.ne hr nofun⟩

/-- The size of a cell that is not there yet. -/
theorem Holds.setSize (h : Holds P R B L p) (hr : P.Is r .size) (hv : v < 2 ^ 64) (ha : R.arr (r + 1) = none) :
    Holds P (R.set r v) B L (p.put r v) :=
  h.put hr hv (h.words.set r v) rfl rfl
    (fun x hx => (set_num_ne R v (hx.ne hr nofun)).trans (if_neg (hx.ne hr nofun)).symm)
    (fun x hx => (if_neg (hx.ne hr nofun)).symm) fun a ws hb hw => by
      have hc := h.cell a ws hb hw
      refine ⟨hc.is.ne hr nofun, fun he => ?_⟩
      rw [← he, hc.is.2.2 rfl, hw] at ha
      cases ha

/-- A loose register may hold any word. -/
theorem Holds.setLoose (h : Holds P R B L p) (hr : P.Is r .loose) (hv : v < 2 ^ 64) {S : Regs} (hS : S.Words)
    (ha : S.arr = R.arr) (hi : S.mine = R.mine) (hn : ∀ x, x ≠ r → S.num x = R.num x)
    (hm : ∀ x, x ≠ r → S.msg x = R.msg x) (hk : S.key = R.key := by rfl) : Holds P S B L (p.put r v) :=
  h.put hr hv hS ha hi (fun x hx => (hn x (hx.ne hr nofun)).trans (if_neg (hx.ne hr nofun)).symm)
    (fun x hx => (congrArg (·.getD 0) (hm x (hx.ne hr nofun))).trans (if_neg (hx.ne hr nofun)).symm)
    (fun a ws hb hw => ⟨(h.cell a ws hb hw).is.ne hr nofun, (h.cell a ws hb hw).size.ne hr nofun⟩) hk

theorem Holds.setMsg (h : Holds P R B L p) (hr : P.Is m .msg) {w : Option Nat} (hw : ∀ x ∈ w, x < wordBound) :
    Holds P (R.setMsg m w) B L (p.put m (w.getD 0)) := by
  have hv : w.getD 0 < 2 ^ 64 := by
    cases w with
    | none => exact Nat.two_pow_pos 64
    | some x => exact hw x rfl
  refine h.put hr hv (h.words.setMsg m hw) rfl rfl (fun x hx => (if_neg (hx.ne hr nofun)).symm) (fun x _ => ?_)
    fun a ws hb ha => ⟨(h.cell a ws hb ha).is.ne hr nofun, (h.cell a ws hb ha).size.ne hr nofun⟩
  show (if x = m then w else R.msg x).getD 0 = _
  by_cases hx : x = m
  · rw [if_pos hx, if_pos hx]
  · rw [if_neg hx, if_neg hx]

/-- Registers that differ in what they know of the locks alone. -/
theorem Holds.regs (h : Holds P R B L p) {S : Regs} (hS : S.Words) (hn : S.num = R.num) (hm : S.msg = R.msg)
    (ha : S.arr = R.arr) (hi : S.mine = R.mine) (hk : ∀ a, S.arr a ≠ none → R.key a = true → S.key a = true) :
    Holds P S B L p :=
  ⟨h.fixed, hS, fun r hr => by rw [hn]; exact h.num r hr, fun m hr => by rw [hm]; exact h.msg m hr,
    fun a ws hb hw => h.cell a ws hb (ha ▸ hw), fun a b ws vs h1 h2 h3 h4 => h.apart a b ws vs h1 h2 (ha ▸ h3)
        (ha ▸ h4),
    fun c hc => by rw [ha]; exact h.live c hc, h.off, h.rooms, h.own,
    h.places.same hi (fun _ _ _ _ h1 => ha ▸ h1) (fun _ _ _ _ _ => rfl) hk⟩

end Gabbro.Core.Lang.M0a.OnS
