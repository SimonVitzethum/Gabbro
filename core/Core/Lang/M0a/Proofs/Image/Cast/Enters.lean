module

public import Core.Lang.M0a.Proofs.Image.Cast.Takes
public import Core.Lang.M0a.Proofs.Image.Several.Text.Open

/-
  A context begins (`Cast.Ok.enters`): a thread at the first instruction of a context, which has the private memory of
  the context and the words of its locks and stands in no queue, puts the addresses of its nodes there and is on the way
  to its first line. And what context 0 keeps for one context is apart from what it keeps for another and from what it
  uses itself (`Cast.Ok.split`, `Cast.Keeps.kept`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight InWord From Meets)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c e j l n b : Nat} {J : List Nat}
  {H : Nat → Option Nat} {σ : Sight} {p q : S.Ledger.Place}

/-- A word the lines of a context use is one of its private memory. -/
theorem lands_word (h1 : (Z.img c).base ≤ l) (h2 : l < (Z.img c).base + (Z.img c).own) (h : InWord l b) :
    Z.Lands c b := word_range ⟨h1, h2⟩ h

/-- Context 0 uses nothing it keeps for another. -/
theorem Cast.Ok.clear (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : Z.Lands 0 b) : ¬ Z.Sheds e b :=
  fun h1 => (O.sheds he h0 h1).2.2 h

/-- A word of the locks that no other context begins with is not kept for it. -/
theorem Cast.Ok.sheds_latch (O : Z.Ok img os hw W) {x : Latch} (hx : Z.Has x) (hn : x.whose ≠ some e) (he : Z.mem e)
    (h0 : e ≠ 0) (h : InWord (Z.latch x) b) : ¬ Z.Sheds e b := by
  rintro (h1 | h1 | ⟨y, h2, h3, h1⟩)
  · exact O.latched.kid x hx e he h0 (S.Ledger.word_same h h1)
  · exact word_lands (O.latched.lands x hx e he) h h1
  · exact hn (O.latched.single x y hx h3 (S.Ledger.word_same h h1) ▸ h2)

/-- What context 0 keeps for two others is apart. -/
theorem Cast.Ok.split (O : Z.Ok img os hw W) (hd : Z.mem c) (h0 : c ≠ 0) (he : Z.mem e) (h0' : e ≠ 0) (hn : c ≠ e)
    (h : Z.Sheds c b) : ¬ Z.Sheds e b := fun h' => by
  have cut : ∀ {m n}, m < n → b < 8 * m + 8 → ¬ 8 * n ≤ b := fun {m n} h1 h2 h3 =>
    Nat.not_lt_of_le h3 (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8 h1 : 8 * (m + 1) ≤ 8 * n))
  rcases h with h | h | ⟨x, hx, h1, h⟩
  · rcases h' with h' | h' | ⟨y, hy, h2, h'⟩
    · exact hn ((O.kid c e hd h0 he h0').2 (S.Ledger.word_same h h'))
    · exact cut (O.kid c e hd h0 he h0').1 h.2 h'.1
    · exact O.latched.kid y h2 c hd h0 (S.Ledger.word_same h' h)
  · rcases h' with h' | h' | ⟨y, hy, h2, h'⟩
    · exact cut (O.kid e c he h0' hd h0).1 h'.2 h.1
    · rcases O.apart c e hd he hn with h1 | h1
      · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h'.1) h.2
      · exact Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h1) h.1) h'.2
    · exact word_lands (O.latched.lands y h2 c hd) h' h
  · exact O.sheds_latch h1 (fun h2 => hn (Option.some.inj (hx.symm.trans h2))) he h0' h h'

/-- The word for the number of a thread is not what that context begins with. -/
theorem Cast.Ok.kid_grants (O : Z.Ok img os hw W) (he : Z.mem e) (h0 : e ≠ 0) (h : InWord (Z.kid e) b) :
    ¬ Z.Grants e b := by
  rintro (h1 | ⟨x, _, h2, h1⟩)
  · exact Nat.not_lt_of_le h1.1 (Nat.lt_of_lt_of_le h.2
      (Nat.mul_le_mul_left 8 (O.kid e e he h0 he h0).1 : 8 * (Z.kid e + 1) ≤ _))
  · exact O.latched.kid x h2 e he h0 (S.Ledger.word_same h1 h)

/-- What the thread of context 0 uses for a lock is nothing it keeps for a context it has not started. -/
theorem Cast.Keeps.kept (O : Z.Ok img os hw W) (h : Z.Keeps W 0 J H σ) (he : Z.mem e) (h0 : e ≠ 0) (hn : e ∉ J)
    (hu : Z.Uses W 0 l (H l) σ b) : ¬ Z.Sheds e b := by
  obtain ⟨hl, h1 | h1 | ⟨h2, m, h3, h4, h1⟩⟩ := hu
  · exact O.sheds_latch (x := .node 0 l) ⟨O.main, hl⟩ (fun h => h0 (Option.some.inj h).symm) he h0 h1
  · exact O.sheds_latch (x := .before 0 l) ⟨O.main, hl⟩ (fun h => h0 (Option.some.inj h).symm) he h0 h1
  · obtain ⟨x, h5, rfl, h6⟩ := O.latched.node_is (O.latched.opens 0 O.main l hl) h3
    refine O.sheds_latch h5 (fun h7 => ?_) he h0 h1
    rcases h6 with rfl | ⟨d, rfl⟩
    · cases h7
    · cases h7
      exact h.apart rfl l hl h2 _ h5 h0 hn h4

theorem Cast.Keeps.stored (O : Z.Ok img os hw W) (h : Z.Keeps W 0 J H σ) (hu : Z.Uses W 0 l (H l) σ b) :
    ¬ Z.Stores J b := by
  rintro ⟨d, h1, h2, h3 | ⟨h3, h4⟩⟩
  · obtain ⟨x, hx, _, h4⟩ := O.latched.uses_is O.main hu
    exact O.latched.kid x hx d h1 h2 (S.Ledger.word_same h4 h3)
  · exact h.kept O h1 h2 h3 hu (.inr h4)

/-- **A take or a release of lock `l`** changes only what the thread uses for this lock. -/
theorem Cast.Keeps.turn {σ' : Sight} {v : Option Nat} (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Keeps W c J H σ)
    (hs : ∀ b, σ.own b → ¬ Z.Uses W c l (H l) σ b → ¬ W.keeps l b → σ'.own b ∧ σ'.val b = σ.val b)
    (hk : σ'.deal.kids = σ.deal.kids) (ht : ∀ k, k ≠ l → σ'.stand k = σ.stand k) (hl : Z.KeyAt W c l v σ')
    (ha : c = 0 → v = none → ∀ d, Z.Has (.first d l) → d ≠ 0 → d ∉ J →
      S.wordOf σ'.val (Z.latch (.node 0 l)) ≠ 8 * Z.latch (.first d l)) :
    Z.Keeps W c J (upd H l v) σ' := by
  have other : ∀ k, k ≠ l → upd H l v k = H k := fun k hk => if_neg hk
  have hs' : ∀ k, k ≠ l → ∀ b, Z.Uses W c k (H k) σ b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b :=
    fun k hk b h1 h2 => hs b h2 (fun h3 => O.latched.uses_apart hc hk h1 h3) ((O.latched.uses_rests hc h1).2 l)
  refine ⟨fun h0 => ?_, fun k => ?_, fun h0 k hk h1 => ?_⟩
  · subst h0
    exact (h.kids rfl).same (fun b hb ho => hs b ho (fun h1 => h.stored O h1 hb) ((O.stores hb).2 l)) hk
  · by_cases hn : k = l
    · subst hn
      rw [show upd H k v k = v from if_pos rfl]
      exact hl
    · rw [other k hn]
      refine (h.keys k).same (hs' k hn) (fun _ b h1 h2 => ?_) (ht k hn)
      exact (hs b h2 (fun h3 => (O.latched.uses_rests hc h3).2 k h1) fun h3 => hn (W.keeps_one k l b h1 h3)).1
  · subst h0
    by_cases hn : k = l
    · subst hn
      exact ha rfl ((if_pos rfl : upd H k v k = v).symm.trans h1)
    · rw [other k hn] at h1
      rw [word_kept fun b hb => (hs' k hn b ⟨hk, .inl hb⟩ ((h.keys k).own hk b (.inl hb))).2]
      exact h.apart rfl k hk h1

/-- Context 0 keeps the locks where it does not touch what it uses for them, and starts only more contexts. -/
theorem Cast.Keeps.grown {J' : List Nat} {σ' : Sight} (h : Z.Keeps W 0 J H σ) (hk : Z.Kids J' σ')
    (hJ : ∀ d ∈ J, d ∈ J') (hs : ∀ l b, Z.Uses W 0 l (H l) σ b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b)
    (ho : ∀ l b, W.keeps l b → σ.own b → σ'.own b) (ht : σ'.stand = σ.stand) : Z.Keeps W 0 J' H σ' := by
  refine ⟨fun _ => hk, fun l => (h.keys l).same (hs l) (fun _ => ho l) (congrFun ht l), fun _ l hl h1 d g1 g2 g3 => ?_⟩
  rw [word_kept fun b hb => (hs l b ⟨hl, .inl hb⟩ ((h.keys l).own hl b (.inl hb))).2]
  exact h.apart rfl l hl h1 d g1 g2 fun g4 => g3 (hJ d g4)

/-- What a new thread sees of a lock where the one that starts it stands so. -/
theorem Cast.Keeps.born (h : Z.Keeps W c J H σ) (l : Nat) :
    (σ.stand l).born = .out ∨ l ∉ Z.locks ∧ ∃ f, (σ.stand l).born = .fresh f := by
  cases h1 : H l with
  | none =>
    rcases (h.keys l).out h1 with h2 | ⟨h2, f, h3⟩
    · exact .inl (by rw [h2]; rfl)
    · exact .inr ⟨h2, f, by rw [h3]; rfl⟩
  | some r =>
    obtain ⟨_, _, m, n, h2, _⟩ := (h.keys l).held r h1
    exact .inl (by rw [h2]; rfl)

/-- What a thread before the first instruction of context `c` has: its bytes, and those are zero where nothing wrote
    them. -/
structure Cast.Enter (Z : Cast) (c : Nat) (p : S.Ledger.Place) : Prop where
  stack : c ≠ 0 → p.reg .rsp = 8 * (Z.img c).base
  words : ∀ g, p.reg g < 2 ^ 64
  own : ∀ b, Z.Grants c b → p.own b
  zero : ∀ b, Z.Lands c b → p.val b = 0
  stand : ∀ l, p.stand l = .out ∨ l ∉ Z.locks ∧ ∃ f, p.stand l = .fresh f
  due : ∀ own val, p.deal.due own val
  sheds : c = 0 → ∀ d, Z.mem d → d ≠ 0 → ∀ b, Z.Sheds d b → p.own b ∧ p.val b = 0

/-- The templates know the two words of a lock. -/
theorem Cast.Ok.seats (O : Z.Ok img os hw W) (hc : Z.mem c) (hl : l ∈ Z.takes c) : S.Ledger.Seats W (Z.yard c) l := by
  have L := O.latched
  obtain ⟨h1, h2⟩ := L.base c hc l hl
  obtain ⟨h3, h4⟩ := L.node c hc l hl
  obtain ⟨h5, h6⟩ := L.before c hc l hl
  have hk := L.opens c hc l hl
  have hne : Z.latch (.node c l) ≠ Z.latch (.before c l) := fun h => nomatch L.single (.node c l) (.before c l)
    ⟨hc, hl⟩ ⟨hc, hl⟩ h
  refine ⟨by rw [S.Ledger.Low, h1]; exact (O.low c hc).1, h2, by rw [(L.tail l hk).1]; exact (L.under (.tail l) hk).2.2,
    h3, h5, fun h => hne (by rw [← h4, ← h6, h]), fun h => ?_, fun b hb =>
      L.kept (x := .node c l) ⟨hc, hl⟩ nofun (by rw [h4] at hb; exact hb) l⟩
  rw [h6] at h
  obtain ⟨x, hx, h7, h8⟩ := L.node_is hk h
  have h9 := L.single (.before c l) x ⟨hc, hl⟩ hx h7
  subst h9
  rcases h8 with h8 | ⟨_, h8⟩ <;> cases h8

/-- **Behind the addresses of its nodes** the thread is on the way to the first line. -/
theorem Cast.Ok.begun (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Enter c p)
    (ha : p.at_ = Z.entry c + (Z.opens c).length + (Z.homes c).length)
    (hw' : ∀ l ∈ Z.takes c, S.wordOf p.val (Z.latch (.node c l)) = 8 * Z.latch (.first c l)) :
    From img os hw W (Z.At W os) j p := fun σ hσ => by
  have L := O.latched
  have hown : ∀ b, Z.Grants c b → σ.own b := fun b h1 => (hσ.own b).mpr (h.own b h1)
  have hval : ∀ b, σ.own b → σ.val b = p.val b := fun b h1 => hσ.val b ((hσ.own b).mp h1)
  have has : ∀ x, x.whose = some c → Z.Has x → ∀ b, InWord (Z.latch x) b → σ.own b := fun x h1 h2 b h3 =>
    hown b (.inr ⟨x, h1, h2, h3⟩)
  have hnode : ∀ l ∈ Z.takes c, S.wordOf σ.val (Z.latch (.node c l)) = 8 * Z.latch (.first c l) := fun l hl =>
    (S.read64_congr fun b h1 h2 => hval b (has (.node c l) rfl ⟨hc, hl⟩ b ⟨h1, h2⟩)).trans (hw' l hl)
  obtain ⟨d, h1, h2⟩ := O.begins c hc ⟨p.at_, p.reg, σ.t.flags, p.val, os.loaded⟩ ha h.stack h.zero rfl
  have h3 : d.rooms [] = [] := by
    cases d with
    | gone b n => exact absurd rfl (h1 b n)
    | _ => rfl
  refine Cast.Way.there (J := []) h2 (fun _ => ⟨[], rfl, fun hl => hl, fun _ => trivial⟩) hc
    ⟨hσ.buf, hσ.rip, hσ.reg, rfl, h.words, hval, fun b hb => hown b (.inl hb), ?_, ?_⟩ ⟨fun h0 => ?_, fun l => ?_, ?_⟩
  · show ∃ r, _ ∧ Rooms _ _ _ (d.rooms []) r
    rw [h3]
    exact ⟨[], rfl, nofun, nofun, nofun, .nil, nofun, nofun, .nil⟩
  · rw [hσ.deal]
    exact h.due
  · have h4 : ∀ d, Z.mem d → d ≠ 0 → ∀ b, Z.Sheds d b → σ.own b ∧ σ.val b = 0 := fun d g1 g2 b g3 =>
      let ⟨g4, g5⟩ := h.sheds h0 d g1 g2 b g3
      have g6 := (hσ.own b).mpr g4
      ⟨g6, (hval b g6).trans g5⟩
    exact ⟨fun d g1 g2 b g3 => (h4 d g1 g2 b (.inl g3)).1, fun d g1 g2 _ b g3 => h4 d g1 g2 b (.inr g3), nofun⟩
  · refine ⟨fun hl b hb => hb.elim (has (.node c l) rfl ⟨hc, hl⟩ b) (has (.before c l) rfl ⟨hc, hl⟩ b),
      fun hl _ => ⟨Z.latch (.first c l), (L.nodes l (L.opens c hc l hl) _).mpr (.inr ⟨c, ⟨hc, hl⟩, rfl⟩),
        has (.first c l) rfl ⟨hc, hl⟩, hnode l hl⟩, nofun,
      fun h1 => absurd rfl h1, fun _ => ?_⟩
    rw [hσ.stand]
    exact h.stand l
  · intro h0 l hl _ d g1 g2 _ g3
    subst h0
    rw [hnode l hl] at g3
    have g4 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) g3
    cases L.single (.first _ l) (.first d l) ⟨hc, hl⟩ g1 g4
    exact g2 rfl

/-- A thread puts the addresses of its nodes of the locks `ls` into its private memory; those of
    the others are there. -/
theorem Cast.Ok.keeping (O : Z.Ok img os hw W) (hc : Z.mem c) : ∀ (ls : List Nat) (p : S.Ledger.Place),
    (∀ l ∈ ls, l ∈ Z.takes c) →
    S.Ledger.Holds img p.at_ (ls.flatMap (homeI (Z.yard c))) →
    p.reg .rbp = 8 * (Z.yard c).base → Z.Enter c p →
    (∀ l ∈ Z.takes c, l ∉ ls → S.wordOf p.val (Z.latch (.node c l)) = 8 * Z.latch (.first c l)) →
    p.at_ + (ls.flatMap (homeI (Z.yard c))).length =
      Z.entry c + (Z.opens c).length + (Z.homes c).length → From img os hw W (Z.At W os) j p
  | [], _, _, _, _, h, h1, h2 => O.begun hc h h2 fun l hl => h1 l hl List.not_mem_nil
  | l :: ls, p, hs, o, hb, h, h1, h2 => by
    have L := O.latched
    have hl := hs l List.mem_cons_self
    have hw' := (L.node c hc l hl).2
    have hx : Z.Has (.node c l) := ⟨hc, hl⟩
    have hf := L.first c hc l hl
    have h8 := (L.under (.first c l) ⟨hc, hl⟩).2.2
    refine From.home (O.seats hc hl) (fun i e he =>
      o i e (List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1 ▸ he))
      hb (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (hf ▸ Nat.le_add_left _ _)) h8) (by
        rw [← Nat.mul_add, Nat.add_comm, show (Z.yard c).base + (Z.yard c).first l = _ from hf]
        exact S.Ledger.word_id h8) (by rw [hw']; exact fun b hb => h.own b (.inr ⟨_, rfl, hx, hb⟩))
      fun q q1 q2 q3 q4 q5 q6 _ q7 q8 => ?_
    rw [hw'] at q4
    have hv : ∀ b, ¬ InWord (Z.latch (.node c l)) b → q.val b = p.val b := q4
    refine O.keeping hc ls q (fun l h => hs l (List.mem_cons_of_mem _ h)) (fun i e he => ?_)
      ((q2 .rbp nofun).trans hb) ⟨fun h0 => (q2 .rsp nofun).trans (h.stack h0), q8 h.words, fun b hb => q3 ▸ h.own b hb,
        fun b hb => (hv b fun h3 => word_lands (L.lands _ hx c hc) h3 hb).trans (h.zero b hb), fun l => q6 ▸ h.stand l,
        q7 ▸ h.due, fun h0 d g1 g2 b g3 => ?_⟩ (fun k hk g1 => ?_) ?_
    · rw [q1, Nat.add_assoc]
      exact o (3 + i) e ((List.getElem?_append_right (Nat.le_add_right 3 i)).trans
        ((congrArg _ (Nat.add_sub_cancel_left 3 i)).trans he))
    · obtain ⟨g4, g5⟩ := h.sheds h0 d g1 g2 b g3
      refine ⟨q3 ▸ g4, (hv b fun g6 => ?_).trans g5⟩
      subst h0
      exact O.sheds_latch hx (fun g7 => g2 (Option.some.inj g7).symm) g1 g2 g6 g3
    · by_cases hk' : k = l
      · subst hk'
        exact hw' ▸ q5.val
      · refine Eq.trans (S.read64_congr fun b g2 g3 => hv b fun g4 => ?_) (h1 k hk fun g5 => ?_)
        · cases L.single (.node c k) (.node c l) ⟨hc, hk⟩ hx (S.Ledger.word_same ⟨g2, g3⟩ g4)
          exact hk' rfl
        · exact (List.mem_cons.mp g5).elim hk' g1
    · rw [q1, ← h2, List.flatMap_cons, List.length_append, Nat.add_assoc]
      rfl

/-- **A context begins.** -/
theorem Cast.Ok.enters (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Enter c p)
    (ha : p.at_ = Z.entry c + (Z.opens c).length) : From img os hw W (Z.At W os) j p := by
  have o := O.homes c hc
  have h2 : (Z.homes c).length = (homesI (Z.finds c) (Z.yard c) (Z.takes c)).length := rfl
  rw [Cast.homes] at o
  cases ht : Z.takes c with
  | nil =>
    refine O.begun hc h ?_ fun l hl => by rw [ht] at hl; cases hl
    rw [h2, ht]
    exact ha
  | cons l ls =>
    rw [ht, homesI] at o h2
    have hl : l ∈ Z.takes c := ht ▸ List.mem_cons_self
    rw [← ha] at o
    obtain ⟨o1, o2⟩ := o 0 _ rfl
    have e1 : S.Ledger.put p.reg .rbp (8 * (Z.yard c).base) .rbp = 8 * (Z.yard c).base :=
      S.Ledger.put_word (O.seats hc hl).high.word
    have e2 : S.Ledger.put p.reg .rbp (8 * (Z.yard c).base) .rsp = p.reg .rsp := S.Ledger.put_other (by exact nofun)
    have key : From img os hw W (Z.At W os) j
        { p with at_ := p.at_ + 1, reg := S.Ledger.put p.reg .rbp (8 * (Z.yard c).base) } := by
      refine O.keeping hc (l :: ls) _ (fun k hk => ht ▸ hk) (fun i e he => ?_) e1 ⟨fun h0 => e2.trans (h.stack h0),
        S.Ledger.put_small h.words, h.own, h.zero, h.stand, h.due, h.sheds⟩ (fun k hk h3 => absurd (ht ▸ hk) h3) ?_
      · show img.code (p.at_ + 1 + i) = _ ∧ img.ann (p.at_ + 1 + i) = _
        rw [Nat.add_assoc, Nat.add_comm 1 i]
        exact o (i + 1) e he
      · rw [h2, List.length_cons, ← ha]
        show p.at_ + 1 + _ = _
        rw [Nat.add_assoc, Nat.add_comm 1]
    by_cases h0 : c = 0
    · subst h0
      exact .of (.movRI (o1.trans (congrArg some
        (show Z.finds 0 = .movRI .rbp (8 * (Z.yard 0).base) from if_pos rfl))) (S.Ledger.quiet_at o2) key)
    · refine .of (.movRR (o1.trans (congrArg some (show Z.finds c = .movRR .rbp .rsp from if_neg h0)))
        (S.Ledger.quiet_at o2) ?_)
      rw [h.stack h0, ← (O.latched.base c hc l hl).1]
      exact key

end Gabbro.Core.Lang.M0a.OnS
