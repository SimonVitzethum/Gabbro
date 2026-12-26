module

public import Core.Lang.M0a.Proofs.Image.Sim.Alloc
public import Core.Lang.M0a.Proofs.Crew.Team

/-
  The lines of the thin forms that go on by themselves. A point of the order, and the line that hands the place of a
  lock on, are the mark of one instruction; the line that makes a place, and the one that gives it up, mark where its
  room begins and ends. Only the line that takes up a handle has no instruction: a context has its handles from its
  start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p : Pt} {R V : Regs}
  {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {x : Extra} {y : Yard}

/-- A step of the lines no instruction shows, or the line that takes up a handle. -/
inductive Hush : Mid → Mid → Prop where
  | quiet {u v : Mid} {e : Option Deed} : u.Step e v → Quiet e → Hush u v
  | pick {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {a i : Nat} {on : (Extra.pick a i).on = true} {k : KCode}
      {K : List KCode} {ev : List Exchange} : (Extra.pick a i).Does R ev V →
      Hush ⟨R, B, L, .atom (.more (.pick a i) on) k, K, false⟩ ⟨V, B, L, k, K, false⟩

/-- The registers differ in the handle alone. -/
theorem pick_same {a i : Nat} {ev : List Exchange} (hd : (Extra.pick a i).Does R ev V) : ev = [] ∧ V.num = R.num ∧
    V.msg = R.msg ∧ V.arr = R.arr ∧ V.mine = R.mine ∧ ∀ b, R.key b = true → V.key b = true := by
  cases hd
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun b h => ?_⟩
  by_cases he : b = a
  · exact if_pos he
  · exact (if_neg he).trans h

/-- The thread at a line whose instructions are done, or that has none, is at the next one. -/
theorem past_rel {a : Atom} {ev : List Exchange} (hf : FineOn (Sound I.yard M) K R (.atom a k))
    (hd : a.Does R ev V) (hF : Follow P K .no k p.rip) (hH : Holds P V B L p) :
    Rel P M ⟨V, B, L, k, K, false⟩ .no p :=
  ⟨rfl, rfl, hf.past fun _ h => ⟨fun hl => h.at_ (.atom hd hl), fun hl => h.fin (.atom hd hl)⟩,
    ⟨.no, hF, trivial⟩, hH⟩

/-- An image with such a line knows of other contexts. -/
theorem Rel.yard {on : x.on = true} (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) :
    ∃ y, I.yard = some y := Option.ne_none_iff_exists'.mp h.fine.here.2.2

theorem more_image (hy : I.yard = some y) (x : Extra) (l : Nat) : I.ends.more x l = (x.image y l).getD [] := by
  rw [Around.more, show I.ends.yard = some y from hy]

theorem yard_some (hy : I.yard = some y) : I.yard ≠ none := fun h => nomatch h.symm.trans hy

/-- *pick a i*. -/
theorem pick_rel {a i : Nat} {on : (Extra.pick a i).on = true}
    (h : Rel P M ⟨R, B, L, .atom (.more (.pick a i) on) k, K, false⟩ d p) :
    ∃ V, Hush ⟨R, B, L, .atom (.more (.pick a i) on) k, K, false⟩ ⟨V, B, L, k, K, false⟩ ∧
      Rel P M ⟨V, B, L, k, K, false⟩ d p := by
  obtain ⟨y, hy⟩ := h.yard
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain rfl := h.fit.2.1
  obtain ⟨h1, h2⟩ := not_or.mp h.sound.1
  obtain ⟨h2, h3⟩ := not_or.mp h2
  have hd : (Extra.pick a i).Does R [] _ :=
    .pick (not_ne_iff.mp h1) (Bool.not_eq_true _ ▸ h2) fun a => not_ne_iff.mp fun h => h3 ⟨a, h⟩
  have himg : (Atom.more (.pick a i) on).image I.size I.ends p.rip = [] := more_image hy _ _
  have hw := h.holds.words
  obtain ⟨-, h3, h4, h5, h6, h7⟩ := pick_same hd
  exact ⟨_, .pick hd, past_rel h.fine (.more hd) (h.next p (by rw [himg]; rfl))
    (h.holds.regs ⟨hw.num, hw.arr, hw.msg⟩ h3 h4 h5 h6 fun b _ => h7 b)⟩

/-- *mark n* and *require n*. -/
theorem point_form {on : x.on = true} {o : S.SOp} {ev : List Exchange}
    (hx : ∀ y l, x.image y l = some [(.movRI .rax 0, some o)]) (hd : x.Does R ev R) (hs : Shows I p R x ev o)
    (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) (h0 : .no = dueAt o := by rfl) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p := by
  obtain ⟨y, hy⟩ := h.yard
  obtain ⟨rfl, _, _, h⟩ := h.starts nofun
  obtain rfl := h.fit.2.1
  have hS := h.stand
  have hF := h.next
  rw [show (Atom.more x on).image I.size I.ends p.rip = _ from more_image hy _ _, hx, Option.getD_some] at hS hF
  refine .take (.noted (yard_some hy) hS.1 (.more hd hs) h0
    (.here ⟨past_rel h.fine (.more hd) (hF _ rfl) ?_, Nat.lt_succ_self _⟩))
  exact h.holds.frame ((frame_set rfl _).trans frame_next)

/-- *share a c* and *grant a c*. -/
theorem hand_form {on : x.on = true} {a c : Nat} {keep : Bool} {ev : List Exchange}
    (hx : ∀ y l, x.image y l = some (handI y a c keep)) (hc : P.Is c .num) (hd : x.Does R ev V)
    (hs : ∀ y q, I.yard = some y → q.reg .rax = S.word (8 * y.home a) → q.reg .rcx = R.num c →
      Shows I q R x ev (.give .rcx .rax keep true))
    (hV : ∀ q, Holds P R B L q → Holds P V B L q)
    (h : Rel P M ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.more x on) k, K, false⟩ d p := by
  obtain ⟨y, hy⟩ := h.yard
  obtain ⟨rfl, _, _, h⟩ := h.starts nofun
  obtain rfl := h.fit.2.1
  have hS := h.stand
  have hF := h.next
  rw [show (Atom.more x on).image I.size I.ends p.rip = _ from more_image hy _ _, hx, Option.getD_some] at hS hF
  refine fetch_leads (t := P.tmp) h.holds.fixed hc.placed rfl (h.holds.num c hc) (h.holds.words.num c) hS.1
    fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hS.2.1) fun q2 k2 r2 e2 f2 => ?_
  have hr : (q2.set .rdx 0).next.rip = p.rip + 3 := by show q2.rip + 1 = _; rw [r2, r1]
  refine .take (.noted (yard_some hy) (by rw [r2, r1]; exact hS.2.2.1)
    (.more hd (hs y q2 hy e2 ((f2 .rcx nofun).trans e1))) rfl (.here ⟨past_rel h.fine (.more hd) (hF _ hr) ?_, ?_⟩))
  · exact hV _ (h.holds.frame ((k1.trans k2).trans ((frame_set rfl _).trans frame_next)))
  · rw [hr]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 2)

/-- *share a c*. -/
theorem share_form {a c : Nat} {on : (Extra.share a c).on = true}
    (h : Rel P M ⟨R, B, L, .atom (.more (.share a c) on) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.more (.share a c) on) k, K, false⟩ d p := by
  obtain ⟨-, _, _, h0⟩ := h.starts nofun
  have hb : ¬ R.key a = false := h0.sound.1
  exact hand_form (fun _ _ => rfl) h0.fit.2.2 (.share (Bool.not_eq_false _ ▸ hb)) (fun _ _ h1 h2 h3 => .share h1 h2 h3)
    (fun _ h => h) h

/-- *grant a c*. -/
theorem grant_form {a c : Nat} {on : (Extra.grant a c).on = true}
    (h : Rel P M ⟨R, B, L, .atom (.more (.grant a c) on) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.more (.grant a c) on) k, K, false⟩ d p := by
  obtain ⟨-, _, _, h0⟩ := h.starts nofun
  obtain ⟨h1, h2⟩ := not_or.mp h0.sound.1
  obtain ⟨h2, h3⟩ := not_or.mp h2
  have h3 := not_ne_iff.mp h3
  refine hand_form (fun _ _ => rfl) h0.fit.2.2 (.give (Bool.not_eq_false _ ▸ h1) (not_ne_iff.mp h2) h3)
    (fun _ _ h1 h2 h3 => .grant h1 h2 h3) (fun q h => ?_) h
  have hw := h.words
  exact h.regs ⟨hw.num, hw.arr, hw.msg⟩ rfl rfl rfl rfl fun b h5 h6 =>
    (if_neg fun he : b = a => h5 (by rw [he]; exact h3)).trans h6

/-- The address of the place of a lock is a word. -/
theorem place_word {a c : Nat} (hH : Holds P R B L p) (hb : I.cell a = some c) : S.word (8 * c) = 8 * c :=
  word_small (word_addr (Nat.lt_of_lt_of_le (P.cells a c hb).2.2.1 hH.fixed.small.2))

/-- *free a* of the place of a lock. -/
theorem leave_form {a c : Nat} (hc : I.cell a = some c) (h : Rel P M ⟨R, B, L, .atom (.free a) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.free a) k, K, false⟩ d p := by
  obtain ⟨rfl, _, _, h⟩ := h.starts nofun
  obtain rfl := h.fit.2
  obtain ⟨ws, ha⟩ := Option.ne_none_iff_exists'.mp h.sound.1
  have hS : Stand I p.rip (freeBy a (I.size a) (I.cell a)) := h.stand
  have hF : ∀ q : Pt, q.rip = p.rip + (freeBy a (I.size a) (I.cell a)).length → Follow P K .no k q.rip := h.next
  rw [hc] at hS hF
  refine num_leads (t := P.tmp) rfl hS.1 fun q k1 r1 e1 _ => ?_
  have hH := h.holds.frame k1
  have hr : (q.set .rdx 0).next.rip = p.rip + 2 := by show q.rip + 1 = _; rw [r1]
  refine .take (.noted (cell_yard hc) (by rw [r1]; exact hS.2.1) (.free hc ha (e1.trans (place_word hH hc))) rfl
    (.here ⟨past_rel h.fine (.free ha) (hF _ hr) ?_, ?_⟩))
  · exact (hH.frame ((frame_set rfl _).trans frame_next)).leave hc
  · rw [hr]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos 1)

/-- *allocL a s*: the host is asked for the memory of the place; what it says is the status. -/
theorem place_form {a s w l m n : Nat} {on : (Extra.allocL a s w l m n).on = true}
    (h : Rel P M ⟨R, B, L, .atom (.more (.allocL a s w l m n) on) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.more (.allocL a s w l m n) on) k, K, false⟩ d p := by
  obtain ⟨y, hy⟩ := h.yard
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨-, rfl, hs⟩ := h.fit
  have hb : ¬ (l ≠ 0 ∨ m ≠ 0 ∨ n ≠ a ∨ a = 0 ∨ R.num w ≠ 1 ∨ R.mine a = none ∨ R.key a = true) := h.sound.1
  obtain ⟨h1, hb⟩ := not_or.mp hb
  obtain ⟨h2, hb⟩ := not_or.mp hb
  obtain ⟨h3, hb⟩ := not_or.mp hb
  obtain ⟨h4, hb⟩ := not_or.mp hb
  obtain ⟨h5, hb⟩ := not_or.mp hb
  obtain ⟨h6, h7⟩ := not_or.mp hb
  obtain rfl := not_ne_iff.mp h1
  obtain rfl := not_ne_iff.mp h2
  obtain rfl := not_ne_iff.mp h3
  obtain ⟨c, hc⟩ := h.holds.places.known n h6 h4
  have himg : (Atom.more (.allocL n s w 0 0 n) on).image I.size I.ends p.rip = placeI c s n p.rip := by
    refine (more_image hy _ _).trans ?_
    show ((y.cell n).map (placeI · s n p.rip)).getD [] = _
    rw [Img.cell, hy] at hc
    rw [show y.cell n = some c from hc]
    rfl
  have hk : R.key n = false := Bool.not_eq_true _ ▸ h7
  have h5 := not_ne_iff.mp h5
  have hd := Extra.Does.placed (s := s) h4 h5 h6 hk
  have hno := Extra.Does.notPlaced (s := s) h4 h5 h6 hk
  have hS := h.stand
  have hF := h.next
  rw [himg] at hS hF
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, _⟩ := hS
  -- the call
  refine num_leads (t := P.tmp) rfl c1 fun q1 k1 r1 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact c2) fun q2 k2 r2 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact c3) fun q3 k3 r3 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact c4) fun q4 k4 r4 e4 _ => ?_
  have H4 := h.holds.frame (((k1.trans k2).trans k3).trans k4)
  have r4' : q4.rip = p.rip + 4 := by rw [r4, r3, r2, r1]
  clear k1 k2 k3 k4 r1 r2 r3 r4
  -- its answer, on both ways
  have test : ∀ v d r c' e, r < 2 ^ 64 →
      (r = committed → ∀ q, Holds P R B L q → q.rip = p.rip + 8 → Leads I (Next P M p.rip) v d q) →
      (r ≠ committed → ∀ q, Holds P R B L q → q.rip = p.rip + 13 → q.reg .rax = 0 →
        Leads I (Next P M p.rip) v d q) →
      Leads I (Next P M p.rip) v d (q4.answer r c' e) := by
    intro v d r c' e hr hy hn
    have H5 : Holds P R B L (q4.answer r c' e) := H4.frame frame_answer
    have r5 : (q4.answer r c' e).rip = p.rip + 5 := congrArg (· + 1) r4'
    have e5 : (q4.answer r c' e).reg .rax = r := word_small hr
    generalize q4.answer r c' e = q5 at H5 r5 e5
    refine go_leads (i := .cmp .rax .r8) (by rw [r5]; exact c6) rfl trivial fun _ => ?_
    refine go_leads (i := .movRI .rax committed) (by
      show I.code (q5.rip + 1) = _
      rw [r5]; exact c7) rfl trivial fun _ => ?_
    refine go_leads (i := .jcc .ne (p.rip + 13)) (by
      show I.code (q5.rip + 1 + 1) = _
      rw [r5]; exact c8) rfl trivial fun _ => ?_
    show Leads I _ v d (if S.Cond.ne.holds (S.cmpFlags (q5.reg .rax) (q5.reg .r8)) then _ else _)
    have h8 : S.Cond.ne.holds (S.cmpFlags (q5.reg .rax) (q5.reg .r8)) = !decide (r = 0) := by
      show (!decide (S.word (q5.reg .rax) = S.word (q5.reg .r8))) = _
      rw [e5, H5.fixed.zero8, word_small hr, word_small (Nat.two_pow_pos 64)]
    rw [h8]
    have k6 : ∀ g, scratch g = false → (if g = .rax then S.word committed else q5.reg g) = q5.reg g :=
      fun g hg => if_neg fun h => by rw [h] at hg; cases hg
    by_cases h0 : r = 0
    · rw [if_neg (by rw [decide_eq_true h0]; exact nofun)]
      refine hy h0 _ (H5.frame (.of k6 rfl rfl)) ?_
      show q5.rip + 1 + 1 + 1 = _
      rw [r5]
    · rw [if_pos (by rw [decide_eq_false h0]; rfl)]
      exact hn h0 _ (H5.frame (.of k6 rfl rfl)) rfl rfl
  refine .take (.asked (yard_some hy) (by rw [r4']; exact c5) e4
    (fun c' e => test _ _ committed c' e (Nat.two_pow_pos 64) (fun _ q H r => ?_) fun h => absurd rfl h)
    ⟨_, .place hc hno, fun r c' e hr h0 => test _ _ r c' e hr (fun h => absurd h h0) fun _ q H r e => ?_⟩)
  swap
  · -- without the room
    refine put_leads H.fixed hs.placed (by rw [r]; exact c14) ?_
    rw [e]
    have r6 : (q.put s 0).next.rip = p.rip + 14 := by
      show (q.put s 0).rip + 1 = _
      rw [put_rip, r]
    refine .here ⟨past_rel h.fine (.more hno) (hF _ r6) ?_, by rw [r6]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 13)⟩
    rw [setArr_none (Classical.not_not.mp fun h => nomatch
      (H.places.named n (by rw [hc]; exact nofun) h).symm.trans hk)]
    exact (H.setNum hs (Nat.two_pow_pos 64)).frame frame_next
  -- the room begins
  refine num_leads (t := P.tmp) rfl (by rw [r]; exact c9) fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1, r]; exact c10) fun q2 k2 r2 e2 f2 => ?_
  have h8 : q2.reg .rax = 8 * c := (f2 .rax nofun).trans (e1.trans (place_word H hc))
  refine .take (.noted (yard_some hy) (by rw [r2, r1, r]; exact c11) (.more hd (.place hc h8 e2)) rfl ?_)
  have k3 := (k1.trans k2).trans ((frame_set (p := q2) (g := .rdx) rfl 0).trans frame_next)
  have r3 : (q2.set .rdx 0).next.rip = p.rip + 11 := by show q2.rip + 1 = _; rw [r2, r1, r]
  have e3 : (q2.set .rdx 0).next.reg .rdx = S.word 0 := rfl
  have g3 : (q2.set .rdx 0).next.reg .rax = 8 * c := h8
  generalize (q2.set .rdx 0).next = q3 at k3 r3 e3 g3 ⊢
  have H3 := H.frame k3
  have h9 := (place_reaches (K := K) (m := k) H3 hc (g3.trans (place_word H3 hc).symm)).1
  refine .take (.lent (i := .store ⟨.rax, 0⟩ .rdx) (yard_some hy) (by rw [r3]; exact c12) rfl
    ⟨rfl, n, c, hc, h6, fun h => Option.some_ne_none [0] ((if_pos rfl).symm.trans h), h9⟩ fun _ => ?_)
  show Leads I _ _ .no { q3.next with view := S.Pending.apply ⟨q3.addr ⟨.rax, 0⟩, S.bytesOf (q3.reg .rdx)⟩ q3.view }
  rw [h9, e3]
  have H4 : Holds P { R.setArr n (some [0]) with key := upd R.key n true } B L
      { q3.next with view := S.storeWord q3.view c (S.word 0) } := by
    have hw := h.holds.words
    exact H3.placed hc ⟨hw.num, (arr_words hw (a := n) fun l hl w hw => by
      cases hl; rw [List.mem_singleton.mp hw]; exact word_pos).arr, hw.msg⟩ rfl rfl rfl h6
          (fun _ h => ⟨rfl, if_neg h⟩) (if_pos rfl) rfl rfl
      (fun l hl => S.wordOf_other hl) (S.wordOf_store (Nat.two_pow_pos 64))
  have r4 : ({ q3.next with view := S.storeWord q3.view c (S.word 0) } : Pt).rip = p.rip + 12 := by
    show q3.rip + 1 = _
    rw [r3]
  change Leads I _ _ .no { q3.next with view := S.storeWord q3.view c (S.word 0) }
  generalize ({ q3.next with view := S.storeWord q3.view c (S.word 0) } : Pt) = q4 at H4 r4 ⊢
  refine num_leads (t := P.tmp) rfl (by rw [r4]; exact c13) fun q5 k5 r5 e5 _ => ?_
  have H5 := H4.frame k5
  refine put_leads H5.fixed hs.placed (by rw [r5, r4]; exact c14) ?_
  rw [e5]
  have r6 : (q5.put s (S.word 1)).next.rip = p.rip + 14 := by
    show (q5.put s (S.word 1)).rip + 1 = _
    rw [put_rip, r5, r4]
  exact .here ⟨past_rel h.fine (.more hd) (hF _ r6) ((H5.setNum hs one_word).frame frame_next),
    by rw [r6]; exact Nat.lt_add_of_pos_right (Nat.succ_pos 13)⟩

end Gabbro.Core.Lang.M0a.OnS
