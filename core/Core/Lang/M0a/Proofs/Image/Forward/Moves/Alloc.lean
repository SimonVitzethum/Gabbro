module

public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Calls

/-
  The instructions of an allocation, as steps of the lines: the place of a room is the host's, any one the contract
  maps apart from every mapped range.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M l n : Nat} {T : Mid → Due → Pt → Prop} {u v : Mid} {d : Due} {p q : Pt} {R V : Regs}
  {B B' : Nat → Nat} {L L' : List (Nat × Nat)} {k m x : KCode} {K : List KCode} {o o' : Owed} {e : Option Deed}
  {a : Atom} {t : Nat}

/-- The refusal: the register of the test is zero, and no cell is there. -/
theorem refuse_leads {a s l : Nat} (h0 : R.arr a = none) (hx : P.Is s .num) (hH : Holds P R B L p)
    (hr : p.rip = l + 27) (hc : I.code (l + 27) = some (putI s .r8, none))
    (hn : ∀ q : Pt, q.rip = l + 28 → Holds P ((R.setArr a none).set s 0) B L q → Leads I T u .no q) :
    Leads I T u .no p := by
  refine put_leads hH.fixed hx.placed (by rw [hr]; exact hc) ?_
  have h8 := hH.fixed.zero8
  rw [h8]
  refine hn _ (by show (p.put s 0).rip + 1 = _; rw [put_rip, hr]) ?_
  rw [setArr_none h0]
  exact (hH.setNum hx (Nat.two_pow_pos 64)).frame frame_next

/-- *allocS a s w*. -/
theorem alloc_form {a s w : Nat} (h : Rel P M ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ d p) :
    Stride P M ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨ho, ho', ha, hq, hx⟩ := h.fit
  have hO := h.owes
  subst ho ho'
  obtain ⟨hz, hO⟩ := hO
  obtain ⟨hn0, ⟨⟨hnone, _⟩, _⟩, _⟩ := h.sound
  have hn0 : R.num w ≠ 0 := hn0
  have hsz : I.size a = w := by have := hq.2.2 rfl; omega
  have hH := h.holds
  have hW := hH.words.num w
  obtain ⟨hs, hs3⟩ := stand_app.mp h.stand
  obtain ⟨hs1, hs2⟩ := stand_plain (is := [getI .rdi w, .movRI .rax mapWords, .cmp .rax .rdi, .jcc .b (p.rip + 27),
    .movRI .rcx 8, .alu .imul .rdi .rcx, .movRI .rsi 0, .movRI .rdx 0, .movRI .rax 2, .syscall]).mp hs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, _⟩ := hs1
  obtain ⟨m1, m2, m3, m4, m5, _⟩ := hs3
  have hF := h.next
  refine fetch_leads (t := P.tmp) hH.fixed hz.placed rfl hO hW c1 fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact c2) fun q2 k2 r2 e2 f2 => ?_
  have H2 := (hH.frame k1).frame k2
  have r2' : q2.rip = p.rip + 2 := by rw [r2, r1]
  refine jump_leads (t' := P.tmp) (c := mapWords < R.num w) (by rw [r2']; exact c3) (by rw [r2']; exact c4) ?_
    (fun hbig q k rq => refuse_leads hnone hx (H2.frame k) rq m5 fun q rq Hq =>
      close (o' := .no) (.noRoom hn0) hbig h.fine (hF q rq) trivial Hq) fun hle q3 k3 r3 e3 => ?_
  · show decide (S.word (q2.reg .rax) < S.word (q2.reg .rdi)) = _
    rw [e2, f2 .rdi nofun, e1, word_word, word_small hW]
    rfl
  have hle : R.num w ≤ mapWords := Nat.not_lt.mp hle
  have hb8 : 8 * R.num w ≤ 2 ^ 47 := Nat.mul_le_mul_left 8 hle
  have hb : 8 * R.num w < 2 ^ 64 := Nat.lt_of_le_of_lt hb8 (Nat.le_of_ble_eq_true rfl)
  have r3' : q3.rip = p.rip + 4 := by rw [r3, r2']
  refine num_leads (t := P.tmp) rfl (by rw [r3']; exact c5) fun q4 k4 r4 e4 f4 => ?_
  refine alu_leads (t := P.tmp) rfl (by rw [r4, r3']; exact c6) fun q5 k5 r5 e5 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r5, r4, r3']; exact c7) fun q6 k6 r6 _ f6 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r6, r5, r4, r3']; exact c8) fun q7 k7 r7 _ f7 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r7, r6, r5, r4, r3']; exact c9) fun q8 k8 r8 e8 f8 => ?_
  have k0 := (k1.trans k2).trans k3
  have H8 := (((((H2.frame k3).frame k4).frame k5).frame k6).frame k7).frame k8
  have r8' : q8.rip = p.rip + 9 := by rw [r8, r7, r6, r5, r4, r3']
  have d8 : q8.reg .rdi = 8 * R.num w := by
    rw [f8 .rdi nofun, f7 .rdi nofun, f6 .rdi nofun, e5, f4 .rdi nofun, e3, f2 .rdi nofun, e1, e4]
    show S.word (S.word (R.num w * S.word 8)) = _
    rw [word_word, show S.word 8 = 8 from rfl, Nat.mul_comm, word_small hb]
  have hpos : 0 < R.num w := Nat.pos_of_ne_zero hn0
  refine .here (.inr (.map (by rw [r8']; exact c10) e8 d8 hpos hle (fun b c e hm hd => ?_)
    ⟨_, .noRoom hn0, fun r c e hr hno => ?_⟩))
  swap
  · refine ⟨⟨_, .noRoom hn0⟩, ?_⟩
    refine answer_leads (t' := P.tmp) (r := r) (s := 8 * R.num w) (l := p.rip + 10) hr
      (Nat.mul_pos (Nat.succ_pos 7) hpos) hb8
      (word_small hr) d8 H8.fixed.zero8 (congrArg (· + 1) r8') hs2 (fun hf => ?_) fun _ q kq rq =>
        refuse_leads hnone hx ((H8.frame frame_answer).frame kq) rq m5 fun q rq Hq =>
          close' (o' := .no) (.noRoom hn0) h.fine (hF q rq) trivial Hq
    obtain ⟨b, rfl⟩ := fits_word hf
    exact absurd (fits_maps.mp hf) (hno b rfl)
  · obtain ⟨hb', hoff⟩ := H8.fresh hpos hm.1 hd
    have hst : (⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ : Mid).Step (some (.room b (R.num w)))
        ⟨(R.setArr a (some (List.replicate (R.num w) 0))).set s 1, upd B a b, (b, R.num w) :: L, k, K, false⟩ :=
      .room hn0 hoff hm
    refine ⟨_, hst, ⟨_, hst⟩, ?_⟩
    have hbb : 8 * b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (fits_maps.mpr hm).2.2)
      (Nat.le_of_ble_eq_true rfl)
    generalize hq0 : ({ q8.answer (8 * b) c e with
      view := S.zeroed q8.view (8 * b) (8 * R.num w), mapped := (8 * b, 8 * R.num w) :: q8.mapped } : Pt) = q0
    have a0 : q0.reg .rax = 8 * b := by subst hq0; exact word_small hbb
    have d0 : q0.reg .rdi = 8 * R.num w := by subst hq0; exact d8
    have r0 : q0.rip = p.rip + 10 := by subst hq0; exact congrArg (· + 1) r8'
    have g0 : ∀ g, scratch g = false → q0.reg g = q8.reg g := by
      subst hq0; exact (frame_answer (I := I) (t := 0) (p := q8) (r := 8 * b) (c := c) (e := e)).reg
    have v0 : q0.view = S.zeroed q8.view (8 * b) (8 * R.num w) := by subst hq0; rfl
    have n0 : q0.mapped = (8 * b, 8 * R.num w) :: q8.mapped := by subst hq0; rfl
    clear hq0
    have F0 : Fixed I q0 := ⟨(g0 _ rfl).trans H8.fixed.base, (g0 _ rfl).trans H8.fixed.zero8,
      (g0 _ rfl).trans H8.fixed.zero9, (g0 _ rfl).trans H8.fixed.zero10, H8.fixed.small⟩
    refine answer_leads (t' := P.tmp) (l := p.rip + 10) hbb (Nat.mul_pos (Nat.succ_pos 7) hpos) hb8 a0 d0 F0.zero8 r0
      hs2
      (fun _ q1 k1 r1 a1 d1 => ?_) fun hf => absurd (fits_maps.mpr hm) hf
    refine .take (.given (r := .rax) (l := .rdi) (by rw [r1]; exact m1) a1 d1 ?_)
    have k2 : Frame I P.tmp q1 (q1.set .rcx 1).next := (frame_set rfl 1).trans (.of (fun _ _ => rfl) rfl rfl)
    have k02 := k1.trans k2
    have a2 : (q1.set .rcx 1).next.reg .rax = 8 * b := a1
    have e2 : (q1.set .rcx 1).next.reg .rcx = 1 := word_small one_word
    have r2 : (q1.set .rcx 1).next.rip = p.rip + 24 := congrArg (· + 1) r1
    generalize (q1.set .rcx 1).next = q2 at k02 a2 e2 r2
    have k08 := ((((k0.trans k4).trans k5).trans k6).trans k7).trans k8
    have F2 := F0.frame k02
    refine put_leads F2 hq.placed (by rw [r2]; exact m2) ?_
    rw [a2]
    have far : ∀ l, l < I.base ∨ I.base + I.own ≤ l →
        S.wordOf (q2.put a (8 * b)).next.view l = S.wordOf (S.zeroed q8.view (8 * b) (8 * R.num w)) l := fun l hl =>
      (word_put F2 hq.placed hl).trans ((k02.word l (hl.imp
        (fun h => by rw [F0.first]; exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
        id)).trans (by rw [v0]))
    have H3 : Holds P (R.setArr a (some (List.replicate (R.num w) 0))) (upd B a b) ((b, R.num w) :: L)
        (q2.put a (8 * b)).next := by
      refine H8.grant hnone hq (hsz.symm ▸ hz) ?_ hpos hm.1 hm.2.2 hd ((F2.put a (8 * b)).frame (t := 0) frame_next)
        (seat_put hbb) (fun r hr hlt => ?_) (fun l hl ho => (far l hl).trans (S.wordOf_apart ho))
        (fun l h1 h2 => (far l (.inr (Nat.le_trans H8.fixed.small.1 (Nat.le_trans hb' h1)))).trans
            (S.wordOf_zeroed ⟨h1, h2⟩))
        ((put_mapped (p := q2)).trans (k02.mapped.trans n0))
      · rw [hsz, k08.seat (P.fits w hz.1)]; exact hO
      · refine (seat_other hr).trans ((k02.seat (P.fits r hlt)).trans ?_)
        rw [seat, seat]
        cases hr' : cellOf r with
        | reg g => exact g0 g (cellOf_reg hr').1
        | slot i =>
          have hi : i < I.own := Nat.lt_of_lt_of_le (P.fits r hlt i hr') (Nat.le_trans (Nat.le_add_right _ _) P.room)
          show S.wordOf q0.view (q0.reg .rbp / 8 + i) = S.wordOf q8.view (q8.reg .rbp / 8 + i)
          rw [v0, F0.first, H8.fixed.first]
          exact S.wordOf_apart (.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _)
            (Nat.le_trans H8.fixed.small.1 hb')))
    have e3 : (q2.put a (8 * b)).next.reg .rcx = 1 := (put_reg (p := q2) rfl).trans e2
    have r3 : (q2.put a (8 * b)).next.rip = p.rip + 25 := by
      show (q2.put a (8 * b)).rip + 1 = _
      rw [put_rip, r2]
    generalize (q2.put a (8 * b)).next = q3 at H3 e3 r3
    refine put_leads H3.fixed hx.placed (by rw [r3]; exact m3) ?_
    rw [e3]
    have H4 := H3.setNum hx one_word
    have r4 : (q3.put s 1).next.rip = p.rip + 26 := by
      show (q3.put s 1).rip + 1 = _
      rw [put_rip, r3]
    refine go_leads (i := .jmp (p.rip + 28)) (by rw [r4]; exact m4) rfl trivial fun _ => ?_
    exact close' hst h.fine (hF _ rfl) trivial (H4.frame (.of (fun _ _ => rfl) rfl rfl))

end Gabbro.Core.Lang.M0a.OnS.Forward
