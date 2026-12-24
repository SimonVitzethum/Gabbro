module

public import Core.Lang.M0a.Proofs.Image.Sim.Calls

/-
  The instructions of an allocation: a size no host maps is refused at once, an answer is taken exactly where the
  contract says that it maps, and the room begins with the mark behind the test.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} {R : Regs}
  {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {t : Nat}

/-- The bits `offPage` tests: those of an address that is the start of no page below `2 ^ 47`. -/
theorem land_offPage {r : Nat} (hr : r < 2 ^ 64) : Nat.land r offPage = 0 ↔ r % 4096 = 0 ∧ r < 2 ^ 47 := by
  have low : offPage % 2 ^ 12 = 2 ^ 12 - 1 := rfl
  have high : offPage / 2 ^ 47 = 2 ^ 17 - 1 := rfl
  have mid : offPage % 2 ^ 47 = 4095 := rfl
  have h17 : r / 2 ^ 47 < 2 ^ 17 := Nat.div_lt_of_lt_mul hr
  constructor
  · intro h
    have h : r &&& offPage = 0 := h
    constructor
    · have h1 : (r &&& offPage) % 2 ^ 12 = 0 := by rw [h, Nat.zero_mod]
      rw [Nat.and_mod_two_pow, low, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod] at h1
      exact h1
    · have h1 : (r &&& offPage) / 2 ^ 47 = 0 := by rw [h, Nat.zero_div]
      rw [Nat.and_div_two_pow, high, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h17] at h1
      exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos 47)).mp h1
  · intro ⟨h1, h2⟩
    show r &&& offPage = 0
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases h47 : i < 47
    · by_cases h12 : i < 12
      · have h3 : (r % 2 ^ 12).testBit i = false := by rw [show r % 2 ^ 12 = 0 from h1, Nat.zero_testBit]
        rw [Nat.testBit_mod_two_pow, decide_eq_true h12, Bool.true_and] at h3
        rw [h3, Bool.false_and]
      · have h3 : (offPage % 2 ^ 47).testBit i = false := by
          rw [mid]
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true rfl : 4095 < 2 ^ 12)
            (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.not_lt.mp h12)))
        rw [Nat.testBit_mod_two_pow, decide_eq_true h47, Bool.true_and] at h3
        rw [h3, Bool.and_false]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (Nat.succ_pos 1) (Nat.not_lt.mp h47))),
        Bool.false_and]

/-- A comparison and the jump behind it. -/
theorem jump_leads {t' : Nat} {g h : S.GReg} {cc : S.Cond} {c : Prop} [Decidable c]
    (h1 : I.code p.rip = some (.cmp g h, none))
    (h2 : I.code (p.rip + 1) = some (.jcc cc t, none)) (hc : cc.holds (S.cmpFlags (p.reg g) (p.reg h)) = decide c)
    (hy : c → ∀ q, Frame I t' p q → q.rip = t → Leads I T u d q)
    (hn : ¬ c → ∀ q, Frame I t' p q → q.rip = p.rip + 2 → q.reg = p.reg → Leads I T u d q) : Leads I T u d p := by
  refine go_leads h1 rfl trivial fun _ => go_leads (i := .jcc cc t) h2 rfl trivial fun _ => ?_
  show Leads I T u d (if cc.holds (S.cmpFlags (p.reg g) (p.reg h)) then _ else _)
  rw [hc]
  by_cases h : c
  · rw [if_pos (decide_eq_true h)]
    exact hy h _ (.of (fun _ _ => rfl) rfl rfl) rfl
  · rw [if_neg (by rw [decide_eq_true_eq]; exact h)]
    exact hn h _ (.of (fun _ _ => rfl) rfl rfl) rfl rfl

/-- Where the contract maps `s` bytes at `r`. -/
def Fits (r s : Nat) : Prop := r % 4096 = 0 ∧ 2 ^ 32 ≤ r ∧ r + s ≤ 2 ^ 47

theorem fits_maps {b n : Nat} : Fits (8 * b) (8 * n) ↔ Maps b n := by
  have h1 : 8 * b % 4096 = 8 * (b % 512) := Nat.mul_mod_mul_left 8 b 512
  have h2 : (2 : Nat) ^ 32 = 8 * ownWord := rfl
  have h3 : (2 : Nat) ^ 47 = 8 * mapWords := rfl
  have up : ∀ {x y}, 8 * x ≤ 8 * y ↔ x ≤ y :=
    ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.succ_pos 7), Nat.mul_le_mul_left 8⟩
  rw [Fits, Maps, h1, h2, h3, ← Nat.mul_add, up, up]
  constructor
  · exact fun ⟨a, b, c⟩ => ⟨b, (Nat.mul_eq_zero.mp a).resolve_left nofun, c⟩
  · exact fun ⟨a, b, c⟩ => ⟨by rw [b], a, c⟩

/-- An answer that fits is a word of a page. -/
theorem fits_word {r s : Nat} (h : Fits r s) : ∃ b, r = 8 * b := by
  refine ⟨r / 8, ?_⟩
  have h1 : r = 4096 * (r / 4096) := by
    have := Nat.div_add_mod r 4096
    rw [h.1] at this
    exact this.symm
  rw [Nat.mul_div_cancel' ⟨512 * (r / 4096), by rw [← Nat.mul_assoc]; exact h1⟩]

/-- The test of the answer. -/
theorem answer_leads {t' r s l e : Nat} (hr : r < 2 ^ 64) (h0 : 0 < s) (hs : s ≤ 2 ^ 47)
    (ha : p.reg .rax = r) (hd : p.reg .rdi = s) (h8 : p.reg .r8 = 0) (hl : p.rip = l)
    (hc : Stand I l (plain [.movRI .rcx offPage, .movRR .rdx .rax, .alu .and .rdx .rcx, .cmp .rdx .r8, .jcc .ne e,
      .movRI .rcx ownBase, .cmp .rax .rcx, .jcc .b e, .movRR .rcx .rax, .alu .add .rcx .rdi, .movRI .rdx (2 ^ 47),
      .cmp .rdx .rcx, .jcc .b e]))
    (hy : Fits r s → ∀ q, Frame I t' p q → q.rip = l + 13 → q.reg .rax = r → q.reg .rdi = s → Leads I T u d q)
    (hn : ¬ Fits r s → ∀ q, Frame I t' p q → q.rip = e → Leads I T u d q) : Leads I T u d p := by
  subst hl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, _⟩ := hc
  refine num_leads (t := t') rfl c1 fun q1 k1 r1 e1 f1 => ?_
  refine copy_leads (t := t') rfl (by rw [r1]; exact c2) fun q2 k2 r2 e2 f2 => ?_
  refine alu_leads (t := t') rfl (by rw [r2, r1]; exact c3) fun q3 k3 r3 e3 f3 => ?_
  have k13 := (k1.trans k2).trans k3
  have hdx : q3.reg .rdx = Nat.land r offPage := by
    have hle : Nat.land r offPage < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left (n := r) (m := offPage)) hr
    rw [e3, e2, f1 .rax nofun, ha, f2 .rcx nofun, e1]
    show S.word (Nat.land (S.word (S.word r)) (S.word (S.word offPage))) = _
    rw [word_word, word_word, word_small hr, show S.word offPage = offPage from rfl, word_small hle]
  have a3 : q3.reg .rax = r := by rw [f3 .rax nofun, f2 .rax nofun, f1 .rax nofun, ha]
  have d3 : q3.reg .rdi = s := by rw [f3 .rdi nofun, f2 .rdi nofun, f1 .rdi nofun, hd]
  have hlt : Nat.land r offPage < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left (n := r) (m := offPage)) hr
  have h47 : 2 ^ 47 + 2 ^ 47 < 2 ^ 64 := Nat.le_of_ble_eq_true rfl
  refine jump_leads (c := ¬ Nat.land r offPage = 0) (by rw [r3, r2, r1]; exact c4) (by rw [r3, r2, r1]; exact c5) ?_
    (fun h q k rq => hn (fun hf => h ((land_offPage hr).mpr ⟨hf.1,
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right h0) hf.2.2⟩)) q (k13.trans k) rq) fun h q4 k4 r4 e4 => ?_
  · show (!decide (S.word (q3.reg .rdx) = S.word (q3.reg .r8))) = _
    rw [hdx, k13.reg .r8 rfl, h8, word_small hlt, word_small (Nat.two_pow_pos 64), decide_not]
  obtain ⟨h1, h2⟩ := (land_offPage hr).mp (Classical.not_not.mp h)
  have r4' : q4.rip = p.rip + 5 := by rw [r4, r3, r2, r1]
  refine num_leads (t := t') rfl (by rw [r4']; exact c6) fun q5 k5 r5 e5 f5 => ?_
  have a5 : q5.reg .rax = r := by rw [f5 .rax nofun, e4, a3]
  have d5 : q5.reg .rdi = s := by rw [f5 .rdi nofun, e4, d3]
  have k15 := (k13.trans k4).trans k5
  refine jump_leads (c := r < 2 ^ 32) (by rw [r5, r4']; exact c7) (by rw [r5, r4']; exact c8) ?_
    (fun h q k rq => hn (fun hf => Nat.not_lt.mpr hf.2.1 h) q (k15.trans k) rq) fun h3 q6 k6 r6 e6 => ?_
  · show decide (S.word (q5.reg .rax) < S.word (q5.reg .rcx)) = _
    rw [a5, e5, word_small hr, word_word]
    rfl
  have r6' : q6.rip = p.rip + 8 := by rw [r6, r5, r4']
  refine copy_leads (t := t') rfl (by rw [r6']; exact c9) fun q7 k7 r7 e7 f7 => ?_
  refine alu_leads (t := t') rfl (by rw [r7, r6']; exact c10) fun q8 k8 r8 e8 f8 => ?_
  refine num_leads (t := t') rfl (by rw [r8, r7, r6']; exact c11) fun q9 k9 r9 e9 f9 => ?_
  have hsum : r + s < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_of_lt_of_le h2 hs) (Nat.le_of_lt h47)
  have c9' : q9.reg .rcx = r + s := by
    rw [f9 .rcx nofun, e8, e7, f7 .rdi nofun, e6, a5, d5]
    show S.word (S.word (S.word r + s)) = _
    rw [word_word, word_small hr, word_small hsum]
  have a9 : q9.reg .rax = r := by rw [f9 .rax nofun, f8 .rax nofun, f7 .rax nofun, e6, a5]
  have d9 : q9.reg .rdi = s := by rw [f9 .rdi nofun, f8 .rdi nofun, f7 .rdi nofun, e6, d5]
  have k19 := (((k15.trans k6).trans k7).trans k8).trans k9
  have r9' : q9.rip = p.rip + 11 := by rw [r9, r8, r7, r6']
  refine jump_leads (c := 2 ^ 47 < r + s) (by rw [r9']; exact c12) (by rw [r9']; exact c13) ?_
    (fun h q k rq => hn (fun hf => Nat.not_lt.mpr hf.2.2 h) q (k19.trans k) rq) fun h4 q k rq eq => ?_
  · show decide (S.word (q9.reg .rdx) < S.word (q9.reg .rcx)) = _
    rw [c9', e9, word_small hsum, word_word]
    rfl
  exact hy ⟨h1, Nat.not_lt.mp h3, Nat.not_lt.mp h4⟩ q (k19.trans k) (by rw [rq, r9']) (by rw [eq, a9]) (by rw [eq, d9])

theorem setArr_none {a : Nat} (h : R.arr a = none) : R.setArr a none = R := by
  have : upd R.arr a none = R.arr := funext fun x => by
    show (if x = a then none else R.arr x) = _
    split
    · rename_i hx; rw [hx, h]
    · rfl
  rw [Regs.setArr, this, h]
  rfl

/-- The refusal: the register of the test is zero, and no cell is there. -/
theorem refuse_leads {a s w l : Nat} {o' : Owed} (hf : FineOn (Sound I.yard M) K ((R.setArr a none).set s 0) k)
    (h0 : R.arr a = none) (hx : P.Is s .num) (hH : Holds P R B L p) (hr : p.rip = l + 27)
    (hc : I.code (l + 27) = some (putI s .r8, none)) (ho : o' = .no)
    (hF : ∀ q : Pt, q.rip = l + 28 → Follow P K o' k q.rip) :
    Leads I (Next P M l) ⟨(R.setArr a none).set s 0, B, L, k, K, false⟩ .no p := by
  subst ho
  refine put_leads hH.fixed hx.placed (by rw [hr]; exact hc) ?_
  have h8 := hH.fixed.zero8
  rw [h8]
  have hrip : (p.put s 0).next.rip = l + 28 := by
    show (p.put s 0).rip + 1 = _
    rw [put_rip, hr]
  refine close' (n := 28) hf (hF _ hrip) trivial ?_ hrip (Nat.succ_ne_zero _)
  rw [setArr_none h0]
  exact (hH.setNum hx (Nat.two_pow_pos 64)).frame frame_next

/-- *allocS a s w*. -/
theorem alloc_form {a s w : Nat} (h : Rel P M ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨ho, ho', ha, hq, hx⟩ := h.fit
  have hO := h.owes
  subst ho ho'
  obtain ⟨hz, hO⟩ := hO
  obtain ⟨hn0, ⟨hnone, _⟩, _⟩ := h.sound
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
  -- the way of every refusal
  have refuse : ∀ q, Holds P R B L q → q.rip = p.rip + 27 →
      Leads I (Next P M p.rip) ⟨(R.setArr a none).set s 0, B, L, k, K, false⟩ .no q := fun q Hq rq =>
    refuse_leads (w := w) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.noRoom (a := a) (s := s) hn0) h.fine rfl)
      hnone.1 hx
      Hq rq m5 rfl hF
  refine fetch_leads (t := P.tmp) hH.fixed hz.placed rfl hO hW c1 fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact c2) fun q2 k2 r2 e2 f2 => ?_
  have H2 := (hH.frame k1).frame k2
  have r2' : q2.rip = p.rip + 2 := by rw [r2, r1]
  refine jump_leads (t' := P.tmp) (c := mapWords < R.num w) (by rw [r2']; exact c3) (by rw [r2']; exact c4) ?_
    (fun h q k rq => .quiet (.noRoom hn0) h (refuse q (H2.frame k) rq)) fun hle q3 k3 r3 e3 => ?_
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
  refine .take (.map (by rw [r8']; exact c10) e8 d8 hpos hle (fun b c e hm hd => ?_)
    ⟨_, .noRoom hn0, fun r c e hr hno => ?_⟩)
  swap
  · refine answer_leads (t' := P.tmp) (r := r) (s := 8 * R.num w) (l := p.rip + 10) hr
      (Nat.mul_pos (Nat.succ_pos 7) hpos) hb8
      (word_small hr) d8 H8.fixed.zero8 (congrArg (· + 1) r8') hs2 (fun hf => ?_) fun _ q kq rq =>
        refuse q ((H8.frame frame_answer).frame kq) rq
    obtain ⟨b, rfl⟩ := fits_word hf
    exact absurd (fits_maps.mp hf) (hno b rfl)
  · obtain ⟨hb', hoff⟩ := H8.fresh hpos hm.1 hd
    have hst : (⟨R, B, L, .atom (.allocS a s w) k, K, false⟩ : Mid).Step (some (.room b (R.num w)))
        ⟨(R.setArr a (some (List.replicate (R.num w) 0))).set s 1, upd B a b, (b, R.num w) :: L, k, K, false⟩ :=
      .room hn0 hoff hm
    refine ⟨_, hst, ?_⟩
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
      refine H8.grant hnone.1 hq (hsz.symm ▸ hz) ?_ hpos hm.1 hm.2.2 hd ((F2.put a (8 * b)).frame (t := 0) frame_next)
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
    exact close' (n := 28) (hst.fine h.fine rfl) (hF _ rfl) trivial (H4.frame (.of (fun _ _ => rfl) rfl rfl)) rfl
      (Nat.succ_ne_zero _)

end Gabbro.Core.Lang.M0a.OnS
