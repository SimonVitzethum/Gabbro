module

public import Core.Lang.M0a.Proofs.Image.Sim.Atoms

/-
  The instructions of the lines that ask the host: a message, a look for an answer, a room that goes back, the end; and
  the question, which has no instruction. A theorem a form.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} {R : Regs}
  {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {a : Atom} {t : Nat}

/-- What a call leaves is free. -/
theorem frame_answer {r c e : Nat} : Frame I t p (p.answer r c e) :=
  (((frame_set (g := .rax) rfl r).trans (frame_set (g := .rcx) rfl c)).trans (frame_set (g := .r11) rfl e)).trans
    (.of (fun _ _ => rfl) rfl rfl)

/-- *send z v c*. -/
theorem send_form {z v c : Nat} (h : Rel P M ⟨R, B, L, .atom (.send z v c) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.send z v c) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hz, hv⟩ := h.fit
  subst ho'
  have hs := h.stand
  have hW := h.holds.words.num
  have hc : R.num z = c := Classical.not_not.mp h.sound.1
  have hb : c < 2 ^ 64 := hc ▸ hW z
  refine num_leads (t := P.tmp) rfl hs.1 fun q1 k1 r1 e1 _ => ?_
  have H1 := h.holds.frame k1
  refine fetch_leads (t := P.tmp) H1.fixed hz.placed rfl (H1.num z hz) (hW z) (by rw [r1]; exact hs.2.1)
    fun q2 k2 r2 e2 f2 => ?_
  have H2 := H1.frame k2
  refine fetch_leads (t := P.tmp) H2.fixed hv.placed rfl (H2.num v hv) (hW v) (by rw [r2, r1]; exact hs.2.2.1)
    fun q3 k3 r3 e3 f3 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 k4 r4 e4 f4 => ?_
  have H4 := (H2.frame k3).frame k4
  have hst : (⟨R, B, L, .atom (.send z v c) k, K, false⟩ : Mid).Step (some (.send c (R.num v)))
      ⟨R, B, L, k, K, false⟩ := .send hc
  refine .take (.send (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) (e4.trans (word_small one_word)) ?_
    ((f4 .rsi nofun).trans ((f3 .rsi nofun).trans (e2.trans hc))) ((f4 .rdx nofun).trans e3)
    H4.fixed.zero10 H4.fixed.zero8 hst fun r x e _ => ?_)
  · rw [f4 .rdi nofun, f3 .rdi nofun, f2 .rdi nofun, e1, word_word, word_small hb]
  · have hr : (q4.answer r x e).rip = p.rip + 5 := by show q4.rip + 1 = _; rw [r4, r3, r2, r1]
    exact close' (n := 5) (hst.fine h.fine rfl) (h.next _ hr) trivial (H4.frame frame_answer) hr (Nat.succ_ne_zero _)

/-- *ask z*: the message before it asked already. -/
theorem ask_form {z : Nat} (h : Rel P M ⟨R, B, L, .atom (.ask z) k, K, false⟩ d p) :
    ∃ e, (⟨R, B, L, .atom (.ask z) k, K, false⟩ : Mid).Step e ⟨R, B, L, k, K, false⟩ ∧ Quiet e ∧
      Rel P M ⟨R, B, L, k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', _⟩ := h.fit
  subst ho'
  exact ⟨_, .ask, trivial, rfl, rfl, Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) .ask h.fine rfl,
    ⟨.no, h.next p rfl, trivial⟩, h.holds⟩

/-- *take m m*: the thread waits, until there is an answer or a signal ends the call. -/
theorem wait_form {m : Nat} {o o' : Owed} (h : Starts P M R B L (.take m m) k K p o o') (ho : o = .asks m)
    (ho' : o' = .waits m) (hm : P.Is m .loose) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.take m m) k, K, false⟩ .no p := by
  subst ho ho'
  have hs := h.stand
  rw [Atom.image, takeI, if_pos rfl] at hs
  refine fetch_leads (t := P.tmp) h.holds.fixed hm.placed rfl h.owes (h.holds.words.num m) hs.1
    fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hs.2.1) fun q2 k2 r2 _ f2 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 k3 r3 e3 f3 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 k4 r4 e4 f4 => ?_
  have H4 := (((h.holds.frame k1).frame k2).frame k3).frame k4
  have hdx : q4.reg .rdx = 1 := (f4 .rdx nofun).trans (e3.trans (word_small one_word))
  -- what ended the call is kept, and the flag says that something did
  have last : ∀ (w : Option Nat) (hw : ∀ y ∈ w, y < wordBound) (n c e : Nat), n < 2 ^ 64 →
      (w = some n ∨ w = none ∧ n = 2 ^ 64 - 4) →
      Leads I (Next P M p.rip) ⟨R.setMsg m w, B, L, k, K, false⟩ .no (q4.answer n c e) := fun w hw n c e hn hwn => by
    have hf := H4.frame (frame_answer (r := n) (c := c) (e := e))
    have hr0 : (q4.answer n c e).rip = p.rip + 5 := by show q4.rip + 1 = _; rw [r4, r3, r2, r1]
    have ha : (q4.answer n c e).reg .rax = n := word_small hn
    refine put_leads hf.fixed hm.placed (by rw [hr0]; exact hs.2.2.2.2.2.1) ?_
    rw [ha]
    have hr : ((q4.answer n c e).put m n).next.rip = p.rip + 6 := by
      show ((q4.answer n c e).put m n).rip + 1 = _
      rw [put_rip, hr0]
    refine close' (n := 6) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.take hw) h.fine rfl) (h.next _ hr) ?_
      ((hf.setLoose hm hn (h.holds.words.setMsg m hw) rfl rfl (fun _ _ => rfl) fun x hx => if_neg hx).frame
          frame_next) hr
      (Nat.succ_ne_zero _)
    refine ⟨?_, ?_⟩
    · show ((q4.answer n c e).put m n).reg .rdx = 1
      rw [put_reg rfl]
      exact hdx
    · show Heard _ m (seat ((q4.answer n c e).put m n) m)
      rw [seat_put hn]
      have h1 : (R.setMsg m w).msg m = w := if_pos rfl
      exact ⟨hn, by rw [h1]; exact hwn⟩
  refine .take (.wait (q := R.num m) (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) (P.waits m hm.1 hm.2.1).1 e4 ?_
    (fun w hw => ?_) ⟨_, .take nofun, fun c e => last none nofun _ c e (Nat.sub_lt (Nat.two_pow_pos 64)
      (Nat.succ_pos 3)) (.inr ⟨rfl, rfl⟩)⟩)
  · rw [f4 .rdi nofun, f3 .rdi nofun, f2 .rdi nofun, e1]
  · have hw' : ∀ y ∈ some w, y < wordBound := fun y hy => by cases hy; exact hw
    exact ⟨_, .take hw', fun c e => last _ hw' w c e hw (.inl rfl)⟩

/-- A thread at the line *take m m* comes to the call that waits, by instructions only. -/
theorem wait_ready {w : Mid} {m : Nat} (h : Rel P M ⟨R, B, L, .atom (.take m m) k, K, false⟩ d p) :
    Leads I (fun _ e q => e = .no ∧ I.code q.rip = some (.syscall, none) ∧ I.waits ∧ q.reg .rax = 0) w d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  rcases h.fit with ⟨_, _, hm, hx⟩ | ⟨ho, _, _, hm⟩
  · exact absurd rfl (hm.ne hx nofun)
  subst ho
  have hs := h.stand
  rw [Atom.image, takeI, if_pos rfl] at hs
  refine fetch_leads (t := P.tmp) h.holds.fixed hm.placed rfl h.owes (h.holds.words.num m) hs.1
    fun q1 _ r1 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hs.2.1) fun q2 _ r2 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 _ r3 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 _ r4 e4 _ => ?_
  exact .here ⟨rfl, by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1, (P.waits m hm.1 hm.2.1).1, e4⟩

/-- *take m p*. -/
theorem take_form {m x : Nat} (h : Rel P M ⟨R, B, L, .atom (.take m x) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.take m x) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  rcases h.fit with ⟨_, ho', hm, hx⟩ | ⟨ho, ho', rfl, hm⟩
  swap
  · exact wait_form h ho ho' hm
  subst ho'
  have hs := h.stand
  rw [Atom.image, takeI, if_neg (hm.ne hx nofun)] at hs
  refine fetch_leads (t := P.tmp) h.holds.fixed hx.placed rfl (h.holds.num x hx) (h.holds.words.num x) hs.1
    fun q1 k1 r1 e1 _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hs.2.1) fun q2 k2 r2 _ f2 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 k3 r3 e3 f3 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 k4 r4 e4 f4 => ?_
  have H4 := (((h.holds.frame k1).frame k2).frame k3).frame k4
  -- the answer is kept, and the flag stays in `rdx`
  have last : ∀ (w : Option Nat) (hw : ∀ y ∈ w, y < wordBound) (q : Pt), Frame I P.tmp q4 q → q.rip = p.rip + 5 →
      q.reg .rax = w.getD 0 → q.reg .rdx = (if w.isSome then 1 else 0) →
      Leads I (Next P M p.rip) ⟨R.setMsg m w, B, L, k, K, false⟩ .no q := fun w hw q kq rq ha hd => by
    refine put_leads (H4.frame kq).fixed hm.placed (by rw [rq]; exact hs.2.2.2.2.2.1) ?_
    rw [ha]
    have hr : (q.put m (w.getD 0)).next.rip = p.rip + 6 := by
      show (q.put m (w.getD 0)).rip + 1 = _
      rw [put_rip, rq]
    refine close' (n := 6) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.take hw) h.fine rfl) (h.next _ hr) ?_
      (((H4.frame kq).setMsg hm hw).frame frame_next) hr (Nat.succ_ne_zero _)
    show (q.put m (w.getD 0)).reg .rdx = if (if m = m then w else R.msg m).isSome then 1 else 0
    rw [put_reg rfl, if_pos rfl]
    exact hd
  have hdx : q4.reg .rdx = 1 := (f4 .rdx nofun).trans (e3.trans (word_small one_word))
  refine .take (.look (q := R.num x) (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) (e4.trans rfl) ?_ hdx
    (fun w hw => ?_) ?_)
  · rw [f4 .rdi nofun, f3 .rdi nofun, f2 .rdi nofun, e1]
  · have hw' : ∀ y ∈ some w, y < wordBound := fun y hy => by cases hy; exact hw
    exact ⟨_, .take hw', fun c e => last _ hw' _ frame_answer
      (by show q4.rip + 1 = _; rw [r4, r3, r2, r1]) (word_small hw) hdx⟩
  · refine ⟨_, .take nofun, fun c e => last none nofun _ ?_ (by show q4.rip + 1 = _; rw [r4, r3, r2, r1]) rfl rfl⟩
    exact (((frame_set (g := .rax) rfl 0).trans (frame_set (g := .rdx) rfl 0)).trans
      (frame_set (g := .rcx) rfl c)).trans ((frame_set (g := .r11) rfl e).trans (.of (fun _ _ => rfl) rfl rfl))

/-- *free a*. -/
theorem free_form {c : Nat} (hb : I.cell c = none) (h : Rel P M ⟨R, B, L, .atom (.free c) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.free c) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho'⟩ := h.fit
  subst ho'
  obtain ⟨ws, hc⟩ := Option.ne_none_iff_exists'.mp h.sound.1
  have hs : Stand I p.rip (freeBy c (I.size c) (I.cell c)) := h.stand
  have hF : ∀ q : Pt, q.rip = p.rip + (freeBy c (I.size c) (I.cell c)).length → Follow P K .no k q.rip := h.next
  rw [hb] at hs hF
  have hC := h.holds.cell c ws hb hc
  have hroom := h.holds.rooms _ hC.room
  have hm : 8 * mapWords < 2 ^ 64 := Nat.le_of_ble_eq_true rfl
  have hb1 : 8 * B c < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_right _ _) hroom.2.2.1)) hm
  have hb2 : 8 * ws.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_trans (Nat.le_add_left _ _) hroom.2.2.1)) hm
  have hb3 : ws.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos 7)) hb2
  refine fetch_leads (t := P.tmp) h.holds.fixed hC.is.placed rfl hC.at_ hb1 hs.1 fun q1 k1 r1 e1 _ => ?_
  have H1 := h.holds.frame k1
  refine fetch_leads (t := P.tmp) H1.fixed hC.size.placed rfl (H1.cell c ws hb hc).len hb3 (by rw [r1]; exact hs.2.1)
    fun q2 k2 r2 e2 f2 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 k3 r3 e3 f3 => ?_
  refine alu_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 k4 r4 e4 f4 => ?_
  have H4 := ((H1.frame k2).frame k3).frame k4
  have hdi : q4.reg .rdi = 8 * B c := by rw [f4 .rdi nofun, f3 .rdi nofun, f2 .rdi nofun, e1]
  have hsi : q4.reg .rsi = 8 * ws.length := by
    rw [e4, f3 .rsi nofun, e2, e3]
    show S.word (S.word (ws.length * S.word 8)) = _
    rw [word_word, show S.word 8 = 8 from rfl, Nat.mul_comm, word_small hb2]
  have hst : (⟨R, B, L, .atom (.free c) k, K, false⟩ : Mid).Step (some (.drop (B c) ws.length))
      ⟨R.setArr c none, B, L.erase (B c, ws.length), k, K, false⟩ := .drop hc
  have hf := hst.fine h.fine rfl
  have hmem := (H4.rooms _ hC.room).2.2.2
  refine .take (.drop (r := .rdi) (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) hdi hst hmem hC.room (fun x hx => ?_) ?_
    fun a k h => by cases h; exact hb)
  · obtain ⟨h1, h2⟩ := h.holds.nodup.mem_erase_iff.mp hx
    exact h.holds.others hC.room h2 h1.symm
  refine num_leads (t := P.tmp) rfl (by show I.code (q4.rip + 1) = _; rw [r4, r3, r2, r1]; exact hs.2.2.2.2.2.1)
    fun q5 k5 r5 e5 f5 => ?_
  have k0 : Frame I P.tmp q4 (q4.set .rdx 0).next := (frame_set rfl 0).trans (.of (fun _ _ => rfl) rfl rfl)
  have k6 := k0.trans k5
  have H5 := H4.frame k6
  have hr5 : q5.rip = p.rip + 6 := by rw [r5]; show q4.rip + 1 + 1 = _; rw [r4, r3, r2, r1]
  have hr : ∀ r x e, (q5.answer r x e).rip = p.rip + 7 := fun r x e => congrArg (· + 1) hr5
  refine .take (.unmap (by rw [hr5]; exact hs.2.2.2.2.2.2.1) (e5.trans rfl) ((f5 .rdi nofun).trans hdi)
    ((f5 .rsi nofun).trans hsi) (fun r x e _ => ?_) fun x e => ?_)
  · exact close' (n := 7) hf (hF _ (hr r x e)) trivial
      (((H5.frame (frame_answer (r := r) (c := x) (e := e))).drop hb hc fun _ hm _ => hm)) (hr r x e)
          (Nat.succ_ne_zero _)
  · refine close' (n := 7) hf (hF _ (hr 0 x e)) trivial ?_ (hr 0 x e) (Nat.succ_ne_zero _)
    exact (H5.frame (frame_answer (r := 0) (c := x) (e := e))).drop hb hc fun _ hm hn =>
        (List.mem_erase_of_ne hn).mpr hm

/-- *stop*. -/
theorem stop_form (hy : I.yard = none) (h : Rel P M ⟨R, B, L, .atom .stop k, K, false⟩ d p) :
    Leads I T ⟨R, B, L, .atom .stop k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  have hs : Stand I p.rip (I.ends.stop p.rip) := (stand_app.mp hF.here.stand).1
  rw [Around.stop, show I.ends.yard = none from hy] at hs
  have hL : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
    obtain ⟨a, ws, _, h1, _⟩ := hH.live c hc
    exact nomatch h1.symm.trans (hf.here.2.1 a)
  refine num_leads (t := P.tmp) rfl hs.1 fun q1 k1 r1 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r1]; exact hs.2.1) fun q2 k2 r2 _ _ => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 k3 r3 _ _ => ?_
  have hm := hs.2.2.2.1
  by_cases h0 : I.marked = 0
  · rw [show I.ends.mark = none from if_pos h0] at hm
    refine num_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hm) fun q4 k4 r4 e4 _ => ?_
    exact .take (.exit (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) (e4.trans rfl) (.inr ⟨rfl, h0⟩) hL .stop rfl hy)
  · rw [show I.ends.mark = some (.finishPrivate .rbp) from if_neg h0] at hm
    refine .take (.leave (r := .rbp) (by rw [r3, r2, r1]; exact hm)
      (((hH.frame k1).frame k2).frame k3).fixed.base h0 ?_)
    refine .take (.exit ?_ rfl (.inl rfl) hL .stop rfl hy)
    show I.code (q3.rip + 1) = _
    rw [r3, r2, r1]
    exact hs.2.2.2.2.1

end Gabbro.Core.Lang.M0a.OnS
