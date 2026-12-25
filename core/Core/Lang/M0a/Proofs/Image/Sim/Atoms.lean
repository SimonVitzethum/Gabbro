module

public import Core.Lang.M0a.Proofs.Image.Sim.Rel

/-
  The instructions of the lines that load, store, copy an answer and check a clause, a theorem a form.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {M : Nat} {T : Mid → Due → Pt → Prop} {u : Mid} {d : Due} {p : Pt} {R : Regs}
  {B : Nat → Nat} {L : List (Nat × Nat)} {k : KCode} {K : List KCode} {a : Atom}

/-- What a line that is no `stop` begins with. -/
structure Starts (P : Plan I) (M : Nat) (R : Regs) (B : Nat → Nat) (L : List (Nat × Nat)) (a : Atom) (k : KCode)
    (K : List KCode) (p : Pt) (o o' : Owed) : Prop where
  fine : FineOn (Sound I.yard M) K R (.atom a k)
  sound : Sound I.yard M a R
  holds : Holds P R B L p
  fit : Fit1 P.Is o a o'
  owes : Owes P R p o
  stand : Stand I p.rip (a.image I.size (I.ends) p.rip)
  next : ∀ q : Pt, q.rip = p.rip + (a.image I.size (I.ends) p.rip).length → Follow P K o' k q.rip

theorem Rel.starts (h : Rel P M ⟨R, B, L, .atom a k, K, false⟩ d p) (ha : a ≠ .stop) :
    d = .no ∧ ∃ o o', Starts P M R B L a k K p o o' := by
  obtain ⟨rfl, _, hf, ⟨o, hF, hO⟩, hH⟩ := h
  obtain ⟨o', h1, ht⟩ := hF.here.typed
  obtain ⟨h2, h3⟩ := stand_app.mp hF.here.stand
  refine ⟨rfl, o, o', hf, hf.here, hH, h1, hO, h2, fun q hq => ?_⟩
  rw [hq]
  refine Follow.past (m := .atom a k) ⟨h3, ht⟩ ?_ (fun h => h.resolve_left ha) hF
  exact (Nat.add_assoc _ _ _).trans (congrArg (p.rip + ·) (List.length_append (as := a.image I.size _ p.rip)).symm)

/-- Every word a program has lies below `2 ^ 47`. -/
theorem word_addr {l : Nat} (h : l < mapWords) : 8 * l < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left h (Nat.succ_pos 7)) (Nat.le_of_ble_eq_true rfl)

/-- The address of a word of a cell. -/
theorem word_leads {c i : Nat} {ws : List Nat} (hH : Holds P R B L p) (hb : I.cell c = none)
    (hc : R.arr c = some ws) (hi : P.Is i .num)
    (hl : R.num i < ws.length) (hs : Stand I p.rip (plain (wordAt c i)))
    (hn : ∀ q, Frame I P.tmp p q → q.rip = p.rip + 5 → q.reg .rax = 8 * (B c + R.num i) → Leads I T u .no q) :
    Leads I T u .no p := by
  have hC := hH.cell c ws hb hc
  have hr := hH.rooms _ hC.room
  dsimp only at hr
  have ha : B c + R.num i < mapWords := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) hr.2.2.1
  have hb := word_addr ha
  have hb1 : 8 * B c < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ _)) hb
  have hb2 : R.num i * 8 < 2 ^ 64 := by
    rw [Nat.mul_comm]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_left _ _)) hb
  refine fetch_leads (t := P.tmp) hH.fixed hC.is.placed rfl hC.at_ hb1 hs.1 fun q1 k1 r1 e1 _ => ?_
  have hH1 := hH.frame k1
  refine fetch_leads (t := P.tmp) hH1.fixed hi.placed rfl (hH1.num i hi) (hH.words.num i) (by rw [r1]; exact hs.2.1)
    fun q2 k2 r2 e2 f2 => ?_
  refine num_leads (t := P.tmp) rfl (by rw [r2, r1]; exact hs.2.2.1) fun q3 k3 r3 e3 f3 => ?_
  refine alu_leads (t := P.tmp) rfl (by rw [r3, r2, r1]; exact hs.2.2.2.1) fun q4 k4 r4 e4 f4 => ?_
  refine alu_leads (t := P.tmp) rfl (by rw [r4, r3, r2, r1]; exact hs.2.2.2.2.1) fun q5 k5 r5 e5 _ => ?_
  refine hn q5 ((((k1.trans k2).trans k3).trans k4).trans k5) (by rw [r5, r4, r3, r2, r1]) ?_
  rw [e5, f4 .rax nofun, f3 .rax nofun, f2 .rax nofun, e1, e4, f3 .rcx nofun, e2, e3]
  show S.word (S.word (8 * B c + S.word (S.word (R.num i * S.word 8)))) = _
  rw [show S.word 8 = 8 from rfl, word_small hb2, word_small hb2, Nat.mul_comm (R.num i), ← Nat.mul_add,
    word_small hb, word_small hb]

/-- The word the program reaches with it. -/
theorem word_reaches {c i : Nat} {ws : List Nat} {m : KCode} (hH : Holds P R B L p) (hb : I.cell c = none)
    (hc : R.arr c = some ws) (hl : R.num i < ws.length) {g : S.GReg} (hg : p.reg g = 8 * (B c + R.num i)) :
    p.addr ⟨g, 0⟩ = 8 * (B c + R.num i) ∧ Reaches I ⟨R, B, L, m, K, false⟩ .no (p.addr ⟨g, 0⟩) := by
  have hC := hH.cell c ws hb hc
  have hr := hH.rooms _ hC.room
  have ha : p.addr ⟨g, 0⟩ = 8 * (B c + R.num i) := by
    show S.word (p.reg g + 0) = _
    rw [hg]
    exact word_small (word_addr (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) hr.2.2.1))
  exact ⟨ha, rfl, _, ha, _, List.mem_cons_of_mem _ hC.room, Nat.le_add_right _ _, Nat.add_lt_add_left hl _⟩

theorem inside_cell {c i : Nat} (h : ¬ ∀ ws, R.arr c = some ws → ws.length ≤ R.num i) :
    ∃ ws, R.arr c = some ws ∧ R.num i < ws.length := by
  obtain ⟨ws, h⟩ := Classical.not_forall.mp h
  obtain ⟨h1, h2⟩ := Classical.not_imp.mp h
  exact ⟨ws, h1, Nat.not_le.mp h2⟩

/-- `rax` into a number register, as the last instruction of a line. -/
theorem put_close {l n x v : Nat} {m : KCode} {e : Option Deed} {o' : Owed} (hf : FineOn (Sound I.yard M) K R m)
    (hs : (⟨R, B, L, m, K, false⟩ : Mid).Step e ⟨R.set x v, B, L, k, K, false⟩) (hq : Quiet e) (ho : o' = .no)
    {g : S.GReg} (hg : p.reg g = v) (hv : v < 2 ^ 64) (hx : P.Is x .num) (hH : Holds P R B L p)
    (hc : I.code p.rip = some (putI x g, none)) (hr : p.rip = l + n)
    (hF : ∀ q : Pt, q.rip = l + n + 1 → Follow P K o' k q.rip) :
    Leads I (Next P M l) ⟨R, B, L, m, K, false⟩ .no p := by
  subst ho
  refine put_leads hH.fixed hx.placed hc ?_
  rw [hg]
  have hrip : (p.put x v).next.rip = l + n + 1 := by
    show (p.put x v).rip + 1 = _
    rw [put_rip, hr]
  exact close (n := n + 1) hs hq hf (hF _ hrip) trivial ((hH.setNum hx hv).frame frame_next) hrip (Nat.succ_ne_zero _)

/-- The place of a lock the thread holds, with its address in register `g`. -/
theorem place_reaches {a c : Nat} {m : KCode} (hH : Holds P R B L p) (hb : I.cell a = some c) {g : S.GReg}
    (hg : p.reg g = S.word (8 * c)) :
    p.addr ⟨g, 0⟩ = 8 * c ∧
      (R.mine a ≠ none → R.arr a ≠ none → Lends I ⟨R, B, L, m, K, false⟩ .no (p.addr ⟨g, 0⟩)) := by
  have h1 := word_small (word_addr (Nat.lt_of_lt_of_le (P.cells a c hb).2.2.1 hH.fixed.small.2))
  have ha : p.addr ⟨g, 0⟩ = 8 * c := by
    show S.word (p.reg g + 0) = _
    rw [hg, Nat.add_zero, h1, h1]
  exact ⟨ha, fun h h' => ⟨rfl, a, c, hb, h, h', ha⟩⟩

theorem cell_yard {a c : Nat} (h : I.cell a = some c) : I.yard ≠ none := fun hy =>
  nomatch (Img.cell_none hy a).symm.trans h

/-- *load x a i*. -/
theorem load_form {x c i : Nat} (h : Rel P M ⟨R, B, L, .atom (.load x c i) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.load x c i) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hx, hi⟩ := h.fit
  obtain ⟨ws, hc, hl⟩ := inside_cell h.sound.1
  have hs : Stand I p.rip (loadBy x c i (I.cell c)) := h.stand
  have hF : ∀ q : Pt, q.rip = p.rip + (loadBy x c i (I.cell c)).length → Follow P K o' k q.rip := h.next
  cases hb : I.cell c with
  | some a =>
    rw [hb] at hs hF
    obtain ⟨hm, w, rfl, -⟩ := h.holds.places.word c ws a hc hb
    have hw : w < 2 ^ 64 := h.holds.words.arr c [w] hc w List.mem_cons_self
    have h0 : R.num i = 0 := Nat.lt_one_iff.mp hl
    refine num_leads (t := P.tmp) rfl hs.1 fun q k1 r1 e1 _ => ?_
    have hH := h.holds.frame k1
    obtain ⟨h3, h4⟩ := place_reaches hH hb e1
    refine .take (.lent (i := .load .rax ⟨.rax, 0⟩) (cell_yard hb) (by rw [r1]; exact hs.2.1) rfl
      (h4 hm (by rw [hc]; exact nofun)) fun _ => ?_)
    show Leads I _ _ .no (q.set .rax (S.read64 q.view (q.addr ⟨.rax, 0⟩))).next
    have he : S.read64 q.view (8 * a) = w := by
      obtain ⟨-, w', h5, h6⟩ := hH.places.word c [w] a hc hb
      cases h5
      exact h6
    rw [h3, he]
    refine put_close (n := 2) h.fine (.load hc (by rw [h0]; rfl)) trivial ho' (g := .rax) (word_small hw) hw hx
      (hH.frame ((frame_set rfl _).trans frame_next)) ?_ ?_ hF
    · show I.code (q.rip + 1) = _
      rw [r1]; exact hs.2.2.1
    · show q.rip + 1 = _
      rw [r1]
  | none =>
  rw [hb] at hs hF
  obtain ⟨h1, h2⟩ := stand_plain.mp hs
  have hw := List.getElem?_eq_getElem hl
  have hv : ws[R.num i] < 2 ^ 64 := h.holds.words.arr c ws hc _ (List.getElem_mem hl)
  refine word_leads h.holds hb hc hi hl h1 fun q k1 r1 e1 => ?_
  have hH := h.holds.frame k1
  obtain ⟨h3, h4⟩ := word_reaches (K := K) (m := .atom (.load x c i) k) hH hb hc hl e1
  refine .take (.go (i := .load .rax ⟨.rax, 0⟩) (by rw [r1]; exact h2.1) rfl h4 fun _ => ?_)
  show Leads I _ _ .no (q.set .rax (S.read64 q.view (q.addr ⟨.rax, 0⟩))).next
  rw [h3]
  have he : S.read64 q.view (8 * (B c + R.num i)) = ws[R.num i] := (hH.cell c ws hb hc).words _ _ hw
  rw [he]
  refine put_close (n := 6) h.fine (.load hc hw) trivial ho' (g := .rax) (word_small hv) hv hx
    (hH.frame ((frame_set rfl _).trans frame_next)) ?_ ?_ hF
  · show I.code (q.rip + 1) = _
    rw [r1]; exact h2.2.1
  · show q.rip + 1 = _
    rw [r1]

/-- *msgPayload x m*. -/
theorem payload_form {x m : Nat} (h : Rel P M ⟨R, B, L, .atom (.payload x m) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.payload x m) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  have hv : (R.msg m).getD 0 < 2 ^ 64 := by
    cases hw : R.msg m with
    | none => exact Nat.two_pow_pos 64
    | some w => exact h.holds.words.msg m w hw
  rcases h.fit with ⟨_, ho', hx, hm⟩ | ⟨ho, ho', hn, hx, hm⟩
  swap
  · -- the word of a wait
    subst ho'
    have hO := h.owes
    rw [ho] at hO
    refine fetch_leads (t := P.tmp) h.holds.fixed hm.placed rfl rfl hO.2.1 h.stand.1 fun q k1 r1 e1 f1 => ?_
    refine put_leads (h.holds.frame k1).fixed hx.placed (by rw [r1]; exact h.stand.2.1) ?_
    rw [e1]
    have hr : (q.put x (seat p m)).next.rip = p.rip + 2 := by
      show (q.put x (seat p m)).rip + 1 = _
      rw [put_rip, r1]
    refine close (n := 2) .payload trivial h.fine (h.next _ hr) ?_ (((h.holds.frame k1).setLoose hx hO.2.1
      (h.holds.words.set x _) rfl rfl (fun y hy => set_num_ne R _ hy) fun _ _ => rfl).frame frame_next) hr
      (Nat.succ_ne_zero _)
    refine ⟨?_, ?_, set_val x hv⟩
    · show (q.put x (seat p m)).reg .rdx = 1
      rw [put_reg rfl, f1 .rdx nofun]
      exact hO.1
    · show Heard _ m (seat (q.put x (seat p m)) x)
      rw [seat_put hO.2.1]
      exact hO.2
  refine fetch_leads (t := P.tmp) h.holds.fixed hm.placed rfl (h.holds.msg m hm) hv h.stand.1 fun q k1 r1 e1 _ => ?_
  exact put_close (n := 1) h.fine .payload trivial ho' e1 hv hx (h.holds.frame k1)
    (by rw [r1]; exact h.stand.2.1) r1 h.next

/-- *msgPresent h m*, the line after the look. -/
theorem present_form {x m : Nat} (h : Rel P M ⟨R, B, L, .atom (.present x m) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.present x m) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  have hO := h.owes
  rcases h.fit with ⟨ho, ho', hx⟩ | ⟨y, ho, ho', hn, hx⟩
  swap
  · -- the thread holds that there was an answer, whatever ended the wait
    subst ho'
    rw [ho] at hO
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := hO
    refine put_leads h.holds.fixed hx.placed h.stand.1 ?_
    rw [h1]
    have hr : (p.put x 1).next.rip = p.rip + 1 := by
      show (p.put x 1).rip + 1 = _
      rw [put_rip]
    have hy : seat (p.put x 1).next y = seat p y := seat_other (Ne.symm hn)
    refine close (n := 1) .present trivial h.fine (h.next _ hr) ?_ ((h.holds.setLoose hx one_word
      (h.holds.words.set x _) rfl rfl (fun y hy => set_num_ne R _ hy) fun _ _ => rfl).frame frame_next) hr
      (Nat.succ_ne_zero _)
    refine ⟨hn, seat_put one_word, by rw [hy]; exact h2, ?_⟩
    rw [hy, set_num_ne R _ (Ne.symm hn), h4]
    rcases h3 with h3 | ⟨h3, h5⟩
    · rw [h3]
      exact .inl ⟨set_val x one_word, rfl⟩
    · rw [h3]
      exact .inr ⟨set_val x (Nat.two_pow_pos 64), rfl, h5⟩
  rw [ho] at hO
  exact put_close (n := 0) h.fine .present trivial ho' hO (by split <;> exact Nat.le_of_ble_eq_true rfl) hx h.holds
    h.stand.1 rfl h.next

/-- *store a i v*. -/
theorem store_form {c i v : Nat} (h : Rel P M ⟨R, B, L, .atom (.store c i v) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.store c i v) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hi, hv⟩ := h.fit
  subst ho'
  obtain ⟨ws, hc, hl⟩ := inside_cell h.sound.1
  have hb := h.holds.words.num v
  have hs : Stand I p.rip (storeBy c i v (I.cell c)) := h.stand
  have hF : ∀ q : Pt, q.rip = p.rip + (storeBy c i v (I.cell c)).length → Follow P K .no k q.rip := h.next
  cases he : I.cell c with
  | some a =>
    rw [he] at hs hF
    refine num_leads (t := P.tmp) rfl hs.1 fun q k1 r1 e1 _ => ?_
    have hH := h.holds.frame k1
    refine fetch_leads (t := P.tmp) hH.fixed hv.placed rfl (hH.num v hv) hb (by rw [r1]; exact hs.2.1)
      fun q2 k2 r2 e2 f2 => ?_
    have hH2 := hH.frame k2
    obtain ⟨h3, h4⟩ := place_reaches hH2 he ((f2 .rax nofun).trans e1)
    refine .take (.lent (i := .store ⟨.rax, 0⟩ .rcx) (cell_yard he) (by rw [r2, r1]; exact hs.2.2.1) rfl
      (h4 (h.holds.places.word c ws a hc he).1 (by rw [hc]; exact nofun)) fun _ => ?_)
    show Leads I _ _ .no { q2.next with view := S.Pending.apply ⟨q2.addr ⟨.rax, 0⟩, S.bytesOf (q2.reg .rcx)⟩ q2.view }
    rw [h3, e2]
    have hr : q2.next.rip = p.rip + 3 := by show q2.rip + 1 = _; rw [r2, r1]
    exact close (n := 3) (.store hc hl) trivial h.fine (hF _ hr) trivial
      ((hH2.writeAt he hc hl hb).frame (.of (fun _ _ => rfl) rfl rfl)) hr (Nat.succ_ne_zero _)
  | none =>
  rw [he] at hs hF
  obtain ⟨h1, h2⟩ := stand_plain.mp hs
  refine word_leads h.holds he hc hi hl h1 fun q k1 r1 e1 => ?_
  have hH := h.holds.frame k1
  refine fetch_leads (t := P.tmp) hH.fixed hv.placed rfl (hH.num v hv) hb (by rw [r1]; exact h2.1)
    fun q2 k2 r2 e2 f2 => ?_
  have hH2 := hH.frame k2
  obtain ⟨h3, h4⟩ := word_reaches (K := K) (m := .atom (.store c i v) k) hH2 he hc hl ((f2 .rax nofun).trans e1)
  refine .take (.go (i := .store ⟨.rax, 0⟩ .rcx) (by rw [r2, r1]; exact h2.2.1) rfl h4 fun _ => ?_)
  show Leads I _ _ .no { q2.next with view := S.Pending.apply ⟨q2.addr ⟨.rax, 0⟩, S.bytesOf (q2.reg .rcx)⟩ q2.view }
  rw [h3, e2]
  have hr : q2.next.rip = p.rip + 7 := by show q2.rip + 1 = _; rw [r2, r1]
  exact close (n := 7) (.store hc hl) trivial h.fine (hF _ hr) trivial
    ((hH2.write he hc hl hb).frame (.of (fun _ _ => rfl) rfl rfl)) hr (Nat.succ_ne_zero _)

/-- *assert r*. -/
theorem assert_form {r : Nat} (h : Rel P M ⟨R, B, L, .atom (.assert r) k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .atom (.assert r) k, K, false⟩ d p := by
  obtain ⟨rfl, o, o', h⟩ := h.starts nofun
  obtain ⟨_, ho', hr⟩ := h.fit
  subst ho'
  refine fetch_leads (t := P.tmp) h.holds.fixed hr.placed rfl (h.holds.num r hr) (h.holds.words.num r) h.stand.1
    fun q k1 r1 e1 _ => ?_
  have hs : (⟨R, B, L, .atom (.assert r) k, K, false⟩ : Mid).Step (some .held) ⟨R, B, L, k, K, false⟩ := .held h.sound.1
  have hrip : (q.set .rax 0).next.rip = p.rip + 2 := congrArg (· + 1) r1
  refine .take (.held (r := .rax) (by rw [r1]; exact h.stand.2.1) (by rw [e1]; exact h.sound.1) hs ?_)
  exact close' (n := 2) (hs.fine h.fine rfl) (h.next _ hrip) trivial
    (h.holds.frame (k1.trans ((frame_set rfl _).trans frame_next))) hrip (Nat.succ_ne_zero _)

end Gabbro.Core.Lang.M0a.OnS
