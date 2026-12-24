module

public import Core.Lang.M0a.Proofs.Image.Sim.Rooms
public import Core.Lang.M0a.Proofs.Image.Tree
public import Core.Lang.M0a.Proofs.B.Lock.Own

/-
  The relation between the lines of a tree and a thread that runs its image: the thread is at the instructions of the
  line, what stands behind the block follows where the block ends, and the registers and rooms are held.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

/-- The lines come to a `stop` before their end. -/
def Closes : KCode → Prop
  | .done => False
  | .set _ _ k | .cond _ _ k | .loop _ _ k | .alt _ _ _ k => Closes k
  | .atom a k => a = .stop ∨ Closes k

variable {I : Img}

/-- The image of the lines `k` at address `l`. -/
abbrev Plan.tree (P : Plan I) (k : KCode) (l : Nat) : SCode := k.image I.size (I.ends) P.tmp l

/-- The image of `k` stands at `l`, and its registers have their roles. -/
structure Here (P : Plan I) (o : Owed) (k : KCode) (l : Nat) : Prop where
  stand : Stand I l (P.tree k l)
  typed : Typed P.Is P.Reads o k

/-- The image of `k` stands at `l`, and behind it, or where a jump there leads, that of the lines after its block. -/
def Follow (P : Plan I) : List KCode → Owed → KCode → Nat → Prop
  | [], o, k, l => Here P o k l ∧ Closes k
  | m :: K, o, k, l => Here P o k l ∧ ∃ l', (l + (P.tree k l).length = l' ∨
      I.code (l + (P.tree k l).length) = some (.jmp l', none)) ∧ Follow P K .no m l'

/-- What a wait left is `w`: the answer, or `2 ^ 64 - 4` where there was none. -/
def Heard (R : Regs) (m w : Nat) : Prop := w < 2 ^ 64 ∧ (R.msg m = some w ∨ R.msg m = none ∧ w = 2 ^ 64 - 4)

/-- What the line before left. -/
def Owes (P : Plan I) (R : Regs) (p : Pt) : Owed → Prop
  | .no => True
  | .size w => P.Is w .size ∧ seat p w = R.num w
  | .took m => p.reg .rdx = if (R.msg m).isSome then 1 else 0
  | .asks m => seat p m = R.num m
  | .waits m => p.reg .rdx = 1 ∧ Heard R m (seat p m)
  | .reads m y => p.reg .rdx = 1 ∧ Heard R m (seat p y) ∧ R.num y = (R.msg m).getD 0
  | .got h y => h ≠ y ∧ seat p h = 1 ∧ seat p y < 2 ^ 64 ∧
    (R.num h = 1 ∧ R.num y = seat p y ∨ R.num h = 0 ∧ R.num y = 0 ∧ seat p y = 2 ^ 64 - 4)

/-- What a line needs of the memory of its context (`InHand`); one that starts, waits, takes a
    lock or gives memory back needs none. -/
def Roomed (M : Nat) : Atom → Regs → Prop
  | .more _ _, _ | .free _, _ => True
  | .stop, S => ∀ a, S.arr a = none
  | a, S => InHand M 0 a S

theorem Roomed.of {a : Atom} {S : Regs} {M : Nat} {me : Ref.Ctx} (h : InHand M me a S) : Roomed M a S := by
  cases a with
  | more | free => trivial
  | stop => exact h.1
  | _ => exact h

/-- What holds at every line of a program in order whose memory is `M`. An image without a yard has no place for a
    second context, so its lines have no form of one. -/
def Sound (y : Option Yard) (M : Nat) (a : Atom) (S : Regs) : Prop :=
  ¬ a.Breaks S ∧ Roomed M a S ∧ (y = none → a.Plain)

/-- The thread `p` is at the line the program `u` comes to. -/
structure Rel (P : Plan I) (M : Nat) (u : Mid) (d : Due) (p : Pt) : Prop where
  due : d = .no
  over : u.over = false
  fine : FineOn (Sound I.yard M) u.rest u.regs u.now
  at_ : ∃ o, Follow P u.rest o u.now p.rip ∧ Owes P u.regs p o
  holds : Holds P u.regs u.base u.rooms p

/-- The same at an instruction behind `l`. -/
def Next (P : Plan I) (M l : Nat) (u : Mid) (d : Due) (p : Pt) : Prop := Rel P M u d p ∧ l < p.rip

variable {P : Plan I} {M l n : Nat} {u v : Mid} {p q : Pt} {R V : Regs} {B B' : Nat → Nat} {L L' : List (Nat × Nat)}
  {k m x : KCode} {K : List KCode} {o o' : Owed} {e : Option Deed}

theorem Follow.here : ∀ {K : List KCode}, Follow P K o k l → Here P o k l
  | [], h => h.1
  | _ :: _, h => h.1

/-- The lines at the end of `m` have the same behind them. -/
theorem Follow.past {l' : Nat} (hk : Here P o' k l') (hl : l' + (P.tree k l').length = l + (P.tree m l).length)
    (hc : Closes m → Closes k) : ∀ {K : List KCode}, Follow P K o m l → Follow P K o' k l'
  | [], h => ⟨hk, hc h.2⟩
  | _ :: _, ⟨_, l2, h1, h2⟩ => ⟨hk, l2, by rw [hl]; exact h1, h2⟩

/-- A block `x`, and `k` behind it. -/
theorem Follow.block {l' lx : Nat} (h : Follow P K o m l) (hx : Here P .no x lx)
    (hj : lx + (P.tree x lx).length = l' ∨ I.code (lx + (P.tree x lx).length) = some (.jmp l', none))
    (hk : Here P .no k l') (hl : l' + (P.tree k l').length = l + (P.tree m l).length) (hc : Closes m → Closes k) :
    Follow P (k :: K) .no x lx := ⟨hx, l', hj, h.past hk hl hc⟩

theorem stand_app {l : Nat} {c d : SCode} : Stand I l (c ++ d) ↔ Stand I l c ∧ Stand I (l + c.length) d :=
  AllAt.append

/-- The line is done: a step of the lines no instruction shows, and the thread is at the next line. -/
theorem close (hs : (⟨R, B, L, m, K, false⟩ : Mid).Step e ⟨V, B', L', k, K, false⟩) (hq : Quiet e)
    (hf : FineOn (Sound I.yard M) K R m) (hF : Follow P K o' k q.rip) (hO : Owes P V q o') (hH : Holds P V B' L' q)
    (hr : q.rip = l + n) (hn : n ≠ 0) : Leads I (Next P M l) ⟨R, B, L, m, K, false⟩ .no q :=
  .quiet hs hq (.here ⟨⟨rfl, rfl, hs.fine hf rfl, ⟨o', hF, hO⟩, hH⟩, by rw [hr]; omega⟩)

/-- The same where an instruction already was the step. -/
theorem close' {K' : List KCode} (hf : FineOn (Sound I.yard M) K' V k) (hF : Follow P K' o' k q.rip)
    (hO : Owes P V q o')
    (hH : Holds P V B' L' q) (hr : q.rip = l + n) (hn : n ≠ 0) :
    Leads I (Next P M l) ⟨V, B', L', k, K', false⟩ .no q :=
  .here ⟨⟨rfl, rfl, hf, ⟨o', hF, hO⟩, hH⟩, by rw [hr]; omega⟩

/-- Only a moved thread is at another instruction, so the first move is there. -/
theorem Leads.moves {T : Mid → Due → Pt → Prop} {d : Due} (h : Leads I T u d p) (hn : ∀ u d, ¬ T u d p) :
    ∃ v, Relation.ReflTransGen (fun u v => ∃ e, u.Step e v ∧ Quiet e) u v ∧ Takes I (Leads I T) v d p := by
  induction h with
  | here h => exact absurd h (hn _ _)
  | quiet h1 h2 _ ih =>
    obtain ⟨w, h3, h4⟩ := ih hn
    exact ⟨w, .head ⟨_, h1, h2⟩ h3, h4⟩
  | move T' h1 h2 _ => exact ⟨_, .refl, h1.mono h2⟩

/-- After a line that gives a size there is the allocation that takes it. -/
theorem owed_size {w : Nat} (h : Typed P.Is P.Reads (.size w) k) :
    ∃ s k', k = .atom (.allocS (w + 1) s w) k' ∧ P.Is (w + 1) .hand ∧ P.Is s .num ∧ Typed P.Is P.Reads .no k' := by
  cases k with
  | done => cases h
  | set => rcases h with ⟨h, _⟩ | ⟨_, _, h, _⟩ <;> cases h
  | cond | loop | alt => cases h.1
  | atom a k =>
    obtain ⟨o', h1, h2⟩ := h
    cases a with
    | allocS a s w' =>
      obtain ⟨h3, h4, h5, h6, h7⟩ := h1
      cases h3
      subst h4 h5
      exact ⟨s, k, rfl, h6, h7, h2⟩
    | take | payload => rcases h1 with h1 | h1 <;> cases h1.1
    | present => rcases h1 with h1 | ⟨_, h1⟩ <;> cases h1.1
    | _ => cases h1.1

theorem length_plain (is : List S.SInstr) : (plain is).length = is.length := List.length_map _

/-- The word of a wait: what the thread holds and what the registers of the text say have the same value. -/
theorem answer_val {h y w : Nat} (hw : w < 2 ^ 64)
    (hr : R.num h = 1 ∧ R.num y = w ∨ R.num h = 0 ∧ R.num y = 0 ∧ w = 2 ^ 64 - 4) : (KExpr.answer h y).val R = w := by
  have h1 : (1 + 2 ^ 64 - 1 % 2 ^ 64 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 = 0 := rfl
  have h2 : ((0 + 2 ^ 64 - 1 % 2 ^ 64 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 + 0) % 2 ^ 64 = 2 ^ 64 - 4 := rfl
  show ((R.num h + 2 ^ 64 - 1 % 2 ^ 64 % 2 ^ 64) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 + R.num y) % 2 ^ 64 = w
  rcases hr with ⟨h3, h4⟩ | ⟨h3, h4, rfl⟩
  · rw [h3, h4, h1, Nat.zero_add, Nat.mod_eq_of_lt hw]
  · rw [h3, h4, h2]

/-- The last line of a wait. -/
theorem answer_form {r h y : Nat} (hf : FineOn (Sound I.yard M) K R (.set r (.answer h y) k))
    (hF : Follow P K (.got h y) (.set r (.answer h y) k) p.rip) (hO : Owes P R p (.got h y))
    (hH : Holds P R B L p) (h1 : P.Is h .loose) (h2 : P.Is y .loose) (h3 : P.Is r .num)
    (ht : Typed P.Is P.Reads .no k) :
    Leads I (Next P M p.rip) ⟨R, B, L, .set r (.answer h y) k, K, false⟩ .no p := by
  obtain ⟨hn, h4, h5, h6⟩ := hO
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨hs, hk⟩ := stand_app.mp hs
  obtain ⟨hs, hp⟩ := stand_plain.mp hs
  -- the registers as the thread holds them
  let V : Regs := { R with num := fun x => if x = h then 1 else if x = y then seat p y else R.num x }
  have hV : ∀ x, V.num x < wordBound := fun x => by
    show (if x = h then 1 else if x = y then seat p y else R.num x) < _
    split
    · exact one_word
    · split
      · exact h5
      · exact hH.words.num x
  have hv1 : V.num h = 1 := if_pos rfl
  have hv2 : V.num y = seat p y := (if_neg (Ne.symm hn)).trans (if_pos rfl)
  have hK : Kept p V P.tmp (.answer h y) := fun x hx => by
    rcases answer_regs.mp hx with rfl | rfl
    · exact ⟨P.fits _ h1.1, h4.trans hv1.symm⟩
    · exact ⟨P.fits _ h2.1, hv2.symm⟩
  refine eval_leads hV (.answer h y) hH.fixed hK
    (Nat.le_trans (Nat.add_le_add_left (P.waits h h1.1 h1.2.1).2 _) P.room) hs fun q hq hr he => ?_
  have hH' := hH.frame hq
  refine put_leads hH'.fixed h3.placed (by rw [hr]; exact hp.1) ?_
  rw [he, answer_val h5 (.inl ⟨hv1, hv2⟩), ← answer_val (R := R) h5 h6]
  have hrip : (q.put r ((KExpr.answer h y).val R)).next.rip =
      p.rip + (plain ((KExpr.answer h y).evalI P.tmp ++ [putI r .rax])).length := by
    show (q.put r _).rip + 1 = _
    rw [put_rip, hr, length_plain, List.length_append]
    rfl
  refine close (o' := .no) .set trivial hf ?_ trivial
    ((hH'.setNum h3 (val_lt hH.words.num _)).frame frame_next) hrip
    (by rw [length_plain, List.length_append]; exact Nat.succ_ne_zero _)
  rw [hrip]
  refine Follow.past (m := .set r (.answer h y) k) ⟨hk, ht⟩ ?_ (fun h => h) hF
  rw [Plan.tree, Plan.tree, KCode.image, List.length_append, Nat.add_assoc]

/-- *set r e*. -/
theorem set_form {r : Nat} {e : KExpr} {d : Due} (h : Rel P M ⟨R, B, L, .set r e k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .set r e k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, hO⟩, hH⟩ := h
  dsimp only at hf hF hH hO
  rcases hF.here.typed with ⟨rfl, hX, o', hro, ht⟩ | ⟨h, y, rfl, rfl, h1, h2, h3, ht⟩
  swap
  · exact answer_form hf hF hO hH h1 h2 h3 ht
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h2⟩ := stand_app.mp hs
  obtain ⟨h3, h4⟩ := stand_plain.mp h1
  have hv := val_lt hH.words.num e
  have hlen : (plain (e.evalI P.tmp ++ [putI r .rax])).length = (e.evalI P.tmp).length + 1 := by
    rw [length_plain, List.length_append]; rfl
  have hP : Placed I r := hro.elim (fun h => h.2.placed) fun h => h.elim (fun h => h.2.placed) fun h => h.2.placed
  have hstep : (⟨R, B, L, .set r e k, K, false⟩ : Mid).Step none ⟨R.set r (e.val R), B, L, k, K, false⟩ := .set
  refine eval_leads hH.words.num e hH.fixed (hH.kept hX) (Nat.le_trans (Nat.add_le_add_left hX.2 _) P.room) h3
    fun q hq hr he => ?_
  have hH' := hH.frame hq
  refine put_leads hH'.fixed hP (by rw [hr]; exact h4.1) ?_
  rw [he]
  have hrip : (q.put r (e.val R)).next.rip = p.rip + (plain (e.evalI P.tmp ++ [putI r .rax])).length := by
    show (q.put r (e.val R)).rip + 1 = _
    rw [put_rip, hr, hlen]; rfl
  have hF' : Follow P K o' k (q.put r (e.val R)).next.rip := by
    rw [hrip]
    refine Follow.past (m := .set r e k) ⟨h2, ht⟩ ?_ (fun h => h) hF
    rw [Plan.tree, Plan.tree, KCode.image, List.length_append, Nat.add_assoc]
  refine close hstep trivial hf hF' ?_ ?_ hrip (by rw [hlen]; exact Nat.succ_ne_zero _)
  · rcases hro with ⟨rfl, _⟩ | ⟨rfl, hr⟩ | ⟨rfl, hr⟩
    · exact True.intro
    · exact ⟨hr, (seat_put hv).trans (set_val r hv).symm⟩
    · exact (seat_put hv).trans (set_val r hv).symm
  · refine Holds.frame ?_ frame_next
    rcases hro with ⟨_, hr⟩ | ⟨rfl, hr⟩ | ⟨_, hr⟩
    · exact hH'.setNum hr hv
    · obtain ⟨s, k', rfl, _⟩ := owed_size ht
      exact hH'.setSize hr hv (hstep.fine hf rfl).here.2.1.1.1
    · exact hH'.setLoose hr hv (hH.words.set r _) rfl rfl (fun x hx => set_num_ne R _ hx) fun _ _ => rfl

/-- The test of a register. -/
theorem test_leads {T : Mid → Due → Pt → Prop} {r t : Nat} (hH : Holds P R B L p) (hr : P.Is r .num)
    (hc : Stand I p.rip (testI r t)) (h0 : R.num r = 0 → ∀ q, Holds P R B L q → q.rip = t → Leads I T u .no q)
    (h1 : R.num r ≠ 0 → ∀ q, Holds P R B L q → q.rip = p.rip + 3 → Leads I T u .no q) : Leads I T u .no p := by
  have hv := hH.words.num r
  refine fetch_leads (t := P.tmp) hH.fixed hr.placed rfl (hH.num r hr) hv hc.1 fun q k1 r1 e1 _ => ?_
  have hH' := hH.frame k1
  refine go_leads (i := .cmp .rax .r8) (by rw [r1]; exact hc.2.1) rfl trivial fun _ => ?_
  have hz : S.Cond.holds .e (S.cmpFlags (q.reg .rax) (q.reg .r8)) = decide (R.num r = 0) := by
    show decide (S.word (q.reg .rax) = S.word (q.reg .r8)) = _
    rw [e1, hH'.fixed.zero8, word_small hv, word_small (Nat.two_pow_pos 64)]
  refine go_leads (i := .jcc .e t) (by show I.code (q.rip + 1) = _; rw [r1]; exact hc.2.2.1) rfl trivial fun _ => ?_
  show Leads I T u .no (if S.Cond.holds .e (S.cmpFlags (q.reg .rax) (q.reg .r8)) then _ else _)
  rw [hz]
  by_cases h : R.num r = 0
  · rw [if_pos (decide_eq_true h)]
    exact h0 h _ (hH'.frame (.of (fun _ _ => rfl) rfl rfl)) rfl
  · rw [if_neg (by rw [decide_eq_true_eq]; exact h)]
    exact h1 h _ (hH'.frame (.of (fun _ _ => rfl) rfl rfl)) (by show q.rip + 1 + 1 = _; rw [r1])

/-- `if` without an `else`. -/
theorem cond_form {r : Nat} {d : Due} (h : Rel P M ⟨R, B, L, .cond r x k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .cond r x k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h4⟩ := stand_app.mp hs
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  have hlen : p.rip + 3 + (P.tree x (p.rip + 3)).length +
      (P.tree k (p.rip + 3 + (P.tree x (p.rip + 3)).length)).length =
      p.rip + (P.tree (.cond r x k) p.rip).length := by
    have := length_cond (size := I.size) (m := I.ends) (tmp := P.tmp) r x k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    dsimp only [Plan.tree]
    omega
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine close (o' := .no) (.skip h0) trivial hf ?_ trivial hq (hrq.trans (Nat.add_assoc _ _ _)) (by omega)
    rw [hrq]
    exact hF.past ⟨h4, htk⟩ hlen fun h => h
  · refine .quiet (.enter h0) trivial (close' (o' := .no) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.enter h0) hf rfl)
      ?_ trivial hq hrq (by omega))
    rw [hrq]
    exact hF.block ⟨h3, htx⟩ (.inl rfl) ⟨h4, htk⟩ hlen fun h => h

/-- `if` and `else`. -/
theorem alt_form {r : Nat} {y : KCode} {d : Due} (h : Rel P M ⟨R, B, L, .alt r x y k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .alt r x y k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, hty, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h6⟩ := stand_app.mp hs
  obtain ⟨h1, h5⟩ := stand_app.mp h1
  obtain ⟨h1, h4⟩ := stand_app.mp h1
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  have hj : ∀ c t, (c ++ plain [.jmp t]).length = c.length + 1 := fun c t => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  rw [hj, hl, ← Nat.add_assoc, ← Nat.add_assoc] at h5
  rw [List.length_append, hj, hl, ← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc] at h6
  obtain ⟨j, hj'⟩ : ∃ j, j = p.rip + 3 + (P.tree x (p.rip + 3)).length + 1 := ⟨_, rfl⟩
  have hlen : j + (P.tree y j).length + (P.tree k (j + (P.tree y j).length)).length =
      p.rip + (P.tree (.alt r x y k) p.rip).length := by
    have := length_alt (size := I.size) (m := I.ends) (tmp := P.tmp) r x y k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    rw [hj']
    dsimp only [Plan.tree]
    omega
  rw [← hj'] at h2 h4 h5 h6
  have hk : Here P .no k (j + (P.tree y j).length) := ⟨h6, htk⟩
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine .quiet (.other h0) trivial (close' (o' := .no) (n := 3 + (P.tree x (p.rip + 3)).length + 1)
      (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.other h0) hf rfl) ?_ trivial hq (by rw [hrq, hj']; omega) (by omega))
    rw [hrq]
    exact hF.block ⟨h5, hty⟩ (.inl rfl) hk hlen fun h => h
  · refine .quiet (.one h0) trivial (close' (o' := .no) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.one h0) hf rfl)
      ?_ trivial hq hrq (by omega))
    rw [hrq]
    exact hF.block ⟨h3, htx⟩ (.inr h4.1) hk hlen fun h => h

/-- `while`. -/
theorem loop_form {r : Nat} {d : Due} (h : Rel P M ⟨R, B, L, .loop r x k, K, false⟩ d p) :
    Leads I (Next P M p.rip) ⟨R, B, L, .loop r x k, K, false⟩ d p := by
  obtain ⟨rfl, _, hf, ⟨o, hF, _⟩, hH⟩ := h
  dsimp only at hf hF hH
  obtain ⟨rfl, hr, htx, htk⟩ := hF.here.typed
  have hs := hF.here.stand
  rw [Plan.tree, KCode.image] at hs
  obtain ⟨h1, h5⟩ := stand_app.mp hs
  obtain ⟨h1, h4⟩ := stand_app.mp h1
  obtain ⟨h2, h3⟩ := stand_app.mp h1
  have hl : ∀ t c, (testI r t ++ c).length = 3 + c.length := fun t c => by rw [List.length_append]; rfl
  have hj : ∀ c t, (c ++ plain [.jmp t]).length = c.length + 1 := fun c t => by rw [List.length_append]; rfl
  rw [hl, ← Nat.add_assoc] at h4
  rw [hj, hl, ← Nat.add_assoc, ← Nat.add_assoc] at h5
  obtain ⟨j, hj'⟩ : ∃ j, j = p.rip + 3 + (P.tree x (p.rip + 3)).length + 1 := ⟨_, rfl⟩
  have hlen : j + (P.tree k j).length = p.rip + (P.tree (.loop r x k) p.rip).length := by
    have := length_loop (size := I.size) (m := I.ends) (tmp := P.tmp) r x k p.rip
    dsimp only at this
    refine Eq.trans ?_ (congrArg (p.rip + ·) this.symm)
    rw [hj']
    dsimp only [Plan.tree]
    omega
  rw [← hj'] at h2 h5
  refine test_leads hH hr h2 (fun h0 q hq hrq => ?_) fun h0 q hq hrq => ?_
  · refine close (o' := .no) (n := 3 + (P.tree x (p.rip + 3)).length + 1) (.leave h0) trivial hf ?_ trivial hq
      (by rw [hrq, hj']; omega) (by omega)
    rw [hrq]
    exact hF.past ⟨h5, htk⟩ hlen fun h => h
  · refine .quiet (.again h0) trivial (close' (o' := .no) (Mid.Step.fine (u := ⟨R, B, L, _, _, _⟩) (.again h0) hf rfl)
      ?_ trivial hq hrq (by omega))
    rw [hrq]
    exact ⟨⟨h3, htx⟩, p.rip, .inr h4.1, hF⟩

end Gabbro.Core.Lang.M0a.OnS
