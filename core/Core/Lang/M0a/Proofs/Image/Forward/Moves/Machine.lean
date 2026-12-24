module

public import Core.Lang.M0a.Proofs.Image.Run.Call
public import Core.Lang.M0a.Proofs.Image.Forward.Moves.Strides

/-
  The machine S moved on purpose: a thread between two instructions with an empty store buffer runs the next one and
  brings its store to memory, or asks the host and gets the answer that was chosen, if the host may give it. Where a
  room is placed is open: any place the contract maps apart from every mapped range.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal

/-- The answers a run may ask of a host: to a request for memory any place the contract maps apart from the mapped
    ranges, and a refusal; any word to a question; and that memory given back is no longer mapped. Where the program
    waits, a signal may end the wait. -/
structure Willing (I : Img) (os : S.Os) : Prop where
  maps : ∀ hist args view mapped b n, args.getD 0 0 = 8 * n → Maps b n →
    (∀ q ∈ mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) → os.answer hist 2 args view mapped (8 * b) []
  refuses : ∀ hist args view mapped, os.answer hist 2 args view mapped 0 []
  sends : ∀ hist args view mapped, ∃ r, r < 2 ^ 64 ∧ os.answer hist 1 args view mapped r []
  looks : ∀ hist args view mapped w, w < 2 ^ 64 → args.getD 2 0 ≠ 0 → os.answer hist 9 args view mapped w []
  gives : ∀ hist args view mapped, os.answer hist 10 args view mapped 0 []
  ends : ∀ hist args view mapped, ∃ r, r < 2 ^ 64 ∧ os.answer hist 4 args view mapped r []
  leaves : ∀ args, os.leavesMapped 10 args = false
  wakes : ∀ hist args view mapped w, w < 2 ^ 64 → os.answer hist 0 args view mapped w []
  breaks : I.waits → os.signals = true

/-- Rooms as ranges of bytes. -/
def bytes (l : List (Nat × Nat)) : List (Nat × Nat) := l.map fun c => (8 * c.1, 8 * c.2)

theorem bytes_inj {c d : Nat × Nat} (h : (8 * c.1, 8 * c.2) = (8 * d.1, 8 * d.2)) : c = d := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h1) (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) h2)

theorem bytes_erase (c : Nat × Nat) : ∀ l : List (Nat × Nat), (bytes l).erase (8 * c.1, 8 * c.2) = bytes (l.erase c)
  | [] => rfl
  | d :: l => by
    by_cases h : d = c
    · subst h
      rw [List.erase_cons_head]
      exact List.erase_cons_head (8 * d.1, 8 * d.2) (bytes l)
    · rw [List.erase_cons_tail (by rw [beq_iff_eq]; exact h)]
      refine (List.erase_cons_tail ?_).trans (congrArg _ (bytes_erase c l))
      rw [beq_iff_eq]
      exact fun h' => h (bytes_inj h')

/-- What is mapped: the rooms, one that is about to go back, and what the loader mapped. -/
def Ranges (os : S.Os) (u : Mid) (d : Due) (mp : List (Nat × Nat)) : Prop :=
  match d with
  | .gone b n => ∃ l, (b, n) ∈ l ∧ u.rooms = l.erase (b, n) ∧ mp = bytes l ++ os.loaded
  | _ => mp = bytes u.rooms ++ os.loaded

/-- The machine stands still at `u`: one thread, nothing buffered, and exactly the memory of the program mapped. -/
structure At (os : S.Os) (u : Mid) (d : Due) (t : S.Thread) (s : S.SState) : Prop where
  only : s.threads = fun j => if j = 0 then some t else none
  entry : t.entry = 0
  awake : t.blocked = false
  still : s.stopping = []
  small : ∀ g, t.reg g < 2 ^ 64
  live : t.done = false
  buf : t.buf = []
  maps : Ranges os u d s.mapped

/-- A step of the one thread, or a crash. -/
def Mine (q : S.SState × S.SEv) : Prop :=
  (∃ t, q.1.threads = (fun j => if j = 0 then some t else none) ∧ t.entry = 0) ∧
    match q.2 with
    | .exec k _ | .drain k _ | .call k _ _ _ _ | .miss k | .wait k | .offer k _ | .intr k => k = 0
    | .crash => True
    | _ => False

/-- A run of the machine that shows the exchanges `X` and the marks `N`. -/
structure Went (img : S.SImage) (os : S.Os) (hw : S.SHw) (s : S.SState) (tr : S.STrace) (s' : S.SState)
    (X : List Shown) (N : List (Nat × Nat)) : Prop where
  run : S.SRun img os hw s tr s'
  mine : ∀ q ∈ tr, Mine q
  shown : tr.filterMap (shownBy img) = X
  marks : tr.filterMap (markBy img 0) = N

variable {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {u v : Mid} {d d' : Due} {t : S.Thread}
  {s s' s'' : S.SState} {tr tr' : S.STrace} {X X' : List Shown} {N N' : List (Nat × Nat)}

theorem Went.nil : Went img os hw s [] s [] [] := ⟨.nil s, nofun, rfl, rfl⟩

theorem run_append (h : S.SRun img os hw s tr s') (h' : S.SRun img os hw s' tr' s'') :
    S.SRun img os hw s (tr ++ tr') s'' := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

theorem Went.trans (h : Went img os hw s tr s' X N) (h' : Went img os hw s' tr' s'' X' N') :
    Went img os hw s (tr ++ tr') s'' (X ++ X') (N ++ N') :=
  ⟨run_append h.run h'.run, fun q hq => (List.mem_append.mp hq).elim (h.mine q) (h'.mine q),
    by rw [List.filterMap_append, h.shown, h'.shown], by rw [List.filterMap_append, h.marks, h'.marks]⟩

theorem Went.cast (h : Went img os hw s tr s' X N) (h1 : X = X') (h2 : N = N') : Went img os hw s tr s' X' N' :=
  h1 ▸ h2 ▸ h

theorem Went.one {e : S.SEv} (h : S.SStep img.code os hw s e s') (hm : Mine (s, e)) :
    Went img os hw s [(s, e)] s' (shownBy img (s, e)).toList (markBy img 0 (s, e)).toList := by
  refine ⟨.cons h (.nil _), fun q hq => List.mem_singleton.mp hq ▸ hm, ?_, ?_⟩
  · rw [List.filterMap_cons, List.filterMap_nil]
    cases shownBy img (s, e) <;> rfl
  · rw [List.filterMap_cons, List.filterMap_nil]
    cases markBy img 0 (s, e) <;> rfl

theorem At.zero (A : At os u d t s) : s.threads 0 = some t := by rw [A.only]; rfl

/-- The machine as the theorems about the image know it. -/
theorem At.alive (H : Host I img os hw) (A : At os u d t s) :
    Alive I (fun _ _ _ => True) (Mid.first .done) .no t s := by
  refine ⟨A.only, A.entry, fun h => absurd (A.awake.symm.trans h) nofun, A.still, A.small,
    ⟨nofun, fun h => ?_, nofun⟩, fun _ => .here trivial,
    fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, h1, h2⟩ := H.own h
    refine ⟨n, h1, ?_⟩
    have hm := A.maps
    cases d with
    | gone => obtain ⟨l, _, _, h⟩ := hm; rw [h]; exact List.mem_append_right _ h2
    | _ => rw [show s.mapped = _ from hm]; exact List.mem_append_right _ h2
  · rw [A.live] at h; cases h
  · rw [A.live] at h; cases h

/-- An instruction that neither calls nor traps runs. -/
theorem exec_any {n : Nat} {m : S.Bytes} {i : S.SInstr} (hi : simple i = true) (hb : t.buf = [])
    (hd : ∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) :
    ∃ t', S.Exec hw n m t i t' m ∧ (t'.buf = [] ∨ ∃ p, t'.buf = [p]) := by
  cases i with
  | movRI a b => exact ⟨_, .movRI a b, .inl hb⟩
  | movRR a b => exact ⟨_, .movRR a b, .inl hb⟩
  | load a b => exact ⟨_, .load a b, .inl hb⟩
  | store a b => exact ⟨_, .store a b, .inr ⟨_, by show t.buf ++ _ = _; rw [hb]; rfl⟩⟩
  | alu a b c => exact ⟨_, .alu a b c t.flags, .inl hb⟩
  | div a => exact ⟨_, .div a t.flags (hd a rfl).1 (hd a rfl).2, .inl hb⟩
  | cmp a b => exact ⟨_, .cmp a b, .inl hb⟩
  | jmp a => exact ⟨_, .jmp a, .inl hb⟩
  | jcc cc a =>
    cases h : cc.holds t.flags with
    | true => exact ⟨_, .jccTaken cc a h, .inl hb⟩
    | false => exact ⟨_, .jccNext cc a h, .inl hb⟩
  | setcc a cc =>
    exact ⟨_, .setcc a cc (if cc.holds t.flags then 1 else 0) (by split <;> exact Nat.le_of_ble_eq_true rfl)
      fun _ => rfl, .inl hb⟩
  | _ => cases hi

/-- The thread runs an instruction, and its store reaches memory. -/
theorem At.exec (H : Host I img os hw) (A : At os u d t s) {i : S.SInstr} {m : Option S.SOp}
    (hc : I.code t.rip = some (i, m)) (hi : simple i = true)
    (hd : ∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) :
    ∃ fr tr t' s', Went img os hw s tr s' [] (readMark t m).toList ∧ ptOf t' s' = (ptOf t s).after fr i ∧
      ∀ v d', Ranges os v d' s.mapped → At os v d' t' s' := by
  have hic : img.code t.rip = some i := by rw [H.code, hc]; rfl
  obtain ⟨t', he, hb⟩ := exec_any (hw := hw) (n := s.starts) (m := s.mem) hi A.buf hd
  obtain ⟨_, e2, e3, e4, fr, e5⟩ := exec_pt (mp := s.mapped) H.told he hi
  have hlen : t'.buf.length ≤ 1 := by
    rcases hb with hb | ⟨p, hb⟩ <;> rw [hb]
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  have hstep := S.SStep.exec (os := os) (s := s) (k := 0) A.zero A.live A.awake hic (H.encodes _ _ hic) he
    (fun n _ => Nat.le_trans hlen (Nat.le_add_left 1 n)) (fun h => by subst h; cases hi)
    (fun o r h => by rcases h with rfl | rfl <;> cases hi) (by rw [A.still]; exact List.not_mem_nil)
  have hw1 := Went.one (img := img) hstep ⟨⟨t, A.only, A.entry⟩, rfl⟩
  rw [exec_mark H (A.alive H) hc, show shownBy img (s, .exec 0 t.rip) = none from rfl] at hw1
  have hthr : (fun j => if j = 0 then some t' else s.threads j) = fun j => if j = 0 then some t' else none := by
    rw [A.only]
    funext j
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]; exact if_neg h0
  have hsm : ∀ g, t'.reg g < 2 ^ 64 := by
    have : t'.reg = ((ptOf t s).after fr i).reg := congrArg Pt.reg e5
    rw [this]
    exact after_small A.small fr i
  rcases hb with hb | ⟨p, hb⟩
  · refine ⟨fr, _, t', _, hw1, e5, fun v d' hr => ?_⟩
    exact ⟨hthr, e4.trans A.entry, e3.trans A.awake, A.still, hsm, e2.trans A.live, hb, hr⟩
  · refine ⟨fr, _, { t' with buf := [] }, _, (hw1.trans (Went.one (.drain (k := 0) (t := t') (p := p) (rest := [])
      (show (if (0 : Nat) = 0 then some t' else s.threads 0) = some t' from if_pos rfl) hb)
        ⟨⟨t', hthr, e4.trans A.entry⟩, rfl⟩)).cast rfl (List.append_nil _), ?_, fun v d' hr => ?_⟩
    · refine Eq.trans ?_ e5
      show Pt.mk _ _ _ (p.apply s.mem) _ = Pt.mk _ _ _ (t'.view s.mem) _
      rw [S.Thread.view, hb]
      rfl
    · refine ⟨funext fun j => ?_, e4.trans A.entry, e3.trans A.awake, A.still, hsm, e2.trans A.live, rfl, hr⟩
      dsimp only
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_neg h0, A.only]; exact if_neg h0

/-- The thread asks, and the host gives the answer `r`. -/
theorem At.call (H : Host I img os hw) (A : At os u d t s) (hc : I.code t.rip = some (.syscall, none)) {r : Nat}
    (hn : t.reg .rax ≠ 0 ∧ t.reg .rax ≠ 3 ∧ t.reg .rax ≠ 8 ∧ t.reg .rax ≠ 11) (hr : r < 2 ^ 64)
    (ha : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r []) :
    Went img os hw s [(s, .call 0 (t.reg .rax) t.args r [])] (S.callState os hw s 0 t r [])
      (shownBy img (s, .call 0 (t.reg .rax) t.args r [])).toList [] := by
  obtain ⟨h0, h3, h8, h11⟩ := hn
  obtain ⟨c, hk, hio, hsp, _⟩ := H.keeps
  have hstep : S.SStep img.code os hw s (.call 0 (t.reg .rax) t.args r []) (S.callState os hw s 0 t r []) := by
    refine .call A.zero A.live (by rw [H.code, hc]; rfl) (fun h => ?_) (fun h => ?_)
      (fun n _ => by rw [A.buf]; exact Nat.zero_le _) (fun h => ?_) hr nofun ha
      (by rw [A.still]; exact List.not_mem_nil)
      fun j h => ?_
    · have h := ((hk.stops _ _ _).mp h).1
      rw [hio] at h
      exact absurd ((decide_eq_true_iff (p := t.reg .rax = 8)).mp h) h8
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      exact absurd ((hk.spawns _ _ _ x.1 x.2 hx).1.trans hsp) h3
    · rw [hk.blocksAgree, hio] at h
      exact absurd (beq_iff_eq.mp h) h0
    · rw [hk.awaitsAgree, hio] at h
      rw [show S.genericContract.io.awaits (t.reg .rax) t.args = none from if_neg h11] at h
      cases h
  have h := Went.one (img := img) hstep ⟨⟨t, A.only, A.entry⟩, rfl⟩
  rwa [call_mark H (A.alive H) hc] at h

/-- After an answer the thread stands at the next instruction. -/
theorem At.answered (H : Host I img os hw) (A : At os u d t s) {r : Nat}
    (hn : t.reg .rax ≠ 3 ∧ t.reg .rax ≠ 8 ∧ t.reg .rax ≠ 4) (hr : Ranges os v d' (mappedAfter os t r s.mapped)) :
    At os v d' (OnS.answered os hw t r) (S.callState os hw s 0 t r []) ∧
      ∃ c e, ptOf (OnS.answered os hw t r) (S.callState os hw s 0 t r []) =
        { (ptOf t s).answer r c e with
          view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped } := by
  obtain ⟨h3, h8, h4⟩ := hn
  obtain ⟨e1, e2, e3, _⟩ := call_state H.toHosted (s := s) (k := 0) (r := r) h3 h8
  obtain ⟨c, e, e5⟩ := call_pt H.toHosted (s := s) (k := 0) (r := r) h3 h8 A.small
  refine ⟨⟨e1.trans (funext fun j => ?_), A.entry, rfl, e2.trans A.still, ?_, H.not_exits h4, ?_, by rw [e3]; exact hr⟩,
    c, e, e5⟩
  · rw [A.only]
    show (if j = 0 then some (OnS.answered os hw t r) else if j = 0 then some t else none) = _
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · have : (OnS.answered os hw t r).reg = ((ptOf t s).answer r c e).reg := congrArg Pt.reg e5
    rw [this]
    exact answer_small A.small r c e
  · show (if drained os t r = true then [] else t.buf ++ S.wordPendings []) = []
    rw [A.buf]
    split <;> rfl

/-- A look finds nothing. -/
theorem At.miss (H : Host I img os hw) (A : At os u d t s) (hc : I.code t.rip = some (.syscall, none))
    (h9 : t.reg .rax = 9) (hx : t.reg .rdx ≠ 0) (hr : Ranges os v d' s.mapped) :
    ∃ t' s' c e, Went img os hw s [(s, .miss 0)] s' [] [] ∧ At os v d' t' s' ∧
      ptOf t' s' = ((((ptOf t s).set .rax 0).set .rdx 0).set .rcx c |>.set .r11 e).next := by
  obtain ⟨c, hk, hio, _⟩ := H.keeps
  have hl : os.looks (t.reg .rax) t.args = true := by
    rw [(hk.looksAgree _ _).1, hio]
    exact (decide_eq_true_iff (p := t.reg .rax = 9 ∧ t.args.getD 2 0 ≠ 0)).mpr ⟨h9, hx⟩
  have hstep := S.SStep.miss (code := img.code) (os := os) (hw := hw) (s := s) (k := 0) A.zero A.live
    (by rw [H.code, hc]; rfl) hl (by rw [A.still]; exact List.not_mem_nil)
  have h := Went.one (img := img) hstep ⟨⟨t, A.only, A.entry⟩, rfl⟩
  rw [miss_mark H (A.alive H) hc, show shownBy img (s, .miss 0) = none from rfl] at h
  refine ⟨((((t.set .rax 0).set .rdx 0).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next, _,
    hw.retAddr (t.rip + 1), hw.rflags t.flags, h,
    ⟨funext fun j => ?_, A.entry, A.awake, A.still, ?_,
    A.live, A.buf, hr⟩, rfl⟩
  · dsimp only
    rw [A.only]
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0]; exact if_neg h0
  · exact set_small (p := (((ptOf t s).set .rax 0).set .rdx 0).set .rcx _)
      (set_small (p := ((ptOf t s).set .rax 0).set .rdx 0)
        (set_small (p := (ptOf t s).set .rax 0) (set_small (p := ptOf t s) A.small _ _) _ _) _ _) _ _

end Gabbro.Core.Lang.M0a.OnS.Forward
