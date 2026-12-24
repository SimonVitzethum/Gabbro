module

public import Core.Lang.M0a.Proofs.A.Asks
public import Core.Lang.M0a.Proofs.B.Text
public import Core.Lang.M0a.Proofs.Crew.Aside

/-
  A program of several contexts: for each one its lines, from its entry on. What the checker decides of each tree alone,
  and what it decides of the starts among them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v w : CSys}
  {tr : List Exchange} {M : Nat} {c d : Ctx} {mo : Crowd}

/-- The contexts the exchanges started. -/
def startsOf (tr : List Exchange) : List Nat := tr.filterMap fun e => match e with
  | .start c true => some c
  | _ => none

theorem startsOf_append (t tr : List Exchange) : startsOf (t ++ tr) = startsOf t ++ startsOf tr := List.filterMap_append

theorem startsOf_ends {t : List Exchange} (h : ∀ x ∈ t, x.OfEnd) : startsOf t = [] :=
  ends_ind (P := fun t => startsOf t = []) rfl (fun x t hx ih => by cases x <;> first | exact ih | exact hx.elim) h

/-- The locks whose places the exchanges handed to context `c`, the last one first: so the context finds them. -/
def handsTo (c : Ctx) (tr : List Exchange) : List Nat := (tr.filterMap fun e => match e with
  | .hand l d => if d = c then some l else none
  | _ => none).reverse

theorem handsTo_append (c : Ctx) (t tr : List Exchange) : handsTo c (t ++ tr) = handsTo c tr ++ handsTo c t := by
  rw [handsTo, List.filterMap_append, List.reverse_append]
  rfl

theorem handsTo_hand (l c : Nat) : handsTo c [.hand l c] = [l] := by
  simp only [handsTo, List.filterMap_cons, if_true, List.filterMap_nil, List.reverse_singleton]

theorem handsTo_none {c : Ctx} {tr : List Exchange} (h : ∀ l, .hand l c ∉ tr) : handsTo c tr = [] := by
  refine List.reverse_eq_nil_iff.mpr (List.filterMap_eq_nil_iff.mpr fun e he => ?_)
  cases e with
  | hand l d =>
    show (if d = c then some l else none) = none
    exact if_neg fun hd => h l (by rw [← hd]; exact he)
  | _ => rfl

theorem handsTo_mem {c : Ctx} {tr : List Exchange} (h : handsTo c tr ≠ []) : ∃ l, .hand l c ∈ tr :=
  Classical.byContradiction fun hn => h (handsTo_none fun l hl => hn ⟨l, hl⟩)

/-- Lock 0, the gate, is held after these exchanges. -/
def Gated (tr : List Exchange) : Prop := ∃ t1 w t2, tr = t1 ++ .lock 0 w :: t2 ∧ ∀ w', .unlock 0 w' ∉ t2

/-- These exchanges started context `x` while they held the gate, and hold it still. -/
def Enclosed (tr : List Exchange) (x : Ctx) : Prop :=
  ∃ t1 w t2, tr = t1 ++ .lock 0 w :: t2 ∧ (∀ w', .unlock 0 w' ∉ t2) ∧ x ∈ startsOf t2

theorem Enclosed.gated {x : Ctx} (h : Enclosed tr x) : Gated tr :=
  let ⟨t1, w, t2, h1, h2, _⟩ := h
  ⟨t1, w, t2, h1, h2⟩

theorem Enclosed.started {x : Ctx} (h : Enclosed tr x) : x ∈ startsOf tr := by
  obtain ⟨t1, w, t2, rfl, _, h⟩ := h
  rw [startsOf_append]
  exact List.mem_append_right _ h

/-- More exchanges: the gate was held before and is held through them, or they take it. -/
theorem split_gate {t ev t1 t2 : List Exchange} {w : Option Nat} (h : t ++ ev = t1 ++ .lock 0 w :: t2) :
    (∃ t3, t = t1 ++ .lock 0 w :: t3 ∧ t2 = t3 ++ ev) ∨ ∃ t3, ev = t3 ++ .lock 0 w :: t2 := by
  rcases List.append_eq_append_iff.mp h with ⟨t3, h1, h2⟩ | ⟨t3, h1, h2⟩
  · exact .inr ⟨t3, h2⟩
  · cases t3 with
    | nil => exact .inr ⟨[], h2.symm⟩
    | cons e t3 =>
      injection h2 with h2 h3
      exact .inl ⟨t3, by rw [h1, h2], h3⟩

theorem Gated.append {t ev : List Exchange} (h : Gated (t ++ ev)) :
    (Gated t ∧ ∀ w, .unlock 0 w ∉ ev) ∨ ∃ w, .lock 0 w ∈ ev := by
  obtain ⟨t1, w, t2, h1, h2⟩ := h
  rcases split_gate h1 with ⟨t3, h3, rfl⟩ | ⟨t3, h3⟩
  · exact .inl ⟨⟨t1, w, t3, h3, fun w' hm => h2 w' (List.mem_append_left _ hm)⟩, fun w' hm =>
      h2 w' (List.mem_append_right _ hm)⟩
  · exact .inr ⟨w, by rw [h3]; exact List.mem_append_right _ (.head _)⟩

theorem Enclosed.append {t ev : List Exchange} {x : Ctx} (h : Enclosed (t ++ ev) x) : Enclosed t x ∨ x ∈ startsOf ev :=
    by
  obtain ⟨t1, w, t2, h1, h2, h3⟩ := h
  rcases split_gate h1 with ⟨t3, h4, rfl⟩ | ⟨t3, rfl⟩
  · rw [startsOf_append] at h3
    exact (List.mem_append.mp h3).imp_left fun h3 =>
      ⟨t1, w, t3, h4, fun w' hm => h2 w' (List.mem_append_left _ hm), h3⟩
  · rw [startsOf_append]
    exact .inr (List.mem_append_right _ h3)

/-- Context `c` before its first exchange: at its entry, words in its registers, no answer, no cell of its own and no
    lock. Context 0 finds no place of a lock; another one has the handles of the places of the locks `gs`. -/
structure Fresh (code : Code) (u : CSys) (c : Ctx) (gs : List Nat) : Prop where
  ended : u.ref.ended c = false
  bare : ∀ b x, ¬ Mine u.ref b x c
  pc : (u.ctl c).pc = code.entry c
  word : ∀ r, (u.ctl c).reg r < wordBound
  msg : ∀ r, (u.ctl c).msg r = none
  locks : ∀ l r, u.ref.locks l ≠ some (c, r)
  places : c = 0 → ∀ l b x, ¬ LockPlace u.ref l b x
  gifts : gs ≠ [] → c ≠ 0 ∧ Gifted gs u.ref c

/-- The registers of the text context `c` finds. -/
def foundBy (ρ : Nat → Reg) (u : CSys) (c : Ctx) (gs : List Nat) : Regs :=
  ⟨fun r => (u.ctl c).reg (ρ r), fun _ => none, fun _ => none, fun _ => false, fun _ => none, gs⟩

variable {gs : List Nat}

namespace Fresh

/-- What a start leaves in the registers. -/
theorem of_ctl (h1 : u.ref.ended c = false) (h2 : ∀ b x, ¬ Mine u.ref b x c)
    (h : AdmissibleCtlOne code c (u.ctl c) ∨ u.ctl c = Ctl.init code c) (h3 : ∀ l r, u.ref.locks l ≠ some (c, r))
    (h4 : c = 0 → ∀ l b x, ¬ LockPlace u.ref l b x) : Fresh code u c [] := by
  refine ⟨h1, h2, h.elim And.left fun h => by rw [h]; rfl, fun r => ?_, fun r => ?_, h3, h4, (absurd rfl ·)⟩
  · rcases h with h | h
    · exact (h.2.1 r).2.2.2.2.2.2.1
    · rw [h]
      exact word_pos
  · rcases h with h | h
    · exact (h.2.1 r).2.2.2.2.1
    · rw [h]
      rfl

theorem new (h : Fresh code u c gs) (ρ : Nat → Reg) : (foundBy ρ u c gs).New gs :=
  ⟨⟨fun r => h.word (ρ r), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, fun _ => rfl, fun _ => rfl, fun _ =>
      rfl, rfl⟩

theorem whole (h : Fresh code u c gs) (hs : u.ref.started c = true) (hw' : World decl hw.pageWords u.ref mo)
    (ρ : Nat → Reg) (W : List Nat) (M : Nat) :
    Whole decl hw ρ W M (foundBy ρ u c gs) u c mo where
  left := {
    world := hw'
    ended := h.ended
    num := fun _ _ => rfl
    word := fun r => h.word (ρ r)
    msg := fun r _ => by rw [h.msg]; rfl
    arr := fun _ _ _ h => by cases h
    apart := fun _ _ _ _ _ h => absurd rfl h
    grip := fun _ _ h => absurd rfl h
    locks := fun _ => ⟨nofun, fun h0 l _ => h.places h0 l, fun l r => ⟨fun hl => absurd hl (h.locks l r), nofun⟩,
      fun _ _ h => absurd rfl h, hs, h.gifts⟩ }
  right := {
    cover := fun b x hx => (h.bare b x hx).elim
    room := fun bs _ hb => by
      cases bs with
      | nil => exact Nat.zero_le _
      | cons b bs => obtain ⟨x, hx⟩ := hb b List.mem_cons_self; exact (h.bare b x hx).elim }

/-- What leaves the context alone leaves it as it was at the start, as long as the places it was given are there. -/
theorem aside (h : Fresh code u c gs) (h' : Adrift u.ref v.ref c)
    (hp : gs ≠ [] → ∀ l b x, LockPlace u.ref l b x → LockPlace v.ref l b x)
    (hc : (v.ctl c).pc = (u.ctl c).pc ∧ (v.ctl c).reg = (u.ctl c).reg ∧ (v.ctl c).msg = (u.ctl c).msg) :
    Fresh code v c gs := by
  refine ⟨h'.ended.trans h.ended, fun b x hx => h.bare b x (h'.mine b x hx), hc.1.trans h.pc,
    by rw [hc.2.1]; exact h.word, by rw [hc.2.2]; exact h.msg,
    fun l r hl => h.locks l r ((h'.locks l r).mp hl), fun h0 l b x hx => h.places h0 l b x (h'.none h0 l b x hx),
    fun hne => ⟨(h.gifts hne).1, (h.gifts hne).2.mono (h'.hand.2 (h.gifts hne).1)
      (fun cap ⟨_, x, hx, _⟩ => absurd hx (h.bare _ x))
      fun l cap ⟨g1, x, g2, g3⟩ => ⟨g1, x, hp hne _ _ _ g2, g3⟩⟩⟩

/-- One more place is handed to the context by a started one. -/
theorem handed {l : Nat} {cap : Cap} (h : Fresh code u c gs) (h0 : c ≠ 0) (hx : Opens u.ref l cap)
    (h1 : v.ref.cells = u.ref.cells) (h2 : v.ref.creator = u.ref.creator) (h3 : v.ref.held c = cap :: u.ref.held c)
    (h4 : v.ref.locks = u.ref.locks) (h5 : v.ref.ended c = u.ref.ended c) (hc : v.ctl c = u.ctl c) :
    Fresh code v c (l :: gs) := by
  have same : ∀ l c, Opens u.ref l c → Opens v.ref l c := fun l c ⟨g1, x, g2, g3⟩ =>
    ⟨g1, x, (place_same h1 h2).mpr g2, g3⟩
  refine ⟨h5.trans h.ended, fun b x hx => h.bare b x ((mine_same h1 h2 h4).mp hx), by rw [hc]; exact h.pc,
    by rw [hc]; exact h.word, by rw [hc]; exact h.msg,
    fun k r => by rw [h4]; exact h.locks k r, fun h => absurd h h0, fun _ => ⟨h0, ?_⟩⟩
  have hg : Gifted gs u.ref c := by
    by_cases hne : gs = []
    · exact ⟨[], [], u.ref.held c, rfl, nofun, by rw [hne]; rfl, fun i l c h => by rw [hne] at h; cases h⟩
    · exact (h.gifts hne).2
  obtain ⟨own, hs, rest, g1, g2, g3, g4⟩ := hg
  cases own with
  | cons c' _ =>
    obtain ⟨_, y, hy, _⟩ := g2 c' (.head _)
    exact absurd hy (h.bare _ y)
  | nil =>
    refine ⟨[], cap :: hs, rest, by rw [h3, g1]; rfl, nofun, congrArg (· + 1) g3, fun i k c hi hc => ?_⟩
    cases i with
    | zero => cases hi; cases hc; exact same _ _ hx
    | succ i => exact same _ _ (g4 i k c hi hc)

end Fresh

/-- The lines, the memory and the first register beyond the names of the text of each context,
    which one starts it, how many starts may follow
    below it, which places of locks it is given at the gate, in which domain it runs, and
    the points of the order it relies on from its start on. -/
structure Team where
  tree : Ctx → KCode
  room : Ctx → Nat
  marks : Ctx → Nat
  owner : Ctx → Ctx
  depth : Ctx → Nat
  gifts : Ctx → List Nat := fun _ => []
  dom : Ctx → Domain
  needs : Ctx → List Nat

/-- What is decided of a program of the contexts `mem`: of each tree alone, that from any registers it breaks no
    guarantee and ends with `stop`; and of the starts, that each context has one place that starts it, in the lines of
    one other context, which goes there once, and is waited for only after that by the one that started it. The
    place of a lock is given up when all started contexts but this one were waited for. And of the points of the
    order: a context requires only what it marked or relies on, and starts one that relies on a point only
    where it marked that point or relies on it itself. And of the gate, lock 0: who starts a context that relies on
    places of locks holds it from before the start until the context has the handles, and the context takes it first;
    for only a context that runs may be given a handle. -/
structure Team.Ok (T : Team) (mem : Ctx → Prop) (code : Code) (decl : Decl) (ρ : Nat → Reg) (t : Reg) (W : List Nat) :
    Prop where
  names : Names ρ t W
  main : mem 0
  form : ∀ {n i}, code.instr n = some i → TeamForm i
  inside : ∀ c, mem c → decl.outside c = false
  holding : ∀ c, mem c → AllAt (Holding code) (code.entry c) ((T.tree c).instrs ρ t (T.marks c) (code.entry c))
  regs : ∀ c, mem c → ∀ r ∈ (T.tree c).regs, r ∈ W
  ends : ∀ c, mem c → ∀ {R tr S}, ¬ Lines R (T.tree c) tr (.fin S)
  lawful : ∀ c, mem c → ∀ {R}, R.New (T.gifts c) → Through (Lawful decl .many c (T.room c)) R (T.tree c)
  member : ∀ c, mem c → ∀ {R tr s x d on S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.more (.spawn s x d) on) S →
    mem (S.num x) ∧ d = T.dom (S.num x)
  once : ∀ c, mem c → ∀ {R tr o}, R.New (T.gifts c) → Lines R (T.tree c) tr o →
    (startsOf tr).Nodup ∧ ∀ e ∈ startsOf tr, T.owner e = c ∧ e ≠ 0 ∧ T.depth e < T.depth c
  waits : ∀ c, mem c → ∀ {R tr x on S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.more (.join x) on) S →
    S.num x ∈ startsOf tr
  /-- The place of a lock is given up where no started context but this one still runs. -/
  closes : ∀ c, mem c → ∀ {R tr a S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.free a) S → S.key a = true →
    (∀ e ∈ startsOf tr, .wait e ∈ tr) ∧ ∀ e, mem e → e ≠ c → ∀ {R tr o}, R.New (T.gifts e) → Lines R (T.tree e) tr o →
      startsOf tr = []
  /-- A context that relies on places of locks takes the gate first. -/
  gate : ∀ c, mem c → T.gifts c ≠ [] → ∃ n on k, T.tree c = .atom (.more (.lock 0 n) on) k
  /-- The place of a lock is handed to a context that this one started and that still waits at the gate. -/
  hands : ∀ c, mem c → ∀ {R tr l x on S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.more (.share l x) on) S →
    mem (S.num x) ∧ T.owner (S.num x) = c ∧ l ∈ T.gifts (S.num x) ∧ Enclosed tr (S.num x) ∧ c = 0
  /-- Who stops holds no lock and gave all handles back; context 0 gave up the places. -/
  leaves : ∀ c, mem c → ∀ {R tr S}, R.New (T.gifts c) → Spot R (T.tree c) tr .stop S →
    (∀ l, S.mine l = none) ∧ (c = 0 → ∀ l, S.key l = false) ∧ ∀ l ∈ T.gifts c, .back l ∈ tr
  /-- While the gate is open, each context that was started has the places it relies on. -/
  handed : ∀ c, mem c → ∀ {R tr o}, R.New (T.gifts c) → Lines R (T.tree c) tr o → ¬ Gated tr →
    ∀ x ∈ startsOf tr, handsTo x tr = T.gifts x
  empty : T.gifts 0 = []
  bare : T.needs 0 = []
  ready : ∀ c, mem c → ∀ {R tr p on S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.more (.require p) on) S →
    .mark p ∈ tr ∨ p ∈ T.needs c
  given : ∀ c, mem c → ∀ {R tr s x d on S}, R.New (T.gifts c) → Spot R (T.tree c) tr (.more (.spawn s x d) on) S →
    ∀ p ∈ T.needs (S.num x), .mark p ∈ tr ∨ p ∈ T.needs c

end Gabbro.Core.Lang.M0a
