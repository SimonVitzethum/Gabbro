module

public import Core.Lang.M0a.Proofs.Run.Owner

/-
  What the outside may do around a program of the stage: with the rows its text selects it never reaches a cell the
  program created, and never moves the program's control.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- What the rows and declarations of a text of the stage give. -/
structure Calm (decl : Decl) (hw : Hw) : Prop where
  faults : hw.faults = false
  cpuFaults : hw.cpuFaults = false
  stable : hw.stableHw = true
  image : hw.imageIntact = true
  coherent : hw.dmaCoherent = true
  iommu : hw.iommuFlushOnRevoke = true
  signals : hw.noSignals = true
  undeclared : hw.noUndeclaredAccess = true
  quiet : hw.deviceReadsQuiet = true
  resident : hw.residentPrivate = true
  physical : hw.noPhysicalObservation = true
  restore : hw.noRestore = true
  reset : hw.noPartialReset = true
  zeroes : hw.zeroesFresh = true
  confined : ∀ c, decl.outside c = true → hw.confined c = true
  pages : hw.pageWords ≠ 0
  main : decl.outside 0 = false
  random : ∀ q, decl.random q = []
  device : ∀ c, decl.device c = false
  delivers : decl.delivers = fun _ => false
  pool : hw.pool = none

/-- Which contexts of the program run: context 0 alone, or every one that was started. -/
inductive Crowd where
  | alone | many

/-- Whether context `c` runs, where `started` has started. No outside party ever does. -/
@[reducible] def Crowd.runs (decl : Decl) : Crowd → (Ctx → Bool) → Ctx → Bool
  | .alone, _, c => decide (c = 0)
  | .many, started, c => started c && !decl.outside c

/-- The cell of a handle of an outside party: live, whole pages, and created outside. -/
def Theirs (decl : Decl) (pw : Nat) (s : State) (b : Loc) (g : Nat) : Prop :=
  ∃ x, s.cells b = some x ∧ x.state = .live ∧ g = x.gen ∧ pw ∣ b ∧ pw ∣ x.size ∧ decl.outside (s.creator b g) = true

/-- What holds of the reference state in every run of the program without a crash; `mo` says which contexts run. -/
structure World (decl : Decl) (pw : Nat) (s : State) (mo : Crowd := .alone) : Prop where
  main : decl.outside 0 = false
  started : ∀ c, s.started c = mo.runs decl s.started c
  durable : s.durRegion = none
  apart : ∀ b d x y, s.cells b = some x → s.cells d = some y → x.state ≠ .freed → y.state ≠ .freed → b ≠ d →
    b + x.size ≤ d ∨ d + y.size ≤ b
  inside : ∀ b x, s.cells b = some x → x.state ≠ .freed → b + x.size ≤ 2 ^ 64
  held : ∀ c cap, decl.outside c = true → cap ∈ s.held c → Theirs decl pw s cap.loc cap.gen
  cache : ∀ e ∈ s.devCache, decl.outside e.1 = true → Theirs decl pw s e.2.1 e.2.2.1
  words : ∀ m ∈ s.received, m.2.payload < 2 ^ 64
  /-- No outside party holds a lock. -/
  guard : ∀ l h, s.locks l = some h → decl.outside h.1 = false
  /-- A lock has one place, which holds one word. -/
  single : ∀ l b d x y, LockPlace s l b x → LockPlace s l d y → b = d
  small : ∀ l b x, LockPlace s l b x → x.size = 1 ∧ s.word b < wordBound

/-- A state without a cell, a handle and an answer, in which only context 0 has started. -/
theorem World.empty {decl : Decl} {pw : Nat} {s : State} (h0 : decl.outside 0 = false)
    (h1 : ∀ c, s.started c = decide (c = 0)) (h2 : s.durRegion = none) (h3 : ∀ b, s.cells b = none)
    (h4 : ∀ c, s.held c = []) (h5 : s.devCache = []) (h6 : s.received = [])
    (h7 : ∀ l, s.locks l = none) : World decl pw s where
  main := h0
  started := h1
  durable := h2
  apart _ _ _ _ h := by rw [h3] at h; cases h
  inside _ _ h := by rw [h3] at h; cases h
  held _ _ _ h := by rw [h4] at h; cases h
  cache _ h := by rw [h5] at h; cases h
  words _ h := by rw [h6] at h; cases h
  guard _ _ h := by rw [h7] at h; cases h
  single _ _ _ _ _ h := by have := h.1; rw [h3] at this; cases this
  small _ _ _ h := by have := h.1; rw [h3] at this; cases this

/-- The cells that are `me`'s to use are as they were, with their words and their locks. -/
def Kept (s t : State) (me : Owner := .ctx 0) : Prop := ∀ b x, Mine s b x me →
  Mine t b x me ∧ (∀ i, i < x.size → t.word (b + i) = s.word (b + i)) ∧ lockOf t b x = lockOf s b x

variable {me : Ctx} {mo : Crowd}

theorem Kept.refl (s : State) {me : Owner} : Kept s s me := fun _ _ h => ⟨h, fun _ _ => rfl, rfl⟩

theorem Kept.trans {s t u : State} {me : Owner} (h : Kept s t me) (h' : Kept t u me) : Kept s u me := fun b x hm =>
  let ⟨h1, h2, h3⟩ := h b x hm
  let ⟨h4, h5, h6⟩ := h' b x h1
  ⟨h4, fun i hi => (h5 i hi).trans (h2 i hi), h6.trans h3⟩

/-- What a context holds only grows, at the end: so it finds its handles where they were. Context 0, which looks for
    none, gets handles back in front. -/
def Grew (s t : State) (me : Ctx) : Prop :=
  (∀ c ∈ s.held me, c ∈ t.held me) ∧ (me ≠ 0 → ∃ l, t.held me = s.held me ++ l)

theorem Grew.app {s t : State} {me : Ctx} (h : ∃ l, t.held me = s.held me ++ l) : Grew s t me :=
  ⟨fun c hc => by obtain ⟨l, h⟩ := h; rw [h]; exact List.mem_append_left l hc, fun _ => h⟩

theorem Grew.trans {s t u : State} {me : Ctx} (h : Grew s t me) (h' : Grew t u me) : Grew s u me :=
  ⟨fun c hc => h'.1 c (h.1 c hc), fun h0 => by
    obtain ⟨l, h1⟩ := h.2 h0
    obtain ⟨m, h2⟩ := h'.2 h0
    exact ⟨l ++ m, by rw [h2, h1, List.append_assoc]⟩⟩

/-- Context `me` got no cell from `s` to `t`, and kept its handles in their places. -/
structure Firm (s t : State) (me : Ctx := 0) : Prop where
  mine : ∀ b x, Mine t b x me → Mine s b x me
  hand : Grew s t me
  ended : t.ended me = s.ended me
  /-- The places of the locks stay while the context runs; only context 0 makes one; and none but the context itself
      takes a lock for it or gives one back. -/
  stay : s.started me = true → s.ended me = false → ∀ l b x, LockPlace s l b x → LockPlace t l b x
  none : me = 0 → ∀ l b x, LockPlace t l b x → LockPlace s l b x
  locks : ∀ l r, t.locks l = some (me, r) ↔ s.locks l = some (me, r)
  on : s.started me = true → t.started me = true

theorem Firm.held {s t : State} (h : Firm s t me) : ∀ c ∈ s.held me, c ∈ t.held me := h.hand.1

theorem Firm.refl (s : State) : Firm s s me :=
  ⟨fun _ _ => id, .app ⟨[], (List.append_nil _).symm⟩, rfl, fun _ _ _ _ _ => id, fun _ _ _ _ => id, fun _ _ => Iff.rfl,
    id⟩

theorem Firm.trans {s t u : State} (h : Firm s t me) (h' : Firm t u me) : Firm s u me :=
  ⟨fun b x hm => h.mine b x (h'.mine b x hm), h.hand.trans h'.hand, h'.ended.trans h.ended,
    fun hs he l b x hp => h'.stay (h.on hs) (h.ended.trans he) l b x (h.stay hs he l b x hp),
    fun h0 l b x hp => h.none h0 l b x (h'.none h0 l b x hp), fun l r => (h'.locks l r).trans (h.locks l r), fun hs =>
      h'.on (h.on hs)⟩

theorem Firm.same {s t : State} (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) (h3 : t.held = s.held)
    (h4 : t.locks = s.locks := by rfl) (h5 : t.ended = s.ended := by rfl)
    (h6 : s.started me = true → t.started me = true := by exact id) : Firm s t me :=
  ⟨fun b x hm => (mine_same h1 h2 h4).mp hm, .app ⟨[], by rw [h3, List.append_nil]⟩, congrFun h5 me,
    fun _ _ _ _ _ => (place_same h1 h2).mpr, fun _ _ _ _ => (place_same h1 h2).mp, fun l r => by rw [h4],
    h6⟩

theorem live_ne {x : Cell} (h : x.state = .live) : x.state ≠ .freed := by rw [h]; exact nofun

theorem pages_range {pw b n l : Nat} (h : pw ≠ 0) (hb : pw ∣ b) (hn : pw ∣ n)
    (hl : b / pw * pw ≤ l ∧ l < (b + n + pw - 1) / pw * pw) : b ≤ l ∧ l < b + n := by
  have hp := Nat.pos_of_ne_zero h
  obtain ⟨k, hk⟩ := Nat.dvd_add hb hn
  rw [Nat.div_mul_cancel hb] at hl
  refine ⟨hl.1, Nat.lt_of_lt_of_eq hl.2 ?_⟩
  rw [hk, Nat.add_sub_assoc hp, Nat.mul_add_div hp, Nat.div_eq_of_lt (Nat.sub_lt hp Nat.one_pos), Nat.add_zero,
    Nat.mul_comm]

section steps

variable {decl : Decl} {hw : Hw} {s : State}

/-- An outside party has not started. -/
theorem World.idle {pw : Nat} {c : Ctx} (h : World decl pw s mo) (hc : Calm decl hw) (ho : decl.outside c = true) :
    s.started c = false := by
  rw [h.started]
  cases mo with
  | alone => exact decide_eq_false fun h0 => by rw [h0, hc.main] at ho; cases ho
  | many => rw [Crowd.runs, ho]; exact Bool.and_false _

theorem Mine.not_theirs {pw b g : Nat} {x : Cell} (h0 : decl.outside 0 = false) {o : Owner}
    (hc : ∀ c, o = .ctx c → decl.outside c = false) (h : Mine s b x o)
    (h' : Theirs decl pw s b g) : False := by
  obtain ⟨y, h1, _, rfl, _, _, h2⟩ := h'
  rw [h.1] at h1
  cases h1
  rcases h.made with h3 | h3
  · rw [h3, h0] at h2
    cases h2
  · rw [hc _ h3] at h2
    cases h2

theorem ctx_out (h : decl.outside me = false) : ∀ c, Owner.ctx me = .ctx c → decl.outside c = false :=
  fun _ he => Owner.ctx.inj he ▸ h

theorem lock_out {l : Lock} : ∀ c, Owner.lock l = .ctx c → decl.outside c = false := nofun

/-- A step that leaves cells, creators and the start of the state, and only takes from or fills the lists as said, with
    a word in the place of each lock. -/
theorem World.wrote {pw : Nat} {t : State} (h : World decl pw s mo) (h1 : t.started = s.started)
    (h2 : t.durRegion = s.durRegion) (h3 : t.cells = s.cells) (h4 : t.creator = s.creator)
    (h5 : ∀ c cap, decl.outside c = true → cap ∈ t.held c → Theirs decl pw s cap.loc cap.gen)
    (h6 : ∀ e ∈ t.devCache, decl.outside e.1 = true → Theirs decl pw s e.2.1 e.2.2.1)
    (h7 : ∀ m ∈ t.received, m.2.payload < 2 ^ 64) (h9 : ∀ l b x, LockPlace s l b x → t.word b < wordBound)
    (h8 : t.locks = s.locks := by rfl) : World decl pw t mo := by
  have he : ∀ b g, Theirs decl pw s b g → Theirs decl pw t b g := fun b g hg => by
    rw [Theirs, h3, h4]
    exact hg
  refine ⟨h.main, fun c => by rw [h1]; exact h.started c, h2.trans h.durable, by rw [h3]; exact h.apart,
    by rw [h3]; exact h.inside, fun c cap hc hm => he _ _ (h5 c cap hc hm), fun e hm hc => he _ _ (h6 e hm hc), h7,
    by rw [h8]; exact h.guard, fun l b d x y hx hy => h.single l b d x y ((place_same h3 h4).mp hx)
      ((place_same h3 h4).mp hy),
    fun l b x hx => ⟨(h.small l b x ((place_same h3 h4).mp hx)).1, h9 l b x ((place_same h3 h4).mp hx)⟩⟩

/-- Such a step that writes nothing. -/
theorem World.same {pw : Nat} {t : State} (h : World decl pw s mo) (h1 : t.started = s.started)
    (h2 : t.durRegion = s.durRegion) (h3 : t.cells = s.cells) (h4 : t.creator = s.creator)
    (h5 : ∀ c cap, decl.outside c = true → cap ∈ t.held c → Theirs decl pw s cap.loc cap.gen)
    (h6 : ∀ e ∈ t.devCache, decl.outside e.1 = true → Theirs decl pw s e.2.1 e.2.2.1)
    (h7 : ∀ m ∈ t.received, m.2.payload < 2 ^ 64) (h9 : t.word = s.word := by rfl) (h8 : t.locks = s.locks := by rfl) :
    World decl pw t mo :=
  h.wrote h1 h2 h3 h4 h5 h6 h7 (fun l b x hx => by rw [h9]; exact (h.small l b x hx).2) h8

theorem Kept.same {t : State} {me : Owner} (h1 : t.cells = s.cells) (h2 : t.creator = s.creator)
    (h3 : t.word = s.word) (h4 : t.locks = s.locks := by rfl) : Kept s t me :=
  fun b x hm => ⟨(mine_same h1 h2 h4).mpr hm, fun i _ => by rw [h3], lockOf_eq (congrFun (congrFun h2 b) x.gen)⟩

/-- A place after an allocation is the new cell, made by context 0, or an old one. -/
theorem place_new {c : Ctx} {b n lb pu e l d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    {x : Ref.Cell} (h : LockPlace (Step.apply s (.alloc c b n lb kd pu e ly ex sh)) l d x) :
    (d = b ∧ c = 0 ∧ l = pu ∧ pu ≠ 0 ∧ x.size = n) ∨ d ≠ b ∧ LockPlace s l d x := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases hd : d = b
  · have hx := (if_pos hd).symm.trans h1
    cases hx
    obtain ⟨h4, h5, h6⟩ := lockOf_some h3
    exact .inl ⟨hd, (if_pos ⟨hd, rfl⟩).symm.trans h6, h4.symm, fun h => h5 (h4.symm.trans h), rfl⟩
  · refine .inr ⟨hd, (if_neg hd).symm.trans h1, h2, (lockOf_eq ?_).symm.trans h3⟩
    exact if_neg fun he => hd he.1

theorem place_old {c : Ctx} {b n lb pu e l d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    {x : Ref.Cell} (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) (h : LockPlace s l d x) :
    LockPlace (Step.apply s (.alloc c b n lb kd pu e ly ex sh)) l d x := by
  have hd : d ≠ b := fun he => live_ne h.2.1 (h2 x (he ▸ h.1))
  refine ⟨(if_neg hd).trans h.1, h.2.1, (lockOf_eq ?_).trans h.2.2⟩
  exact if_neg fun he => hd he.1

/-- A cell of an outside party, or of the program, is created. -/
theorem alloc_world {me : Owner} {c : Ctx} {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex :
    Bool} {sh : Label}
    (h : World decl hw.pageWords s mo)
    (h1 : ∀ d cell, s.cells d = some cell → cell.state ≠ .freed → d + cell.size ≤ b ∨ b + n ≤ d)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) (h3 : b + n ≤ 2 ^ 64)
    (h4 : decl.outside c = true → hw.pageWords ∣ b ∧ hw.pageWords ∣ n)
    (hp : c = 0 → pu ≠ 0 → n = 1 ∧ ∀ d x, ¬ LockPlace s pu d x) :
    World decl hw.pageWords (Step.apply s (.alloc c b n lb kd pu d ly ex sh)) mo ∧
      Kept s (Step.apply s (.alloc c b n lb kd pu d ly ex sh)) me := by
  have hk : s.keeps c b n lb kd ex = false := by rw [State.keeps, h.durable]
  have hne : ∀ d x, s.cells d = some x → x.state ≠ .freed → d ≠ b := fun d x hd hx he => hx (h2 x (he ▸ hd))
  have hold : ∀ d g, Theirs decl hw.pageWords s d g →
      Theirs decl hw.pageWords (Step.apply s (.alloc c b n lb kd pu d ly ex sh)) d g := by
    rintro d g ⟨x, h5, h6, h7, h8, h9, h10⟩
    have hd := hne d x h5 (live_ne h6)
    exact ⟨x, (if_neg hd).trans h5, h6, h7, h8, h9, by
      rw [show (Step.apply s (.alloc c b n lb kd pu d ly ex sh)).creator d g = s.creator d g from
        if_neg fun he => hd he.1]
      exact h10⟩
  refine ⟨⟨h.main, h.started, h.durable, ?_, ?_, ?_, fun e he hc => hold _ _ (h.cache e he hc), h.words, h.guard, ?_,
    ?_⟩, ?_⟩
  · intro d e x y hx hy hxs hys hde
    by_cases h5 : d = b
    · by_cases h6 : e = b
      · exact absurd (h5.trans h6.symm) hde
      · have hx := (if_pos h5).symm.trans hx
        have hy := (if_neg h6).symm.trans hy
        cases hx
        rw [h5]
        exact (h1 e y hy hys).symm
    · have hx := (if_neg h5).symm.trans hx
      by_cases h6 : e = b
      · have hy := (if_pos h6).symm.trans hy
        cases hy
        rw [h6]
        exact h1 d x hx hxs
      · have hy := (if_neg h6).symm.trans hy
        exact h.apart d e x y hx hy hxs hys hde
  · intro d x hx hxs
    by_cases h5 : d = b
    · have hx := (if_pos h5).symm.trans hx
      cases hx
      rw [h5]
      exact h3
    · exact h.inside d x ((if_neg h5).symm.trans hx) hxs
  · intro e cap he hm
    by_cases h5 : e = c
    · replace hm : cap ∈ upd s.held c _ e := hm
      rw [upd, if_pos h5] at hm
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨h6, h7⟩ := h4 (h5 ▸ he)
        refine ⟨_, if_pos rfl, rfl, rfl, h6, h7, ?_⟩
        rw [show (Step.apply s (.alloc c b n lb kd pu d ly ex sh)).creator b _ = c from if_pos ⟨rfl, rfl⟩]
        exact h5 ▸ he
      · exact hold _ _ (h.held c cap (h5 ▸ he) hm)
    · replace hm : cap ∈ upd s.held c _ e := hm
      rw [upd, if_neg h5] at hm
      exact hold _ _ (h.held e cap he hm)
  · intro l d e x y hx hy
    rcases place_new hx with ⟨rfl, g1, g2, g3, _⟩ | ⟨g1, hx'⟩ <;>
      rcases place_new hy with ⟨rfl, g4, g5, g6, _⟩ | ⟨g4, hy'⟩
    · rfl
    · exact absurd (g2 ▸ hy') ((hp g1 g3).2 e y)
    · exact absurd (g5 ▸ hx') ((hp g4 g6).2 d x)
    · exact h.single l d e x y hx' hy'
  · intro l d x hx
    rcases place_new hx with ⟨rfl, g1, g2, g3, g4⟩ | ⟨g1, hx⟩
    · have hn := (hp g1 g3).1
      refine ⟨g4.trans hn, Nat.lt_of_le_of_lt (Nat.le_of_eq (if_pos ⟨hk, Nat.le_refl _, ?_⟩)) (Nat.two_pow_pos 64)⟩
      rw [hn]
      exact Nat.lt_succ_self _
    · refine ⟨(h.small l d x hx).1, Nat.lt_of_le_of_lt (Nat.le_of_eq (if_neg fun he => ?_)) (h.small l d x hx).2⟩
      have hs := (h.small l d x hx).1
      rcases h1 d x hx.1 (live_ne hx.2.1) with h | h
      · rw [hs] at h
        exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_trans h he.2.1)) (Nat.lt_irrefl _)
      · exact absurd (Nat.lt_of_lt_of_le he.2.2 h) (Nat.lt_irrefl _)
  · rintro d x ⟨h5, h6, h7⟩
    have hd := hne d x h5 (live_ne h6)
    refine ⟨⟨(if_neg hd).trans h5, h6, (owner_new hd).trans h7⟩, fun i hi => if_neg fun he => ?_,
      lockOf_eq (if_neg fun he => hd he.1)⟩
    obtain ⟨_, h8, h9⟩ := he
    rcases h1 d x h5 (live_ne h6) with h | h
    · exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi d) (Nat.le_trans h h8)) (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_of_lt_of_le h9 (Nat.le_trans h (Nat.le_add_right d i))) (Nat.lt_irrefl _)

/-- A store of an outside party into a cell of its own handle. -/
theorem write_world {me : Owner} {l v : Nat} {t : State} {cap : Cap} (h : World decl hw.pageWords s mo)
    (hme : ∀ c, me = .ctx c → decl.outside c = false)
    (ht : Theirs decl hw.pageWords s cap.loc cap.gen)
      (hl : ∀ x, s.cells cap.loc = some x → cap.loc ≤ l ∧ l < cap.loc + x.size)
    (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) (h3 : t.word = upd s.word l v)
    (h4 : t.locks = s.locks := by rfl) : Kept s t me := by
  intro b x hm
  refine ⟨(mine_same h1 h2 h4).mpr hm, fun i hi => ?_, lockOf_eq (congrFun (congrFun h2 b) x.gen)⟩
  rw [h3]
  refine if_neg fun he => ?_
  obtain ⟨y, h5', h5, h6, h7⟩ := ht
  have hb : b ≠ cap.loc := fun hb => hm.not_theirs h.main hme ⟨y, by rw [hb]; exact h5', h5, h6, by rw [hb]; exact h7⟩
  obtain ⟨h8, h9⟩ := hl y h5'
  rw [← he] at h8 h9
  rcases h.apart b cap.loc x y hm.1 h5' (live_ne hm.2.1) (live_ne h5) hb with h | h
  · exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b) (Nat.le_trans h h8)) (Nat.lt_irrefl _)
  · exact absurd (Nat.lt_of_lt_of_le h9 (Nat.le_trans h (Nat.le_add_right b i))) (Nat.lt_irrefl _)

/-- No outside party owns the place of a lock. -/
theorem World.place_in {pw l b : Nat} {x : Ref.Cell} (h : World decl pw s mo) (hp : LockPlace s l b x) :
    ∀ c, owner s b x = .ctx c → decl.outside c = false := fun c hc => by
  rcases owner_ctx hc with ⟨h1, _⟩ | ⟨k, r, _, h2⟩
  · rw [hp.2.2] at h1
    cases h1
  · exact h.guard k _ h2

/-- No outside party reaches anything through a translation it kept. -/
theorem not_stale {c : Ctx} {cap : Cap} {ev : Event} (h : World decl hw.pageWords s mo) (hc : Calm decl hw)
    (ho : decl.outside c = true) : ¬ StaleReach hw s c cap ev := by
  rintro ⟨h1, sz, h2, _⟩
  rcases h1 with h1 | ⟨_, _, h1⟩
  · rw [hc.iommu] at h1
    cases h1
  · obtain ⟨x, h3, h4, h5, _⟩ := h.cache _ h2 ho
    exact h1 x h3 h5.symm h4

/-- What a confined party reaches lies in the cell of a handle it holds. -/
theorem reach_theirs {c : Ctx} {cap : Cap} {ev : Event} {w : Prop} (h : World decl hw.pageWords s mo)
    (hc : Calm decl hw) (ho : decl.outside c = true) (hr : ConfinedReach hw s c cap ev w) :
    Theirs decl hw.pageWords s cap.loc cap.gen ∧
      ∀ x, s.cells cap.loc = some x → cap.loc ≤ ev.loc ∧ ev.loc < cap.loc + x.size := by
  have stale : ¬ StaleReach hw s c cap ev := not_stale h hc ho
  rcases hr with ⟨h1, _, ⟨_, x, h2, _, _, h3, _⟩ | h2⟩ | ⟨_, h1⟩
  · have ht := h.held c cap ho h1
    refine ⟨ht, fun y hy => ?_⟩
    obtain ⟨z, h4, _, _, h5, h6, _⟩ := ht
    rw [h2] at hy h4
    cases hy
    cases h4
    exact pages_range hc.pages h5 h6 h3
  · exact absurd h2 stale
  · exact absurd h1 stale

/-- A handle an outside party passes on: the lists gain only its own handles. -/
theorem given_theirs {c d e : Ctx} {cap x : Cap} (h : World decl hw.pageWords s mo) (hc : Calm decl hw)
    (ho : decl.outside c = true) (hu : Usable s c cap) (he : decl.outside e = true)
    (hx : x ∈ upd s.held d (s.given c d cap) e) : Theirs decl hw.pageWords s x.loc x.gen := by
  rw [upd] at hx
  split at hx
  · have hn : s.started c = false := h.idle hc ho
    rename_i hed
    rw [State.given, hn, if_neg Bool.false_ne_true] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.held d x (hed ▸ he) hx
    · rw [List.mem_singleton.mp hx]
      exact h.held c cap ho hu.1
  · exact h.held e x he hx

end steps

end Gabbro.Core.Lang.M0a
