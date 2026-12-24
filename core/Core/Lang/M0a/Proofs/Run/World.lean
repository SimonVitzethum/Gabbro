module

public import Core.Trusted.Runs.CodeTransient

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

/-- Which contexts of the program run: context 0 alone, or every one that was started. -/
inductive Crowd where
  | alone | many

/-- Whether context `c` runs, where `started` has started. No outside party ever does. -/
@[reducible] def Crowd.runs (decl : Decl) : Crowd → (Ctx → Bool) → Ctx → Bool
  | .alone, _, c => decide (c = 0)
  | .many, started, c => started c && !decl.outside c

/-- The cell at `b` is a live one that context `me` of the program created. -/
def Mine (s : State) (b : Loc) (x : Cell) (me : Ctx := 0) : Prop := s.cells b = some x ∧ x.state = .live ∧ s.creator b
    x.gen = me

/-- The cell of a handle of an outside party: live, whole pages, and created outside. -/
def Theirs (decl : Decl) (pw : Nat) (s : State) (b : Loc) (g : Nat) : Prop :=
  ∃ x, s.cells b = some x ∧ x.state = .live ∧ g = x.gen ∧ pw ∣ b ∧ pw ∣ x.size ∧ decl.outside (s.creator b g) = true

/-- What holds of the reference state in every run of the program without a crash; `mo` says which contexts run. -/
structure World (decl : Decl) (pw : Nat) (s : State) (mo : Crowd := .alone) : Prop where
  started : ∀ c, s.started c = mo.runs decl s.started c
  durable : s.durRegion = none
  apart : ∀ b d x y, s.cells b = some x → s.cells d = some y → x.state ≠ .freed → y.state ≠ .freed → b ≠ d →
    b + x.size ≤ d ∨ d + y.size ≤ b
  inside : ∀ b x, s.cells b = some x → x.state ≠ .freed → b + x.size ≤ 2 ^ 64
  held : ∀ c cap, decl.outside c = true → cap ∈ s.held c → Theirs decl pw s cap.loc cap.gen
  cache : ∀ e ∈ s.devCache, decl.outside e.1 = true → Theirs decl pw s e.2.1 e.2.2.1
  words : ∀ m ∈ s.received, m.2.payload < 2 ^ 64

/-- The cells context `me` created are as they were, with their words. -/
def Kept (s t : State) (me : Ctx := 0) : Prop := ∀ b x, Mine s b x me → Mine t b x me ∧ ∀ i, i < x.size → t.word
    (b + i) = s.word (b + i)

variable {me : Ctx} {mo : Crowd}

theorem Kept.refl (s : State) : Kept s s me := fun _ _ h => ⟨h, fun _ _ => rfl⟩

theorem Kept.trans {s t u : State} (h : Kept s t me) (h' : Kept t u me) : Kept s u me := fun b x hm =>
  ⟨(h' b x (h b x hm).1).1, fun i hi => ((h' b x (h b x hm).1).2 i hi).trans ((h b x hm).2 i hi)⟩

/-- Context `me` created no cell from `s` to `t`, and kept its handles. -/
structure Firm (s t : State) (me : Ctx := 0) : Prop where
  mine : ∀ b x, Mine t b x me → Mine s b x me
  held : ∀ c ∈ s.held me, c ∈ t.held me

theorem Firm.refl (s : State) : Firm s s me := ⟨fun _ _ => id, fun _ => id⟩

theorem Firm.trans {s t u : State} (h : Firm s t me) (h' : Firm t u me) : Firm s u me :=
  ⟨fun b x hm => h.mine b x (h'.mine b x hm), fun c hc => h'.held c (h.held c hc)⟩

theorem Firm.same {s t : State} (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) (h3 : t.held = s.held) :
    Firm s t me := ⟨fun b x hm => by rw [Mine, ← h1, ← h2]; exact hm, fun c hc => by rw [h3]; exact hc⟩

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

theorem Mine.not_theirs {pw b g : Nat} {x : Cell} (hc : decl.outside me = false) (h : Mine s b x me)
    (h' : Theirs decl pw s b g) : False := by
  obtain ⟨y, h1, _, rfl, _, _, h2⟩ := h'
  rw [h.1] at h1
  cases h1
  rw [h.2.2, hc] at h2
  cases h2

/-- A step that leaves cells, creators and the start of the state, and only takes from or fills the lists as said. -/
theorem World.same {pw : Nat} {t : State} (h : World decl pw s mo) (h1 : t.started = s.started)
    (h2 : t.durRegion = s.durRegion) (h3 : t.cells = s.cells) (h4 : t.creator = s.creator)
    (h5 : ∀ c cap, decl.outside c = true → cap ∈ t.held c → Theirs decl pw s cap.loc cap.gen)
    (h6 : ∀ e ∈ t.devCache, decl.outside e.1 = true → Theirs decl pw s e.2.1 e.2.2.1)
    (h7 : ∀ m ∈ t.received, m.2.payload < 2 ^ 64) : World decl pw t mo := by
  have he : ∀ b g, Theirs decl pw s b g → Theirs decl pw t b g := fun b g hg => by
    rw [Theirs, h3, h4]
    exact hg
  refine ⟨fun c => by rw [h1]; exact h.started c, h2.trans h.durable, by rw [h3]; exact h.apart,
    by rw [h3]; exact h.inside, fun c cap hc hm => he _ _ (h5 c cap hc hm), fun e hm hc => he _ _ (h6 e hm hc), h7⟩

theorem Kept.same {t : State} (h1 : t.cells = s.cells) (h2 : t.creator = s.creator)
    (h3 : t.word = s.word) : Kept s t me :=
  fun b x hm => ⟨by rw [Mine, h1, h2]; exact hm, fun i _ => by rw [h3]⟩

/-- A cell of an outside party, or of the program, is created. -/
theorem alloc_world {c : Ctx} {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : World decl hw.pageWords s mo)
    (h1 : ∀ d cell, s.cells d = some cell → cell.state ≠ .freed → d + cell.size ≤ b ∨ b + n ≤ d)
    (h2 : ∀ cell, s.cells b = some cell → cell.state = .freed) (h3 : b + n ≤ 2 ^ 64)
    (h4 : decl.outside c = true → hw.pageWords ∣ b ∧ hw.pageWords ∣ n) :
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
  refine ⟨⟨h.started, h.durable, ?_, ?_, ?_, fun e he hc => hold _ _ (h.cache e he hc), h.words⟩, ?_⟩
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
  · rintro d x ⟨h5, h6, h7⟩
    have hd := hne d x h5 (live_ne h6)
    refine ⟨⟨(if_neg hd).trans h5, h6, (if_neg fun he => hd he.1).trans h7⟩, fun i hi => if_neg fun he => ?_⟩
    obtain ⟨_, h8, h9⟩ := he
    rcases h1 d x h5 (live_ne h6) with h | h
    · exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi d) (Nat.le_trans h h8)) (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_of_lt_of_le h9 (Nat.le_trans h (Nat.le_add_right d i))) (Nat.lt_irrefl _)

/-- A store of an outside party into a cell of its own handle. -/
theorem write_world {l v : Nat} {t : State} {cap : Cap} (h : World decl hw.pageWords s mo)
    (hme : decl.outside me = false)
    (ht : Theirs decl hw.pageWords s cap.loc cap.gen) (hl : ∀ x, s.cells cap.loc = some x → cap.loc ≤ l ∧ l < cap.loc + x.size)
    (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) (h3 : t.word = upd s.word l v) : Kept s t me := by
  intro b x hm
  refine ⟨by rw [Mine, h1, h2]; exact hm, fun i hi => ?_⟩
  rw [h3]
  refine if_neg fun he => ?_
  obtain ⟨y, h4, h5, h6, h7⟩ := ht
  have hb : b ≠ cap.loc := fun hb => hm.not_theirs hme ⟨y, by rw [hb]; exact h4, h5, h6, by rw [hb]; exact h7⟩
  obtain ⟨h8, h9⟩ := hl y h4
  rw [← he] at h8 h9
  rcases h.apart b cap.loc x y hm.1 h4 (live_ne hm.2.1) (live_ne h5) hb with h | h
  · exact absurd (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b) (Nat.le_trans h h8)) (Nat.lt_irrefl _)
  · exact absurd (Nat.lt_of_lt_of_le h9 (Nat.le_trans h (Nat.le_add_right b i))) (Nat.lt_irrefl _)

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

/-- Every step of the outside but a crash keeps the world and the cells of the program. -/
theorem outside_world {r : Step} (h : World decl hw.pageWords s mo) (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    (hme : decl.outside me = false := by
      first | assumption | exact Calm.main (by assumption)) :
    World decl hw.pageWords (r.apply s) mo ∧ Kept s (r.apply s) me ∧ (r.apply s).ended = s.ended := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases r with
  | recv c m =>
    refine ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) fun x hx => ?_, Kept.same rfl rfl rfl, rfl⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h.words x hx
    · rw [List.mem_singleton.mp hx]
      exact hr.2.2.1
  | access c cap ev a dur =>
    obtain ⟨ho, _, h3, _⟩ := hr
    obtain ⟨ht, hl⟩ := reach_theirs h hc ho (h3 (hc.confined c ho))
    refine ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words, ?_, rfl⟩
    cases hw : ev.kind.writes with
    | true => exact write_world h hme ht hl rfl rfl (if_pos hw)
    | false => exact Kept.same rfl rfl (if_neg (by rw [hw]; exact Bool.false_ne_true))
  | alloc c b n lb kd pu d ly ex sh =>
    obtain ⟨_, _, _, _, _, _, _, _, h3, h4, _, h5, h6, h7, _⟩ := hr
    obtain ⟨h8, h9⟩ := alloc_world (c := c) (lb := lb) (kd := kd) (pu := pu) (d := d) (ly := ly) (ex := ex) (sh := sh)
      h h3 h4 h7 fun _ => ⟨Nat.dvd_of_mod_eq_zero h5, Nat.dvd_of_mod_eq_zero h6⟩
    exact ⟨h8, h9, rfl⟩
  | grant c d cap a sh =>
    obtain ⟨ho, _, hu, _⟩ := hr
    refine ⟨h.same rfl rfl rfl rfl (fun e x he hx => ?_) (fun e he hc' => ?_) h.words, Kept.same rfl rfl rfl, rfl⟩
    · replace hx : x ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (s.given c d cap) e := hx
      by_cases hed : e = d
      · rw [upd, if_pos hed] at hx
        exact given_theirs (d := d) h hc ho hu he (by rw [upd, if_pos hed]; exact hx)
      · rw [upd, if_neg hed, upd] at hx
        split at hx
        · rename_i hec
          exact h.held e x he (hec ▸ (List.mem_filter.mp hx).1)
        · exact h.held e x he hx
    · rcases List.mem_append.mp he with he | he
      · rw [State.loseEntries] at he
        split at he
        · split at he
          · rw [List.mem_singleton.mp he]
            exact h.held c cap ho hu.1
          · cases he
        · cases he
      · exact h.cache e he hc'
  | share c d cap sh =>
    obtain ⟨ho, _, hu, _⟩ := hr
    exact ⟨h.same rfl rfl rfl rfl (fun e x he hx => given_theirs (d := d) h hc ho hu he hx) (fun e => h.cache e) h.words,
      Kept.same rfl rfl rfl, rfl⟩
  | flushDev c l g =>
    exact ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e he => h.cache e (List.mem_filter.mp he).1) h.words,
      Kept.same rfl rfl rfl, rfl⟩
  | writeBack l =>
    exact ⟨h.same rfl rfl rfl rfl (fun c cap => h.held c cap) (fun e => h.cache e) h.words, Kept.same rfl rfl rfl, rfl⟩
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | devWrite c cap ev => exact (ff hc.coherent hr.2.1).elim
  | drainDev l => exact (ff hc.coherent hr.1).elim
  | drainDevTo c via ev v => exact (ff hc.coherent hr.1).elim
  | preempt c c' shp =>
    rcases hr.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases hr.1 with h3 | h3
    · exact (ff h3 hc.faults).elim
    · exact (ff hc.stable h3).elim
  | resetDev d => exact (ff hc.reset hr.1).elim
  | allocFresh c b n lb kd pu d ly ex sh ct => exact (ff hc.zeroes hr.2.2.2.1).elim
  | undRead l => exact (ff hc.undeclared hr.1).elim
  | undWrite l v => exact hr.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut l => exact (ff hc.resident hr.1).elim
  | aliasPage a b n => exact (ff hc.resident hr.1).elim
  | undRegRead c r v => exact (ff hc.undeclared hr.1).elim
  | physObsCF c a b => exact (ff hc.physical hr.1).elim
  | physObs l => exact (ff hc.physical hr.1).elim
  | hwFlip k v =>
    rcases hr with h3 | ⟨_, h3⟩
    · exact (ff hc.stable h3).elim
    · exact (ff hc.image h3).elim
  | fork n => exact (ff hc.restore hr).elim
  | _ => exact hr.elim

/-- Nor does a step of the outside create a cell for the program or take a handle from it. -/
theorem outside_firm {r : Step} (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm)
    (hme : decl.outside me = false := by
      first | assumption | exact Calm.main (by assumption)) : Firm s (r.apply s) me := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  have other : ∀ {c : Ctx}, decl.outside c = true → me ≠ c := fun h h' => by rw [← h', hme] at h; cases h
  cases r with
  | recv | flushDev | writeBack => exact .same rfl rfl rfl
  | access => exact .same rfl rfl rfl
  | alloc c b n lb kd pu d ly ex sh =>
    have ho := hr.1
    refine ⟨fun e x hm => ?_, fun x hx => ?_⟩
    · by_cases he : e = b
      · have h3 := (if_pos he).symm.trans hm.1
        cases h3
        have h4 := (if_pos ⟨he, rfl⟩).symm.trans hm.2.2
        exact absurd h4.symm (other ho)
      · exact ⟨(if_neg he).symm.trans hm.1, hm.2.1, (if_neg fun h => he h.1).symm.trans hm.2.2⟩
    · show x ∈ upd s.held c _ me
      rw [upd, if_neg (other ho)]
      exact hx
  | grant c d cap a sh =>
    have ho := hr.1
    refine ⟨fun _ _ => id, fun x hx => ?_⟩
    have h3 : upd s.held c ((s.held c).filter fun x => decide (x ≠ cap)) me = s.held me := by
      rw [upd, if_neg (other ho)]
    show x ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap))) d (s.given c d cap) me
    rw [upd]
    split
    · rename_i hd
      subst hd
      rw [State.given]
      split
      · exact List.mem_cons_of_mem _ hx
      · exact List.mem_append_left _ hx
    · rw [h3]
      exact hx
  | share c d cap sh =>
    refine ⟨fun _ _ => id, fun x hx => ?_⟩
    show x ∈ upd s.held d (s.given c d cap) me
    rw [upd]
    split
    · rename_i hd
      subst hd
      rw [State.given]
      split
      · exact List.mem_cons_of_mem _ hx
      · exact List.mem_append_left _ hx
    · exact hx
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | devWrite c cap ev => exact (ff hc.coherent hr.2.1).elim
  | drainDev l => exact (ff hc.coherent hr.1).elim
  | drainDevTo c via ev v => exact (ff hc.coherent hr.1).elim
  | preempt c c' shp =>
    rcases hr.2.2.2 with ⟨_, h3, _⟩ | ⟨h3, _⟩
    · exact (ff hc.signals h3).elim
    · exact (ff h3 (hc.device _)).elim
  | fault l v =>
    rcases hr.1 with h3 | h3
    · exact (ff h3 hc.faults).elim
    · exact (ff hc.stable h3).elim
  | resetDev d => exact (ff hc.reset hr.1).elim
  | allocFresh c b n lb kd pu d ly ex sh ct => exact (ff hc.zeroes hr.2.2.2.1).elim
  | undRead l => exact (ff hc.undeclared hr.1).elim
  | undWrite l v => exact hr.1.elim (fun h => (ff hc.undeclared h).elim) fun h => (ff hc.quiet h.1).elim
  | copyOut l => exact (ff hc.resident hr.1).elim
  | aliasPage a b n => exact (ff hc.resident hr.1).elim
  | undRegRead c r v => exact (ff hc.undeclared hr.1).elim
  | physObsCF c a b => exact (ff hc.physical hr.1).elim
  | physObs l => exact (ff hc.physical hr.1).elim
  | hwFlip k v =>
    rcases hr with h3 | ⟨_, h3⟩
    · exact (ff hc.stable h3).elim
    · exact (ff hc.image h3).elim
  | fork n => exact (ff hc.restore hr).elim
  | _ => exact hr.elim

/-- No step of the outside but a crash starts a context or ends one. -/
theorem outside_started {r : Step} (hc : Calm decl hw)
    (hr : OutsideStep decl hw hw.confined hw.faults hw.crashes s r) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) :
    (r.apply s).started = s.started := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases r with
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | resetDev d => exact (ff hc.reset hr.1).elim
  | fork n => exact (ff hc.restore hr).elim
  | spawn | restore => exact hr.elim
  | _ => rfl

end steps

end Gabbro.Core.Lang.M0a
