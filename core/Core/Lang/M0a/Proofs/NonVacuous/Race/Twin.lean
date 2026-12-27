module

public import Core.Lang.M0a.Proofs.NonVacuous.Race.Course
public import Core.Lang.M0a.Proofs.NonVacuous.Full

/-
  A text whose two contexts share a cell and race for it, the steps of its instructions, and what its runs show.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- The state after context `c` did the instruction whose step is `r` and whose control afterwards is `l`. -/
def _root_.Gabbro.Core.Ref.CSys.didBy (u : CSys) (c : Ctx) (r : Option Step) (l : Ctl) (rd : Bool) : CSys :=
  ⟨Step.apply (applyOpt u.ref r) (.tick c 1 rd), upd u.ctl c l, upd u.uarch (u.ref.dom c) 0,
    u.timeline ++ [(c, (applyOpt u.ref r).dom c, 1)]⟩

def didByEv (u : CSys) (c : Ctx) (r : Option Step) (rd : Bool) : CEv :=
  .act c r (visibleTo u.ref r) 1 (u.ref.dom c) 0 rd

/-- An instruction of any context of the program before the rest of the run. -/
theorem Solo.goesBy (S : Solo ds ss) (hh : PlainHw h) (c : Ctx)
    (hc : (stage.decl (refText ds ss)).outside c = false) {u v : CSys} {i : Instr} {r : Option Step} {l : Ctl}
    {es : List (Option CEv)}
    (h1 : u.ref.started c = true) (h2 : u.ref.ended c = false) (h3 : (u.ctl c).ctl = [])
    (h4 : refInstr ds.length ss (u.ctl c).pc = some i)
    (h5 : Exec h u.ref c (u.ctl c) 1 (u.ref.clockTicks h.isolated c) i r l)
    (h6 : ∀ s, r = some s → KeptAt (stage.decl (refText ds ss)) u.ref s)
    (h7 : TestRun ds ss h (u.didBy c r l i.readsArrival) es v) :
    TestRun ds ss h u (some (didByEv u c r i.readsArrival) :: es) v := by
  have h8 : (u.ctl c).atJoin (stage.code (refText ds ss)) = u.ctl c := by
    unfold Ctl.atJoin
    rw [h3]
    exact congrArg (fun k => { u.ctl c with ctl := k }) h3.symm
  have h9 := CStep.act (code := stage.code (refText ds ss)) (decl := stage.decl (refText ds ss)) (hw := h) (u := u)
    (c := c) (i := i) (r := r) (l := l) (fun hf => by rw [hf c h1 hc] at h2; cases h2) hc h1 h2 ((S.instr _).trans h4)
  rw [h8, hh.dur, hh.cell, hh.touch] at h9
  refine ⟨.cons _ (h9 h5) h7.run, ?_⟩
  cases r with
  | none => exact ⟨kept_mild rfl, kept_mild rfl, h7.kept⟩
  | some s => exact ⟨h6 s rfl, kept_mild rfl, kept_mild rfl, h7.kept⟩

/-- The race. Both contexts run the text from its first line: the first starts the second, makes a cell of as many words
    as the start succeeded, shares it and loads it; the second, whose own start of a context fails, makes none, takes
    the handle it was given, and stores. -/
def twinHead : List DeclLine := fullHead [.deterministic]
def twinText : List Stmt := [.const (.num 1) 1, .spawn (.num 3) (.num 1) 0,
  .allocS (.num 0) (.num 2) (.num 3) 0 0 0 false, .pick (.num 0) (.num 4), .share (.num 0) (.num 1),
  .load (.num 5) (.num 0) (.num 4) .na 0 1, .store (.num 0) (.num 4) (.num 1) .na 0 1 none, .stop]

noncomputable abbrev twinHw : Hw := fullHw (refText twinHead twinText)

abbrev TwinRun (es : List (Option CEv)) : Prop :=
  (∃ u, TestRun twinHead twinText twinHw (beginAt twinHead) es u) ∧
    Axiomatic.Confined (readOf twinHead es) ∧ Axiomatic.SharesConfined (readOf twinHead es)

theorem kept_share {d : Decl} {s : State} {c c' sh : Nat} {cap : Cap} {cell : Ref.Cell} (h1 : cap ∈ s.held c)
    (h2 : s.cells cap.loc = some cell) (h3 : cell.state = .live) (h4 : cap.gen = cell.gen) :
    KeptAt d s (.share c c' cap sh) :=
  ⟨⟨h1, _, h2, h3, h4⟩, trivial, trivial, ⟨h1, _, h2, h3, h4⟩, trivial, trivial, trivial⟩

theorem full_twin : fullOk twinHead twinText = true := rfl

/-- Sharing a handle comes before everything the receiver does later. -/
theorem hbGiven {es : List (Option CEv)} {i j c d sh : Nat} {k : Handle} {e : Axiomatic.Ev} (hij : i < j)
    (h1 : (readOf ds es).event i = some (.share c d k sh)) (h2 : (readOf ds es).event j = some e) (h3 : e.ctx = d)
    (h4 : e.ofHw = false) : Hb (readOf ds es) i j :=
  .sw (.inr (.inl ⟨hij, .inr (.inr (.inr (.inl ⟨_, _, _, _, _, h1, h2, h3, h4⟩)))⟩))

theorem holds_given {es : List (Option CEv)} {s i c d sh : Nat} {k : Handle} {e : Axiomatic.Ev} (hsi : s < i)
    (h1 : (readOf ds es).event s = some (.share c d k sh)) (h2 : (readOf ds es).event i = some e)
    (h3 : e.ctx = d) (h4 : e.ofHw = false) (h5 : (((eventsOf ds es).take i).drop (s + 1)).any isLoss = false) :
    (readOf ds es).Holds d k i := by
  refine ⟨s, hbGiven hsi h1 h2 h3 h4, .inr (.inr (.inr (.inl ⟨_, _, h1⟩))), fun t ht1 ht2 ht => ?_⟩
  have h6 : ∀ e', (readOf ds es).event t = some e' → isLoss e' = false := fun e' he =>
    noEvBetween h5 (AB.hb_lt_readX ht1) (AB.hb_lt_readX ht2) he
  rcases ht with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | h | h | h | ⟨_, _, _, h⟩ |
    ⟨_, _, h⟩ <;> cases h6 _ h

theorem live_given {es : List (Option CEv)} {a s i b size g o l p du shp d sh : Nat} {k : Handle}
    {kd : Axiomatic.CellKind}
    {ly : Nat → Option (Nat × Nat)} {e : Axiomatic.Ev} (has : a < s) (hsi : s < i)
    (h0 : (readOf ds es).event a = some (.alloc 0 b size g o l kd p du ly shp))
    (h1 : (readOf ds es).event s = some (.share 0 d k sh)) (h2 : (readOf ds es).event i = some e)
    (h3 : e.ctx = d) (h4 : e.ofHw = false) (h5 : (eventsOf ds es).any isCrash = false)
    (h6 : (eventsOf ds es).any isEnd = false) : (readOf ds es).LiveAt i b g :=
  ⟨a, _, _, _, _, _, .inl ⟨_, _, _, _, h0⟩, .trans (hbNext has h0 h1 rfl rfl rfl) (hbGiven hsi h1 h2 h3 h4), noCrash h5,
    fun f hf => by
      rcases hf with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> cases noEv h6 h⟩

/-- The word an access carries. -/
def wordIn : Axiomatic.Ev → Nat
  | .access _ e _ _ => e.value
  | _ => 2

theorem wordIn_renamed (θ : Nat → Nat) (e : Axiomatic.Ev) : wordIn (e.renamed θ) = wordIn e := by cases e <;> rfl

/-- What the proofs below read off the event list of a run of two contexts that share a cell: handles are passed at `10`
    and, if at all, at `m`; the first context makes the cell at `5` and shares it at `10`. -/
structure PassedAt (m : Nat) (L : List Axiomatic.Ev) : Prop where
  granted : L.any (fun e => e matches .grant ..) = false
  crashed : L.any isCrash = false
  ended : L.any isEnd = false
  lost : L.any isLoss = false
  before : (L.take 10).any isPass = false
  between : ((L.take m).drop 11).any isPass = false
  after : (L.drop (m + 1)).any isPass = false
  made : ∃ d, L[5]? = some (.alloc 0 0 1 0 0 0 .data 0 d (fun _ => some (0, 1)) 0)
  passed : ∃ q, L[10]? = some (.share 0 1 ⟨0, 0, true⟩ q)
  again : ∀ c d k q, L[m]? = some (.share c d k q) → c = 1 ∧ k = ⟨0, 0, true⟩

/-- In a run of the race the second share, if any, is at `23`. -/
structure TwinSeen (L : List Axiomatic.Ev) : Prop extends PassedAt 23 L where
  start : L[2]? = some (.spawn 0 1 0)
  homely : L.all (fun e => homely e && (e.ctx == 0 || e.ctx == 1)) = true

theorem PassedAt.confined {m : Nat} (hm : 10 < m) {es : List (Option CEv)} (T : PassedAt m (eventsOf ds es)) :
    Axiomatic.Confined (readOf ds es) ∧ Axiomatic.SharesConfined (readOf ds es) := by
  refine ⟨fun _ _ _ _ _ _ he => (by cases noEv T.granted he), fun i c d k q he => ?_⟩
  obtain ⟨p, h1⟩ := T.made
  obtain ⟨r', h2⟩ := T.passed
  have hl : ∀ a b, (((eventsOf ds es).take a).drop b).any isLoss = false := fun a b =>
    List.any_eq_false.mpr fun e h => List.any_eq_false.mp T.lost e (List.mem_of_mem_take (List.mem_of_mem_drop h))
  rcases Nat.lt_trichotomy i 10 with h | rfl | h
  · have h3 : ((eventsOf ds es).take 10)[i]? = some (.share c d k q) := (List.getElem?_take_of_lt h).trans he
    exact absurd (List.any_eq_false.mp T.before _ (List.mem_of_getElem? h3)) (not_not_intro rfl)
  · cases h2.symm.trans he
    exact ⟨holds_made (s := 5) (by omega) h1 he rfl rfl (hl _ _),
      live_made (s := 5) (by omega) h1 he rfl rfl T.crashed T.ended⟩
  rcases Nat.lt_trichotomy i m with h' | rfl | h'
  · cases noEvBetween (p := isPass) T.between h h' he
  · obtain ⟨rfl, rfl⟩ := T.again _ _ _ _ he
    exact ⟨holds_given (s := 10) hm h2 he rfl rfl (hl _ _),
      live_given (a := 5) (s := 10) (by omega) hm h1 h2 he rfl rfl T.crashed T.ended⟩
  · cases noEvAfter (p := isPass) (w := m) T.after h' he

section
variable (u : CSys) (c : Ctx)

/-- One load or store of a whole word, as the text has them. -/
def wholeWord : Width := elaborateWidth [] 1 none

/-- The steps of the text, line by line, and the states behind them. -/
def constU : CSys := u.didBy c none ((u.ctl c).set 1 1 (u.ctl c).ctlLab).next false
def spawnS : Step := .spawn c ((u.ctl c).reg 1) 0
def spawnFailS : Step := .spawnFail c ((u.ctl c).reg 1) 0
def spawnU (n : Nat) (r : Step) : CSys := u.didBy c (some r) ((u.ctl c).set 3 n
  (joinLabel (joinLabel ((u.ctl c).lab 1) (u.ctl c).ctlLab) u.ref.shapeLab)).next false
def cellSlots : Nat → Option (Nat × Nat) := fun _ => some (0, 1)
def allocLab : Nat := joinLabel (joinLabel ((u.ctl c).lab 3) (u.ctl c).ctlLab) u.ref.shapeLab
def allocS : Step := .alloc c 0 ((u.ctl c).reg 3) 0 (kindOf 0) 0 1 cellSlots false
  (joinLabel ((u.ctl c).lab 3) (u.ctl c).ctlLab)
def allocU : CSys := u.didBy c (some (allocS u c)) ((((u.ctl c).withCap 0
  ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab 0 (allocLab u c)).set 2 1 (allocLab u c)) false
def allocFailS : Step := .allocFail c ((u.ctl c).reg 3) 0 (kindOf 0) 0 1 cellSlots false (u.ref.dom c)
  (joinLabel ((u.ctl c).lab 3) (u.ctl c).ctlLab)
def allocFailU : CSys := u.didBy c (some (allocFailS u c)) ((((u.ctl c).withCap 0 noCap).withCapLab 0
  (allocLab u c)).set 2 0 (allocLab u c)) false
def pickU : CSys := u.didBy c none (((u.ctl c).withCap 0 (((u.ref.held c)[(u.ctl c).reg 4]?).getD noCap)).withCapLab 0
  (joinLabel (joinLabel ((u.ctl c).lab 4) (u.ctl c).ctlLab) u.ref.shapeLab)) false
def shareS : Step := .share c ((u.ctl c).reg 1) ((u.ctl c).cap 0)
  (joinLabel (joinLabel (cellLabel u.ref ((u.ctl c).cap 0)) ((u.ctl c).capLab 0)) (u.ctl c).ctlLab)
def shareU : CSys := u.didBy c (some (shareS u c)) (u.ctl c).next false
def loadS : Step := .access c ((u.ctl c).cap 0)
  { ctx := c, kind := .read, loc := (u.ctl c).addr 0 4, order := .na,
    value := (wholeWord.bytes (u.ctl c).reg).keep (u.ref.word ((u.ctl c).addr 0 4)),
    rf := readsFrom u.ref ((u.ctl c).addr 0 4) (wholeWord.bytes (u.ctl c).reg), width := wholeWord.words, ty := 0,
    part := wholeWord.bytes (u.ctl c).reg } none 1
def loadU : CSys := u.didBy c (some (loadS u c)) ((u.ctl c).set 5
  ((wholeWord.bytes (u.ctl c).reg).get (u.ref.word ((u.ctl c).addr 0 4)))
  (joinLabel (joinLabel (u.ref.wordLabel ((u.ctl c).cap 0) ((u.ctl c).addr 0 4)) (wholeWord.label (u.ctl c).lab 4))
    (joinLabel ((u.ctl c).capLab 0) (u.ctl c).ctlLab))).next false
def storeS : Step := .access c ((u.ctl c).cap 0)
  { ctx := c, kind := .write, loc := (u.ctl c).addr 0 4, order := .na,
    value := (wholeWord.bytes (u.ctl c).reg).set (u.ref.word ((u.ctl c).addr 0 4)) ((u.ctl c).reg 1), rf := none,
    width := wholeWord.words, ty := 0,
    label := joinLabel (joinLabel ((u.ctl c).lab 1) (wholeWord.label (u.ctl c).lab 4))
      (joinLabel ((u.ctl c).capLab 0) (u.ctl c).ctlLab), part := wholeWord.bytes (u.ctl c).reg }
  (authMsg u.ref c (u.ctl c) none) 1
def storeU : CSys := u.didBy c (some (storeS u c)) (u.ctl c).next false
end

/-- The states of the first context up to the share, then those of the second, then the load. -/
def w0 : CSys := beginAt twinHead
def w1 : CSys := constU w0 0
def w2 : CSys := spawnU w1 0 1 (spawnS w1 0)
def w3 : CSys := allocU w2 0
def w4 : CSys := pickU w3 0
def w5 : CSys := shareU w4 0
def w6 : CSys := constU w5 1
def w7 : CSys := spawnU w6 1 0 (spawnFailS w6 1)
def w8 : CSys := allocFailU w7 1
def w9 : CSys := pickU w8 1
def w10 : CSys := shareU w9 1
def w11 : CSys := loadU w10 1
def w12 : CSys := storeU w11 1

def opening : List (Option CEv) := [some (didByEv w0 0 none false), some (didByEv w1 0 (some (spawnS w1 0)) false),
  some (didByEv w2 0 (some (allocS w2 0)) false), some (didByEv w3 0 none true),
  some (didByEv w4 0 (some (shareS w4 0)) false)]
def mineFirst : List (Option CEv) := opening ++ [some (didByEv w5 0 (some (loadS w5 0)) false)]
def yoursFirst : List (Option CEv) := opening ++ [some (didByEv w5 1 none false),
  some (didByEv w6 1 (some (spawnFailS w6 1)) false), some (didByEv w7 1 (some (allocFailS w7 1)) false),
  some (didByEv w8 1 none true), some (didByEv w9 1 (some (shareS w9 1)) false),
  some (didByEv w10 1 (some (loadS w10 1)) false), some (didByEv w11 1 (some (storeS w11 1)) false),
  some (didByEv w12 0 (some (loadS w12 0)) false)]

end Gabbro.Core.Lang.M0a
