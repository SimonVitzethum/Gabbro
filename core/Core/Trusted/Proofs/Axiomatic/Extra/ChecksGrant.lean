module

public import Core.Trusted.Proofs.Axiomatic.Extra.ChecksAlloc

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

/-- The context a spawn starts, the context an end ends, whether an event is a crash. -/
def spawnedCtx : Option Ev → Option Ctx
  | some (.spawn _ d _) => some d
  | _ => none

def endedCtx : Option Ev → Option Ctx
  | some (.endCtx d shp) => some d
  | some (.preempt _ d _ shp) => some d
  | _ => none

theorem spawnedCtx_some {o : Option Ev} {d : Ctx} (h : spawnedCtx o = some d) : ∃ c₀ dm, o = some (.spawn c₀ d dm) := by
  cases o with
  | none => cases h
  | some e => cases e <;> cases h <;> exact ⟨_, _, rfl⟩

/-- The grant at `i` goes to a context that runs: `0` or one spawned before with no crash since, and in either
    case neither ended nor forced out before. -/
def grantRunsAt (evs : List Ev) (i : Nat) (d : Ctx) : Bool :=
  (decide (d = 0) || (List.range i).any fun s => decide (spawnedCtx evs[s]? = some d) &&
      (List.range i).all fun k => decide (s < k → isCrash evs[k]? = false)) &&
    (List.range i).all fun e => decide (endedCtx evs[e]? ≠ some d)

/-- Every grant goes to a context that runs. -/
def grantsRun (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.grant _ d _ _ _) => grantRunsAt evs i d
    | _ => true

/-- Every share goes to a context that runs, as every grant does. -/
def sharesRun (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.share _ d _ _) => grantRunsAt evs i d
    | _ => true

theorem outsideCleared_of {hw : Hw} (h : grantsRun evs = true) (hs : sharesRun evs = true) (cl : Ctx → Nat) :
    OutsideCleared (Execution.ofList evs dom) hw (fun _ => false) cl := by
  refine ⟨fun i c d hh _ _ ho => (by rcases ho with h | h <;> cases h), fun i c d hh a shp he _ _ => ?_,
    fun i c d hh shp he _ _ => ?_, fun _ _ _ _ _ => rfl⟩
  have he' : evs[i]? = some (.grant c d hh a shp) := he
  have hi : i < evs.length := lt_of_event he
  have hg : grantRunsAt evs i d = true := by
    have hm := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [he'] at hm
    exact hm
  simp only [grantRunsAt, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨h0, hend⟩ := hg
  refine ⟨?_, fun e _shp he hee => ?_⟩
  · rcases h0 with h0 | ⟨s, hs, hsp, hnc⟩
    · exact Or.inl h0
    · obtain ⟨c₀, dm, hes⟩ := spawnedCtx_some hsp
      refine Or.inr ⟨s, c₀, dm, hes, hs, fun k h1 h2 => ⟨fun hk => by
        have hc := hnc k h2 h1
        have hk' : evs[k]? = some .crash := hk
        rw [hk'] at hc
        exact absurd hc (by decide), fun hk => by
        have hc := hnc k h2 h1
        have hk' : evs[k]? = some .crashWarm := hk
        rw [hk'] at hc
        exact absurd hc (by decide)⟩⟩
  · have hc := hend e he
    rcases hee with hee | ⟨c₀, hs, shp2, hee⟩
    · have hee' : evs[e]? = some (.endCtx d _shp) := hee
      rw [hee'] at hc
      exact absurd rfl hc
    · have hee' : evs[e]? = some (.preempt c₀ d hs shp2) := hee
      rw [hee'] at hc
      exact absurd rfl hc
  have he' : evs[i]? = some (.share c d hh shp) := he
  have hi : i < evs.length := lt_of_event he
  have hg : grantRunsAt evs i d = true := by
    have hm := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
    rw [he'] at hm
    exact hm
  simp only [grantRunsAt, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨h0, hend⟩ := hg
  refine ⟨?_, fun e _shp he hee => ?_⟩
  · rcases h0 with h0 | ⟨s, hs2, hsp, hnc⟩
    · exact Or.inl h0
    · obtain ⟨c₀, dm, hes⟩ := spawnedCtx_some hsp
      refine Or.inr ⟨s, c₀, dm, hes, hs2, fun k h1 h2 => ⟨fun hk => by
        have hc := hnc k h2 h1
        have hk' : evs[k]? = some .crash := hk
        rw [hk'] at hc
        exact absurd hc (by decide), fun hk => by
        have hc := hnc k h2 h1
        have hk' : evs[k]? = some .crashWarm := hk
        rw [hk'] at hc
        exact absurd hc (by decide)⟩⟩
  · have hc := hend e he
    rcases hee with hee | ⟨c₀, hsx, shp2, hee⟩
    · have hee' : evs[e]? = some (.endCtx d _shp) := hee
      rw [hee'] at hc
      exact absurd rfl hc
    · have hee' : evs[e]? = some (.preempt c₀ d hsx shp2) := hee
      rw [hee'] at hc
      exact absurd rfl hc


/-- No share. -/
def noShare (evs : List Ev) : Bool := evs.all fun e => match e with
  | .share .. => false
  | _ => true

theorem sharesConfined_of (h : noShare evs = true) : SharesConfined (Execution.ofList evs dom) := by
  intro i c d hh shp he
  have := List.all_eq_true.mp h _ (mem_of_event he)
  cases this

/-- The allocation `a` creates the cell of `h` with a slot at the offset of `ev` of its type and positive width, and is no
    cell of code if `ev` writes. -/
def allocFits (h : Handle) (ev : Event) : Ev → Bool
  | .alloc _ b s g _ _ k _ _ ly shp => decide (b = h.base) && decide (g = h.gen) &&
      decide (h.base ≤ ev.loc) && decide (ly (ev.loc - h.base) = some (ev.ty, ev.width)) &&
      decide (ev.loc - h.base + ev.width ≤ s) && decide (0 < ev.width) &&
      (!ev.kind.writes || !decide (k = .code))
  | .allocFresh _ b s g _ _ k _ _ ly shp _ => decide (b = h.base) && decide (g = h.gen) &&
      decide (h.base ≤ ev.loc) && decide (ly (ev.loc - h.base) = some (ev.ty, ev.width)) &&
      decide (ev.loc - h.base + ev.width ≤ s) && decide (0 < ev.width) &&
      (!ev.kind.writes || !decide (k = .code))
  | _ => false

/-- Every access goes to a slot an allocation of its cell before it declares with its type and width. -/
def typedOk (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.access h ev _ _) => (List.range i).any fun n => match evs[n]? with | some f => allocFits h ev f | none => false
    | some (.devWrite h ev) => (List.range i).any fun n => match evs[n]? with | some f => allocFits h ev f | none => false
    | some (.free _ h _ _) => h.write | some (.erase _ h) => h.write
    | some (.undRead _ _) | some (.undWrite _ _) | some (.undSet _ _ _ _ _ _) |
      some (.undRegRead _ _ _) | some (.aliasPage _ _ _) | some (.copyOut _ _) |
      some (.physObs _ _) | some (.physObsCF _ _ _) | some (.hwFlip _ _) => false
    | some (.alloc _ _ size _ _ _ _ _ _ ly _) =>
        (List.range size).all fun off => match ly off with
          | none => true | some (_, w) => decide (0 < w && off + w ≤ size)
    | some (.allocFresh _ _ size _ _ _ _ _ _ ly _ _) =>
        (List.range size).all fun off => match ly off with
          | none => true | some (_, w) => decide (0 < w && off + w ≤ size)
    | _ => true

theorem typed_of (h : typedOk evs = true) : Typed (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hh e a d he
    have he' : evs[i]? = some (.access hh e a d) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    obtain ⟨n, hnmem, hfit⟩ := List.any_eq_true.mp hc
    have hle : n < evs.length :=
      lt_of_lt_of_le (List.mem_range.mp hnmem) (Nat.le_of_lt (List.getElem_of_getElem? he').1)
    have hfn : evs[n]? = some evs[n] := List.getElem?_eq_getElem hle
    rw [hfn] at hfit
    cases hfg : evs[n]
    case alloc c b size g owner label kind purpose dur ly shp =>
      rw [hfg] at hfit hfn
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb := hfit.1.1.1.1.1.1
      have hg := hfit.1.1.1.1.1.2
      have hlo := hfit.1.1.1.1.2
      have hly := hfit.1.1.1.2
      have hsz := hfit.1.1.2
      have hwpos := hfit.1.2
      have hcode := hfit.2
      rw [hb, hg] at hfn
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, Or.inl hfn, List.mem_range.mp hnmem, hlo, hly, hwpos, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode; cases hcode
    case allocFresh c b size g owner label kind purpose dur ly shp content =>
      rw [hfg] at hfit hfn
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb := hfit.1.1.1.1.1.1
      have hg := hfit.1.1.1.1.1.2
      have hlo := hfit.1.1.1.1.2
      have hly := hfit.1.1.1.2
      have hsz := hfit.1.1.2
      have hwpos := hfit.1.2
      have hcode := hfit.2
      rw [hb, hg] at hfn
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, Or.inr ⟨content, hfn⟩, List.mem_range.mp hnmem, hlo, hly, hwpos, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode; cases hcode
    all_goals (rw [hfg] at hfit; change false = true at hfit; cases hfit)
  · intro i c hh d shp he
    have he' : evs[i]? = some (.free c hh d shp) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc; exact Or.inl hc
  · intro i c hh he
    have he' : evs[i]? = some (.erase c hh) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc; exact hc
  · intro i c base size gen owner label kind purpose dur ly shp _ b n hdur
    cases hdur
  · intro i c base size gen owner label kind purpose dur ly shp content _ b n hdur
    cases hdur
  · intro i l v hi
    have he' : evs[i]? = some (.undRead l v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i l v hi
    have he' : evs[i]? = some (.undWrite l v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i c pc r v hh npc hi
    have he' : evs[i]? = some (.undSet c pc r v hh npc) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i c r v hi
    have he' : evs[i]? = some (.undRegRead c r v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i vp ps sz hi
    have he' : evs[i]? = some (.aliasPage vp ps sz) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i hh e a d he j vp ps sz hj _ _ _ _
    have he' : evs[j]? = some (.aliasPage vp ps sz) := hj
    have hc := List.all_eq_true.mp h j (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i hh e he j vp ps sz hj _ _ _ _
    have he' : evs[j]? = some (.aliasPage vp ps sz) := hj
    have hc := List.all_eq_true.mp h j (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i l hi j vp ps sz hj _ _ _ _
    have he' : evs[j]? = some (.aliasPage vp ps sz) := hj
    have hc := List.all_eq_true.mp h j (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i hh e v hi j vp ps sz hj _ _ _ _
    have he' : evs[j]? = some (.aliasPage vp ps sz) := hj
    have hc := List.all_eq_true.mp h j (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i l v hi
    have he' : evs[i]? = some (.copyOut l v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i l v hi
    have he' : evs[i]? = some (.physObs l v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i c pc nxt hi
    have he' : evs[i]? = some (.physObsCF c pc nxt) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
  · intro i hh e he
    have he' : evs[i]? = some (.devWrite hh e) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    obtain ⟨n, hnmem, hfit⟩ := List.any_eq_true.mp hc
    have hle : n < evs.length :=
      lt_of_lt_of_le (List.mem_range.mp hnmem) (Nat.le_of_lt (List.getElem_of_getElem? he').1)
    have hfn : evs[n]? = some evs[n] := List.getElem?_eq_getElem hle
    rw [hfn] at hfit
    cases hfg : evs[n]
    case alloc c b size g owner label kind purpose dur ly shp =>
      rw [hfg] at hfit hfn
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb := hfit.1.1.1.1.1.1
      have hg := hfit.1.1.1.1.1.2
      have hlo := hfit.1.1.1.1.2
      have hly := hfit.1.1.1.2
      have hsz := hfit.1.1.2
      have hwpos := hfit.1.2
      have hcode := hfit.2
      rw [hb, hg] at hfn
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, Or.inl hfn, List.mem_range.mp hnmem, hlo, hly, hwpos, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode; cases hcode
    case allocFresh c b size g owner label kind purpose dur ly shp content =>
      rw [hfg] at hfit hfn
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb := hfit.1.1.1.1.1.1
      have hg := hfit.1.1.1.1.1.2
      have hlo := hfit.1.1.1.1.2
      have hly := hfit.1.1.1.2
      have hsz := hfit.1.1.2
      have hwpos := hfit.1.2
      have hcode := hfit.2
      rw [hb, hg] at hfn
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, Or.inr ⟨content, hfn⟩, List.mem_range.mp hnmem, hlo, hly, hwpos, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode; cases hcode
    all_goals (rw [hfg] at hfit; change false = true at hfit; cases hfit)
  · intro i c base size gen owner label kind purpose dur ly shp hev off ty w hoff hly
    have he' : evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp) := hev
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    have hc2 := List.all_eq_true.mp hc off (List.mem_range.mpr hoff)
    rw [hly] at hc2
    have hcc := decide_eq_true_iff.mp hc2
    rw [Bool.and_eq_true] at hcc
    exact ⟨decide_eq_true_iff.mp hcc.1, decide_eq_true_iff.mp hcc.2⟩
  · intro i c base size gen owner label kind purpose dur ly shp content hev off ty w hoff hly
    have he' : evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) := hev
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    have hc2 := List.all_eq_true.mp hc off (List.mem_range.mpr hoff)
    rw [hly] at hc2
    have hcc := decide_eq_true_iff.mp hc2
    rw [Bool.and_eq_true] at hcc
    exact ⟨decide_eq_true_iff.mp hcc.1, decide_eq_true_iff.mp hcc.2⟩
  · intro i k v hi
    have he' : evs[i]? = some (.hwFlip k v) := hi
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    cases hc
