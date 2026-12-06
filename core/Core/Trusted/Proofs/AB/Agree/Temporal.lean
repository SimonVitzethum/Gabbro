module

public import Core.Trusted.Proofs.AB.Agree.Life

/-
  A and B agree on temporal safety and on confinement: every event of the reading that uses, grants or
  shares a handle comes from a step of A that uses it, so the handle is held and its cell alive; a cell
  ends at most once, since an end needs a live cell and a memory-safe run never revives an ended one; and
  every cell is created once. They agree on order obligations and on protocols, which A states in its
  happens-before and B in its own.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- An event of the reading that uses a handle is the reading of a step of A that uses it. -/
theorem use_of_ev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {ev : Ev} {c : Ctx} {h : Handle} (he : (readX dom dR run).event i = some ev) (hu : ev.Uses c h) :
    ∃ r cap, run[i]? = some r ∧ r.capUsed = some cap ∧ toHandle cap = h ∧ r.ctx = c := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hr : run[i]? = some run[i] := List.getElem?_eq_getElem hk
  have hctx := ctx_of_run hR hr
  subst hs
  revert hr hctx hu
  generalize run[i] = st
  intro hr hctx hu
  cases st with
  | access c0 v E a d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h1.symm, hctx.symm.trans h2⟩
  | free c0 v d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | quarantine c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | protect c0 v rr =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | crypto c0 key n p al d =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, key, hr, rfl, h2.symm, h1.symm⟩
  | wrap c0 key dest =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, key, hr, rfl, h2.symm, h1.symm⟩
  | erase c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | persist c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | revoke c0 v =>
    obtain ⟨h1, h2⟩ := hu
    exact ⟨_, v, hr, rfl, h2.symm, h1.symm⟩
  | _ => exact hu.elim

/-- A step that ends a cell uses its handle. -/
theorem end_used {dom : Ctx → Domain} {run : Run} {f base g : Nat} (h : (readX dom dR run).Ends f base g) :
    ∃ r cap, run[f]? = some r ∧ r.capUsed = some cap ∧ cap.loc = base ∧ cap.gen = g := by
  obtain ⟨hfl, c, via, hb, hg, hr⟩ := ends_step h
  refine ⟨run[f], via, List.getElem?_eq_getElem hfl, ?_, hb, hg⟩
  rcases hr with ⟨d, hr⟩ | hr | hr <;> rw [hr] <;> rfl

/-- The reading of a run of A is temporally safe. -/
theorem agree_temporal {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Temporal (readX dom dR run) := by
  refine ⟨fun i ev c h he hu => ?_, fun f g base gen hf hg => ?_, fun a b base s1 s2 gen o1 o2 l1 l2 k1 k2 p1 p2 ha hb => ?_⟩
  · obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu
    subst hcap hc
    exact ⟨holds_of_use hR hr hcu, live_of_use hR hr hcu⟩
  · have once : ∀ f g, f < g → (readX dom dR run).Ends f base gen → (readX dom dR run).Ends g base gen → False := by
      intro f g hfg hf hg
      obtain ⟨r, cap, hr, hcu, hl, hgn⟩ := end_used hg
      have hgl : g < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨_, cell, hcell, hlive, hgen⟩ := usable_of_use hR hr hcu
      rw [hl] at hcell
      exact noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hgl) hcell (hgen.symm.trans hgn) hlive f hfg hf
    rcases Nat.lt_trichotomy f g with h | h | h
    · exact (once f g h hf hg).elim
    · exact h
    · exact (once g f h hg hf).elim
  · by_cases hab : a = b
    · exact hab
    · obtain ⟨c1, d1, y1, ha'⟩ := ha
      obtain ⟨c2, d2, y2, hb'⟩ := hb
      exact (reading_freshGen _ run dom a b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab ha' hb').elim

/-- Every grant of the reading of a run of A passes a handle its context holds, of a live cell. -/
theorem agree_confined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    Gabbro.Core.Axiomatic.Confined (readX dom dR run) := by
  intro i c d h a he
  obtain ⟨cap, a', hr, hcap⟩ := run_grant_of he
  subst hcap
  exact ⟨holds_of_use hR hr rfl, live_of_use hR hr rfl⟩

/-- Every share of the reading of a run of A passes a handle its context holds, of a live cell. -/
theorem agree_sharesConfined {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) : SharesConfined (readX dom dR run) := by
  intro i c d h he
  obtain ⟨cap, hr, hcap⟩ := run_share_of he
  subst hcap
  exact ⟨holds_of_use hR hr rfl, live_of_use hR hr rfl⟩

/-- Every requirement of the reading of a run whose requirements follow a mark in A's happens-before follows
    that mark in B's, with no crash between. -/
theorem agree_required {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (h : RequiredOrdered run) : Gabbro.Core.Axiomatic.Required (readX dom dR run) := by
  intro i c p he
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  generalize hr : run[i] = r at hstep
  cases r with
  | require c' q =>
    cases hstep
    obtain ⟨j, cm, hm, hhb, hnc⟩ := h i c p (by rw [List.getElem?_eq_getElem hk, hr])
    obtain ⟨hjl, hmj⟩ := List.getElem?_eq_some_iff.mp hm
    have hjm : (readRun (State.empty dom dR) [] run)[j]? = some (.mark cm p) := by
      rw [readRun_get _ run j hjl, hmj]
      rfl
    refine ⟨j, cm, hjm, stepHb_read hR hhb, ?_⟩
    rintro ⟨k, hkc, h1, h2⟩
    exact hnc k (hR.hb j k h1) (hR.hb k i h2) ((crash_reading (dR := dR) (dom := dom)).mpr hkc)
  | _ => cases hstep

/-- A send of the reading on a channel is the reading of a send of A there. -/
theorem send_of_reading {dom : Ctx → Domain} {run : Run} {i : Nat} {c : Ctx} {m : Message} {ch : Nat} {r : Bool}
    {a : Option Nat} (he : (readX dom dR run).event i = some (.send c m ch r a)) :
    ∃ c' m' a', run[i]? = some (.send c' m' ch r a') := by
  obtain ⟨hk, hstep⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  generalize hr : run[i] = st at hstep
  cases st with
  | send c' m' ch' r' a' =>
    cases hstep
    exact ⟨_, _, _, by rw [List.getElem?_eq_getElem hk, hr]⟩
  | _ => cases hstep

/-- The messages the reading of a run of A sends on a channel with a declared protocol walk it in every start
    and are ordered by happens-before, when they are in A. -/
theorem agree_protocolsKept {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    {protocol : Nat → Option (List (Nat × Nat × Nat))} (hR : RunOk decl hw dom dR run)
    (h : Gabbro.Core.Axiomatic.ProtocolsKept protocol run) : (readX dom dR run).ProtocolsKept protocol := by
  intro ch ts hp
  obtain ⟨hA, hord⟩ := h ch ts hp
  refine ⟨fun i j c c' m m' r r' a a' hij hi hj hnc => ?_, fun es ⟨is, hpw, hmem, hmap⟩ => ?_⟩
  · obtain ⟨c1, m1, a1, hi'⟩ := send_of_reading hi
    obtain ⟨c2, m2, a2, hj'⟩ := send_of_reading hj
    exact stepHb_read hR (hord i j c1 c2 m1 m2 r r' a1 a2 hij hi' hj'
      fun k h1 h2 hc => hnc k h1 h2 ((crash_reading (dR := dR) (dom := dom)).mp hc))
  suffices hs : sentOnEvs ch es = sentOn ch run by
    rw [hs]
    exact hA
  have his : is = (List.range run.length).filter (chanMember (readX dom dR run) ch) := by
    refine sorted_eq _ _ (hpw.imp fun hb => hR.hb _ _ hb) (List.pairwise_lt_range.filter _) (fun x => ?_)
    rw [hmem, List.mem_filter, List.mem_range]
    constructor
    · intro hx
      obtain ⟨e, he, _⟩ := id hx
      exact ⟨(reading_at (he : (readRun (State.empty dom dR) [] run)[x]? = _)).1, chanMember_iff.mpr hx⟩
    · intro ⟨_, hq⟩
      exact chanMember_iff.mp hq
  unfold sentOnEvs sentOn
  rw [filterMap_of_map_some is es hmap, his, List.filterMap_filter]
  rw [filterMap_eq_range _ run]
  refine filterMap_congr_mem _ fun i hi => ?_
  have hil : i < run.length := List.mem_range.mp hi
  rw [List.getElem?_eq_getElem hil]
  cases hr' : run[i] with
  | send c' m ch' rr a =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    have hq : chanMember (readX dom dR run) ch i = Nat.beq ch' ch := by
      unfold chanMember
      rw [hev]
      rfl
    rw [hq, hev]
    by_cases hch : ch' = ch
    · rw [hch, Nat.beq_refl, if_pos rfl]
      rfl
    · have hb : Nat.beq ch' ch = false := by
        cases hb' : Nat.beq ch' ch with
        | false => rfl
        | true => exact absurd (Nat.eq_of_beq_eq_true hb') hch
      rw [hb]
      show none = (if ch' = ch then some (some m.qid) else none)
      rw [if_neg hch]
  | crash =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    have hq : chanMember (readX dom dR run) ch i = true := by
      unfold chanMember
      rw [hev]
      rfl
    rw [hq, if_pos rfl, hev]
    rfl
  | _ =>
    have hev := readX_at (dR := dR) (dom := dom) hil hr'
    split
    · rw [hev]
      rfl
    · rfl

end Gabbro.Core.AB
