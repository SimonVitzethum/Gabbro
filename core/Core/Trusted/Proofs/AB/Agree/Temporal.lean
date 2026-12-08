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

theorem readStep_ctEq_inv {s : State} {evs : List Ev} {r : Step} {c : Ctx} {a b : Handle} {d : Nat}
    {fa fb : Option Nat} (hr : readStep s evs r = .ctEq c a b d fa fb) :
    ∃ a' b', r = .ctEq c a' b' d ∧ toHandle a' = a ∧ toHandle b' = b := by
  cases r with
  | ctEq c' a' b' d' => cases hr; exact ⟨a', b', rfl, rfl, rfl⟩
  | _ => cases hr

/-- A comparison of A is made by a context that has not ended. -/
theorem notEnded_ctEq {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {c : Ctx} {a b : Cap} {d : Nat} (h : run[k]? = some (.ctEq c a b d)) :
    ((State.empty dom dR).after (run.take k)).ended c = false := by
  obtain ⟨hk, hr⟩ := List.getElem?_eq_some_iff.mp h
  have ho := allSteps_at hR.origin hk
  rw [hr] at ho
  rcases ho with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨hT, _⟩
  · have hc' : c = c0 := hc
    rw [hc']
    exact hend
  · exact (ho : False).elim
  · cases hT

/-- The cell of a handle a context holds was created before, in happens-before. -/
theorem created_hb_holds {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {k : Nat} {c : Ctx} {h : Handle} (hh : (readX dom dR run).Holds c h k) :
    ∃ a size o lb kd p, (readX dom dR run).Created a h.base size h.gen o lb kd p ∧ Hb (readX dom dR run) a k := by
  obtain ⟨s, hsk, hgives, _⟩ := hh
  rcases hgives with ⟨size, o, lb, kd, p, du, ly, hes, _⟩ | ⟨d, a, hes⟩ | ⟨d, hes⟩ | ⟨h0, hes, hb0, hg0, _⟩ |
    ⟨c3, hs3, hes, _, hm3⟩
  · exact ⟨s, size, o, lb, kd, p, ⟨c, du, ly, hes⟩, hsk⟩
  · obtain ⟨cap', a', hrs, hcap⟩ := run_grant_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap' hrs rfl
    have hl : cap'.loc = h.base := congrArg Handle.base hcap
    have hg : cap'.gen = h.gen := congrArg Handle.gen hcap
    rw [hl, hg] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
  · obtain ⟨cap', hrs, hcap⟩ := run_share_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ cap' hrs rfl
    have hl : cap'.loc = h.base := congrArg Handle.base hcap
    have hg : cap'.gen = h.gen := congrArg Handle.gen hcap
    rw [hl, hg] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
  · obtain ⟨via, hrs, hvia⟩ := run_protect_of hes
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_hb hR (s + 1) s (Nat.lt_succ_self s) _ via hrs rfl
    have hl : via.loc = h.base := (congrArg Handle.base hvia).trans hb0
    have hg : via.gen = h.gen := (congrArg Handle.gen hvia).trans hg0
    rw [hl, hg] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩
  · obtain ⟨hsl, hst⟩ := reading_at (hes : (readRun (State.empty dom dR) [] run)[s]? = _)
    obtain ⟨hrr, hhs⟩ := readStep_preempt_inv hst.symm
    rw [hhs] at hm3
    obtain ⟨cap0, hcap0, hch⟩ := List.mem_map.mp hm3
    obtain ⟨a0, size, o, lb, kd, p, hcr, hb⟩ := created_preempt hR s
      (fun k _ r cap hr hu => created_hb hR (k + 1) k (Nat.lt_succ_self k) r cap hr hu) s (Nat.le_refl s) _ c3 cap0
      (by rw [List.getElem?_eq_getElem hsl, hrr]) hcap0
    rw [show cap0.loc = h.base from congrArg Handle.base hch, show cap0.gen = h.gen from congrArg Handle.gen hch] at hcr
    exact ⟨a0, size, o, lb, kd, p, hcr, Hb.trans hb hsk⟩

/-- A comparison of the reading uses held handles of live cells. -/
theorem ctEq_use {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {a b h : Handle} {d : Nat} {fa fb : Option Nat}
    (he : (readX dom dR run).event i = some (.ctEq c a b d fa fb))
    (hh : h = a ∨ h = b) :
    (readX dom dR run).Holds c h i ∧ (readX dom dR run).LiveAt i h.base h.gen := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨a', b', hr, ha, hb⟩ := readStep_ctEq_inv hs.symm
  have hri : run[i]? = some (.ctEq c a' b' d) := by rw [List.getElem?_eq_getElem hk, hr]
  have hms := allSteps_at hR.guar.memorySafe hk
  rw [hr] at hms
  obtain ⟨cap, hcapU, rfl⟩ : ∃ cap, Usable ((State.empty dom dR).after (run.take i)) c cap ∧ toHandle cap = h := by
    rcases hh with rfl | rfl
    · exact ⟨a', hms.1, ha⟩
    · exact ⟨b', hms.2.1, hb⟩
  have hcap : cap = a' ∨ cap = b' := by
    rcases hh with hh | hh
    · left
      rw [← ha] at hh
      cases cap
      cases a'
      cases hh
      rfl
    · right
      rw [← hb] at hh
      cases cap
      cases b'
      cases hh
      rfl
  obtain ⟨g, hg, hgive, hnone⟩ := held_inv dom run dom i (Nat.le_of_lt hk) c cap hcapU.1 (notEnded_ctEq hR hri)
  have hholds : (readX dom dR run).Holds c (toHandle cap) i :=
    holds_of_given hR.sw (Nat.le_refl i) (ev_of_run hri) (Or.inl ⟨ctx_of_run hR hri, rfl⟩)
      (fun l _ h1 h2 _ => absurd h2 (by omega)) hg hgive hnone
  refine ⟨hholds, ?_⟩
  obtain ⟨a0, size, o, lb, kd, p, hcr, hb0⟩ := created_hb_holds hR hholds
  obtain ⟨_, cell, hcell, hlive, hgen⟩ := hcapU
  have hcr' := hcr
  rw [show (toHandle cap).gen = cell.gen from hgen] at hcr'
  have hnc := noCrash_of_live hR (Nat.le_of_lt hk) hcell hlive hcr'
  refine ⟨a0, size, o, lb, kd, p, hcr, hb0, hnc, fun f hf => ?_⟩
  rcases Nat.lt_trichotomy f i with hlt | heq | hgt
  · exact (noEnds dom run hR.guar.memorySafe (Nat.le_of_lt hk) hcell hgen.symm hlive f hlt hf).elim
  · exact Or.inl heq
  · right
    obtain ⟨hfl, c', via, hb', hg', hr'⟩ := ends_step hf
    have hend : (run[f]?).bind Step.capEnded = some via := by
      rw [List.getElem?_eq_getElem hfl]
      rcases hr' with ⟨d', hr'⟩ | hr' | hr' <;> rw [hr'] <;> rfl
    by_cases hkf : StepHb run i f
    · exact stepHb_read hR hkf
    · refine (hR.guar.raceFree.1 i f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, a', b', d, via, hri, hend, ?_, hgt, hkf⟩)))))))).elim
      rcases hcap with rfl | rfl
      · exact Or.inl ⟨hb', hg'⟩
      · exact Or.inr ⟨hb', hg'⟩

/-- An event of the reading that uses a handle is the reading of a step of A that uses it. -/
theorem use_of_ev {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {i : Nat} {ev : Ev} {c : Ctx} {h : Handle} (he : (readX dom dR run).event i = some ev) (hu : ev.Uses c h)
    (hne : ∀ c a b d fa fb, ev ≠ .ctEq c a b d fa fb) :
    ∃ r cap, run[i]? = some r ∧ r.capUsed = some cap ∧ toHandle cap = h ∧ r.ctx = c := by
  obtain ⟨hk, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
  have hr : run[i]? = some run[i] := List.getElem?_eq_getElem hk
  have hctx := ctx_of_run hR hr
  subst hs
  revert hr hctx hu hne
  generalize run[i] = st
  intro hr hctx hu hne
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
  | ctEq c0 a b d => exact (hne _ _ _ _ _ _ rfl).elim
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
  · by_cases hct : ∃ c' a b d fa fb, ev = .ctEq c' a b d fa fb
    · obtain ⟨c', a, b, d, fa, fb, rfl⟩ := hct
      obtain ⟨rfl, hh⟩ := hu
      exact ctEq_use hR he hh
    · have hne : ∀ c' a b d fa fb, ev ≠ .ctEq c' a b d fa fb :=
        fun c' a b d fa fb h => hct ⟨c', a, b, d, fa, fb, h⟩
      obtain ⟨r, cap, hr, hcu, hcap, hc⟩ := use_of_ev hR he hu hne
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
