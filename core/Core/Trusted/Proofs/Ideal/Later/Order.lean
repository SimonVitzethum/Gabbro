module

public import Core.Trusted.Proofs.Ideal.Later.Later

/-
  What a step reads through the order of the events is the same in an execution and in one that goes on after it with
  ticks and touches: the crashes between two events, the domain of a context, the handles it holds, the cells in use,
  the updates of a word that hold, the answer an effect cites.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Later

variable {x y : Execution} (L : Later x y)
include L

theorem hb {i j : Nat} (hi : i < x.size) (hj : j < x.size) : Hb y i j ↔ Hb x i j := (L.at_ j hj).hb i hi

theorem po {i j : Nat} (hi : i < x.size) (hj : j < x.size) : y.po i j ↔ x.po i j := (L.at_ j hj).po i hi

theorem ltc {k : Nat} (h : x.event k = some .crash ∨ x.event k = some .crashWarm) : k < x.size :=
  h.elim (fun h => L.lt h) fun h => L.lt h

theorem crashBetween {a j j' : Nat} (ha : a < x.size) (h : At x y j j') :
    y.CrashBetween a j' ↔ x.CrashBetween a j := by
  simp only [Execution.CrashBetween, L.ev]
  exact exists_congr fun k => and_congr_right fun hc => and_congr (L.hb ha (L.ltc hc)) (h.hb k (L.ltc hc))

theorem crashB {a b : Nat} (ha : a < x.size) (hb : b < x.size) : y.CrashBetween a b ↔ x.CrashBetween a b :=
  L.crashBetween ha (L.at_ b hb)

theorem noCrashBetween {a b : Nat} (ha : a < x.size) (hb : b < x.size) :
    y.NoCrashBetween a b ↔ x.NoCrashBetween a b := by
  simp only [Execution.NoCrashBetween, L.ev]
  exact forall_congr' fun k => imp_congr_right fun hc => by rw [L.hb ha (L.ltc hc), L.hb (L.ltc hc) hb]

theorem startDomainAt {c j j' d : Nat} (h : At x y j j') : y.StartDomainAt c j' d ↔ x.StartDomainAt c j d := by
  simp only [Execution.StartDomainAt, L.ev, L.domain0]
  refine or_congr ?_ (and_congr_left' ?_)
  · refine exists_congr fun s => exists_congr fun c0 => and_congr_right fun hs => and_congr (h.hb s (L.lt hs)) ?_
    refine forall_congr' fun t => forall_congr' fun c1 => forall_congr' fun d' => imp_congr_right fun ht => ?_
    rw [L.hb (L.lt hs) (L.lt ht), h.hb t (L.lt ht)]
  · refine forall_congr' fun s => forall_congr' fun c0 => forall_congr' fun d' => imp_congr_right fun hs => ?_
    rw [h.hb s (L.lt hs)]

theorem domainAt {c j j' d : Nat} (h : At x y j j') : y.DomainAt c j' d ↔ x.DomainAt c j d := by
  rw [Execution.DomainAt, Execution.DomainAt, L.startDomainAt h]
  simp only [L.ev, ne_eq]
  refine or_congr ?_ (and_congr_left' ?_)
  · refine exists_congr fun s => exists_congr fun shp => ?_
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hs := L.lt h2
      refine ⟨(h.po s hs).mp h1, h2, fun h5 => h3 ((L.crashBetween hs h).mpr h5), fun t d' shp h5 h6 h7 => ?_⟩
      exact h4 t d' shp ((L.po hs (L.lt h7)).mpr h5) ((h.po t (L.lt h7)).mpr h6) h7
    · rintro ⟨h1, h2, h3, h4⟩
      have hs := L.lt h2
      refine ⟨(h.po s hs).mpr h1, h2, fun h5 => h3 ((L.crashBetween hs h).mp h5), fun t d' shp h5 h6 h7 => ?_⟩
      exact h4 t d' shp ((L.po hs (L.lt h7)).mp h5) ((h.po t (L.lt h7)).mp h6) h7
  · refine forall_congr' fun s => forall_congr' fun d' => forall_congr' fun shp => ?_
    constructor
    · intro h1 h2 h3
      exact (L.crashBetween (L.lt h3) h).mp (h1 ((h.po s (L.lt h3)).mpr h2) h3)
    · intro h1 h2 h3
      exact (L.crashBetween (L.lt h3) h).mpr (h1 ((h.po s (L.lt h3)).mp h2) h3)

open Classical in
theorem domainAtDet {c i : Nat} (hi : i < x.size) : y.domainAtDet c i = x.domainAtDet c i := by
  have h1 : ∀ s, s ∈ List.range i → (match y.event s with
      | some (.switchDomain c' d _) =>
          if c' == c && decide (y.po s i) && decide (¬ y.CrashBetween s i) then some (s, d) else .none
      | _ => .none) = (match x.event s with
      | some (.switchDomain c' d _) =>
          if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else .none
      | _ => .none) := fun s hs => by
    have hs := Nat.lt_trans (List.mem_range.mp hs) hi
    simp only [L.event s hs, L.po hs hi, L.crashB hs hi]
  have h2 : ∀ s, s ∈ List.range i → (match y.event s with
      | some (.spawn _ c' d) => if c' == c && decide (Hb y s i) then some (s, d) else .none
      | _ => .none) = (match x.event s with
      | some (.spawn _ c' d) => if c' == c && decide (Hb x s i) then some (s, d) else .none
      | _ => .none) := fun s hs => by
    have hs := Nat.lt_trans (List.mem_range.mp hs) hi
    simp only [L.event s hs, L.hb hs hi]
  rw [Execution.domainAtDet, Execution.domainAtDet, L.domain0]
  dsimp only
  have e1 := filterMap_agree h1
  have e2 := filterMap_agree h2
  congr 1
  · exact congrArg List.getLast? e1
  · funext _
    congr 1
    exact congrArg List.getLast? e2

theorem liveAt {i b g : Nat} (hi : i < x.size) : y.LiveAt i b g ↔ x.LiveAt i b g := by
  simp only [Execution.LiveAt, L.created, L.ends_]
  refine exists_congr fun a => exists_congr fun s => exists_congr fun o => exists_congr fun l => exists_congr fun k =>
    exists_congr fun p => and_congr_right fun hc => ?_
  have ha : a < x.size := hc.elim (fun ⟨_, _, _, _, h⟩ => L.lt h) fun ⟨_, _, _, _, _, h⟩ => L.lt h
  refine and_congr (L.hb ha hi) (and_congr (not_congr (L.crashB ha hi)) ?_)
  refine forall_congr' fun f => imp_congr_right fun hf => or_congr_right (L.hb hi ?_)
  rcases hf with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> exact L.lt h

theorem lt_gives {c : Ctx} {h : Handle} {s : Nat} (hs : x.Gives c h s) : s < x.size := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> exact L.lt h

theorem lt_loses {c : Ctx} {h : Handle} {l : Nat} (hl : x.Loses c h l) : l < x.size := by
  rcases hl with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | h | h | h | ⟨_, _, _, h⟩ |
    ⟨_, _, h⟩ <;> exact L.lt h

theorem holds {c : Ctx} {h : Handle} {i : Nat} (hi : i < x.size) : y.Holds c h i ↔ x.Holds c h i := by
  simp only [Execution.Holds, L.gives, L.loses]
  refine exists_congr fun s => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs := L.lt_gives h2
    refine ⟨(L.hb hs hi).mp h1, h2, fun l h4 h5 h6 => ?_⟩
    have hl : l < x.size := L.lt_loses h6
    exact h3 l ((L.hb hs hl).mpr h4) ((L.hb hl hi).mpr h5) h6
  · rintro ⟨h1, h2, h3⟩
    have hs := L.lt_gives h2
    refine ⟨(L.hb hs hi).mpr h1, h2, fun l h4 h5 h6 => ?_⟩
    have hl : l < x.size := L.lt_loses h6
    exact h3 l ((L.hb hs hl).mp h4) ((L.hb hl hi).mp h5) h6

theorem staleBefore {hw : Hw} {c : Ctx} {h : Handle} {i : Nat} (hi : i < x.size) :
    y.StaleBefore hw c h i ↔ x.StaleBefore hw c h i := by
  simp only [Execution.StaleBefore, L.ends_, L.losesSelf, L.ev, L.unflushed (Nat.le_of_lt hi), L.holds hi, ne_eq]

end Later

end Gabbro.Core.Axiomatic
