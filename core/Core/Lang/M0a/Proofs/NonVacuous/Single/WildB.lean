module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.OnB
public import Core.Lang.M0a.Proofs.NonVacuous.Buffered.Late

/-
  A context that writes a word it was never given, on B: an outside party makes a region on the page at `0`, and the
  context writes its first word through a register that holds no handle. Nothing shows that write, so between it and the
  step of the party on the same word stands no visible step of the context (`wild_met`).
  And a text that marks the point of a detected fault without one (`masked_brokenB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- A field of the declaration, computed from the lines of the header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- A plain write through a register that holds no handle. -/
def wildStore : List Stmt := [.store (.num 5) (.num 4) (.num 3) .na 0 1 none, .stop]

/-- The region the party makes: one page. -/
def pageMade : Step := .alloc 1 0 512 0 .data 0 0 (rawLayout 512) false 0

def pageEv : Axiomatic.Ev := .alloc 1 0 512 0 0 0 .data 0 0 (rawLayout 512) 0

/-- The write of the context. -/
def wildEvent : Event :=
  { ctx := 0, kind := .write, loc := 0, order := .na, value := Bytes.set {} 0 0, rf := none, width := 1, ty := 0,
    label := joinLabel (joinLabel 0 0) (joinLabel 0 0) }

theorem page_slots : LayoutOk 512 (rawLayout 512) := fun off ty w ho h => by
  unfold rawLayout at h
  rw [if_pos ho] at h
  cases h
  exact ⟨Nat.one_pos, ho⟩

section wild

variable {D : List DeclLine} {h : Hw}

/-- The party alone. -/
theorem page_runs (S : Solo D wildStore) (ho : (stage.decl (refText D wildStore)).outside 1 = true)
    (hc : (stage.decl (refText D wildStore)).clearance 1 = 0) (hd : durableIn D = none) (hh : PlainHw h)
    (hp : h.pageWords = 512) (hm : h.dmaCoherent = true) :
    stage.execsB (refText D wildStore) h (listX D [pageEv]) := by
  have r : ∃ u, TestRun D wildStore h (beginAt D) [some (.env pageMade)] u :=
    ⟨_, .env (r := pageMade)
      ⟨ho, rfl, rfl, .inl rfl, Nat.succ_pos _, rfl, hc.symm, fun b n hb => (by
          rw [show (beginAt D).ref.durRegion = none from hd] at hb
          cases hb), nofun, nofun, rfl, Nat.zero_mod _, (by rw [hp]), Nat.le_of_ble_eq_true rfl,
        Nat.lt_of_sub_eq_succ rfl, fun _ hp => nomatch hh.pool.symm.trans hp⟩
      ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
      (kept_alloc (fun _ => rfl) (Nat.succ_pos _) (Nat.le_of_ble_eq_true rfl) hd page_slots) (.done _)⟩
  obtain ⟨u, r⟩ := r
  have h9 := AB.coupled_fit (hw := h) stage (p := refText D wildStore) hm
    (by rw [S.init]; exact r.run) (by rw [S.start]; exact r.kept.keeps)
    (by rw [S.dom, S.durable]; exact fun _ _ _ _ _ _ he => (by cases noEv (p := isPass) rfl he))
    (by rw [S.dom, S.durable]; exact fun _ _ _ _ _ he => (by cases noEv (p := isPass) rfl he))
  rw [S.dom, S.durable] at h9
  exact h9

/-- The context writes from its start, in every execution in which its page is in the domain `0`. -/
theorem wild_goes (S : Solo D wildStore)
    (hi : refInstr D.length wildStore D.length = some (.store 5 4 3 .na 0 1 none)) (hd : h.dur = fun _ _ _ => 1)
    (x : Execution) (i : Nat)
    (hx : x.DomainAt 0 i 0) :
    Thread x (stage.code (refText D wildStore)) h 0 (TCtl.init (stage.code (refText D wildStore)) 0)
      [(i, .access ⟨0, 0, false⟩ wildEvent none 1)] := by
  have hen : (stage.code (refText D wildStore)).entry 0 = D.length := congrArg (fun u => (u.ctl 0).pc) S.init
  have h9 : (stage.code (refText D wildStore)).instr (TCtl.init (stage.code (refText D wildStore)) 0).pc =
      some (.store 5 4 3 .na 0 1 none) := by
    show (stage.code (refText D wildStore)).instr ((stage.code (refText D wildStore)).entry 0) = _
    rw [hen, S.instr, hi]
  refine .emit (t' := (TCtl.init (stage.code (refText D wildStore)) 0).next) 0 _ rfl h9 ?_ hx rfl (.done _)
  have h10 := Emits.store (x := x) (hw := h) (dur := fun ins' => h.dur ins' (x.uarchAt i (h.timingCell 0))
    ((TCtl.init (stage.code (refText D wildStore)) 0).view x i ins')) (c := 0) (i := i)
    (t := TCtl.init (stage.code (refText D wildStore)) 0) 5 4 3 .na 0 1 none none none 0 rfl rfl
  rw [hd] at h10 ⊢
  exact h10

/-- And the context behind it. -/
theorem wild_runs (S : Solo D wildStore)
    (hi : refInstr D.length wildStore D.length = some (.store 5 4 3 .na 0 1 none))
    (ho : (stage.decl (refText D wildStore)).outside 1 = true)
    (hc : (stage.decl (refText D wildStore)).clearance 1 = 0) (hd : durableIn D = none) (hh : PlainHw h)
    (hp : h.pageWords = 512) (hm : h.dmaCoherent = true) :
    stage.execsB (refText D wildStore) h ((listX D [pageEv]).snoc 0 (.access ⟨0, 0, false⟩ wildEvent none 1)) := by
  have X := page_runs S ho hc hd hh hp hm
  have only : ∀ i e, (listX D [pageEv]).event i = some e → e = pageEv ∧ i = 0 := fun i e hi => by
    match i, hi with
    | 0, hi => exact ⟨(Option.some.inj hi).symm, rfl⟩
    | _ + 1, hi => cases hi
  have hw := X.1.2.2.1
  have hhx := ExecutionOfFrom.handoff X.1
  have hsh : ∀ i e, (listX D [pageEv]).event i = some e → e.Shared := fun i e hi => by
    rw [(only i e hi).1]
    trivial
  have hlk : ∀ i e, (listX D [pageEv]).event i = some e → e.lockless = true := fun i e hi => by
    rw [(only i e hi).1]
    rfl
  have ht : (listX D [pageEv]).Takes (.access ⟨0, 0, false⟩ wildEvent none 1) := fun _ _ _ _ he => by
    cases he
    exact ⟨⟨rfl, rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  have hup : (listX D [pageEv]).Up 0 (listX D [pageEv]).size := fun i _ _ h => by
    rcases h with h | h <;> cases (only _ _ h).1
  have he : (listX D [pageEv]).EventsOf 0 [] := ⟨fun i e hi h => (by
    rw [(only i e hi).1] at h
    rcases h with ⟨h, -⟩ | h | h <;> cases h), (fun _ h => by cases h), List.Pairwise.nil⟩
  have dom : ((listX D [pageEv]).snoc 0 (.access ⟨0, 0, false⟩ wildEvent none 1)).DomainAt 0 1 0 := by
    have hn : ∀ j e, ((listX D [pageEv]).snoc 0 (.access ⟨0, 0, false⟩ wildEvent none 1)).event j = some e →
        moves e = false := fun j e h => by
      rcases snoc_cases hw h with ⟨-, h⟩ | ⟨-, h⟩
      · rw [(only j e h).1]
        rfl
      · rw [h]
        rfl
    exact .inr ⟨fun j _ _ _ h => (nomatch hn j _ h), .inr ⟨fun j _ _ h _ => (nomatch hn j _ h), rfl⟩⟩
  refine execsB_snoc X (fun i c m h => by cases (only _ _ h).1) rfl S.inside ?_
  refine ExecutionOfFrom.addsOf X.1 hsh (fun s c₁ c' d h => by cases (only _ _ h).1) S.inside ⟨rfl, rfl⟩ ht
    (runtime_snoc hw hhx X.1.2.2.2.2.1 hsh (.inl rfl) (Nat.zero_le _) hup (Locks.free hlk 0 _)
      (fun i c l _ h => by cases (only _ _ h).1) ⟨rfl, rfl⟩ ht nofun nofun nofun)
    (fun h => absurd rfl h) ?_ he ?_
  · intro _ _ _ _ _ _ h3
    rcases h3 with ⟨_, _, _, _, h3, _⟩ | ⟨_, _, _, h3, _⟩ | ⟨_, _, _, h3, _⟩ <;>
      cases snoc_last.symm.trans h3
  · exact wild_goes S hi hh.1 _ _ dom

/-- The write of the context lies within no unit of its own. -/
theorem wild_met (S : Solo D wildStore) (E : Execution → Prop)
    (hX : E ((listX D [pageEv]).snoc 0 (.access ⟨0, 0, false⟩ wildEvent none 1)))
    (ho : (stage.decl (refText D wildStore)).outside 1 = true) :
    ¬ IdealRun.RefinesIdeal (implB E (stage.decl (refText D wildStore)).outside none) [] := fun H => by
  have hv : (Axiomatic.Ev.access ⟨0, 0, false⟩ wildEvent none 1).shown (stage.decl (refText D wildStore)).outside
      none [pageEv] = false := by
    show ((stage.decl (refText D wildStore)).outside 0 || _) = false
    rw [S.inside]
    rfl
  have h1 := H [([], some (pageEv, pageEv.shown (stage.decl (refText D wildStore)).outside none [])),
      ([pageEv], some (.access ⟨0, 0, false⟩ wildEvent none 1, (Axiomatic.Ev.access ⟨0, 0, false⟩ wildEvent none
        1).shown (stage.decl (refText D wildStore)).outside none [pageEv]))] _
    (.cons ⟨_, _, hX, fun i hi => by
        cases Nat.lt_one_iff.mp hi
        rfl, rfl, rfl⟩ (.cons ⟨_, _, hX, fun i hi => by
        match i, hi with
        | 0, _ => rfl
        | 1, _ => rfl, rfl, rfl⟩ (.nil _)))
    0 1 0 0 _ _ rfl rfl
    (by
      show (if (stage.decl (refText D wildStore)).outside 0 then _ else _) = _
      rw [S.inside]
      rfl)
    hv
    (by
      show (if (stage.decl (refText D wildStore)).outside 1 then _ else _) ≠ _
      rw [ho]
      nofun)
    nofun rfl rfl
  obtain ⟨k, _, -, h2, -⟩ := h1
  rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Nat.not_lt_zero k (Nat.lt_of_lt_of_le h3 (Nat.zero_le _))
  · cases k with
    | zero => exact Nat.lt_irrefl 0 h2
    | succ k => exact Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ h3)

end wild

/-- The execution of either header is one of the program, and none has a fault. -/
theorem wild_broken {D : List DeclLine} (hD : D = fullHead raceHead ∨ D = faultyHead (.faults 1 none :: raceHead))
    (S : Solo D wildStore) (f : Bool) :
    ¬ IdealRun.RefinesIdeal (implB (InEnvelopeB (stage.decl (refText D wildStore))
      (stage.execsB (refText D wildStore) (shakyHw (refText D wildStore) f)))
      (stage.decl (refText D wildStore)).outside (durableOfText (refText D wildStore))) [] := by
  have ho : (stage.decl (refText D wildStore)).outside 1 = true := by
    unfold CodeModel.decl Decl.ofText
    dsimp only
    rw [S.lines]
    rcases hD with rfl | rfl <;> rfl
  have hc : (stage.decl (refText D wildStore)).clearance 1 = 0 := by
    unfold CodeModel.decl Decl.ofText
    dsimp only
    rw [S.lines]
    rcases hD with rfl | rfl <;> rfl
  have hd : durableIn D = none := by rcases hD with rfl | rfl <;> rfl
  have hi : refInstr D.length wildStore D.length = some (.store 5 4 3 .na 0 1 none) := by
    rcases hD with rfl | rfl <;> rfl
  rw [S.durable, hd]
  refine wild_met S _ ⟨wild_runs S hi ho hc hd (shaky_plain _ f) rfl rfl, fun k pt _ => ⟨[], Nat.zero_le _,
    fun i l v h => ?_⟩⟩ ho
  match i, h with
  | 0, h => cases h
  | 1, h => cases h

theorem refines_brokenB : ∃ p h, RefusedOn stage p h ∧ ¬ IdealRun.RefinesIdeal (implB (InEnvelopeB (stage.decl p)
    (stage.execsB p h)) (stage.decl p).outside (durableOfText p)) [] :=
  have F := full_of (ds := fullHead raceHead) (ss := wildStore) rfl
  ⟨_, _, F.refused false, wild_broken (.inl rfl) F.solo false⟩

/-- The same on hardware on which a word of memory may change of its own. -/
theorem refines_shakyB : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ Selects stage p ∧ stage.rowsHold p h ∧
    h.faults = true ∧ ¬ IdealRun.RefinesIdeal (implB (InEnvelopeB (stage.decl p) (stage.execsB p h))
      (stage.decl p).outside (durableOfText p)) [] :=
  have F := full_of (ds := faultyHead (.faults 1 none :: raceHead)) (ss := wildStore) rfl
  ⟨_, _, F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.shaky rfl true, rfl, wild_broken (.inr rfl) F.solo true⟩

/-- A text that marks the point of a detected fault though no word of memory changed. -/
theorem masked_brokenB : ∃ p h k pt, ¬ stage.accepts p ∧ WellFormedText p ∧ Selects stage p ∧ stage.rowsHold p h ∧
    (stage.decl p).faults = some (k, pt) ∧ ¬ Axiomatic.FaultsMasked (stage.execsB p h) (stage.decl p).outside k pt := by
  have F := full_of (ds := fullHead [.faults 1 (some 5)]) (ss := [.mark 5, .const (.num 0) 0, .stop]) rfl
  have S := F.solo
  refine ⟨_, _, 1, some 5, F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.crash false, by field S, fun h => ?_⟩
  have H := refHw_steady (refText (fullHead [.faults 1 (some 5)]) [.mark 5, .const (.num 0) 0, .stop]) false
  have X := S.execution (es := _) (S.goes H (u := beginAt (fullHead [.faults 1 (some 5)])) rfl rfl rfl rfl (.mark 5)
    (stepMild rfl) (.done _)) rfl
  exact h.1 5 rfl _ X (fun i l v he => match i, he with
    | 0, he => by cases he
    | 1, he => by cases he
    | 2, he => by cases he) 0 0 rfl

end Gabbro.Core.Lang.M0a
