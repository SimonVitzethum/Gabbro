module

public import Core.Lang.M0a.Proofs.Refuted.Reading
public import Core.Lang.M0a.Proofs.Refuted.ListA2

/-
  Executions of refused texts that break the legs of machine B one by one, each without a cell.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt} {h : Hw}

/-- A field of the declarations of the text, read from its header. -/
local macro "field" S:term : tactic =>
  `(tactic| (unfold CodeModel.decl Decl.ofText; dsimp only; rw [($S).lines]; rfl))

/-- Program order of two events of a concrete reading. -/
theorem hbNext {es : List (Option CEv)} {i j : Nat} {a b : Axiomatic.Ev} (hij : i < j)
    (ha : (readOf ds es).event i = some a) (hb : (readOf ds es).event j = some b) (h1 : a.ctx = b.ctx)
    (h2 : a.ofHw = false) (h3 : b.ofHw = false) : Axiomatic.Hb (readOf ds es) i j :=
  .po ⟨hij, a, b, ha, hb, h1, h2, h3⟩

/-- A register set to a number. -/
def numText : List Stmt := [.const (.num 0) 0, .stop]

theorem Solo.numGoes (S : Solo ds numText) (hh : PlainHw h) : ∃ v, TestRun ds numText h (beginAt ds)
    [some (didEv (beginAt ds) none false)] v :=
  ⟨_, S.goes hh (i := .const 0 0) rfl rfl rfl
    (by
      show (if ds.length < ds.length then none else numText[ds.length - ds.length]?.map (elaborateStmt [])) = _
      rw [if_neg (Nat.lt_irrefl _), Nat.sub_self]
      rfl) (.const _ _) (stepMild rfl) (.done _)⟩

theorem brokenB_14 : BrokenB 14 :=
  brokenB [.budget 0 0] numText false true rfl fun S => by
    obtain ⟨v, hv⟩ := S.numGoes (refHw_steady (refText [.budget 0 0] numText) false true)
    refine ⟨_, v, hv, rfl, fun h => ?_⟩
    have h1 := h 0 0 (by field S) [0] (List.nodup_singleton 0)
      (fun _ _ k _ _ _ _ => ⟨fun h => (by cases noEv (p := isCrash) rfl h), fun h => (by
        cases noEv (p := isCrash) rfl h)⟩)
      (fun i hi => by
        rcases List.mem_singleton.mp hi with rfl
        exact ⟨_, rfl, domainZero rfl _ _⟩)
    exact Nat.not_succ_le_zero _ h1

theorem brokenB_11 : BrokenB 11 :=
  brokenB [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.send ..) (stepMild rfl) (.done _), rfl, fun h => by
      have h1 : Flows 1 ((stage.decl (refText [.protocol 0 []] sendText)).channelLevel 0) := h 0 _ _ _ _ _ rfl
      rw [show (stage.decl (refText [.protocol 0 []] sendText)).channelLevel 0 = 0 by
        show ((stage.decl _).channel 0).elim 0 Prod.snd = 0
        rw [show (stage.decl (refText [.protocol 0 []] sendText)).channel 0 = none by
          show channelOfText _ _ = _
          unfold channelOfText
          rw [S.lines]
          rfl]
        rfl] at h1
      cases h1⟩

theorem brokenB_27 : BrokenB 27 :=
  brokenB [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.send ..) (stepMild rfl) (.done _), rfl, fun h => by
      cases (h 0 [] (by field S)).2 [_] ⟨[0], List.pairwise_singleton _ _, fun i => ⟨fun hi => by
          rcases List.mem_singleton.mp hi with rfl
          exact ⟨_, rfl, .inl ⟨_, _, _, _, rfl⟩⟩, fun ⟨e, he, h1⟩ => by
          match i, he with
          | 0, _ => exact .head _
          | 1, he => cases he; rcases h1 with ⟨_, _, _, _, h1⟩ | h1 | h1 <;> cases h1
          | 2, he => cases he; rcases h1 with ⟨_, _, _, _, h1⟩ | h1 | h1 <;> cases h1
          | n + 3, he => cases he⟩, rfl⟩ with
      | step h1 _ => cases h1⟩

theorem brokenB_28 : BrokenB 28 :=
  brokenB [.protocol 0 []] sendText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.send ..) (stepMild rfl) (.done _), rfl, fun h => by
      have h1 := (h 0 _ rfl).1 (by
        show (_ || deviceCtx _ 0) = false
        rw [S.inside, S.device]
        rfl)
      rw [show (stage.decl (refText [.protocol 0 []] sendText)).channel 0 = none by
        show channelOfText _ _ = _
        unfold channelOfText
        rw [S.lines]
        rfl] at h1
      cases h1⟩

theorem brokenB_15 : BrokenB 15 :=
  brokenB [.budget 0 0] [.require 0, .const (.num 0) 0, .stop] false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.require ..) (stepMild rfl) (.done _), rfl, fun h => by
      obtain ⟨j, c, h1, _⟩ := h 0 _ _ rfl
      cases noEv (p := fun e => e matches .mark ..) rfl h1⟩

theorem brokenB_21 : BrokenB 21 :=
  brokenB [.budget 0 0] [.assert (.num 0), .stop] false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.assert ..) (stepMild rfl) (.done _), rfl, fun h =>
      nomatch h 0 _ _ rfl⟩

theorem brokenB_34 : BrokenB 34 :=
  brokenB [.budget 0 0] [.switchDomain 1, .const (.num 0) 0, .stop] false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.switchDomain ..) (stepMild rfl) (.done _), rfl, fun h => by
      have h1 := h.1 0 0 1 _ rfl 0 (.inr ⟨fun s d shp hs => absurd hs.1 (Nat.not_lt_zero _), .inr ⟨fun _ _ _ he => (by
        cases noEv (p := fun e => e matches .spawn ..) rfl he), rfl⟩⟩)
      rw [show (stage.decl (refText [.budget 0 0] [.switchDomain 1, .const (.num 0) 0, .stop])).switches 0 1 = false by
        field S] at h1
      cases h1⟩

theorem brokenB_16 : BrokenB 16 :=
  brokenB recoverHead numText true true rfl fun S =>
    ⟨_, _, .env (r := .crash) (.inl rfl) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩ (kept_mild rfl) (.done _), rfl,
      fun h => by
        have h1 := h 0 (.inl rfl) (fun _ => 0) fun l => .inr ⟨(by
          unfold Axiomatic.Execution.seedVal
          split
          · split <;> rfl
          · rfl), fun u _ _ ⟨p, c, _, h2, _⟩ => by
          cases noEv (p := fun e => e matches .persist ..) rfl h2⟩
        rw [show (stage.decl (refText recoverHead numText)).recover (fun _ => 0) = false by
          show (declLines _).all _ = _
          unfold durableOfText
          rw [S.lines]
          rfl] at h1
        cases h1⟩

/-- A lock taken by its two steps, waiting and taking. -/
theorem kept_wait {d : Decl} {s : State} {c : Ctx} {l : Lock} (h1 : s.ticket c l = none) :
    KeptAt d s (.lockWait c l) := ⟨trivial, trivial, trivial, trivial, h1, trivial, trivial⟩

theorem kept_take {d : Decl} {s : State} {c : Ctx} {l : Lock} {r : Nat} (h1 : s.locks l = none)
    (h2 : s.ticket c l = some (s.serving l)) : KeptAt d s (.lockAcquire c l r) :=
  ⟨trivial, trivial, trivial, trivial, ⟨h1, h2⟩, trivial, trivial⟩

theorem brokenB_6 : BrokenB 6 :=
  brokenB [.holdLimit 0 0] lockText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl .stop (stepMild rfl) (.done _), rfl, fun h => by
        rcases (h.2.1 6 0 0 0 _ rfl).1 3 rfl (hbNext (by omega) rfl rfl rfl rfl rfl) with h1 | ⟨t, _, _, h1⟩
        · exact noCrash rfl h1
        · cases noEv (p := fun e => e matches .lockRelease ..) rfl h1⟩

theorem brokenB_24 : BrokenB 24 :=
  brokenB [.holdLimit 0 0] lockText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) (.done _), rfl,
      fun h => by
        have h1 := (h 3 0 0 0 0 rfl (by field S)).1 [4] (List.nodup_singleton 4) fun k hk => by
          rcases List.mem_singleton.mp hk with rfl
          exact ⟨⟨_, 0, rfl, domainZero rfl _ _, domainZero rfl _ _⟩, by omega, noCrash rfl, fun j _ _ h2 => by
            cases noEv (p := fun e => e matches .lockRelease ..) rfl h2⟩
        exact Nat.not_succ_le_zero _ h1⟩

/-- Two locks taken against the order of their ranks. -/
def rankText : List Stmt := [.lock 1 1, .lock 0 0, .const (.num 0) 0, .stop]

theorem brokenB_8 : BrokenB 8 :=
  brokenB [.budget 0 0] rankText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lockWait _ _ rfl) (stepKept (kept_wait rfl)) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.lock _ _ rfl rfl) (stepKept (kept_take rfl rfl)) (.done _), rfl,
      fun h => by
        refine Nat.not_succ_le_zero _ ((h.1 9 0 0 0 rfl).2 3 1 1 ?_ rfl ⟨3, 1, ?_, rfl, noCrash rfl, fun t _ _ h2 => by
          cases noEv (p := fun e => e matches .lockRelease ..) rfl h2⟩)
        · exact ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem recvCount_zero {es : List (Option CEv)} (hn : (AB.readRun (State.empty (fun _ => 0) (durableIn ds)) []
    (emitted CEv.emit es)).any (fun e => e matches .recv ..) = false) (j c q : Nat) :
    (readOf ds es).recvCount j c q = 0 :=
  List.countP_eq_zero.mpr fun k _ h2 => by
    split at h2
    · rename_i h3
      cases noEv hn h3
    · cases h2

open Classical in
theorem askCount_pos {es : List (Option CEv)} (hn : (AB.readRun (State.empty (fun _ => 0) (durableIn ds)) []
    (emitted CEv.emit es)).any isCrash = false) {k j c q : Nat} (hk : k < j)
    (he : (readOf ds es).event k = some (.ask c q)) : 0 < (readOf ds es).askCount j c q := by
  refine List.countP_pos_iff.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  rw [he]
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _, beq_self_eq_true _⟩, ?_⟩
  rw [decide_eq_false]
  · rfl
  · rintro ⟨i, _, hi | hi, _⟩
    · cases noEv hn hi
    · cases noEv hn hi

theorem brokenB_29 : BrokenB 29 :=
  brokenB [.budget 0 0] askText false true rfl fun S =>
    ⟨_, _, S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.ask _) (stepMild rfl) <|
      S.goes (refHw_steady _ _ _) rfl rfl rfl rfl (.ask _) (stepMild rfl) (.done _), rfl, fun h => by
        have h1 := h 3 0 0 rfl
        rw [recvCount_zero rfl] at h1
        exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (askCount_pos rfl (Nat.succ_pos 2) rfl) h1)⟩

end Gabbro.Core.Lang.M0a
