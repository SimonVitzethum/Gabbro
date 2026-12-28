module

public import Core.Lang.M0a.Proofs.NonVacuous.Hard.B

/-
  Hardware that resets a part of the machine, hands out memory it did not clear or queues the writes of devices: the
  executions of machine B with those steps, and the legs they break.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- A share of the handle in register `0`. -/
def shareText : List Stmt := [.share (.num 0) (.num 0), .stop]

theorem hardB_30 : ∃ p h x i d, h.noPartialReset = false ∧ stage.execsB p h x ∧ x.event i = some (.resetDev d) ∧
    (∃ j c' d' hh shp, i < j ∧ x.event j = some (.share c' d' hh shp)) ∧ ¬ SharesConfined x := by
  have P : Unrowed idleHead shareText := unrowed_of rfl
  have hx : Fits idleHead shareText offHw
      [.resetDev 0, .share 0 0 ⟨0, 0, false⟩ (joinLabel (joinLabel (1 <<< 64) 0) 0)] := ⟨⟨rfl, rfl⟩, rfl, trivial⟩
  exact ⟨_, offHw, _, 0, 0, rfl, played P.solo hx rfl
    (.resetDev (.emit 0 _ rfl (P.first rfl) (.share 0 0) (Eased.domain hx 0 1) rfl (.done _))), rfl,
    ⟨1, _, _, _, _, Nat.one_pos, rfl⟩, fun h => by
      obtain ⟨_, _, _, _, _, _, h1, _⟩ := (h 1 _ _ _ _ rfl).2
      exact uncreated rfl h1⟩

/-- An outside party without a declared level. -/
def partyHead : List DeclLine := [.outside 1 0]

theorem party_outside {ss : List Stmt} (P : Unrowed partyHead ss) :
    (stage.decl (refText partyHead ss)).outside 1 = true := by
  show (declLines (refText _ _)).any _ = _
  rw [P.solo.lines]
  rfl

theorem party_clearance {ss : List Stmt} (P : Unrowed partyHead ss) :
    (stage.decl (refText partyHead ss)).clearance 1 = 0 := by
  unfold CodeModel.decl Decl.ofText
  dsimp only
  rw [P.solo.lines]
  rfl

/-- The outside creates a cell of the word `0`. -/
theorem party_pages {es : List Ev} {hw : Hw} (h : hw.pageWords = 1) : PagesFree (listX partyHead es) hw 0 1 :=
  ⟨nofun, Nat.one_pos, by rw [h], by rw [h], one_word⟩

theorem hardB_31 : ∃ p h x i c base size gen owner label kind purpose dur ly shp content, h.zeroesFresh = false ∧
    stage.execsB p h x ∧ x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
    (∃ j hh e a d, i < j ∧ x.event j = some (.access hh e a d) ∧ e.kind.writes = true) ∧ ¬ StoresWithinLabel x := by
  have P : Unrowed partyHead storeText := unrowed_of rfl
  have hp : (TCtl.init (stage.code (refText partyHead storeText)) 0).pc < 2 ^ 64 := by
    rw [show (TCtl.init (stage.code (refText partyHead storeText)) 0).pc = 1 from
      congrArg (fun u => (u.ctl 0).pc) P.solo.init]
    exact Nat.one_lt_two_pow (Nat.succ_ne_zero 63)
  have hx : Fits partyHead storeText { offHw with noUndeclaredAccess := false }
      [.allocFresh 1 0 1 0 0 0 .data 0 0 (rawLayout 1) 0 fun _ => 0,
        .undSet 0 (TCtl.init (stage.code (refText partyHead storeText)) 0).pc 0 0 ⟨0, 0, true⟩
          (TCtl.init (stage.code (refText partyHead storeText)) 0).pc, storeEv true (1 <<< 64)] :=
    ⟨⟨party_outside P, .inl rfl, rfl, rfl, rfl, party_pages rfl, rfl, (party_clearance P).symm, rfl,
      Nat.one_lt_two_pow (Nat.succ_ne_zero 63), rfl, fun _ => nought_word,
      fun _ hp => nomatch hp⟩, ⟨rfl, rfl, nought_word, hp⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, trivial⟩
  refine ⟨_, _, _, 0, _, _, _, _, _, _, _, _, _, _, _, _, rfl, played P.solo hx rfl
    (.undSet rfl rfl (stores P rfl hx rfl rfl rfl rfl rfl rfl rfl rfl rfl)), rfl,
    ⟨2, _, _, _, _, Nat.two_pos, rfl, rfl⟩, fun h => ?_⟩
  have h1 := h.1 2 _ _ _ _ rfl rfl 0 (.inl ⟨0, 1, 0, .data, 0, .live, Nat.two_pos, .inr ⟨_, _, _, _, _, rfl⟩, rfl,
    nofun⟩)
  cases h1

theorem hardB_warm : ∃ p h x i, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    stage.execsB p h x ∧ x.event i = some .crashWarm ∧ (∃ j hh e, i < j ∧ x.event j = some (.devWrite hh e)) ∧
    ¬ CrashScoped x (stage.decl p).outside (durableOfText p) := by
  have P : Unrowed partyHead storeText := unrowed_of rfl
  have hx : Fits partyHead storeText offHw
      [.alloc 1 0 1 0 0 0 .data 0 0 (rawLayout 1) 0, .crashWarm, storeEv false 0, .devWrite ⟨0, 0, false⟩
        { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1, ty := 0 }] :=
    ⟨⟨party_outside P, .inl rfl, rfl, rfl, rfl, party_pages rfl, rfl, (party_clearance P).symm, rfl,
      Nat.one_lt_two_pow (Nat.succ_ne_zero 63), fun _ hp => nomatch hp⟩, ⟨.inr rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl,
          rfl⟩,
      ⟨party_outside P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nought_word⟩, trivial⟩
  refine ⟨_, _, _, 1, rfl, .inr rfl, played P.solo hx rfl
    (.crashWarm ⟨.inr rfl, nofun⟩ (stores P rfl hx rfl rfl rfl rfl rfl rfl rfl rfl rfl)), rfl,
    ⟨3, _, _, by omega, rfl⟩, fun h => ?_⟩
  exact h.1 2 _ 0 ⟨0, 0, false⟩ rfl (.inl ⟨rfl, rfl⟩) P.solo.inside 0 1 0 0 .data 0 (.inl ⟨_, _, _, _, rfl⟩)
    ⟨1, .inr rfl, listX_wf.crashIn 1 0 (.inr rfl) Nat.one_pos, listX_wf.crashOut 1 2 (.inr rfl) ⟨_, rfl⟩ (by omega)⟩

/-- A write of the outside party that waits in the queue. -/
def queued : Ref.Event :=
  { ctx := 1, kind := .write, loc := 0, order := .rlx, value := 0, rf := none, width := 1, ty := 0 }

theorem between {i j k : Nat} (h : j = i + 1) (h1 : i < k) (h2 : k < j) : False := by omega

theorem hardB_drain : ∃ p h x i j hh e, h.dmaCoherent = false ∧ stage.execsB p h x ∧ i < j ∧
    x.event i = some (.devWrite hh e) ∧ x.event j = some (.drainDev e.loc) := by
  have P : Unrowed partyHead storeText := unrowed_of rfl
  have hx : Fits partyHead storeText offHw [.devWrite ⟨0, 0, false⟩ queued, .drainDev 0] :=
    ⟨⟨party_outside P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nought_word⟩, ⟨rfl, 0, ⟨0, 0, false⟩, queued, rfl, rfl,
      rfl, Nat.one_pos, fun _ _ _ h1 h2 => (between rfl h1 h2).elim, fun _ h1 h2 => (between rfl h1 h2).elim,
      fun _ h1 h2 => (between rfl h1 h2).elim, fun _ h1 h2 => (between rfl h1 h2).elim, rfl⟩, trivial⟩
  exact ⟨_, _, _, 0, 1, _, _, rfl, played P.solo hx rfl (.done _), Nat.one_pos, rfl, rfl⟩

theorem hardB_drainTo : ∃ p h x i j hh e v, h.dmaCoherent = false ∧ stage.execsB p h x ∧ i < j ∧
    x.event i = some (.devWrite hh e) ∧ x.event j = some (.drainDevTo hh e v) := by
  have P : Unrowed partyHead storeText := unrowed_of rfl
  have hx : Fits partyHead storeText offHw [.devWrite ⟨0, 0, false⟩ queued, .drainDevTo ⟨0, 0, false⟩ queued 0] :=
    ⟨⟨party_outside P, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nought_word⟩, ⟨rfl, ⟨0, rfl, rfl, rfl, Nat.one_pos,
      fun _ h1 h2 => (between rfl h1 h2).elim, rfl⟩, rfl, nought_word, rfl, rfl⟩, trivial⟩
  exact ⟨_, _, _, 0, 1, _, _, _, rfl, played P.solo hx rfl (.done _), Nat.one_pos, rfl, rfl⟩

end Gabbro.Core.Lang.M0a
