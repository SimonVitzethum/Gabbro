module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Twin

/-
  The two runs of the race: the first context loads before the second starts, or after the second stored.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

section
variable (S : Solo twinHead twinText)
include S

/-- The step keeps what every run keeps. -/
abbrev KeptTwin (u : CSys) (s : Step) : Prop := KeptAt (stage.decl (refText twinHead twinText)) u.ref s

/-- What a context of the program needs to go on at the line `k`. -/
def ReadyAt (u : CSys) (c : Ctx) (k : Nat) : Prop := (stage.decl (refText twinHead twinText)).outside c = false ∧
  u.ref.started c = true ∧ u.ref.ended c = false ∧ (u.ctl c).ctl = [] ∧ (u.ctl c).pc = k

variable {u v : CSys} {c : Ctx} {es : List (Option CEv)}

theorem run_const (r : ReadyAt u c 26)
    (h : TestRun twinHead twinText twinHw (constU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c none false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.const ..) (stepMild rfl) h

theorem run_spawn (r : ReadyAt u c 27) (hk : KeptTwin u (spawnS u c))
    (h : TestRun twinHead twinText twinHw (spawnU u c 1 (spawnS u c)) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (spawnS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.spawn ..) (stepKept hk) h

theorem run_spawnFail (r : ReadyAt u c 27) (hk : KeptTwin u (spawnFailS u c))
    (h : TestRun twinHead twinText twinHw (spawnU u c 0 (spawnFailS u c)) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (spawnFailS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.spawnFail ..) (stepKept hk) h

theorem go_alloc (r : ReadyAt u c 28) (hk : KeptTwin u (allocS u c))
    (h1 : 0 < (u.ctl c).reg 3) (h2 : ∀ b, u.ref.cells b = none) (h3 : 0 + (u.ctl c).reg 3 ≤ 2 ^ 64)
    (h4 : u.ref.durRegion = none)
    (h : TestRun twinHead twinText twinHw (allocU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (allocS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl)
    (.allocS _ _ _ _ _ _ _ _ 0 h1 (fun _ _ => Nat.zero_mod _) (fun b cell hb => by rw [h2] at hb; cases hb)
      (fun cell hb => by rw [h2] at hb; cases hb) h3 (fun b n hb => by rw [h4] at hb; cases hb)
      (Hw.inPool_none rfl)) (stepKept hk) h

theorem go_allocFail (r : ReadyAt u c 28) (hk : KeptTwin u (allocFailS u c))
    (h : TestRun twinHead twinText twinHw (allocFailU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (allocFailS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) 
    (.allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none rfl)) (stepKept hk) h

theorem run_pick (r : ReadyAt u c 29)
    (h : TestRun twinHead twinText twinHw (pickU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c none true) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.pick ..) (stepMild rfl) h

theorem run_share (r : ReadyAt u c 30) (hk : KeptTwin u (shareS u c))
    (h : TestRun twinHead twinText twinHw (shareU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (shareS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.share ..) (stepKept hk) h

theorem run_load (r : ReadyAt u c 31) (hk : KeptTwin u (loadS u c))
    (h : TestRun twinHead twinText twinHw (loadU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (loadS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.load ..) (stepKept hk) h

theorem go_store (r : ReadyAt u c 32) (hk : KeptTwin u (storeS u c))
    (h : TestRun twinHead twinText twinHw (storeU u c) es v) :
    TestRun twinHead twinText twinHw u (some (didByEv u c (some (storeS u c)) false) :: es) v :=
  S.goesBy (fullHw_plain _) c r.1 r.2.1 r.2.2.1 r.2.2.2.1 (by rw [r.2.2.2.2]; rfl) (.store ..) (stepKept hk) h

theorem run_opening (hc : (stage.decl (refText twinHead twinText)).outside 1 = false)
    (h : TestRun twinHead twinText twinHw w5 es v) :
    TestRun twinHead twinText twinHw (beginAt twinHead) (opening ++ es) v :=
  have r := S.inside
  run_const S (u := w0) ⟨r, rfl, rfl, rfl, rfl⟩ <|
  run_spawn S (u := w1) ⟨r, rfl, rfl, rfl, rfl⟩ ⟨trivial, trivial, trivial, rfl, trivial, trivial, hc⟩ <|
  go_alloc S (u := w2) ⟨r, rfl, rfl, rfl, rfl⟩
    (kept_alloc (fun _ => rfl) Nat.one_pos (Nat.le_of_ble_eq_true rfl) rfl (slots_ok 1)) Nat.one_pos (fun _ => rfl)
      (Nat.le_of_ble_eq_true rfl) rfl <|
  run_pick S (u := w3) ⟨r, rfl, rfl, rfl, rfl⟩ <|
  run_share S (u := w4) ⟨r, rfl, rfl, rfl, rfl⟩ (kept_share (.head _) rfl rfl rfl) h

theorem run_second (hc : (stage.decl (refText twinHead twinText)).outside 1 = false)
    (h : TestRun twinHead twinText twinHw w10 es v) :
    TestRun twinHead twinText twinHw w5 (some (didByEv w5 1 none false) ::
      some (didByEv w6 1 (some (spawnFailS w6 1)) false) :: some (didByEv w7 1 (some (allocFailS w7 1)) false) ::
      some (didByEv w8 1 none true) :: some (didByEv w9 1 (some (shareS w9 1)) false) :: es) v :=
  run_const S (u := w5) ⟨hc, rfl, rfl, rfl, rfl⟩ <|
  run_spawnFail S (u := w6) ⟨hc, rfl, rfl, rfl, rfl⟩ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ <|
  go_allocFail S (u := w7) ⟨hc, rfl, rfl, rfl, rfl⟩ ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ <|
  run_pick S (u := w8) ⟨hc, rfl, rfl, rfl, rfl⟩ <|
  run_share S (u := w9) ⟨hc, rfl, rfl, rfl, rfl⟩ (kept_share (.head _) rfl rfl rfl) h

theorem kept_loadS (d : Decl) {u : CSys} {c : Ctx} (h : u = w5 ∧ c = 0 ∨ u = w10 ∧ c = 1 ∨ u = w12 ∧ c = 0) :
    KeptAt d u.ref (loadS u c) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  exact kept_load (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
    (Nat.two_pow_pos 64) rfl

theorem run_mine (hc : (stage.decl (refText twinHead twinText)).outside 1 = false) :
    ∃ v, TestRun twinHead twinText twinHw (beginAt twinHead) mineFirst v :=
  ⟨_, run_opening S hc <|
    run_load S (u := w5) ⟨S.inside, rfl, rfl, rfl, rfl⟩ (kept_loadS S _ (.inl ⟨rfl, rfl⟩)) (.done _)⟩

theorem run_yours (hc : (stage.decl (refText twinHead twinText)).outside 1 = false) :
    ∃ v, TestRun twinHead twinText twinHw (beginAt twinHead) yoursFirst v :=
  ⟨_, run_opening S hc <| run_second S hc <|
    run_load S (u := w10) ⟨hc, rfl, rfl, rfl, rfl⟩ (kept_loadS S _ (.inr (.inl ⟨rfl, rfl⟩))) <|
    go_store S (u := w11) ⟨hc, rfl, rfl, rfl, rfl⟩
      (kept_access (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
        (Nat.two_pow_pos 64) rfl rfl rfl rfl nofun) <|
    run_load S (u := w12) ⟨S.inside, rfl, rfl, rfl, rfl⟩ (kept_loadS S _ (.inr (.inr ⟨rfl, rfl⟩))) (.done _)⟩
end

theorem mine_granted :
    (eventsOf twinHead mineFirst).any (fun e => e matches .grant ..) = false := rfl
theorem mine_crashed :
    (eventsOf twinHead mineFirst).any isCrash = false := rfl
theorem mine_ended :
    (eventsOf twinHead mineFirst).any isEnd = false := rfl
theorem mine_lost :
    (eventsOf twinHead mineFirst).any isLoss = false := rfl
theorem mine_before :
    ((eventsOf twinHead mineFirst).take 10).any isPass = false := rfl
theorem mine_between :
    (((eventsOf twinHead mineFirst).take 23).drop 11).any isPass = false := rfl
theorem mine_after :
    ((eventsOf twinHead mineFirst).drop 24).any isPass = false := rfl
theorem mine_homely :
    (eventsOf twinHead mineFirst).all (fun e => homely e && (e.ctx == 0 || e.ctx == 1)) = true := rfl

theorem seen_mine : TwinSeen (eventsOf twinHead mineFirst) where
  granted := mine_granted
  crashed := mine_crashed
  ended := mine_ended
  lost := mine_lost
  before := mine_before
  between := mine_between
  after := mine_after
  homely := mine_homely
  start := rfl
  made := ⟨_, rfl⟩
  passed := ⟨_, rfl⟩
  again := nofun

theorem yours_granted :
    (eventsOf twinHead yoursFirst).any (fun e => e matches .grant ..) = false := rfl
theorem yours_crashed :
    (eventsOf twinHead yoursFirst).any isCrash = false := rfl
theorem yours_ended :
    (eventsOf twinHead yoursFirst).any isEnd = false := rfl
theorem yours_lost :
    (eventsOf twinHead yoursFirst).any isLoss = false := rfl
theorem yours_before :
    ((eventsOf twinHead yoursFirst).take 10).any isPass = false := rfl
theorem yours_between :
    (((eventsOf twinHead yoursFirst).take 23).drop 11).any isPass = false := rfl
theorem yours_after :
    ((eventsOf twinHead yoursFirst).drop 24).any isPass = false := rfl
theorem yours_homely :
    (eventsOf twinHead yoursFirst).all (fun e => homely e && (e.ctx == 0 || e.ctx == 1)) = true := rfl

theorem seen_yours : TwinSeen (eventsOf twinHead yoursFirst) where
  granted := yours_granted
  crashed := yours_crashed
  ended := yours_ended
  lost := yours_lost
  before := yours_before
  between := yours_between
  after := yours_after
  homely := yours_homely
  start := rfl
  made := ⟨_, rfl⟩
  passed := ⟨_, rfl⟩
  again := fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩

/-- What the first context is told in both runs: the thread it starts and the cell it gets. -/
def twinTold : List (Option Axiomatic.Ev) := [none, some (.spawn 0 1 0), none,
  some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0), none, none, none, none, none, none]

theorem told_mine : toldOf 0 (eventsOf twinHead mineFirst) = twinTold := rfl
theorem told_yours : toldOf 0 (eventsOf twinHead yoursFirst) = twinTold := rfl
theorem word_mine : ((Port.thread 0 (eventsOf twinHead mineFirst))[8]?).map wordIn = some 0 := rfl
theorem word_yours : ((Port.thread 0 (eventsOf twinHead yoursFirst))[8]?).map wordIn = some 1 := rfl

theorem told_mine_second : toldOf 1 (eventsOf twinHead mineFirst) = [] := by
  unfold toldOf Port.thread
  have h : (eventsOf twinHead mineFirst).any (fun e => e.ctx == 1) = false := rfl
  rw [List.filter_eq_nil_iff.mpr fun e he h' => List.any_eq_false.mp h e he
    (by rw [(Port.seenBy_iff.mp h').1]; rfl)]
  rfl

end Gabbro.Core.Lang.M0a
