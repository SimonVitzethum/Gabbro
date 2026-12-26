module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Along
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Locks
public import Core.Lang.M0a.Proofs.Together.Way

/-
  Machine A goes along the lines of one context with the exchanges asked of it (`Rides.does`): the environment gives
  each room and each place of a lock behind all that were given before, so no other context has to be asked.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward Script

/-- All contexts are at their lines, and what the environment gave lies before `b`; a lock without a place is told an
    address no cell has. -/
structure Rides (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (a : CSys) (b : Nat) : Prop where
  stage : Stage G code decl hw ρ t W P w X L σ a
  places : ∀ l, P l + 1 ≤ b ∨ P l = 2 ^ 64
  rooms : ∀ c, ∀ r ∈ (L c).rooms, r.1 + r.2 ≤ b

/-- A run of A without a crash in which context `d` does the exchanges `ev` and comes to the line `v`, for `n` more
    words. -/
def Rolls (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (w : CSys)
    (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (a : CSys) (b : Nat) (d : Ctx) (ev : List Exchange) (v : Mid)
    (n : Nat) : Prop :=
  ∃ m a' P' b', GoesAll code decl hw m a (ev.map (d, ·)) a' ∧ b' ≤ b + n ∧
    Rides G code decl hw ρ t W P' w (upd X d (X d ++ ev)) (upd L d v) (σ.after (ev.map (d, ·))) a' b'

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {d : Ctx} {v : Mid} {b n : Nat}
  {ev : List Exchange} {ex : List Shown} {mk : List (Nat × Nat)} {R V : Regs} {B : Nat → Nat}
  {N : List (Nat × Nat)} {s : Atom} {k : KCode} {K : List KCode}

/-- Every live cell lies before `b`. -/
theorem Rides.below (h : Rides G code decl hw ρ t W P w X L σ a b) {e : Nat} {y : Ref.Cell}
    (hy : a.ref.cells e = some y) (hn : y.state ≠ .freed) : e + y.size ≤ b := by
  have hw' := h.stage.scene.crew.elim fun _ hc => hc.world
  obtain ⟨h1, ⟨l, h2, h3⟩ | ⟨_, _, _, _, h2⟩⟩ := h.stage.scene.cells _ _ hy hn
  · have h4 := (hw'.small l e y ⟨hy, h1, h2⟩).1
    have h5 := hw'.inside e y hy hn
    rw [h4, h3] at h5 ⊢
    exact (h.places l).elim id fun h6 => absurd h5 (by rw [h6]; exact Nat.not_succ_le_self _)
  · exact h.rooms _ _ h2

/-- A step of the lines for which the environment gives nothing. -/
theorem Rides.keep (h : Rides G code decl hw ρ t W P w X L σ a b) (hr : v.rooms = (L d).rooms)
    (hc : Comes code decl hw a d ex mk ev (Stages G code decl hw ρ t W P w X L σ d ev v)) :
    Rolls G code decl hw ρ t W w X L σ a b d ev v n := by
  obtain ⟨es, a', _, g, _, h1⟩ := hc
  refine ⟨_, a', P, b, g, Nat.le_add_right _ _, h1, h.places, fun c r hm => ?_⟩
  rw [upd] at hm
  split at hm
  · exact h.rooms d r (hr ▸ hm)
  · exact h.rooms c r hm

/-- **An instruction line** of a context, with the exchanges asked of it. -/
theorem Rides.does (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hpw : hw.pageWords ≠ 0)
    (h : Rides G code decl hw ρ t W P w X L σ a b) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom s k, K, false⟩) (hd : s.Does R ev V) (hf : σ.Fits (ev.map (d, ·)))
    (hw' : ∀ c, .wait c ∈ ev → a.ref.ended c = true) (hb : b + space hw.pageWords ev ≤ 2 ^ 64) :
    ∃ v, Forward.Alike (bare V k K) v ∧ Rolls G code decl hw ρ t W w X L σ a b d ev v (space hw.pageWords ev) := by
  have hL := h.stage.lawful hG hs hl
  have hm := h.stage.member hs
  have hN : (L d).rooms = N := by rw [hl]
  have at_ : ¬ G.AtGate X d → At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom s k, K, false⟩ a := fun hg =>
    h.stage.at_ hs hg hl rfl
  have off : (∀ l n on, s ≠ .more (.lock l n) on) → ¬ G.AtGate X d := fun h' =>
    h.stage.off hG hs hl fun n on _ he => h' 0 n on (by cases he; rfl)
  have on : ∀ {S : Regs} {ev ex mk}, Comes code decl hw a d ex mk ev (Stages G code decl hw ρ t W P w X L σ d ev
      ⟨S, B, N, k, K, false⟩) → ∃ v, Forward.Alike (bare S k K) v ∧
        Rolls G code decl hw ρ t W w X L σ a b d ev v (space hw.pageWords ev) := fun {S _ _ _} hc =>
    ⟨⟨S, B, N, k, K, false⟩, ⟨rfl, rfl, rfl, rfl⟩, h.keep hN.symm hc⟩
  have hup := le_pageUp hpw b
  have hle := pageUp_le hw.pageWords b
  cases hd with
  | load h1 h2 => exact on (h.stage.quiet hG hs hl (.load h1 h2) rfl)
  | store h1 h2 => exact on (h.stage.quiet hG hs hl (.store h1 h2) rfl)
  | present => exact on (h.stage.quiet hG hs hl .present rfl)
  | payload => exact on (h.stage.quiet hG hs hl .payload rfl)
  | @granted g s q h1 =>
    have hb' : space hw.pageWords [.room (R.num q) true] = R.num q + hw.pageWords := Nat.add_zero _
    rw [hb'] at hb ⊢
    obtain ⟨es, a', _, g1, _, g2⟩ := h.stage.does hs hl (.granted h1)
      ((at_ (off nofun)).gets (c := pageUp hw.pageWords b) hG hL (off nofun) h1
        (fun _ _ hy hn => .inl (Nat.le_trans (h.below hy hn) hup)) (fun _ => pageUp_mod _ _) (by omega))
    refine ⟨⟨_, upd B g (pageUp hw.pageWords b), (pageUp hw.pageWords b, R.num q) :: N, k, K, false⟩,
      ⟨rfl, rfl, rfl, rfl⟩, _, a', P, pageUp hw.pageWords b + R.num q, g1, by omega, g2,
      fun l => (h.places l).imp (fun hx => by omega) id, fun c r hr => ?_⟩
    rw [upd] at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · exact Nat.le_trans (h.rooms d r (hN ▸ hr)) (by omega)
    · exact Nat.le_trans (h.rooms c r hr) (by omega)
  | refused h1 => exact on (h.stage.does hs hl (.refused h1) ((at_ (off nofun)).noRoom hG hL (off nofun) h1))
  | free h1 => exact on (h.stage.does hs hl (.free h1) ((at_ (off nofun)).drops hG hL (off nofun) h1 fun _ hr _ => hr))
  | send h1 => exact on (h.stage.does hs hl (.send h1) ((at_ (off nofun)).send hG hL (off nofun) rfl h1))
  | ask => exact on (h.stage.does hs hl .ask ((at_ (off nofun)).ask hG hL (off nofun) rfl))
  | take h1 => exact on (h.stage.does hs hl (.take h1) ((at_ (off nofun)).looks hG hL (off nofun) h1
      fun _ => (hO d hm (h.stage.spot hs hl)).2))
  | assert h1 => exact on (h.stage.does hs hl (.assert h1) ((at_ (off nofun)).held hG hL (off nofun) rfl h1))
  | more hd =>
    cases hd with
    | lock h1 h2 h3 =>
      obtain ⟨⟨g1, g2⟩, _⟩ := hf
      refine on (h.stage.takes hG hs hl (.lock h1 h2 h3)
        (Option.map_eq_none_iff.mp ((h.stage.scene.shows.holder _).symm.trans g1)) fun x y hx hy => ?_)
      exact Option.some.inj (hx.symm.trans (g2 y hy))
    | unlock h1 h2 => exact on (h.stage.unlocks hG hs hl (.unlock h1 h2))
    | @placed l s q h1 h2 h3 h4 =>
      have hb' : space hw.pageWords [.room 1 true] = 1 + hw.pageWords := Nat.add_zero _
      rw [hb'] at hb ⊢
      have hno := (at_ (off nofun)).unplaced rfl hL h4
      have h' : Stage G code decl hw ρ t W (upd P l (pageUp hw.pageWords b)) w X L σ a :=
        ⟨h.stage.scene.repin hno _, h.stage.heard, h.stage.told⟩
      have hc : upd P l (pageUp hw.pageWords b) l = pageUp hw.pageWords b := if_pos rfl
      obtain ⟨es, a', _, g1, _, g2⟩ := h'.does hs hl (.more (.placed h1 h2 h3 h4))
        ((h'.at_ hs (off nofun) hl rfl).puts hG hL rfl (off nofun) h1 h2 h3 h4
          (fun _ _ hy hn => .inl (by rw [hc]; exact Nat.le_trans (h.below hy hn) hup))
        (fun _ => by rw [hc]; exact pageUp_mod _ _) (by rw [hc]; omega))
      refine ⟨⟨_, B, N, k, K, false⟩, ⟨rfl, rfl, rfl, rfl⟩, _, a', upd P l (pageUp hw.pageWords b),
        pageUp hw.pageWords b + 1, g1, by omega, g2, fun m => ?_, fun c r hr => ?_⟩
      · rw [upd]
        split
        · exact .inl (Nat.le_refl _)
        · exact (h.places m).imp (fun hx => by omega) id
      · rw [upd] at hr
        split at hr
        · exact Nat.le_trans (h.rooms d r (hN ▸ hr)) (by omega)
        · exact Nat.le_trans (h.rooms c r hr) (by omega)
    | notPlaced h1 h2 h3 h4 => exact on (h.stage.does hs hl (.more (.notPlaced h1 h2 h3 h4))
        ((at_ (off nofun)).placesNot hG hL rfl (off nofun) h1 h2 h3 h4))
    | started => exact on (h.stage.does hs hl (.more .started) ((at_ (off nofun)).starts hG hL rfl (off nofun)))
    | notStarted => exact on (h.stage.does hs hl (.more .notStarted)
        ((at_ (off nofun)).startsNot hG hL rfl (off nofun)))
    | join => exact on (h.stage.does hs hl (.more .join) ((at_ (off nofun)).joins hG hL rfl (off nofun)
        (hw' _ (.head _))))
    | mark => exact on (h.stage.does hs hl (.more .mark) ((at_ (off nofun)).marks hG hL rfl (off nofun)))
    | require => exact on (h.stage.does hs hl (.more .require) ((at_ (off nofun)).requires hG hL rfl (off nofun)))
    | share h1 => exact on (h.stage.does hs hl (.more (.share h1)) ((at_ (off nofun)).shares hG hL rfl (off nofun) h1))
    | pick h1 h2 h3 => exact on (h.stage.picks hG hs hl (.pick h1 h2 h3))
    | give h1 h2 h3 => exact on (h.stage.does hs hl (.more (.give h1 h2 h3))
        ((at_ (off nofun)).gives hG hL rfl (off nofun) h1 h2 h3))

/-- A step without an exchange. -/
theorem Rides.still (h : Rides G code decl hw ρ t W P w X L σ a b) (hr : v.rooms = (L d).rooms)
    (hc : Comes code decl hw a d ex mk [] (Stages G code decl hw ρ t W P w X L σ d [] v)) :
    ∃ m a', GoesAll code decl hw m a [] a' ∧ Rides G code decl hw ρ t W P w X (upd L d v) σ a' b := by
  obtain ⟨es, a', _, g, _, h1⟩ := hc
  refine ⟨_, a', g, ?_, h.places, fun c r hm => ?_⟩
  · rwa [Stages, List.append_nil, upd_same] at h1
  · rw [upd] at hm
    split at hm
    · exact h.rooms d r (hr ▸ hm)
    · exact h.rooms c r hm

theorem Rides.stays {P' : Nat → Nat} {L' : Ctx → Mid} {a' : CSys} {b' : Nat}
    (h : Rides G code decl hw ρ t W P w X L σ a b) (h' : Rides G code decl hw ρ t W P' w X L' σ a' b') {c : Ctx}
    (hs : a.ref.started c = true) : a'.ref.started c = true := (h'.stage.started c).mpr ((h.stage.started c).mp hs)

theorem Rolls.after {a' : CSys} {b' m : Nat} {u : Mid} (h : Rolls G code decl hw ρ t W w X (upd L d u) σ a' b' d ev v n)
    (hg : GoesAll code decl hw m a [] a') (hb : b' ≤ b) : Rolls G code decl hw ρ t W w X L σ a b d ev v n := by
  obtain ⟨m', a₂, P', b₂, h1, h2, h3⟩ := h
  rw [upd_twice] at h3
  exact ⟨_, a₂, P', b₂, hg.trans h1, by omega, h3⟩

/-- A step between two lines. -/
theorem Rides.line {S : Regs} {m : KCode} {M : List KCode} (hG : G.Ok code decl hw ρ t W)
    (h : Rides G code decl hw ρ t W P w X L σ a b) (hs : a.ref.started d = true)
    (ha : Forward.Alike (bare R k K) (L d)) (hl : (bare R k K).Step none (bare S m M)) (hn : ∀ a k', k ≠ .atom a k') :
    ∃ v n a', Forward.Alike (bare S m M) v ∧ GoesAll code decl hw n a [] a' ∧
      Rides G code decl hw ρ t W P w X (upd L d v) σ a' b := by
  obtain ⟨u, h1, h2, _, h3, _⟩ := ha.step hl hn
  obtain ⟨n, a', h4⟩ := h.still h3 (h.stage.quiet hG hs rfl h1 h2.over.symm)
  exact ⟨u, n, a', h2, h4⟩

/-- An instruction line without an exchange. -/
theorem Rides.mute (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hpw : hw.pageWords ≠ 0)
    (h : Rides G code decl hw ρ t W P w X L σ a b) (hs : a.ref.started d = true)
    (ha : Forward.Alike (bare R (.atom s k) K) (L d)) (hd : s.Does R [] V) (hb : b ≤ 2 ^ 64) :
    ∃ v n a' P' b', Forward.Alike (bare V k K) v ∧ GoesAll code decl hw n a [] a' ∧ b' ≤ b ∧
      Rides G code decl hw ρ t W P' w X (upd L d v) σ a' b' := by
  obtain ⟨v, h1, m, a', P', b', h2, h3, h4⟩ := h.does hG hO hpw hs ha.bare hd trivial nofun hb
  rw [List.append_nil, upd_same] at h4
  exact ⟨v, m, a', P', b', h1, h2, h3, h4⟩

theorem over_aside {c : Ctx} (h : c ≠ d) (ho : (L c).over = true) : (upd L d v c).over = true := by
  rw [upd, if_neg h]
  exact ho

/-- **A context goes on to its next exchange** and does it. -/
theorem Rides.next (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hpw : hw.pageWords ≠ 0) {x : Exchange}
    {tr tl : List Exchange} {o : Bool} (hw' : Way R k K tr o) : tr = x :: tl → ∀ {P L a b},
      Rides G code decl hw ρ t W P w X L σ a b → a.ref.started d = true → Forward.Alike (bare R k K) (L d) →
      σ.Fit d x → (∀ c, x = .wait c → c ≠ d ∧ a.ref.started c = true ∧ (L c).over = true) →
      b + space hw.pageWords [x] ≤ 2 ^ 64 → ∃ v S m M, Forward.Alike (bare S m M) v ∧ Way S m M tl o ∧
        Rolls G code decl hw ρ t W w X L σ a b d [x] v (space hw.pageWords [x]) := by
  induction hw' with
  | cut | stop => exact nofun
  | line h1 h2 _ ih =>
    intro he P L a b h hs ha hf hc hb
    obtain ⟨u, n, a', h3, h4, h5⟩ := h.line hG hs ha h1 h2
    obtain ⟨v, S, m, M, g1, g2, g3⟩ := ih he h5 (h.stays h5 hs) (by rw [upd_at]; exact h3) hf
      (fun c hx => ⟨(hc c hx).1, h.stays h5 (hc c hx).2.1, over_aside (hc c hx).1 (hc c hx).2.2⟩) hb
    exact ⟨v, S, m, M, g1, g2, g3.after h4 (Nat.le_refl _)⟩
  | @does R S s k K ev tr o hd h1 ih =>
    intro he P L a b h hs ha hf hc hb
    rcases does_short hd with rfl | ⟨y, rfl⟩
    · obtain ⟨u, n, a', P', b', h3, h4, h6, h5⟩ := h.mute hG hO hpw hs ha hd (by omega)
      obtain ⟨v, S, m, M, g1, g2, g3⟩ := ih he h5 (h.stays h5 hs) (by rw [upd_at]; exact h3) hf
        (fun c hx => ⟨(hc c hx).1, h.stays h5 (hc c hx).2.1, over_aside (hc c hx).1 (hc c hx).2.2⟩)
        (by omega)
      exact ⟨v, S, m, M, g1, g2, g3.after h4 h6⟩
    · cases he
      have hx : ∀ c, .wait c ∈ [x] → a.ref.ended c = true := fun c hx => by
        obtain ⟨_, h4, h5⟩ := hc c (List.mem_singleton.mp hx).symm
        rw [h.stage.scene.over c h4, h5]
      obtain ⟨v, h2, h3⟩ := h.does hG hO hpw hs ha.bare hd ⟨hf, trivial⟩ hx hb
      exact ⟨v, _, _, _, h2, h1, h3⟩

/-- **A context without another exchange comes to its end**, where its lines do. -/
theorem Rides.finish (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hpw : hw.pageWords ≠ 0) {tr : List Exchange}
    {o : Bool} (hw' : Way R k K tr o) : tr = [] → o = true → ∀ {P L a b}, Rides G code decl hw ρ t W P w X L σ a b →
      a.ref.started d = true → Forward.Alike (bare R k K) (L d) → b ≤ 2 ^ 64 →
      ∃ v n a' P' b', v.over = true ∧ GoesAll code decl hw n a [] a' ∧ b' ≤ b ∧
        Rides G code decl hw ρ t W P' w X (upd L d v) σ a' b' := by
  induction hw' with
  | cut => exact nofun
  | stop R k K =>
    intro _ _ P L a b h hs ha _
    obtain ⟨n, a', h1, h2⟩ := h.still (v := ⟨R, (L d).base, (L d).rooms, k, K, true⟩) rfl (h.stage.ends hG hs ha.bare)
    exact ⟨_, n, a', P, b, rfl, h1, Nat.le_refl _, h2⟩
  | line h1 h2 _ ih =>
    intro he ho P L a b h hs ha hb
    obtain ⟨u, n, a', h3, h4, h5⟩ := h.line hG hs ha h1 h2
    obtain ⟨v, m, a₂, P₂, b₂, g1, g2, g3, g4⟩ := ih he ho h5 (h.stays h5 hs) (by rw [upd_at]; exact h3) hb
    rw [upd_twice] at g4
    exact ⟨v, _, a₂, P₂, b₂, g1, h4.trans g2, g3, g4⟩
  | does hd _ ih =>
    intro he ho P L a b h hs ha hb
    obtain ⟨rfl, he⟩ := List.append_eq_nil_iff.mp he
    obtain ⟨u, n, a', P', b', h3, h4, h6, h5⟩ := h.mute hG hO hpw hs ha hd hb
    obtain ⟨v, m, a₂, P₂, b₂, g1, g2, g3, g4⟩ := ih he ho h5 (h.stays h5 hs) (by rw [upd_at]; exact h3) (by omega)
    rw [upd_twice] at g4
    exact ⟨v, _, a₂, P₂, b₂, g1, h4.trans g2, Nat.le_trans g3 h6, g4⟩

end Gabbro.Core.Lang.M0a.OnS.ByA
