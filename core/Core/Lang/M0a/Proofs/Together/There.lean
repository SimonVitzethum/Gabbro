module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Explained
public import Core.Lang.M0a.Proofs.Together.Ride
public import Core.Lang.M0a.Proofs.Together.Runs

/-
  **Every run of all contexts of a program together is one of machine A** (`Prog.Ok.together_there`): the contexts go on
  by turns, each to its next exchange.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

namespace OnS.ByA

open Forward (bare)
open Script (Way)

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a : CSys} {L : Ctx → Mid} {c d : Ctx} {b : Nat} {D T : List (Ctx × Exchange)} {o : Ctx → Bool}

/-- The exchanges `D` are done and `T` are to come: each context has ended or is on the way through its own of `T`. -/
structure Trip (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (w : CSys)
    (o : Ctx → Bool) (D T : List (Ctx × Exchange)) (P : Nat → Nat) (L : Ctx → Mid) (a : CSys) (b : Nat) : Prop where
  ride : Rides G code decl hw ρ t W P w (ofCtx · D) L (Shelf.new.after D) a b
  ways : ∀ c ∈ G.crew, ((L c).over = true ∧ ofCtx c T = []) ∨
    ∃ R k K, Forward.Alike (bare R k K) (L c) ∧ Way R k K (ofCtx c T) (o c)

theorem Trip.started (h : Trip G code decl hw ρ t W w o D T P L a b) (hc : c = 0 ∨ ∃ d, (d, .start c true) ∈ D) :
    a.ref.started c = true :=
  (h.ride.stage.started c).mpr (hc.imp id fun ⟨d, hd⟩ => ⟨d, starts_iff.mpr hd⟩)

/-- A context with nothing to come that comes to its end ends, and all that have ended stay so. -/
theorem Trip.settle (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (h : Trip G code decl hw ρ t W w o D T P L a b)
    (hs : a.ref.started c = true) (ho : o c = true) (ht : ofCtx c T = []) (hb : b ≤ 2 ^ 64) :
    ∃ n P' L' a' b', GoesAll code decl hw n a [] a' ∧ b' ≤ b ∧ Trip G code decl hw ρ t W w o D T P' L' a' b' ∧
      (L' c).over = true ∧ ∀ d, (L d).over = true → (L' d).over = true := by
  rcases h.ways c (h.ride.stage.member hs) with ⟨h1, _⟩ | ⟨R, k, K, h1, h2⟩
  · exact ⟨0, P, L, a, b, .refl a, Nat.le_refl b, h, h1, fun _ => id⟩
  · obtain ⟨v, n, a', P', b', g1, g2, g3, g4⟩ := Rides.finish hG hO hG.calm.pages h2 ht ho h.ride hs h1 hb
    refine ⟨n, P', upd L c v, a', b', g2, g3, ⟨g4, fun e he => ?_⟩, by rw [upd_at]; exact g1, fun e he => ?_⟩
    · by_cases hec : e = c
      · subst hec
        rw [upd_at]
        exact .inl ⟨g1, ht⟩
      · rw [upd, if_neg hec]
        exact h.ways e he
    · rw [upd]
      split
      · exact g1
      · exact he

/-- **The contexts go on through all exchanges that are to come.** -/
theorem Trip.along (hG : G.Ok code decl hw ρ t W) (hO : G.Once) : ∀ {T D : List (Ctx × Exchange)} {P L a b},
    Trip G code decl hw ρ t W w o D T P L a b → (Shelf.new.after D).Fits T →
    (∀ {G1 c x G2}, T = G1 ++ (c, x) :: G2 → c = 0 ∨ ∃ d, (d, .start c true) ∈ D ++ G1) →
    (∀ {G1 d c G2}, T = G1 ++ (d, .wait c) :: G2 → c ≠ d ∧ (c = 0 ∨ ∃ e, (e, .start c true) ∈ D ++ G1) ∧
      o c = true ∧ ofCtx c G2 = []) →
    b + space hw.pageWords (T.map Prod.snd) ≤ 2 ^ 64 →
    ∃ n P' L' a' b', GoesAll code decl hw n a T a' ∧ b' ≤ 2 ^ 64 ∧ Trip G code decl hw ρ t W w o (D ++ T) [] P' L' a' b'
  | [], D, P, L, a, b, h, _, _, _, hb => ⟨0, P, L, a, b, .refl a, hb, by rwa [List.append_nil]⟩
  | (d, x) :: T, D, P, L, a, b, h, hf, hs, hw', hb => by
    have hsp : space hw.pageWords (((d, x) :: T).map Prod.snd) = space hw.pageWords [x] +
        space hw.pageWords (T.map Prod.snd) := space_append hw.pageWords [x] _
    rw [hsp] at hb
    have hb0 : b ≤ 2 ^ 64 := by omega
    have hsd : a.ref.started d = true := h.started (by simpa only [List.append_nil] using hs (G1 := []) rfl)
    have ready : ∃ n P' L' a' b', GoesAll code decl hw n a [] a' ∧ b' ≤ b ∧
        Trip G code decl hw ρ t W w o D ((d, x) :: T) P' L' a' b' ∧
          ∀ c, x = .wait c → c ≠ d ∧ a'.ref.started c = true ∧ (L' c).over = true := by
      by_cases hx : ∃ c, x = .wait c
      · obtain ⟨c, rfl⟩ := hx
        obtain ⟨h1, h2, h3, h4⟩ := hw' (G1 := []) rfl
        rw [List.append_nil] at h2
        obtain ⟨n, P', L', a', b', g1, g2, g3, g4, _⟩ := h.settle hG hO (h.started h2) h3
          ((ofCtx_skip h1).trans h4) hb0
        exact ⟨n, P', L', a', b', g1, g2, g3, fun e he => by cases he; exact ⟨h1, g3.started h2, g4⟩⟩
      · exact ⟨0, P, L, a, b, .refl a, Nat.le_refl b, h, fun c hc => absurd ⟨c, hc⟩ hx⟩
    obtain ⟨n, P, L, a', b', g1, g2, h, g3⟩ := ready
    have hsd : a'.ref.started d = true := h.started (by simpa only [List.append_nil] using hs (G1 := []) rfl)
    rcases h.ways d (h.ride.stage.member hsd) with ⟨_, h1⟩ | ⟨R, k, K, h1, h2⟩
    · rw [ofCtx_self] at h1
      cases h1
    · obtain ⟨v, S, m, M, k1, k2, n', a₂, P₂, b₂, k3, k4, k5⟩ := Rides.next hG hO hG.calm.pages h2 ofCtx_self h.ride hsd
        h1 hf.1 g3 (by omega)
      have hd : Trip G code decl hw ρ t W w o (D ++ [(d, x)]) T P₂ (upd L d v) a₂ b₂ := by
        refine ⟨?_, fun e he => ?_⟩
        · have := ofCtx_more (G := D) (d := d) [x]
          rw [show [x].map (d, ·) = [(d, x)] from rfl] at this
          rw [this, Shelf.after_append]
          exact k5
        · by_cases hed : e = d
          · subst hed
            rw [upd_at]
            exact .inr ⟨S, m, M, k1, k2⟩
          · rw [upd, if_neg hed]
            have := h.ways e he
            rwa [ofCtx_skip hed] at this
      obtain ⟨n₂, P₃, L₃, a₃, b₃, j1, j2, j3⟩ := Trip.along hG hO hd (by rw [Shelf.after_append]; exact hf.2)
        (fun {G1 c y G2} he => by
          rw [List.append_assoc]
          exact hs (G1 := (d, x) :: G1) (congrArg _ he))
        (fun {G1 e c G2} he => by
          rw [List.append_assoc]
          exact hw' (G1 := (d, x) :: G1) (congrArg _ he)) (by omega)
      rw [List.append_assoc] at j3
      exact ⟨_, P₃, L₃, a₃, b₃, g1.trans (k3.trans j1), j2, j3⟩

/-- At the end every context that comes to its end ends. -/
theorem Trip.close (hG : G.Ok code decl hw ρ t W) (hO : G.Once) : ∀ (cs : List Ctx) {P L a b},
    Trip G code decl hw ρ t W w o D [] P L a b → (∀ c ∈ cs, o c = true → c = 0 ∨ ∃ d, (d, .start c true) ∈ D) →
    b ≤ 2 ^ 64 → ∃ n P' L' a' b', GoesAll code decl hw n a [] a' ∧ Trip G code decl hw ρ t W w o D [] P' L' a' b' ∧
      (∀ c ∈ cs, o c = true → (L' c).over = true) ∧ ∀ d, (L d).over = true → (L' d).over = true
  | [], P, L, a, b, h, _, _ => ⟨0, P, L, a, b, .refl a, h, nofun, fun _ => id⟩
  | c :: cs, P, L, a, b, h, hs, hb => by
    by_cases ho : o c = true
    · obtain ⟨n, P₁, L₁, a₁, b₁, g1, g2, g3, g4, g5⟩ := h.settle hG hO (h.started (hs c (.head _) ho)) ho rfl hb
      obtain ⟨m, P₂, L₂, a₂, b₂, k1, k2, k3, k4⟩ := Trip.close hG hO cs g3 (fun e he => hs e (.tail _ he)) (by omega)
      refine ⟨_, P₂, L₂, a₂, b₂, g1.trans k1, k2, fun e he h1 => ?_, fun e he => k4 e (g5 e he)⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact k4 _ g4
      · exact k3 e he h1
    · obtain ⟨m, P₂, L₂, a₂, b₂, k1, k2, k3, k4⟩ := Trip.close hG hO cs h (fun e he => hs e (.tail _ he)) hb
      refine ⟨m, P₂, L₂, a₂, b₂, k1, k2, fun e he h1 => ?_, k4⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact absurd h1 ho
      · exact k3 e he h1

end OnS.ByA

open OnS OnS.ByA OnS.Script

variable {p : Prog} {hw : Hw} {D : List (Ctx × Exchange)} {o : Ctx → Outcome}

/-- **Preservation, there, for all contexts together.** -/
theorem Prog.Ok.together_there (hp : p.Ok) (hsel : Selected p.text hw) (h : p.Together D o)
    (hf : space hw.pageWords (D.map Prod.snd) ≤ 2 ^ 64) :
    ∃ n u, GoesAll (elaborateText p.text) (Decl.ofText p.text) hw n
      (startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0) D u ∧
        ∀ c ∈ p.contexts, (o c).over → u.ref.ended c = true := by
  classical
  have hG := hp.rig hsel
  have h0 : Trip p.rig (elaborateText p.text) (Decl.ofText p.text) hw (wordReg p.text) (tempBase p.text) p.whole.regs
      (startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0) (fun c => decide (o c).over) [] D
      (fun _ => 2 ^ 64) (fun c => Mid.first (p.rig.tree c) (Regs.begin (p.rig.gifts c)))
      (startA (elaborateText p.text) (domainsOfText p.text) fun _ => 0) 0 := by
    refine ⟨⟨Prog.Ok.stage hp hsel _, fun _ => .inr rfl, fun _ => nofun⟩, fun c hc => .inr ?_⟩
    obtain ⟨e, h1, h2, h3⟩ := hp.lines_of (Regs.begin_new (p.giftsTo c)) hc (h.runs c hc)
    refine ⟨Regs.begin (p.giftsTo c), p.codeOf c, [], ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have h4 := onward h1 []
    by_cases ho : (o c).over
    · rw [h3 ho] at h4
      rw [decide_eq_true ho]
      exact h4
    · rw [decide_eq_false ho]
      rcases h2 with rfl | rfl
      · exact h4
      · have := onward (lines_prefix h1 (List.prefix_refl _)) []
        exact this
  obtain ⟨n, P, L, a, b, g1, g2, g3⟩ := h0.along hG hp.once h.locks (fun he => h.begun he)
    (fun he => ⟨(h.waited he).1, (h.waited he).2.1, decide_eq_true (h.waited he).2.2.1, (h.waited he).2.2.2⟩)
    (by rw [Nat.zero_add]; exact hf)
  obtain ⟨m, P', L', a', b', k1, k2, k3, _⟩ := g3.close hG hp.once p.contexts (fun c hc ho => h.live c hc
    (decide_eq_true_iff.mp ho)) g2
  have := g1.trans k1
  rw [List.append_nil] at this
  refine ⟨_, a', this, fun c hc ho => ?_⟩
  rw [k2.ride.stage.scene.over c (k2.started (h.live c hc ho))]
  exact k3 c hc (decide_eq_true ho)

end Gabbro.Core.Lang.M0a
