module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Same

/-
  The lines of one context of several that make a cell or give one up, each as a run of machine A: a room is where
  machine S mapped it, and the place of a lock has an address of its own beyond all rooms.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {d : Ctx} {u v : Mid} {R : Regs} {B : Nat → Nat}
  {N : List (Nat × Nat)} {x : Extra} {on : x.on = true} {k : KCode} {K : List KCode} {z : State} {b c n : Nat}

/-- The addresses of the places of the locks `W`: beyond all rooms, and each lock has its own. -/
structure Far (W : List Nat) (P : Nat → Nat) : Prop where
  beyond : ∀ l, mapWords ≤ P l
  inside : ∀ l ∈ W, P l + 1 ≤ 2 ^ 64
  own : ∀ l m, P l = P m → l = m

/-- Locks with small numbers have places. -/
theorem far_places (h : ∀ l ∈ W, l < 2 ^ 32) : Far W (mapWords + ·) where
  beyond l := Nat.le_add_right _ l
  inside l hl := by
    have h1 := h l hl
    rw [mapWords]
    omega
  own _ _ := Nat.add_left_cancel

/-- Every cell in use is a place of a lock or a room. -/
def AllRoomed (P : Nat → Nat) (L : Ctx → Mid) (z : State) : Prop :=
  ∀ b y, z.cells b = some y → y.state ≠ .freed → Roomed P L z b y

theorem Roomed.up {y : Ref.Cell} {s : State} (h : Roomed P L z b y) (h1 : s.creator b y.gen = z.creator b y.gen)
    (h2 : s.started = z.started) (h3 : v.over = false) (h4 : (b, y.size) ∈ (L d).rooms → (b, y.size) ∈ v.rooms) :
    Roomed P (upd L d v) s b y := by
  have hl : lockOf s b y = lockOf z b y := lockOf_eq h1
  refine h.imp_right (.imp (fun ⟨l, k1, k2⟩ => ⟨l, hl.trans k1, k2⟩) fun ⟨k1, k2, k3, k4, k5⟩ => ?_)
  rw [h1, h2]
  refine ⟨k1, ?_, hl.trans k3, k4, ?_⟩ <;> rw [upd] <;> split
  · exact h3
  · exact k2
  · rename_i hc
    exact h4 (hc ▸ k5)
  · exact k5

/-- A new cell is a room of its context, or the place of a lock context 0 made. -/
theorem AllRoomed.made {pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : AllRoomed P L z) (hs : z.started d = true) (hv : v.over = false) (h1 : ∀ r ∈ (L d).rooms, r ∈ v.rooms)
    (h2 : pu = 0 ∧ n ≠ 0 ∧ (c, n) ∈ v.rooms ∨ pu ≠ 0 ∧ d = 0 ∧ c = P pu) :
    AllRoomed P (upd L d v) (Step.apply z (.alloc d c n 0 kd pu e ly ex sh)) := by
  intro b y hy hn
  by_cases hb : b = c
  · subst hb
    have hy := (if_pos rfl).symm.trans hy
    cases hy
    have hc : (Step.apply z (.alloc d b n 0 kd pu e ly ex sh)).creator b ((z.cells b).elim 0 fun cell => cell.gen + 1) =
      d := if_pos ⟨rfl, rfl⟩
    rcases h2 with ⟨rfl, h3, h4⟩ | ⟨h3, rfl, h4⟩
    · refine ⟨rfl, .inr ⟨?_, ?_, if_neg fun h => h.1 rfl, h3, ?_⟩⟩ <;> dsimp only <;> rw [hc]
      · exact hs
      · rw [upd, if_pos rfl]
        exact hv
      · rw [upd, if_pos rfl]
        exact h4
    · exact ⟨rfl, .inl ⟨pu, lockOf_place rfl h3 hc, h4⟩⟩
  · exact (h b y ((if_neg hb).symm.trans hy) hn).up (s := Step.apply z (.alloc d c n 0 kd pu e ly ex sh))
      (if_neg fun he => hb he.1) rfl hv (h1 _)

/-- A cell is given up. -/
theorem AllRoomed.less {e : Nat} {sh : Label} {cap : Cap} (h : AllRoomed P L z) (hv : v.over = false)
    (h1 : ∀ r ∈ (L d).rooms, r.1 ≠ cap.loc → r ∈ v.rooms) :
    AllRoomed P (upd L d v) (Step.apply z (.free d cap e sh)) := by
  intro b y hy hn
  replace hy : upd z.cells cap.loc ((z.cells cap.loc).map fun (c : Ref.Cell) => { c with state := .freed }) b =
    some y := hy
  rw [upd] at hy
  split at hy
  · obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp hy
    exact absurd rfl hn
  · rename_i hb
    exact (h b y hy hn).up (s := Step.apply z (.free d cap e sh)) rfl rfl hv fun h2 => h1 _ h2 hb

/-- A register beside the emptied one names what it named. -/
theorem key_beside {g r : Nat} (h : r ≠ g) (hk : (R.setArr g none).key r = false) : R.key r = false := by
  replace hk : (if (R.arr g).isSome then upd R.key g false else R.key) r = false := hk
  split at hk
  · exact (if_neg h).symm.trans hk
  · exact hk

theorem told_room {n e : Nat} {sh : Label} {pu : Nat} :
    Told [Step.alloc d b n 0 (kindOf 0) pu e (fun _ => some (0, 1)) false sh] d []
      [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair n (Nat.pair pu (slotCode (List.replicate n true))))))] [] := by
  refine .plain rfl rfl rfl ?_ (fun _ _ _ => rfl) rfl
  have h : (List.range n).map (fun _ => true) = List.replicate n true := by
    rw [List.map_const', List.length_range]
  show [((0 : Nat), Nat.pair 0 (Nat.pair 0 (Nat.pair n (Nat.pair pu (slotCode
    ((List.range n).map fun _ => true))))))] = _
  rw [h]

/-- No live cell is empty. -/
theorem Scene.sized (h : Scene G code decl hw ρ t W P w X L σ a) {y : Ref.Cell} (hy : a.ref.cells b = some y)
    (hn : y.state ≠ .freed) : y.size ≠ 0 := by
  obtain ⟨h1, ⟨l, h2, _⟩ | ⟨_, _, _, h2, _⟩⟩ := h.cells _ _ hy hn
  · rw [((h.crew.elim fun _ hc => hc.world).small l b y ⟨hy, h1, h2⟩).1]
    exact Nat.one_ne_zero
  · exact h2

/-- Where `n` words are free no live cell begins. -/
theorem Scene.fresh (h : Scene G code decl hw ρ t W P w X L σ a) (h0 : n ≠ 0)
    (h1 : ∀ b y, a.ref.cells b = some y → y.state ≠ .freed → b + y.size ≤ c ∨ c + n ≤ b) {y : Ref.Cell}
    (hy : a.ref.cells c = some y) : y.state = .freed := by
  refine Classical.byContradiction fun hn => (h1 c y hy hn).elim (fun h2 => h.sized hy hn ?_) fun h2 => h0 ?_
  · exact Nat.le_antisymm (Nat.le_of_add_le_add_left (a := c) h2) (Nat.zero_le _)
  · exact Nat.le_antisymm (Nat.le_of_add_le_add_left (a := c) h2) (Nat.zero_le _)

/-- **The environment gives a room** where no live cell is. -/
theorem At.gets {g s q : Nat} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.allocS g s q) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.allocS g s q)) (hg : ¬ G.AtGate X d) (h0 : R.num q ≠ 0)
    (h1 : ∀ b y, a.ref.cells b = some y → y.state ≠ .freed → b + y.size ≤ c ∨ c + R.num q ≤ b)
    (h2 : R.num q % hw.pageWords = 0 → c % hw.pageWords = 0) (h3 : c + R.num q ≤ 2 ^ 64) :
    Comes code decl hw a d []
      [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair (R.num q) (Nat.pair 0 (slotCode (List.replicate (R.num q) true))))))]
      [.room (R.num q) true]
      (Lands G code decl hw ρ t W P w X L σ d [.room (R.num q) true]
        ⟨(R.setArr g (some (List.replicate (R.num q) 0))).set s 1, upd B g c, (c, R.num q) :: N, k, K, false⟩) := by
  have hq := h.num (.tail _ (.tail _ (.head _)))
  have hr := h.here.lies.atom.2.1
  have hgw : g ∈ W := hr g (.head _)
  refine (h.scene.line (ev := [.room (R.num q) true]) (r := fun e => some (.alloc d c ((a.ctl d).reg (ρ q)) 0
      (kindOf 0) 0 e
    (fun _ => some (0, 1)) false _)) hG h.started h.here (.granted h0) hl (fun e tl =>
    .allocS (ρ g) (ρ s) (ρ q) 0 0 0 (fun _ => some (0, 1)) false c
      (by show 0 < (a.ctl d).reg (ρ q); rw [hq]; exact Nat.pos_of_ne_zero h0) (fun _ hm => h2 (hq ▸ hm))
      (fun e y hy hn => ?_) (fun y hy => h.scene.fresh h0 h1 hy)
      (by show _ + (a.ctl d).reg (ρ q) ≤ _; rw [hq]; exact h3)
      (fun _ _ h' => by rw [h.here.carries.world.durable] at h'; cases h')
      (Hw.inPool_none hG.calm.pool)) (fun _ => ?_) (fun _ => ?_)
      (gate_off (.inl hg)) fun e rd b hb hc hs => ⟨fun r hr hn hk => ?_, ?_⟩).mono fun b hb => ⟨hb.1,
      h.heard.more hb.2.1 fun c l => hb.2.2.elim fun _ hx => (congrFun (congrFun hx c) l).trans (h.heard.calm c l)⟩
  · show e + y.size ≤ c ∨ c + (a.ctl d).reg (ρ q) ≤ e
    rw [hq]
    exact h1 _ _ hy hn
  · show [Exchange.room ((a.ctl d).reg (ρ q)) true] = _
    rw [hq]
  · rw [hq]
    exact told_room
  · show (upd (a.ctl d).cap (ρ g) _ (ρ r)).loc = upd B g c r
    rw [upd, upd]
    by_cases he : r = g
    · rw [if_pos he, if_pos (congrArg ρ he)]
    · rw [if_neg he, if_neg fun h => he (hG.ok.names.inj r hr g hgw h)]
      exact h.here.base r hr (fun h' => hn ((if_neg he).trans h')) hk
  · have h4 := AllRoomed.made (d := d) (c := c) (n := R.num q) (pu := 0) (e := e) (kd := kindOf 0) (ly := fun _ =>
      some (0, 1)) (ex := false) (sh := joinLabel ((a.ctl d).lab (ρ q)) ((a.ctl d).atJoin code).ctlLab)
      (v := ⟨(R.setArr g (some (List.replicate (R.num q) 0))).set s 1, upd B g c, (c, R.num q) :: N, k, K, false⟩)
      (P := P) (L := L) h.scene.cells h.started rfl (fun r hr => .tail _ (by rw [h.line] at hr; exact hr))
      (.inl ⟨rfl, h0, .head _⟩)
    rw [hb, hq]
    exact h4

/-- **The environment gives a room** at the place it has on S. -/
theorem At.room {g s q : Nat} (hG : G.Ok code decl hw ρ t W) (hP : Far W P) (hpw : hw.pageWords = 512)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.allocS g s q) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.allocS g s q)) (hg : ¬ G.AtGate X d) (h0 : R.num q ≠ 0)
    (h1 : ∀ e, a.ref.started e = true → (L e).over = false → ∀ r ∈ (L e).rooms, Off (c, R.num q) r)
    (h2 : Maps c (R.num q)) : Comes code decl hw a d []
      [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair (R.num q) (Nat.pair 0 (slotCode (List.replicate (R.num q) true))))))]
      [.room (R.num q) true]
      (Lands G code decl hw ρ t W P w X L σ d [.room (R.num q) true]
        ⟨(R.setArr g (some (List.replicate (R.num q) 0))).set s 1, upd B g c, (c, R.num q) :: N, k, K, false⟩) := by
  have hmax : mapWords ≤ 2 ^ 64 := Nat.pow_le_pow_right Nat.two_pos (by omega)
  refine h.gets hG hl hg h0 (fun b y hy hn => ?_) (fun _ => by rw [hpw]; exact h2.2.1) (Nat.le_trans h2.2.2 hmax)
  rcases (h.scene.cells _ _ hy hn).2 with ⟨l, _, h3⟩ | ⟨h3, h4, _, _, h5⟩
  · exact .inr (h3 ▸ Nat.le_trans h2.2.2 (hP.beyond l))
  · exact (h1 _ h3 h4 _ h5).symm

/-- The environment refuses a room. -/
theorem At.noRoom {g s q : Nat} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.allocS g s q) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.allocS g s q)) (hg : ¬ G.AtGate X d) (h0 : R.num q ≠ 0) :
    Comes code decl hw a d [] [] [.room (R.num q) false]
      (Lands G code decl hw ρ t W P w X L σ d [.room (R.num q) false]
        ⟨(R.setArr g none).set s 0, B, N, k, K, false⟩) := by
  have hq := h.num (.tail _ (.tail _ (.head _)))
  have hgw : g ∈ W := h.here.lies.atom.2.1 g (.head _)
  refine h.same (r := fun e => some (.allocFail d _ 0 (kindOf 0) 0 e (fun _ => some (0, 1)) false _ _)) hG hl (.inl hg)
    (.refused h0) (fun _ _ => .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none hG.calm.pool)) (fun _ => ?_) (fun _ => .plain
        rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
    (fun _ => ⟨rfl, rfl, rfl⟩) fun r hr hn hk => ?_
  · show [Exchange.room ((a.ctl d).reg (ρ q)) false] = _
    rw [hq]
  · have he : r ≠ g := fun he => hn (if_pos he)
    refine ⟨fun h' => hn ((if_neg he).trans h'), key_beside he hk, ?_⟩
    show upd (a.ctl d).cap (ρ g) _ (ρ r) = _
    rw [upd, if_neg fun h => he (hG.ok.names.inj r hr g hgw h)]

/-- The environment refuses the place of a lock. -/
theorem At.placesNot {l s q : Nat} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more x on) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.more x on)) (hx : x = .allocL l s q 0 0 l) (hg : ¬ G.AtGate X d)
    (h0 : l ≠ 0) (h1 : R.num q = 1) (h2 : R.mine l ≠ none) (h3 : R.key l = false) :
    Comes code decl hw a d [] [] [.room 1 false] (Lands G code decl hw ρ t W P w X L σ d [.room 1 false]
        ⟨(R.setArr l none).set s 0, B, N, k, K, false⟩) := by
  subst hx
  have hq := (h.num (.tail _ (.tail _ (.head _)))).trans h1
  have hgw : l ∈ W := h.here.lies.atom.2.1 l (.head _)
  refine h.same (r := fun e => some (.allocFail d _ 0 (kindOf 0) l e (fun _ => some (0, 1)) false _ _)) hG hl (.inl hg)
    (.more (.notPlaced h0 h1 h2 h3)) (fun _ _ => .allocSFail _ _ _ _ _ _ _ _ (Hw.refuses_none hG.calm.pool)) (fun _ =>
        ?_)
    (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (fun _ => ⟨rfl, rfl, rfl⟩) fun r hr hn hk => ?_
  · show [Exchange.room ((a.ctl d).reg (ρ q)) false] = _
    rw [hq]
  · have he : r ≠ l := fun he => hn (if_pos he)
    refine ⟨fun h' => hn ((if_neg he).trans h'), key_beside he hk, ?_⟩
    show upd (a.ctl d).cap (ρ l) _ (ρ r) = _
    rw [upd, if_neg fun h => he (hG.ok.names.inj r hr l hgw h)]

/-- *free g*: a room ends, or the place of a lock. -/
theorem At.drops {g : Nat} {ws : List Nat} {N' : List (Nat × Nat)} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.free g) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.free g)) (hg : ¬ G.AtGate X d) (h0 : R.arr g = some ws)
    (h1 : ∀ r ∈ N, r.1 ≠ ((a.ctl d).cap (ρ g)).loc → r ∈ N') :
    Comes code decl hw a d [] [(1, 1)] [] (Lands G code decl hw ρ t W P w X L σ d []
        ⟨R.setArr g none, B, N', k, K, false⟩) := by
  refine (h.scene.line (ev := []) (r := fun e => some (.free d _ e _)) hG h.started h.here (.free h0) hl
    (fun _ _ => .free _) (fun _ => rfl) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl) (gate_off (.inl hg))
    fun e rd b hb hc hs => ⟨fun r hr hn hk => ?_, ?_⟩).mono fun b hb => ⟨hb.1,
      h.heard.more hb.2.1 fun c l => hb.2.2.elim fun _ hx => (congrFun (congrFun hx c) l).trans (h.heard.calm c l)⟩
  · have he : r ≠ g := fun he => hn (if_pos he)
    exact h.here.base r hr (fun h' => hn ((if_neg he).trans h')) (key_beside he hk)
  · rw [hb]
    exact AllRoomed.less (P := P) (L := L) (d := d) (e := e) (sh := joinLabel (joinLabel (cellLabel a.ref
      ((a.ctl d).cap (ρ g))) ((a.ctl d).capLab (ρ g))) ((a.ctl d).atJoin code).ctlLab)
      (v := ⟨R.setArr g none, B, N', k, K, false⟩) h.scene.cells rfl
      (by rw [h.line]; exact h1)

/-- *allocL l s q*: context 0 makes the place of lock `l`, which it holds, where no live cell is. -/
theorem At.puts {l s q : Nat} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more x on) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.more x on)) (hx : x = .allocL l s q 0 0 l) (hg : ¬ G.AtGate X d)
    (h0 : l ≠ 0) (h1 : R.num q = 1) (h2 : R.mine l ≠ none) (h3 : R.key l = false)
    (h4 : ∀ b y, a.ref.cells b = some y → y.state ≠ .freed → b + y.size ≤ P l ∨ P l + 1 ≤ b)
    (h5' : 1 % hw.pageWords = 0 → P l % hw.pageWords = 0) (h6' : P l + 1 ≤ 2 ^ 64) :
    Comes code decl hw a d []
      [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair 1 (Nat.pair l (slotCode (List.replicate 1 true))))))] [.room 1 true]
      (Lands G code decl hw ρ t W P w X L σ d [.room 1 true]
        ⟨{ R.setArr l (some [0]) with key := upd R.key l true }.set s 1, B, N, k, K, false⟩) := by
  subst hx
  have hd : d = 0 := hl.2.2
  have hq := (h.num (.tail _ (.tail _ (.head _)))).trans h1
  have hlw : l ∈ W := h.here.lies.atom.2.1 l (.head _)
  refine (h.scene.line (ev := [.room 1 true]) (B' := B) (N' := N) (r := fun e => some (.alloc d (P l)
    ((a.ctl d).reg (ρ q)) 0 (kindOf 0) l e (fun _ => some (0, 1)) false _)) hG
    h.started h.here (.more (.placed h0 h1 h2 h3)) hl (fun e tl =>
    .allocS (ρ l) (ρ s) (ρ q) 0 0 l (fun _ => some (0, 1)) false (P l)
      (by show 0 < (a.ctl d).reg (ρ q); rw [hq]; exact Nat.one_pos) (fun _ h5 => ?_) (fun e y hy hn => ?_)
      (fun y hy => h.scene.fresh Nat.one_ne_zero h4 hy)
      (by show _ + (a.ctl d).reg (ρ q) ≤ _; rw [hq]; exact h6')
      (fun _ _ h' => by rw [h.here.carries.world.durable] at h'; cases h')
      (Hw.inPool_none hG.calm.pool)) (fun _ => ?_) (fun _ => ?_)
      (gate_off (.inl hg)) fun e rd b hb hc hs => ⟨fun r hr hn hk => ?_, ?_⟩).mono fun b hb => ⟨hb.1,
      h.heard.more hb.2.1 fun c l => hb.2.2.elim fun _ hx => (congrFun (congrFun hx c) l).trans (h.heard.calm c l)⟩
  · have h6 : (a.ctl d).reg (ρ q) % hw.pageWords = 0 := h5
    rw [hq] at h6
    exact h5' h6
  · show e + y.size ≤ P l ∨ P l + (a.ctl d).reg (ρ q) ≤ e
    rw [hq]
    exact h4 _ _ hy hn
  · show [Exchange.room ((a.ctl d).reg (ρ q)) true] = _
    rw [hq]
  · rw [hq]
    exact told_room
  · have he : r ≠ l := fun he => by
      have : upd R.key l true r = false := hk
      rw [upd, if_pos he] at this
      cases this
    show (upd (a.ctl d).cap (ρ l) _ (ρ r)).loc = _
    rw [upd, if_neg fun h => he (hG.ok.names.inj r hr l hlw h)]
    exact h.here.base r hr (fun h' => hn ((if_neg he).trans h')) ((if_neg he).symm.trans hk)
  · have h3 := AllRoomed.made (d := d) (c := P l) (n := 1) (pu := l) (e := e) (kd := kindOf 0) (ly := fun _ =>
      some (0, 1)) (ex := false) (sh := joinLabel ((a.ctl d).lab (ρ q)) ((a.ctl d).atJoin code).ctlLab)
      (v := ⟨{ R.setArr l (some [0]) with key := upd R.key l true }.set s 1, B, N, k, K, false⟩)
      (P := P) (L := L) h.scene.cells h.started rfl (fun r hr => by rw [h.line] at hr; exact hr)
      (.inr ⟨h0, hd, rfl⟩)
    rw [hb, hq]
    exact h3
/-- A lock whose place its maker does not name has none. -/
theorem At.unplaced {l s q : Nat} (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more x on) k, K, false⟩ a)
    (hx : x = .allocL l s q 0 0 l) (hl : Lawful decl .many d (G.room d) R (.more x on)) (h3 : R.key l = false) :
    ∀ b y, ¬ LockPlace a.ref l b y := by
  subst hx
  exact (h.here.carries.locks rfl).none hl.2.2 l h3

/-- Another address for a lock without a place. -/
theorem Scene.repin {l : Nat} (h : Scene G code decl hw ρ t W P w X L σ a) (hn : ∀ b y, ¬ LockPlace a.ref l b y)
    (c : Nat) : Scene G code decl hw ρ t W (upd P l c) w X L σ a := by
  refine ⟨h.crew, h.alive, h.init, h.first, h.here, h.over, fun b x hx hf => ?_, h.shows, h.asked⟩
  obtain ⟨h1, h2⟩ := h.cells b x hx hf
  refine ⟨h1, h2.imp_left fun ⟨m, k1, k2⟩ => ⟨m, k1, k2.trans (if_neg fun he => ?_).symm⟩⟩
  exact hn b x (he ▸ ⟨hx, h1, k1⟩)

/-- *allocL l s q*: context 0 makes the place of lock `l`, which it holds and which has none, beyond all rooms. -/
theorem At.places {l s q : Nat} (hG : G.Ok code decl hw ρ t W) (hP : Far W P) (hpw : hw.pageWords = 512)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more x on) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.more x on)) (hx : x = .allocL l s q 0 0 l) (hg : ¬ G.AtGate X d)
    (h0 : l ≠ 0) (h1 : R.num q = 1) (h2 : R.mine l ≠ none) (h3 : R.key l = false)
    (h4 : ∀ e, a.ref.started e = true → (L e).over = false → ∀ r ∈ (L e).rooms, r.1 + r.2 ≤ mapWords) :
    Comes code decl hw a d []
      [(0, Nat.pair 0 (Nat.pair 0 (Nat.pair 1 (Nat.pair l (slotCode (List.replicate 1 true))))))] [.room 1 true]
      (Lands G code decl hw ρ t W P w X L σ d [.room 1 true]
        ⟨{ R.setArr l (some [0]) with key := upd R.key l true }.set s 1, B, N, k, K, false⟩) := by
  -- the lock has no place yet
  have hno : ∀ b y, ¬ LockPlace a.ref l b y := h.unplaced hx hl h3
  have hlw : l ∈ W := h.here.lies.atom.2.1 l (by subst hx; exact .head _)
  have far : ∀ {b y}, a.ref.cells b = some y → y.state ≠ .freed → b + y.size ≤ P l ∨ P l + 1 ≤ b :=
      fun {b y} hy hn => by
    obtain ⟨hlive, ⟨m, h5, h6⟩ | ⟨h5, h6, _, h7, h8⟩⟩ := h.scene.cells _ _ hy hn
    · have h7 : LockPlace a.ref m b y := ⟨hy, hlive, h5⟩
      have hne : b ≠ P l := fun he => hno b y (by rwa [hP.own m l (h6.symm.trans he)] at h7)
      rw [(h.here.carries.world.small m b y h7).1]
      exact Nat.lt_or_gt_of_ne hne
    · exact .inl (Nat.le_trans (h4 _ h5 h6 _ h8) (hP.beyond l))
  refine h.puts hG hl hx hg h0 h1 h2 h3 (fun _ _ => far) (fun h5 => ?_) (hP.inside l hlw)
  rw [hpw] at h5
  cases h5

end Gabbro.Core.Lang.M0a.OnS.ByA
