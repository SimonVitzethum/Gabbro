module

public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Stage

/-
  A context takes a free lock on machine A, at the gate too, and gives it back (`Stage.takes`, `Stage.leaves`). It draws
  its turn right before it takes the lock, so no context waits between two lines, and the turn is served at once.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref

/-- Where nobody waits the next ticket is served. -/
theorem Queued.idle {ranks : Nat → Nat} {s : State} (h : Queued ranks s) (hc : ∀ c l, s.ticket c l = none) (l : Lock) :
    s.serving l = s.nextTicket l := by
  refine Nat.le_antisymm (h.order l).1 (Nat.not_lt.mp fun hl => ?_)
  obtain ⟨c, h1⟩ := h.waits l _ (Nat.le_refl _) hl
  rw [hc] at h1
  cases h1

namespace OnS.ByA

open Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {d : Ctx} {u : Mid} {R V : Regs} {B : Nat → Nat}
  {N : List (Nat × Nat)} {k : KCode} {K : List KCode} {l n : Nat} {v : Option Nat} {s s' : State}

theorem Late.found (h : Late s s') (c : Ctx) (l : Lock) : placeWord s' c l = placeWord s c l := by
  have h1 : lockOf s' = lockOf s := by
    funext b x
    exact lockOf_eq (by rw [h.creator])
  rw [placeWord, placeWord, h.held, h.cells, h.word, h1]

/-- *lock l n* of a free lock: the context draws its turn, and takes it; at the gate too. -/
theorem At.takes {on : (Extra.lock l n).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩ a)
    (hl : Lawful decl .many d (G.room d) R (.more (.lock l n) on)) (h1 : R.mine l = none)
    (h2 : ∀ k r, R.mine k = some r → r < n) (h3 : R.Finds l v) (h4 : a.ref.locks l = none)
    (h5 : placeWord a.ref d l = v) : Comes code decl hw a d [] [(4, Nat.pair l n)] [.lock l v]
      (Lands G code decl hw ρ t W P w X L σ d [.lock l v] ⟨R.took l n v, B, N, k, K, false⟩) := by
  obtain ⟨es, b, g1, k0, g2, g3, g4, g5, g6, g7, g8⟩ := h.draws hG
  have h6 : a.ref.serving l = a.ref.nextTicket l := h.scene.alive.elim fun _ hx => hx.queue.idle h.heard.calm l
  have h7 : b.ref.ticket d l = some (b.ref.serving l) := by
    rw [g8, g7, h6, upd, if_pos rfl, upd, if_pos rfl]
  have base : ∀ g ∈ W, (R.took l n v).arr g ≠ none → (R.took l n v).key g = false → ((b.ctl d).cap (ρ g)).loc = B g :=
    fun g hg hn hk => by
      refine g4.base g hg (fun h' => hn ?_) hk
      cases v with
      | none => exact h'
      | some v =>
        have hgl : g ≠ l := fun he => by
          have h8 : true = R.key l := h3.1
          rw [← he, show R.key g = false from hk] at h8
          cases h8
        exact (if_neg hgl).trans h'
  obtain ⟨es', c, k1, k9, k2, k3, k4, m, k5⟩ := g3.line (r := fun _ => some (.lockAcquire d l n)) (ex := [])
    (mk := [(4, Nat.pair l n)]) (ev := [.lock l v]) (B' := B) (N' := N) hG
    (by rw [g6.started]; exact h.started) g4 (.more (.lock h1 h2 h3)) hl
    (fun _ _ => .lock _ _ (by rw [g6.locks]; exact h4) h7)
    (fun _ => by
      show [Exchange.lock l (placeWord b.ref d l)] = _
      rw [g6.found, h5]) (fun _ => .plain rfl rfl rfl rfl (fun _ _ _ => rfl) rfl)
    (gate_off (.inr (List.cons_ne_nil _ _)))
    fun m rd c hc _ hs => ⟨base, g3.kept hs (by rw [hc]; rfl) (by rw [hc]; rfl) rfl (by rw [h.line])⟩
  refine ⟨es ++ es', c, reaches_trans g1 k1, by rw [List.length_append]; exact k0.trans k9, g2.append k2, k3,
    h.heard.more (k4.trans g5) fun c' l' => ?_⟩
  rw [k5]
  show upd b.ref.ticket d (upd (b.ref.ticket d) l none) c' l' = none
  rw [g8, upd]
  split
  · rw [upd]
    split
    · rfl
    · rename_i hx
      rw [upd, if_pos rfl, upd, if_neg hx]
      exact h.heard.calm _ _
  · rename_i hx
    rw [upd, if_neg hx]
    exact h.heard.calm _ _

/-- Where the gate is open, who waits there is at its first line with all it relies on. -/
theorem Stage.enters (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hg : G.AtGate X d) (hf : a.ref.locks 0 = none) :
    At G code decl hw ρ t W P w X L σ d (L d) a := by
  obtain ⟨see, hc⟩ := h.scene.crew
  have hm := hc.member d hs
  have h1 := hc.passes hG.ok hG.calm (fun e he => by
    obtain ⟨_, k1, k2, o, k3⟩ := hc.lined hG.ok hG.calm he
    exact ⟨_, o, k1, k2, k3⟩) hs hg hf
  refine ⟨h.scene, h.heard, hs, rfl, ?_⟩
  rw [h.scene.first d (.inr hg)]
  exact enter hG.ok hm h1 hs hc.world fun r => by
    rw [((hc.idle d (.inr hg)).2 hm).2]
    exact h.scene.init d hm r

/-- **A context takes a free lock**, and finds in its place what was last left there. -/
theorem Stage.takes {on : (Extra.lock l n).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩) (hd : (Extra.lock l n).Does R [.lock l v] V)
    (hf : a.ref.locks l = none) (hv : ∀ x y, σ.left l = some x → v = some y → x = y) :
    Comes code decl hw a d [] [(4, Nat.pair l n)] [.lock l v]
      (Stages G code decl hw ρ t W P w X L σ d [.lock l v] ⟨V, B, N, k, K, false⟩) := by
  have hL := h.lawful hG hs hl
  have A : At G code decl hw ρ t W P w X L σ d ⟨R, B, N, .atom (.more (.lock l n) on) k, K, false⟩ a := by
    by_cases hg : G.AtGate X d
    · obtain ⟨m, on', k', h1⟩ := hG.ok.gate d (h.member hs) hg.1
      have h2 := congrArg Mid.now ((h.scene.first d (.inr hg)).symm.trans hl)
      cases (h1.symm.trans h2 : _)
      exact hl ▸ h.enters hG hs hg hf
    · exact h.at_ hs hg hl rfl
  have hw' := A.here.carries.world
  cases hd with
  | lock h1 h2 h3 =>
    refine h.does hs hl (.more (.lock h1 h2 h3)) (A.takes hG hL h1 h2 h3 hf ?_)
    rcases (A.here.carries.locks rfl).finds hw' hL.2.2 with ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩
    · cases v with
      | none => cases (h3.1.trans g1 : false = true)
      | some y =>
        rw [g2, hv _ y ((take_shows (d := d) (n := n) h.scene.shows hw' hf).1.2 _ g2) rfl]
    · cases v with
      | none => exact g2
      | some y => cases (h3.1.trans g1 : true = false)

/-- A context gives a lock back; where it leaves nothing, what was left before stays told. -/
theorem Stage.unlocks {on : (Extra.unlock l).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom (.more (.unlock l) on) k, K, false⟩) (hd : (Extra.unlock l).Does R [.unlock l v] V) :
    Comes code decl hw a d [] [(5, l)] [.unlock l v]
      (Stages G code decl hw ρ t W P w X L σ d [.unlock l v] ⟨V, B, N, k, K, false⟩) := by
  have hL := h.lawful hG hs hl
  have hg : ¬ G.AtGate X d := h.off hG hs hl nofun
  have A := h.at_ hs hg hl rfl
  have hu := A.here.carries
  cases hd with
  | unlock h1 h2 =>
    refine h.does hs hl (.more (.unlock h1 h2)) (A.unlocks hG hL rfl hg h1 h2 ?_)
    rcases (hu.locks rfl).finds hu.world hL.2.2 with ⟨g1, g2, _⟩ | ⟨g1, g2, _⟩
    · cases v with
      | none => cases (g1.symm.trans h2 : true = false)
      | some y =>
        obtain ⟨hlw, _⟩ := (hu.locks rfl).key l g1
        obtain ⟨_, _, _, h4⟩ := hu.arr l hlw _ h2.2
        have h5 : a.ref.word ((a.ctl d).cap (ρ l)).loc = y := h4 0 y rfl
        rwa [h5] at g2
    · cases v with
      | some y => cases (g1.symm.trans h2.1 : false = true)
      | none => exact g2

/-- **A context gives a lock back** and leaves there what lies in its place; where it leaves nothing the lock has no
    place. -/
theorem Stage.leaves {on : (Extra.unlock l).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom (.more (.unlock l) on) k, K, false⟩) (hd : (Extra.unlock l).Does R [.unlock l v] V) :
    Comes code decl hw a d [] [(5, l)] [.unlock l v] (Stage G code decl hw ρ t W P w (upd X d (X d ++ [.unlock l v]))
      (upd L d ⟨V, B, N, k, K, false⟩) ⟨upd σ.holder l none, upd σ.left l v⟩) := by
  have hL := h.lawful hG hs hl
  have hg : ¬ G.AtGate X d := h.off hG hs hl nofun
  have A := h.at_ hs hg hl rfl
  have hu := A.here.carries
  cases v with
  | some y => exact h.unlocks hG hs hl hd
  | none =>
    cases hd with
    | unlock h1 h2 =>
      rcases (hu.locks rfl).finds hu.world hL.2.2 with ⟨g1, g2, _⟩ | ⟨g1, g2, g3⟩
      · cases (g1.symm.trans h2 : true = false)
      · -- what was left stands for no place
        have h' : Stage G code decl hw ρ t W P w X L ⟨σ.holder, upd σ.left l none⟩ a :=
          { h with
            scene := { h.scene with
              shows := ⟨h.scene.shows.holder, fun m b x hp hc => by
                have hm : m ≠ l := fun he => g3 b x (he ▸ hp)
                exact (if_neg hm).trans (h.scene.shows.left m b x hp hc)⟩ } }
        have hx := h'.does hs hl (.more (.unlock h1 h2)) ((h'.at_ hs hg hl rfl).unlocks hG hL rfl hg h1 h2 g2)
        have h3 : (⟨σ.holder, upd σ.left l none⟩ : Shelf).after ([Exchange.unlock l none].map (d, ·)) =
            ⟨upd σ.holder l none, upd σ.left l none⟩ := by
          show Shelf.mk _ (upd (upd σ.left l none) l (upd σ.left l none l)) = _
          rw [upd, if_pos rfl]
          congr 1
          funext m
          rw [upd]
          split
          · rename_i hm; rw [upd, if_pos hm]
          · rfl
        rwa [Stages, h3] at hx

end OnS.ByA

end Gabbro.Core.Lang.M0a
