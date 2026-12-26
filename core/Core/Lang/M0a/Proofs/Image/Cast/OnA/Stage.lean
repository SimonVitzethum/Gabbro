module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Hushes
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Rooms
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Thin
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Turns

/-
  A step of the lines of one context, whichever it is, as a run of machine A (`Stage.go`), with what is told of the
  lines of each context (`Stage`): so a line of A breaks no guarantee, and a look finds nothing only where the context
  took no answer yet.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- What a deed of context `c` exchanges and marks. -/
def showsOf (c : Nat) : Option Deed → List Shown
  | some (.send l v) => [(c, true, l, l, v, [])]
  | some (.look q (some w)) => [(c, false, 0, q, w, [])]
  | _ => []
def marksOf : Option Deed → List (Nat × Nat)
  | some (.room _ n) => [roomMark n]
  | some (.drop _ _) => [(1, 1)]
  | some .held => [(7, 1)]
  | _ => []

namespace ByA

/-- A line looks only for an answer the context asked for and has not taken. -/
def _root_.Gabbro.Core.Lang.M0a.Rig.Once (G : Rig) : Prop := ∀ c ∈ G.crew, ∀ {t : List Exchange} {m p : Nat} {S : Regs},
  Spot (.begin (G.gifts c)) (G.tree c) t (.take m p) S → S.num p ∈ asksOf t ∧ S.num p ∉ Lang.M0a.answered [] t

/-- Where all contexts are, with what is told of the lines each has before it. -/
structure Stage (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (a : CSys) : Prop where
  scene : Scene G code decl hw ρ t W P w X L σ a
  heard : Heard X a
  told : ∀ c ∈ G.crew, (L c).over = false →
    Obeys (Spot (.begin (G.gifts c)) (G.tree c)) (L c).rest (X c) (L c).regs (L c).now

/-- After the exchanges `ev` context `d` is at `v`, and all others are where they were. -/
abbrev Stages (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (P : Nat → Nat)
    (w : CSys) (X : Ctx → List Exchange) (L : Ctx → Mid) (σ : Shelf) (d : Ctx) (ev : List Exchange) (v : Mid) :
    CSys → Prop := Stage G code decl hw ρ t W P w (upd X d (X d ++ ev)) (upd L d v) (σ.after (ev.map (d, ·)))

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat}
  {w a b : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid} {σ : Shelf} {c d : Ctx} {u v : Mid} {ev : List Exchange}
  {R V : Regs} {B : Nat → Nat} {N : List (Nat × Nat)} {s : Atom} {k : KCode} {K : List KCode} {e : Option Deed}
  {ev' : List Exchange}

/-- No lock is given back in the exchanges `ev`. -/
def Stays (ev : List Exchange) : Prop := ∀ l w, Exchange.unlock l w ∉ ev

theorem stays_nil : Stays [] := fun _ _ => List.not_mem_nil

theorem stays_one {e : Exchange} (h : ∀ l w, e ≠ .unlock l w) : Stays [e] := fun l w hx =>
  h l w (List.mem_singleton.mp hx).symm

theorem Stays.append (h : Stays ev) (h' : Stays ev') : Stays (ev ++ ev') := fun l w hx =>
  (List.mem_append.mp hx).elim (h l w) (h' l w)

theorem ex_stays (e : Option Deed) : Stays (exOf e) := by
  intro l w h
  cases e with
  | none => cases h
  | some e => cases e <;> cases h <;> rename_i h <;> cases h

/-- Where no lock is given back, what was left in the places stays the same. -/
theorem Stays.left : ∀ {ev : List Exchange} {σ : Shelf}, Stays ev → (σ.after (ev.map (d, ·))).left = σ.left
  | [], _, _ => rfl
  | e :: ev, σ, h => by
    refine (Stays.left (ev := ev) (σ := σ.put d e) fun l w hx => h l w (.tail _ hx)).trans ?_
    cases e with
    | unlock l w => exact absurd (.head _) (h l w)
    | _ => rfl

theorem Stage.lands (h : Stage G code decl hw ρ t W P w X L σ a) (hl : Lands G code decl hw ρ t W P w X L σ d ev v b)
    (ho : v.over = false → Obeys (Spot (.begin (G.gifts d)) (G.tree d)) v.rest (X d ++ ev) v.regs v.now) :
    Stages G code decl hw ρ t W P w X L σ d ev v b := by
  refine ⟨hl.1, hl.2, fun c hc hv => ?_⟩
  by_cases hcd : c = d
  · subst hcd
    rw [show upd L c v c = v from if_pos rfl] at hv ⊢
    rw [show upd X c (X c ++ ev) c = _ from if_pos rfl]
    exact ho hv
  · rw [show upd L d v c = L c from if_neg hcd] at hv ⊢
    rw [show upd X d (X d ++ ev) c = X c from if_neg hcd]
    exact h.told c hc hv

theorem Stage.member (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true) : d ∈ G.crew :=
  h.scene.crew.elim fun _ hc => hc.member d hs

theorem Stage.at_ (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true) (hg : ¬ G.AtGate X d)
    (hl : L d = u) (ho : u.over = false) : At G code decl hw ρ t W P w X L σ d u a :=
  ⟨h.scene, h.heard, hs, hl, hl ▸ h.scene.here d hs hg (hl ▸ ho)⟩

theorem Stage.spot (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom s k, K, false⟩) : Spot (.begin (G.gifts d)) (G.tree d) (X d) s R := by
  have := h.told d (h.member hs) (by rw [hl])
  rw [hl] at this
  exact this.here

theorem Stage.lawful (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hl : L d = ⟨R, B, N, .atom s k, K, false⟩) : Lawful decl .many d (G.room d) R s :=
  hG.ok.lawful d (h.member hs) (Regs.begin_new _) (h.spot hs hl)

/-- Who waits at the gate is at the line that takes it. -/
theorem Stage.off (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hl : L d = u) (hn : ∀ n on k, u.now ≠ .atom (.more (.lock 0 n) on) k) :
    ¬ G.AtGate X d := fun hg => by
  obtain ⟨n, on, k, h1⟩ := hG.ok.gate d (h.member hs) hg.1
  refine hn n on k ?_
  rw [← hl, h.scene.first d (.inr hg)]
  exact h1

/-- A step of the lines that does no deed, but a `stop`. -/
theorem Stage.quiet (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hl : L d = u) (hu : u.Step none v) (hv : v.over = false) :
    Comes code decl hw a d [] [] [] (Stages G code decl hw ρ t W P w X L σ d [] v) := by
  have ho := hu.source
  have hg : ¬ G.AtGate X d := h.off hG hs hl fun n on k hn => by cases hu <;> cases hn
  have ht := h.told d (h.member hs) (hl ▸ ho)
  rw [hl] at ht
  refine ((h.at_ hs hg hl ho).quiet hG hg (fun s k hn => ?_) hu hv).mono fun b hb => h.lands hb (hu.told ht)
  obtain ⟨R, B, N, n, K, o⟩ := u
  cases hn
  cases ho
  exact h.lawful hG hs hl

/-- *stop*. -/
theorem Stage.ends (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hl : L d = ⟨R, B, N, .atom .stop k, K, false⟩) :
    Comes code decl hw a d [] [] [] (Stages G code decl hw ρ t W P w X L σ d [] ⟨R, B, N, k, K, true⟩) := by
  have hg : ¬ G.AtGate X d := h.off hG hs hl nofun
  exact ((h.at_ hs hg hl rfl).ends hG (h.lawful hG hs hl) hg).mono fun b hb => h.lands hb nofun

/-- **A step of the lines of one context** is a run of A that shows what the step does. -/
theorem Stage.go (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true) (hl : L d = u) (hu : u.Step e v)
    (h1 : ∀ b n, e = some (.room b n) →
      ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, Off (b, n) r)
    (h2 : ∀ g k, u.now = .atom (.free g) k → u.regs.key g = false) :
    Comes code decl hw a d (showsOf d e) (marksOf e) (exOf e)
      (Stages G code decl hw ρ t W P w X L σ d (exOf e) v) := by
  have ho := hu.source
  have hg : ¬ G.AtGate X d := h.off hG hs hl fun n on k hn => by cases hu <;> cases hn
  have A := h.at_ hs hg hl ho
  have ht := h.told d (h.member hs) (hl ▸ ho)
  rw [hl] at ht
  have on : ∀ {ex mk}, Comes code decl hw a d ex mk (exOf e) (Lands G code decl hw ρ t W P w X L σ d (exOf e) v) →
      Comes code decl hw a d ex mk (exOf e) (Stages G code decl hw ρ t W P w X L σ d (exOf e) v) :=
    fun hc => hc.mono fun b hb => h.lands hb (hu.told ht)
  cases hv : v.over with
  | true =>
    cases hu <;> cases hv
    exact h.ends hG hs hl
  | false =>
    cases e with
    | none => exact h.quiet hG hs hl hu hv
    | some e =>
      refine on ?_
      cases hu with
      | room g1 _ g3 => exact A.room hG hP hpw (h.lawful hG hs hl) hg g1 (h1 _ _ rfl) g3
      | noRoom g1 => exact A.noRoom hG (h.lawful hG hs hl) hg g1
      | @drop R B N g k K ws g1 =>
        refine A.drops hG (h.lawful hG hs hl) hg g1 fun r hr hn => ?_
        have := A.here.base g (A.here.lies.atom.2.1 g (.head _)) (by rw [g1]; exact nofun) (h2 g k rfl)
        exact (List.mem_erase_of_ne fun he => hn (by rw [he, this])).mpr hr
      | send g1 => exact A.send hG (h.lawful hG hs hl) hg rfl g1
      | ask => exact A.ask hG (h.lawful hG hs hl) hg rfl
      | @take _ _ _ _ _ _ _ x g1 =>
        have := A.looks hG (h.lawful hG hs hl) hg g1 fun _ => (hO d (h.member hs) (h.spot hs hl)).2
        cases x <;> exact this
      | held g1 => exact A.held hG (h.lawful hG hs hl) hg rfl g1

/-- A line does its exchanges. -/
theorem Stage.does {ex : List Shown} {mk : List (Nat × Nat)}
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom s k, K, false⟩) (hd : s.Does R ev V) {B' : Nat → Nat}
    {N' : List (Nat × Nat)}
    (hc : Comes code decl hw a d ex mk ev (Lands G code decl hw ρ t W P w X L σ d ev ⟨V, B', N', k, K, false⟩)) :
    Comes code decl hw a d ex mk ev (Stages G code decl hw ρ t W P w X L σ d ev ⟨V, B', N', k, K, false⟩) := by
  have ht := h.told d (h.member hs) (by rw [hl])
  rw [hl] at ht
  exact hc.mono fun b hb => h.lands hb fun _ => ht.act hd

/-- *pick*, which has no instruction on S. -/
theorem Stage.picks {x i : Nat} {on : (Extra.pick x i).on = true} (hG : G.Ok code decl hw ρ t W)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = ⟨R, B, N, .atom (.more (.pick x i) on) k, K, false⟩) (hd : (Extra.pick x i).Does R ev V) :
    Comes code decl hw a d [] [] [] (Stages G code decl hw ρ t W P w X L σ d [] ⟨V, B, N, k, K, false⟩) := by
  have hg : ¬ G.AtGate X d := h.off hG hs hl fun _ _ _ => nofun
  cases hd with
  | pick g1 g2 g3 =>
    exact h.does hs hl (.more (.pick g1 g2 g3)) ((h.at_ hs hg hl rfl).picks hG (h.lawful hG hs hl) rfl hg g1 g2 g3)


/-- A mark that is a step of the lines. -/
theorem Stage.notes {I : Img} {p : Pt} {o : Gabbro.Core.S.SOp} {T : Gabbro.Core.S.Thread} (hG : G.Ok code decl hw ρ t W)
    (hP : Far W P) (hpw : hw.pageWords = 512) (h : Stage G code decl hw ρ t W P w X L σ a) (hs : a.ref.started d = true)
    (hl : L d = u) (hu : Notes I p u o v) (hp : p.reg = T.reg)
    (h1 : ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, r.1 + r.2 ≤ mapWords) :
    ∃ m ev, sMarkOf (o.read T) = some m ∧ startsOf ev = [] ∧ Stays ev ∧
      Comes code decl hw a d [] [m] ev (Stages G code decl hw ρ t W P w X L σ d ev v) := by
  have hg : ¬ G.AtGate X d := h.off hG hs hl fun n on k hn => by
    cases hu with
    | more _ hs => cases hs <;> cases hn
    | free => cases hn
  have A := h.at_ hs hg hl hu.keeps.1
  cases hu with
  | more hd hx =>
    have hL := h.lawful hG hs hl
    cases hx with
    | mark =>
      cases hd
      exact ⟨_, [.mark _], rfl, rfl, stays_one nofun, h.does hs hl (.more .mark) (A.marks hG hL rfl hg)⟩
    | require =>
      cases hd
      exact ⟨_, [.require _], rfl, rfl, stays_one nofun,
        h.does hs hl (.more .require) (A.requires hG hL rfl hg)⟩
    | share _ _ g3 =>
      cases hd with
      | share g4 =>
        refine ⟨_, [.hand _ _], ?_, rfl, stays_one nofun, h.does hs hl (.more (.share g4))
          (A.shares hG hL rfl hg g4)⟩
        rw [← g3, hp]
        rfl
    | grant _ _ g3 =>
      cases hd with
      | give g4 g5 g6 =>
        refine ⟨_, [.back _], ?_, rfl, stays_one nofun, h.does hs hl (.more (.give g4 g5 g6))
          (A.gives hG hL rfl hg g4 g5 g6)⟩
        rw [← g3, hp]
        rfl
    | place _ _ g3 =>
      cases hd with
      | placed g4 g5 g6 g7 =>
        exact ⟨_, [.room 1 true], room_read (k := 1) (by rw [← hp]; exact g3), rfl,
          stays_one nofun,
          h.does hs hl (.more (.placed g4 g5 g6 g7)) (A.places hG hP hpw hL rfl hg g4 g5 g6 g7 h1)⟩
  | @free R B N g c ws k K r g1 g2 g3 =>
    have hL := h.lawful hG hs hl
    exact ⟨_, [], rfl, rfl, stays_nil, h.does hs hl (.free g2) (A.drops hG hL hg g2 fun _ hr _ => hr)⟩

/-- The place of a lock gets no room. -/
theorem Stage.refuses {I : Img} (hG : G.Ok code decl hw ρ t W) (h : Stage G code decl hw ρ t W P w X L σ a)
    (hs : a.ref.started d = true) (hl : L d = u) (hu : Refuses I u v) :
    Comes code decl hw a d [] [] [.room 1 false] (Stages G code decl hw ρ t W P w X L σ d [.room 1 false] v) := by
  have hg : ¬ G.AtGate X d := h.off hG hs hl fun n on k hn => by cases hu; cases hn
  have A := h.at_ hs hg hl hu.keeps.1
  cases hu with
  | place _ hd =>
    cases hd with
    | notPlaced g4 g5 g6 g7 =>
      exact h.does hs hl (.more (.notPlaced g4 g5 g6 g7)) (A.placesNot hG (h.lawful hG hs hl) rfl hg g4 g5 g6 g7)

end ByA

end Gabbro.Core.Lang.M0a.OnS
