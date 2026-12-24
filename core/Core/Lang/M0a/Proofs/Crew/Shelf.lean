module

public import Core.Lang.M0a.Proofs.Crew.Aside

/-
  What the contexts exchange with the locks, all of them in the order of the run: a lock is taken while nobody holds it,
  given back by who holds it, and shows the value that was last left in its place.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Who holds each lock, and the value last left in its place. -/
structure Shelf where
  holder : Nat → Option Ctx
  left : Nat → Option Nat

/-- No lock is held, and nothing was left. -/
def Shelf.new : Shelf := ⟨fun _ => none, fun _ => none⟩

/-- The exchange `e` of context `c`. A context without the place of the lock leaves nothing: what was there stays. -/
def Shelf.put (σ : Shelf) (c : Ctx) : Exchange → Shelf
  | .lock l _ => ⟨upd σ.holder l (some c), σ.left⟩
  | .unlock l w => ⟨upd σ.holder l none, upd σ.left l (w.or (σ.left l))⟩
  | _ => σ

/-- The exchange fits: the lock is free and shows what was last left, or it is given back by who holds it. -/
def Shelf.Fit (σ : Shelf) (c : Ctx) : Exchange → Prop
  | .lock l w => σ.holder l = none ∧ ∀ v ∈ w, σ.left l = some v
  | .unlock l _ => σ.holder l = some c
  | _ => True

def Shelf.after : Shelf → List (Ctx × Exchange) → Shelf
  | σ, [] => σ
  | σ, e :: G => (σ.put e.1 e.2).after G

def Shelf.Fits : Shelf → List (Ctx × Exchange) → Prop
  | _, [] => True
  | σ, e :: G => σ.Fit e.1 e.2 ∧ (σ.put e.1 e.2).Fits G

theorem Shelf.after_append : ∀ {σ : Shelf} {G H : List (Ctx × Exchange)}, σ.after (G ++ H) = (σ.after G).after H
  | _, [], _ => rfl
  | _, _ :: G, _ => after_append (G := G)

theorem Shelf.fits_append : ∀ {σ : Shelf} {G H : List (Ctx × Exchange)},
    σ.Fits (G ++ H) ↔ σ.Fits G ∧ (σ.after G).Fits H
  | _, [], _ => ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | _, _ :: G, _ => (and_congr_right fun _ => fits_append (G := G)).trans and_assoc.symm

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {s s' : State} {σ : Shelf} {tr : List Exchange} {M : Nat} {c d : Ctx} {l b pw : Nat} {x : Ref.Cell}

/-- Who holds lock `l`, if anybody, still runs and has no handle of the place at `b`: nobody can write there. -/
def Closed (s : State) (l : Lock) (b : Loc) : Prop :=
  ∀ c r, s.locks l = some (c, r) → s.ended c = false ∧ ∀ cap ∈ s.held c, cap.loc ≠ b

/-- The state agrees with the exchanges: the holders are the same, and in the place of a lock lies what was last left,
    until its holder writes there. -/
structure Shelf.Shows (σ : Shelf) (s : State) : Prop where
  holder : ∀ l, σ.holder l = (s.locks l).map Prod.fst
  left : ∀ l b x, LockPlace s l b x → Closed s l b → σ.left l = some (s.word b)

theorem Closed.free (h : s.locks l = none) : Closed s l b := fun c r h' => by rw [h] at h'; cases h'

/-- A step that takes and gives back no lock and writes nothing in a closed place. -/
theorem Shelf.Shows.mono (h : σ.Shows s) (h1 : s'.locks = s.locks) (h2 : ∀ l b x, LockPlace s' l b x →
    Closed s' l b → LockPlace s l b x ∧ Closed s l b ∧ s'.word b = s.word b) : σ.Shows s' where
  holder l := by rw [h1]; exact h.holder l
  left l b x hp hc := by
    obtain ⟨h3, h4, h5⟩ := h2 l b x hp hc
    rw [h5]
    exact h.left l b x h3 h4

theorem Closed.back (h1 : s'.locks = s.locks) (h2 : ∀ c, s'.ended c = false → s.ended c = false)
    (h3 : ∀ c r, s.locks l = some (c, r) → ∀ cap ∈ s.held c, cap.loc = b → ∃ cap' ∈ s'.held c, cap'.loc = b)
    (h : Closed s' l b) : Closed s l b := fun c r hl => by
  obtain ⟨g1, g2⟩ := h c r (by rw [h1]; exact hl)
  refine ⟨h2 c g1, fun cap hc hb => ?_⟩
  obtain ⟨cap', g3, g4⟩ := h3 c r hl cap hc hb
  exact g2 cap' g3 g4

/-- A step that leaves cells, words, locks and ends, and only adds handles. -/
theorem Shelf.Shows.same (h : σ.Shows s) (h1 : s'.cells = s.cells) (h2 : s'.creator = s.creator)
    (h3 : s'.word = s.word) (h4 : s'.locks = s.locks) (h5 : s'.ended = s.ended)
    (h6 : ∀ c, ∀ cap ∈ s.held c, cap ∈ s'.held c) : σ.Shows s' :=
  h.mono h4 fun _ _ _ hp hc => ⟨(place_same h1 h2).mp hp, hc.back h4 (fun c => by rw [h5]; exact id)
    fun c _ _ cap hm hb => ⟨cap, h6 c cap hm, hb⟩, by rw [h3]⟩

/-- What only the outside and the hardware do. -/
theorem Shelf.Shows.rest (h : σ.Shows s) (hs : World decl pw s .many) (ht : World decl pw s' .many)
    (h1 : ∀ c, decl.outside c = false → Firm s s' c)
    (h2 : ∀ l b x, LockPlace s l b x → LockPlace s' l b x ∧ s'.word b = s.word b) : σ.Shows s' := by
  have h3 : s'.locks = s.locks := funext fun l => Option.ext fun ⟨c, r⟩ =>
    ⟨fun hl => ((h1 c (ht.guard l _ hl)).locks l r).mp hl, fun hl => ((h1 c (hs.guard l _ hl)).locks l r).mpr hl⟩
  refine h.mono h3 fun l b x hp hc => ?_
  have hp' := (h1 0 hs.main).none rfl l b x hp
  refine ⟨hp', fun c r hl => ?_, (h2 l b x hp').2⟩
  obtain ⟨g1, g2⟩ := hc c r (by rw [h3]; exact hl)
  have hf := h1 c (hs.guard l _ hl)
  exact ⟨hf.ended.symm.trans g1, fun cap hm => g2 cap (hf.held cap hm)⟩

theorem Shelf.Shows.tick (h : σ.Shows s) {e : Nat} {rd : Bool} (hs : s' = Step.apply s (.tick d e rd)) :
    σ.Shows s' := by
  rw [hs]
  exact h.same rfl rfl rfl rfl rfl fun _ _ => id

/-- Who may use the place of a lock holds the lock. -/
theorem LockPlace.taken {y : Ref.Cell} (h : LockPlace s l b x) (hm : Mine s b y (.ctx d)) :
    ∃ r, s.locks l = some (d, r) := by
  cases h.1.symm.trans hm.1
  cases hl : s.locks l with
  | none => exact nomatch hm.2.2.symm.trans (owner_free h.2.2 hl)
  | some o =>
    obtain ⟨c, r⟩ := o
    cases hm.2.2.symm.trans (owner_held h.2.2 hl)
    exact ⟨r, rfl⟩

theorem alloc_shows {n lb pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : σ.Shows s) (hw : World decl pw s .many)
    (h1 : ∀ d cell, s.cells d = some cell → cell.state ≠ .freed → d + cell.size ≤ b ∨ b + n ≤ d)
    (h2 : pu ≠ 0 → ∃ r, s.locks pu = some (d, r)) :
    σ.Shows (Step.apply s (.alloc d b n lb kd pu e ly ex sh)) := by
  refine h.mono rfl fun l b' y hp hcl => ?_
  rcases place_new hp with ⟨rfl, _, rfl, h0, _⟩ | ⟨_, hp'⟩
  · obtain ⟨r, hr⟩ := h2 h0
    refine absurd rfl ((hcl d r hr).2 ⟨b', (s.cells b').elim 0 fun cell => cell.gen + 1, true⟩ ?_)
    show _ ∈ upd s.held d _ d
    rw [upd, if_pos rfl]
    exact .head _
  · refine ⟨hp', Closed.back (s := s) ?_ ?_ (fun c r _ cap hm hb => ⟨cap, ?_, hb⟩) hcl, if_neg fun ⟨_, h3, h4⟩ => ?_⟩
    · rfl
    · exact fun _ => id
    · show _ ∈ upd s.held d _ c
      rw [upd]
      split
      · rename_i hd
        exact .tail _ (hd ▸ hm)
      · exact hm
    · have h5 := (hw.small _ _ _ hp').1
      rcases h1 b' y hp'.1 (live_ne hp'.2.1) with h6 | h6
      · rw [h5] at h6
        exact absurd h3 (Nat.not_le.mpr h6)
      · exact absurd h4 (Nat.not_lt.mpr h6)

theorem free_shows {e : Nat} {sh : Label} {cap : Cap} (h : σ.Shows s) (hm : Mine s cap.loc x (.ctx d)) :
    σ.Shows (Step.apply s (.free d cap e sh)) := by
  refine h.mono rfl fun l b y hp hcl => ?_
  have hb : b ≠ cap.loc := fun hb => by
    have := hp.1
    rw [hb] at this
    replace this : upd s.cells cap.loc _ cap.loc = some y := this
    rw [upd, if_pos rfl, hm.1] at this
    cases this
    exact nomatch hp.2.1
  refine ⟨⟨(if_neg hb).symm.trans hp.1, hp.2⟩, Closed.back (s := s) ?_ ?_
    (fun c r _ cap' hm hb' => ⟨cap', ?_, hb'⟩) hcl, rfl⟩
  · rfl
  · exact fun _ => id
  show _ ∈ upd s.held d _ c
  rw [upd]
  split
  · rename_i hd
    refine List.mem_filter.mpr ⟨hd ▸ hm, decide_eq_true_iff.mpr fun he => hb ?_⟩
    rw [← hb', he]
  · exact hm

theorem take_shows {n : Nat} (h : σ.Shows s) (hw : World decl pw s .many) (h1 : s.locks l = none) :
    σ.Fit d (.lock l (placeWord s d l)) ∧
      (σ.put d (.lock l (placeWord s d l))).Shows (Step.apply s (.lockAcquire d l n)) := by
  refine ⟨⟨by rw [h.holder, h1]; rfl, fun v hv => ?_⟩, fun k => ?_, fun k b x hp hcl => ?_⟩
  · by_cases hc : ∀ cap ∈ s.held d, ∀ x, ¬ LockPlace s l cap.loc x
    · rw [placeWord_unheld hc] at hv
      cases hv
    · obtain ⟨cap, hc⟩ := Classical.not_forall.mp hc
      obtain ⟨hm, hc⟩ := Classical.not_imp.mp hc
      obtain ⟨x, hc⟩ := Classical.not_forall.mp hc
      have hp := Classical.not_not.mp hc
      rw [placeWord_some hw hm hp] at hv
      cases hv
      exact h.left l _ x hp (.free h1)
  · show upd σ.holder l (some d) k = (upd s.locks l (some (d, n)) k).map Prod.fst
    rw [upd, upd]
    split
    · rfl
    · exact h.holder k
  · refine h.left k b x hp fun c r hl => hcl c r ((if_neg fun hk => ?_).trans hl)
    rw [hk, h1] at hl
    cases hl

theorem give_shows {n : Nat} (h : σ.Shows s) (hw : World decl pw s .many) (h1 : s.locks l = some (d, n))
    (he : s.ended d = false) : σ.Fit d (.unlock l (placeWord s d l)) ∧
      (σ.put d (.unlock l (placeWord s d l))).Shows (Step.apply s (.lockRelease d l)) := by
  have ho : ∀ k, k ≠ l → (Step.apply s (.lockRelease d l)).locks k = s.locks k := fun k hk => if_neg fun h => hk h.1
  refine ⟨by rw [Shelf.Fit, h.holder, h1]; rfl, fun k => ?_, fun k b x hp hcl => ?_⟩
  · show upd σ.holder l none k = _
    by_cases hk : k = l
    · rw [hk, give_locks h1, upd, if_pos rfl]
      rfl
    · rw [ho k hk, upd, if_neg hk]
      exact h.holder k
  · show upd σ.left l _ k = some (s.word b)
    have hp : LockPlace s k b x := hp
    by_cases hk : k = l
    · subst hk
      rw [upd, if_pos rfl]
      by_cases hc : ∀ cap ∈ s.held d, ∀ x, ¬ LockPlace s k cap.loc x
      · rw [placeWord_unheld hc]
        refine h.left k b x hp fun c r hl => ?_
        cases h1.symm.trans hl
        exact ⟨he, fun cap hm hb => hc cap hm x (hb ▸ hp)⟩
      · obtain ⟨cap, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hm, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨y, hc⟩ := Classical.not_forall.mp hc
        have hp' := Classical.not_not.mp hc
        rw [placeWord_some hw hm hp', hw.single k _ _ _ _ hp hp']
        rfl
    · rw [upd, if_neg hk]
      exact h.left k b x hp fun c r hl => hcl c r ((ho k hk).trans hl)

/-- An instruction that computes. -/
theorem silent_shows {i : Instr} (hq : Silent i) (h : Acts code hw u i tr v d) (hs : σ.Shows u.ref) :
    σ.Shows v.ref := by
  obtain ⟨e, tl, r, rd, h1, h2, _⟩ := h
  generalize v.ctl d = l at h1
  have h0 : r = none := by
    cases h1 <;> first | rfl | exact hq.elim
  subst h0
  exact hs.tick h2

/-- The instruction of a line that breaks no guarantee fits, and what it leaves agrees with its exchanges. -/
theorem line_shows {a : Atom} (hc : Calm decl hw) (hr : ∀ r ∈ a.writes ++ a.reads, r ∈ W)
    (hu : Carries decl hw ρ W R u d .many) (hb : ¬ a.Breaks R) (h : Acts code hw u (a.instr ρ) tr v d)
    (hs : σ.Shows u.ref) : σ.Fits (tr.map (d, ·)) ∧ (σ.after (tr.map (d, ·))).Shows v.ref := by
  obtain ⟨e, tl, r, rd, h1, h2, h3, hnw⟩ := h
  subst h3
  refine And.imp_right (fun h => Shelf.Shows.tick h h2) ?_
  generalize v.ctl d = l at h1
  have fresh : hw.zeroesFresh ≠ false := by rw [hc.zeroes]; exact nofun
  cases a with
  | load x a i =>
    cases h1
    exact ⟨trivial, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
  | store a i w =>
    obtain ⟨ws, hb⟩ := Classical.not_forall.mp hb
    obtain ⟨hws, hb⟩ := Classical.not_imp.mp hb
    have hlt := Nat.not_le.mp hb
    have hf := hu.arr a (hr _ (.head _)) ws hws
    have hadd := hf.addr hu.world hlt
    have hg := hu.grip a (hr _ (.head _)) (by rw [hws]; exact nofun)
    obtain ⟨x, hm, hsize, _⟩ := hf
    have h4 : ((u.ctl d).atJoin code).addr (ρ a) (ρ i) = ((u.ctl d).cap (ρ a)).loc + R.num i := by
      rw [show ((u.ctl d).atJoin code).addr (ρ a) (ρ i) = wrapLoc (((u.ctl d).cap (ρ a)).loc + (u.ctl d).reg (ρ i))
        from rfl, hu.num i (hr _ (.tail _ (.head _))), hadd]
    cases h1
    refine ⟨trivial, hs.mono rfl fun l b y hp hcl => ?_⟩
    have hp : LockPlace u.ref l b y := hp
    refine ⟨hp, hcl, if_neg fun he => ?_⟩
    replace he : b = ((u.ctl d).atJoin code).addr (ρ a) (ρ i) := he
    rw [h4] at he
    by_cases hbl : b = ((u.ctl d).cap (ρ a)).loc
    · subst hbl
      obtain ⟨r, hl⟩ := hp.taken hm
      exact (hcl d r hl).2 _ hg.held rfl
    · rcases hu.world.apart _ _ _ _ hp.1 hm.1 (live_ne hp.2.1) (live_ne hm.2.1) hbl with h | h
      · exact hbl (Nat.le_antisymm (Nat.le_trans (Nat.le_add_right _ _) h) (he ▸ Nat.le_add_right _ _))
      · rw [he, hsize] at h
        exact absurd hlt (Nat.not_lt.mpr (Nat.le_of_add_le_add_left h))
  | allocS a s w =>
    cases h1 with
    | allocS _ _ _ _ _ _ _ _ base g1 g2 g3 g4 g5 g6 =>
      exact ⟨⟨trivial, trivial⟩, alloc_shows (e := e) hs hu.world g3 (absurd rfl)⟩
    | allocSFail => exact ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
    | allocSFresh => exact absurd (by assumption) fresh
  | free a =>
    obtain ⟨ws, hws⟩ := Option.ne_none_iff_exists'.mp hb
    obtain ⟨x, hm, _⟩ := hu.arr a (hr _ (.head _)) ws hws
    cases h1
    exact ⟨trivial, free_shows (e := e) hs hm⟩
  | send | ask | take =>
    cases h1
    exact ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
  | present | payload | assert =>
    cases h1
    exact ⟨trivial, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
  | stop =>
    cases h1
    refine ⟨trivial, hs.mono rfl fun l b x hp hcl => ⟨hp, fun c r hl => ?_, rfl⟩⟩
    obtain ⟨g1, g2⟩ := hcl c r hl
    replace g1 : upd u.ref.ended d true c = false := g1
    replace g2 : ∀ cap ∈ upd u.ref.held d [] c, cap.loc ≠ b := g2
    have hcd : c ≠ d := fun hcd => by
      rw [upd, if_pos hcd] at g1
      cases g1
    rw [upd, if_neg hcd] at g1 g2
    exact ⟨g1, g2⟩
  | more x on =>
    cases x with
    | spawn =>
      cases h1 <;> exact ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
    | join | mark | require =>
      cases h1
      exact ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
    | pick =>
      cases h1
      exact ⟨trivial, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
    | grant l x =>
      obtain ⟨g1, g2⟩ := not_or.mp hb
      obtain ⟨g2, _⟩ := not_or.mp g2
      have hL := hu.locks rfl
      obtain ⟨_, z, hz, _⟩ := hL.opens (Bool.not_eq_false _ ▸ g1)
      cases h1
      refine ⟨⟨trivial, trivial⟩, hs.mono rfl fun k b y hp hcl => ?_⟩
      have hp : LockPlace u.ref k b y := hp
      refine ⟨hp, Closed.back (s := u.ref) ?_ ?_ (fun c r hl cap hm hb' => ⟨cap, ?_, hb'⟩) hcl, rfl⟩
      · rfl
      · exact fun _ => id
      · refine grant_keeps (a := none) hm fun hcd he => g2 fun h0 => ?_
        have he : cap = (u.ctl d).cap (ρ l) := he
        rw [← he, hb'] at hz
        have h2 := hz.1.symm.trans hp.1
        cases h2
        cases hz.2.2.symm.trans hp.2.2
        rw [hcd] at hl
        rw [(hL.mine _ r).mp hl] at h0
        cases h0
    | share l x =>
      cases h1
      refine ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun c cap hm => ?_⟩
      show _ ∈ upd u.ref.held _ _ c
      rw [upd]
      split
      · rename_i hd
        rw [State.given]
        split
        · exact .tail _ (hd ▸ hm)
        · exact List.mem_append_left _ (hd ▸ hm)
      · exact hm
    | lock l n =>
      cases h1 with
      | lockWait => exact absurd trivial hnw
      | lock _ _ g1 g2 =>
        obtain ⟨k1, k2⟩ := take_shows (d := d) (n := n) hs hu.world g1
        exact ⟨⟨k1, trivial⟩, k2⟩
    | unlock l =>
      cases h1
      obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp fun h => hb (.inl h)
      obtain ⟨k1, k2⟩ := give_shows hs hu.world (((hu.locks rfl).mine l n).mpr h0) hu.ended
      exact ⟨⟨k1, trivial⟩, k2⟩
    | allocL b s w l k p =>
      obtain ⟨g1, k⟩ := not_or.mp hb
      obtain ⟨g2, k⟩ := not_or.mp k
      obtain ⟨g3, k⟩ := not_or.mp k
      obtain ⟨g4, k⟩ := not_or.mp k
      obtain ⟨g5, k⟩ := not_or.mp k
      obtain ⟨g6, g7⟩ := not_or.mp k
      cases Classical.not_not.mp g1
      cases Classical.not_not.mp g2
      cases Classical.not_not.mp g3
      obtain ⟨n, h0⟩ := Option.ne_none_iff_exists'.mp g6
      cases h1 with
      | allocS _ _ _ _ _ _ _ _ base k1 k2 k3 k4 k5 k6 =>
        exact ⟨⟨trivial, trivial⟩, alloc_shows (e := e) hs hu.world k3 fun _ => ⟨n, ((hu.locks rfl).mine _ n).mpr h0⟩⟩
      | allocSFail => exact ⟨⟨trivial, trivial⟩, hs.same rfl rfl rfl rfl rfl fun _ _ => id⟩
      | allocSFresh => exact absurd (by assumption) fresh
    | _ => exact absurd trivial hb

end Gabbro.Core.Lang.M0a
