module

public import Core.Lang.M0a.Proofs.Crew.Shelf
public import Core.Lang.M0a.Proofs.Crew.Step

/-
  The exchanges of all contexts in the order of the run: a context that takes a lock is shown the value last left in it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {v w x : CSys}
  {G H : List (Ctx × Exchange)} {c d : Ctx} {l : Nat} {T : Team} {mem : Ctx → Prop} {σ : Shelf}

/-- The exchanges of context `c` among all of them. -/
def ofCtx (c : Ctx) (G : List (Ctx × Exchange)) : List Exchange :=
  G.filterMap fun e => if e.1 = c then some e.2 else none

theorem ofCtx_append : ofCtx c (G ++ H) = ofCtx c G ++ ofCtx c H := List.filterMap_append

theorem ofCtx_own (c : Ctx) : ∀ tr : List Exchange, ofCtx c (tr.map (c, ·)) = tr
  | [] => rfl
  | e :: tr => by
    simp only [ofCtx, List.map_cons, List.filterMap_cons, if_true]
    exact congrArg (e :: ·) (ofCtx_own c tr)

theorem ofCtx_other (h : c ≠ d) : ∀ tr : List Exchange, ofCtx c (tr.map (d, ·)) = []
  | [] => rfl
  | e :: tr => by
    simp only [ofCtx, List.map_cons, List.filterMap_cons, if_neg h.symm]
    exact ofCtx_other h tr

/-- The exchanges of all contexts after some more of one. -/
theorem ofCtx_more (ev : List Exchange) :
    (fun c => ofCtx c (G ++ ev.map (d, ·))) = upd (fun c => ofCtx c G) d (ofCtx d G ++ ev) := by
  funext c
  rw [ofCtx_append, upd]
  split
  · rename_i hcd
    rw [hcd, ofCtx_own]
  · rename_i hcd
    rw [ofCtx_other hcd, List.append_nil]

/-- The value last left in a lock is that of the last exchange that left one, if there is one. -/
theorem Shelf.left_after {v : Nat} : ∀ {G : List (Ctx × Exchange)} {σ : Shelf}, (σ.after G).left l = some v →
    (σ.left l = some v ∧ ∀ c' v', (c', .unlock l (some v')) ∉ G) ∨
      ∃ G1 c G2, G = G1 ++ (c, .unlock l (some v)) :: G2 ∧ ∀ c' v', (c', .unlock l (some v')) ∉ G2
  | [], _, h => .inl ⟨h, fun _ _ => nofun⟩
  | (c, e) :: G, σ, h => by
    rcases left_after (G := G) h with ⟨h1, h2⟩ | ⟨G1, c', G2, h1, h2⟩
    · have next : σ.left l = some v → (∀ v', e ≠ .unlock l (some v')) →
          σ.left l = some v ∧ ∀ c' v', (c', .unlock l (some v')) ∉ (c, e) :: G := fun h3 h4 =>
        ⟨h3, fun c' v' hm => (List.mem_cons.mp hm).elim (fun he => h4 v' (by cases he; rfl)) (h2 c' v')⟩
      cases e with
      | unlock k o =>
        replace h1 : upd σ.left k (o.or (σ.left k)) l = some v := h1
        by_cases hk : l = k
        · subst hk
          rw [upd, if_pos rfl] at h1
          cases o with
          | none => exact .inl (next h1 fun _ => nofun)
          | some o =>
            cases h1
            exact .inr ⟨[], c, G, rfl, h2⟩
        · rw [upd, if_neg hk] at h1
          exact .inl (next h1 fun _ he => hk (by cases he; rfl))
      | _ => exact .inl (next h1 fun _ => nofun)
    · exact .inr ⟨(c, e) :: G1, c', G2, congrArg _ h1, h2⟩

/-- A lock shows the value that was last left in it. -/
theorem Shelf.Fits.shown {v : Nat} (h : Shelf.new.Fits (G ++ (c, .lock l (some v)) :: H)) : ∃ G1 d G2,
    G = G1 ++ (d, .unlock l (some v)) :: G2 ∧ ∀ c' v', (c', .unlock l (some v')) ∉ G2 :=
  (Shelf.left_after ((Shelf.fits_append.mp h).2.1.2 v rfl)).resolve_left nofun

/-- A lock is taken only while nobody holds it. -/
theorem Shelf.Fits.free {o : Option Nat} (h : Shelf.new.Fits (G ++ (c, .lock l o) :: H)) :
    (Shelf.new.after G).holder l = none :=
  (Shelf.fits_append.mp h).2.1.1

/-- A step that brings no context to another line exchanges nothing. -/
theorem seen_rest {e : Option CEv} (h : CStep code decl hw v e x) (hp : ∀ c, (x.ctl c).pc = (v.ctl c).pc) :
    seenAll code v e = [] := by
  cases h with
  | @act c i r l _ _ _ _ h5 h6 =>
    have h1 : l.pc = (v.ctl c).pc := (congrArg Ctl.pc (if_pos rfl)).symm.trans (hp c)
    rw [seenAll, h5]
    have h2 : shown v.ref (v.ctl c) r i c = [] := by
      generalize v.ref.clockTicks hw.isolated c = tl at h6
      cases h6 <;> first | rfl | exact absurd h1 (Nat.succ_ne_self _)
    exact congrArg _ h2
  | _ => rfl

/-- Every step but a crash adds exchanges that fit. -/
theorem Crew.shelf_step {see : Ctx → List Nat} (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw)
    (h : Crew T mem code decl hw w v (ofCtx · G) see) (hf : σ.Fits G) (hs : (σ.after G).Shows v.ref) {e : Option CEv}
    (h1 : CStep code decl hw v e x) (hn : ¬ Crash e) :
    Crew T mem code decl hw w x (ofCtx · (G ++ seenAll code v e)) (knownAfter see (CEv.emit e)) ∧
      σ.Fits (G ++ seenAll code v e) ∧ (σ.after (G ++ seenAll code v e)).Shows x.ref := by
  obtain ⟨tr', h2, ⟨rfl, h3, h4, h5⟩ | ⟨d, i, ev, h3, h4, h5, h6, rfl, _, _, _, _, _, _, rfl, he⟩⟩ := h.step hT hc h1 hn
  · rw [seen_rest h1 h5, List.append_nil]
    exact ⟨h2, hf, hs.rest h.world h2.world h3 h4⟩
  · rw [show seenAll code v _ = ev.map (d, ·) by rw [seenAll, h5, he]; rfl]
    refine ⟨?_, ?_⟩
    · rw [ofCtx_more]
      exact h2
    · rw [Shelf.fits_append, Shelf.after_append]
      obtain ⟨hm, hnew, hst⟩ := h.stand_act hT hc h3 h5 h6
      rcases hst with ⟨g1, _⟩ | ⟨S, hu, ⟨⟨j, g1, g2⟩, _⟩ | ⟨a, g1, g2⟩⟩
      · rw [h4] at g1
        cases g1
      · rw [h5] at g1
        cases g1
        have h7 : ev = [] := by
          obtain ⟨e', tl, r, rd, k1, _, rfl, _⟩ := h6
          generalize x.ctl d = m at k1
          cases k1 <;> first | rfl | exact g2.elim
        subst h7
        exact ⟨⟨hf, trivial⟩, silent_shows g2 h6 hs⟩
      · rw [h5] at g2
        cases g2
        have hl := hT.lawful d hm hnew g1
        obtain ⟨k1, k2⟩ := line_shows hc (fun r hr => hT.regs d hm r (g1.regs r hr)) hu.1 hl.1.1 h6 hs
        exact ⟨⟨hf, k1⟩, k2⟩

/-- Every run of a team from its start on: the exchanges of all contexts in one order, in which every lock shows what
    was last left. -/
theorem Crew.shelf (hT : T.Ok mem code decl ρ t W) (hc : Calm decl hw) {es : List (Option CEv)}
    (hr : ReachesBy (CStep code decl hw) v es x) : ∀ {G see}, Crew T mem code decl hw w v (ofCtx · G) see →
    σ.Fits G → (σ.after G).Shows v.ref → (∀ e ∈ es, ¬ Crash e) →
    ∃ H see', Crew T mem code decl hw w x (ofCtx · (G ++ H)) see' ∧ σ.Fits (G ++ H) ∧
      (σ.after (G ++ H)).Shows x.ref := by
  induction hr with
  | refl => exact fun h hf hs _ => ⟨[], _, by rw [List.append_nil]; exact ⟨h, hf, hs⟩⟩
  | cons e hs _ ih =>
    intro G see h hf hsh hn
    obtain ⟨h1, h2, h3⟩ := h.shelf_step hT hc hf hsh hs (hn e List.mem_cons_self)
    obtain ⟨H', see', h4⟩ := ih h1 h2 h3 fun e he => hn e (List.mem_cons_of_mem _ he)
    exact ⟨_ ++ H', see', by rw [← List.append_assoc]; exact h4⟩

/-- At a start of a program no lock is held and nothing was left. -/
theorem Shelf.Shows.start {s : State} (h : ∀ l, s.locks l = none) (h1 : ∀ l b x, ¬ LockPlace s l b x) :
    Shelf.new.Shows s := ⟨fun l => by rw [h]; rfl, fun l b x hp => absurd hp (h1 l b x)⟩

end Gabbro.Core.Lang.M0a
