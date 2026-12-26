module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Place
public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Does

/-
  **Every run of the lines of all contexts is a run of machine S** (`Plays.played`): from each state in which the
  threads stand still where the script has them the run goes on by its next line, whichever context does it, and by a
  crash.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Refusing Reached)

/-- What the lines and the host are, for a script of these lines to be a run of machine S: `room` is the share of the
    memory of each context, `plan` says which start of a thread succeeds. -/
structure Ready (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (Q : Sites) (plan : Nat → Bool) (cs : List Nat)
    (room : Nat → Nat) (Law : Ctx → Regs → Atom → Prop) : Prop where
  going : S.Ledger.Going img os hw Q (Z.trail img os Q) Tale.ctx (Z.start 0)
  ok : Z.Ok img os hw Q
  still : ∀ c, ¬ (Z.img c).waits
  refusing : Refusing os
  plans : Plans os plan
  mem : ∀ c, Z.mem c → c ∈ cs
  size : (cs.map room).sum ≤ 2 ^ 38
  low : ∀ q ∈ os.loaded, q.1 + q.2 ≤ 2 ^ 42
  once : os.loaded.Nodup
  begins : ∀ c, ∃ gs, Z.regs c = Regs.begin gs
  law : ∀ c R a, Law c R a → InHand (room c) c a R ∧ ∀ g s w, a = .allocS g s w → (Z.img c).cell g = none

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {plan : Nat → Bool} {cs : List Nat}
  {room : Nat → Nat} {Law : Ctx → Regs → Atom → Prop} {cr : Bool} {T : List Bool} {E : List Shown}
  {K : Nat → List (Nat × Nat)} {X : Posture} {s : S.SState} {R W : Regs} {a : Atom} {ev : List Exchange} {m M c : Nat}
  {tr : S.STrace} {γ : Nat → Tale} {V : Nat → Sight} {B : Book} {r : S.GReg → Nat} {fl : S.Flags} {N : Nat}

/-- A new room is one there is room for. -/
theorem room_held (hd : a.Does R ev W) (h : InHand M c a R) (he : ev = [.room m true]) : RoomFor M R m := by
  subst he
  cases hd with
  | granted => exact h.1.2
  | more hd => cases hd with | placed _ h1 => exact h1 ▸ h.1.2

/-- Only a room larger than any host has is refused in silence. -/
theorem hush_room {B : Nat → Nat} {L : List (Nat × Nat)} {g s w : Nat} {k : KCode} {Ks : List KCode} {v : Mid}
    (h : Hush ⟨R, B, L, .atom (.allocS g s w) k, Ks, false⟩ v) : mapWords < R.num w := by
  cases h with
  | quiet h h1 =>
    cases h with
    | room => exact h1.elim
    | noRoom => exact h1

/-- At a start of the machine all threads stand still. -/
theorem Stands.dawn (G : Ready Z img os hw Q plan cs room Law) (h : S.Ledger.Fresh.Alone os Q V s r fl)
    (hγ : ∀ k, γ k = Z.start 0) (h1 : s.mapped = os.loaded) (h3 : S.exchangesAll img tr = E)
    (h4 : ∀ c, sMarksOf img tr c = K c) (h5 : begun s.hist = N) :
    Stands Z img os (Cast.dawn Z) (Cast.dawn Z).lines E K N tr γ V B s := by
  refine ⟨.dawn h hγ G.ok.main G.going.entry h1 G.once h3 h4 h5, fun j u hj => ?_⟩
  obtain ⟨rfl, _⟩ := h.only j u hj
  rw [hγ]
  exact ⟨eased_first _, fun _ l => .inl (by rw [h.meets.stand]; rfl)⟩

/-- **Machine S plays the script**, on the host whose plan says which starts succeed in it. -/
theorem Plays.played (G : Ready Z img os hw Q plan cs room Law) (hcr : cr = true → hw.crashes = true)
    (h : Plays Law cr (Cast.dawn Z) T E K X) : (∀ i b, T[i]? = some b → plan i = b) → ∃ tr R V D B s L,
      Reached tr img os hw Q (Z.trail img os Q) Tale.ctx R V D B s ∧
        Stands Z img os X L E K T.length tr R.tale V B s ∧ ∀ c ∈ cs, Handy (Z.img c) (room c) (L c) := by
  have first : ∀ c ∈ cs, Handy (Z.img c) (room c) ((Cast.dawn Z).lines c) := fun c _ => by
    obtain ⟨gs, h⟩ := G.begins c
    show Handy _ _ (Mid.first _ _)
    rw [h]
    exact .first
  have room_le : ∀ c ∈ cs, room c ≤ 2 ^ 38 := fun c hc =>
    (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hc)).trans G.size
  have live_mem : ∀ {tr γ V B s X L E K N c}, Mate Z img os tr γ V B s X L E K N → X.live c = true → c ∈ cs :=
    fun M hc => by
      obtain ⟨k, t, h1, h2⟩ := M.each _ hc
      exact G.mem _ (h2 ▸ (M.mem k t h1).1)
  induction h with
  | nil =>
    intro _
    obtain ⟨R, V, D, B, r, fl, h1, h2, h3⟩ := G.going.begun
    exact ⟨[], R, V, D, B, _, _, h1, .dawn G h3 h2 rfl rfl (fun _ => rfl) rfl, first⟩
  | @quiet T E K X c v _ hc hs hn ih =>
    intro hT
    obtain ⟨tr, R, V, D, B, s, L, h1, h2, h3⟩ := ih hT
    have al := h2.mate.alike c
    obtain ⟨w, h4, h5, h6, h7, h8⟩ := al.step hs hn
    refine ⟨tr, R, V, D, B, s, upd L c w, h1, h2.hush (X' := { X with lines := upd X.lines c v }) hc
      (.quiet h4 trivial) rfl rfl (fun d hd => if_neg hd) ?_ (h5.over.symm.trans h8), fun d hd => ?_⟩
    · show Alike (upd X.lines c v c) w
      rw [show upd X.lines c v c = v from if_pos rfl]
      exact h5
    · by_cases h9 : d = c
      · subst h9
        rw [show upd L d w d = w from if_pos rfl]
        exact (h3 d hd).quiet h4 fun a k h => hn a k (al.now.trans h)
      · rw [show upd L c w d = L d from if_neg h9]
        exact h3 d hd
  | @does T E K X c R V a k Ks ev _ hc hX hn hL hd hF ih =>
    intro hT
    obtain ⟨tr, T₁, V₁, D, B, s, L, h1, h2, h3⟩ := ih fun i b h =>
      hT i b ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1).trans h)
    have hcs := live_mem h2.mate hc
    have hu := Alike.bare (hX ▸ h2.mate.alike c)
    obtain ⟨g1, g2⟩ := G.law c R a hL
    have hand := h3 c hcs
    have old : ∀ {w : Mid}, Handy (Z.img c) (room c) w → ∀ d ∈ cs, Handy (Z.img d) (room d) (upd L c w d) :=
      fun {w} h d hd => by
        by_cases h9 : d = c
        · subst h9
          rw [show upd L d w d = w from if_pos rfl]
          exact h
        · rw [show upd L c w d = L d from if_neg h9]
          exact h3 d hd
    have small : ∀ g s w, a = .allocS g s w → ev = [.room (R.num w) true] → R.num w ≤ mapWords := fun g s w h h' =>
      Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) ((hand.words
        (.inr (hu ▸ room_held hd g1 h'))).1)) (room_le c hcs)) (Nat.le_of_ble_eq_true rfl)
    rcases hushed (B := (L c).base) (L := (L c).rooms) (k := k) (K := Ks) hd hn small with
      ⟨h4, h5, h6, h7, h8, h9, _⟩ | hs
    · refine ⟨tr, T₁, V₁, D, B, s, upd L c ⟨V, (L c).base, (L c).rooms, k, Ks, false⟩, h1, ?_, old ?_⟩
      · rw [h5, h6, h8, List.append_nil, List.append_nil, List.append_nil, show upd K c (K c) = K from
          funext fun x => by
            by_cases hx : x = c
            · subst hx; exact if_pos rfl
            · exact if_neg hx]
        refine h2.hush (X' := X.next c ev (bare V k Ks)) hc (hu ▸ h4) (funext fun d => ?_) (h9 _)
          (fun d hd => if_neg hd) ?_ rfl
        · show (X.live d || decide (d ∈ startsOf ev)) = X.live d
          rw [h7]
          exact Bool.or_false _
        · show Alike (upd X.lines c _ c) _
          rw [show upd X.lines c (bare V k Ks) c = bare V k Ks from if_pos rfl]
          exact ⟨rfl, rfl, rfl, rfl⟩
      · refine Handy.next (b := 0) (hu ▸ hand) hd g1 g2 (fun n h => ?_) (Hush.stored h4)
        subst h
        cases hd with
        | granted => exact absurd (small _ _ _ rfl rfl) (Nat.not_le_of_lt (hush_room h4))
        | more hd => cases hd with | placed => exact absurd h4 (shut_more (by intro _ _ h; cases h) _)
    · have place : ∃ b, ∀ m, ev = [.room m true] → Maps b m ∧
          (∀ q ∈ os.loaded, 8 * b + 8 * m ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) ∧
            (∀ d ∈ cs, ∀ r ∈ (L d).rooms, b + m ≤ r.1 ∨ r.1 + r.2 ≤ b) ∧ Memory.Placed 512 29 [(b, m)] := by
        by_cases h : ∃ m, ev = [.room m true]
        · obtain ⟨m, h⟩ := h
          obtain ⟨b, h4⟩ := room_free h3 hcs (by rw [hu]; exact room_held hd g1 h) G.size G.low
          exact ⟨b, fun m' h' => by cases h.symm.trans h'; exact h4⟩
        · exact ⟨0, fun m h' => absurd ⟨m, h'⟩ h⟩
      obtain ⟨b, hb⟩ := place
      obtain ⟨tr', T', V', D', B', s', B₁, L₁, h4, h5, h6⟩ := h2.does (b := b) G.going G.ok G.still G.refusing G.plans
        h1 hc hX hd hn (hu ▸ hs) hF (fun x h => hT _ x (by rw [h, List.getElem?_concat_length]))
        fun _ m h => let ⟨h5, h6, h7, _⟩ := hb m h; ⟨h5, h6, fun d hd => h7 d (live_mem h2.mate hd)⟩
      rw [← List.length_append] at h6
      refine ⟨tr', T', V', D', B', s', _, h4, h6, old ?_⟩
      exact Handy.next (hu ▸ hand) hd g1 g2 (fun n h => (hb n h).2.2.2) (hu ▸ h5)
  | @stop T E K X c R k Ks _ hc hX hL ih =>
    intro hT
    obtain ⟨tr, T₁, V₁, D, B, s, L, h1, h2, h3⟩ := ih hT
    have hcs := live_mem h2.mate hc
    have hu := Alike.bare (hX ▸ h2.mate.alike c)
    obtain ⟨tr', T', V', D', B', s', h4, h5⟩ := h2.stops G.going G.ok G.refusing G.plans h1 hc hX
    refine ⟨tr', T', V', D', B', s', _, h4, h5, fun d hd => ?_⟩
    by_cases h9 : d = c
    · subst h9
      rw [show upd L d _ d = _ from if_pos rfl]
      exact (h3 d hd).regs rfl rfl (by rw [hu]) (by rw [hu])
    · rw [show upd L c _ d = L d from if_neg h9]
      exact h3 d hd
  | @crash T E K X hc _ ih =>
    intro hT
    obtain ⟨tr, T₁, V₁, D, B, s, L, h1, h2, _⟩ := ih hT
    obtain ⟨R', V', D', B', r, fl, h4, h5, h6⟩ := h1.fell G.going (.crash (hcr hc))
    refine ⟨_, R', V', D', B', _, _, h4, .dawn G h6 h5 rfl ?_ (fun c => ?_) ?_, first⟩
    · rw [shown_on, h2.mate.shown]
      rfl
    · rw [marks_on (mk := []) (c := 0) fun d => (ite_self _).symm]
      have h7 : sMarksOf img tr c = K c := by
        by_cases h7 : X.live c = true
        · obtain ⟨k, u, h8, rfl⟩ := h2.mate.each c h7
          rw [← h2.mate.told k u h8, (h2.calm k u h8).1.owes, List.append_nil]
        · exact h2.mate.marks c (Bool.eq_false_iff.mpr h7)
      split
      · next h8 => rw [← h8, h7, List.append_nil]
      · exact h7
    · show begun (s.hist ++ [S.restartMark]) = _
      rw [begun, List.countP_append, List.countP_singleton, if_neg nofun]
      exact h2.mate.count

end Gabbro.Core.Lang.M0a.OnS.Forward
