module

public import Core.Lang.M0a.Proofs.Image.Forward.Crew.Lands
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Drives

/-
  From every state in which all threads stand still, the run of machine S can go on by any line the script lets come
  next, with the exchanges machine A made there (`Stands.does`), or end a context (`Stands.stops`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Rates Refusing Reached RunSays Pulls Up)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s : S.SState}
  {T : Rates Tale} {V : Nat → Sight} {D : Nat → Deal} {B : Book} {k c N b : Nat}
  {tr : S.STrace} {X X' : Posture} {L : Nat → Mid} {w : Mid} {E : List Shown} {γ : Nat → Tale}
  {K : Nat → List (Nat × Nat)} {ev : List Exchange} {plan : Nat → Bool} {R W : Regs}
  {a : Atom} {kk : KCode} {Ks : List KCode}

theorem hush_source {u v : Mid} (h : Hush u v) : u.over = false := by
  cases h with
  | quiet h => exact h.source
  | pick => rfl

/-- **What is due is settled.** -/
theorem Owes.settled (H : S.Ledger.Going img os hw Q (Z.trail img os Q) Tale.ctx (Z.start 0)) (O : Z.Ok img os hw Q)
    (hO : Refusing os) (hP : Plans os plan) (h : Reached tr img os hw Q (Z.trail img os Q) Tale.ctx T V D B s)
    (C : Owes Z img os k X L E K N tr T.tale V B s) : ∃ tr' T' V' D' B' s',
      Reached tr' img os hw Q (Z.trail img os Q) Tale.ctx T' V' D' B' s' ∧
        Stands Z img os X L E K N tr' T'.tale V' B' s' := by
  refine H.drives (k := k) (I := fun tr T V B s => Owes Z img os k X L E K N tr T.tale V B s)
    (A := fun tr T V B s => Stands Z img os X L E K N tr T.tale V B s) (fun {tr T V D B s} h C => ?_)
    (fun {tr T V D B s} h C => ?_) h C
  · refine ripe_at (u := { (T.tale k).line with over := true }) hO H.tagged h.rated C.up (fun h1 => ?_)
      (shut_over rfl) (fun {_ _ _ _ _ _ _ _} h1 => nomatch congrArg Mid.over h1)
      (fun {_ _ _ _ _ _ _} h1 => nomatch congrArg Mid.over h1)
    rcases C.due with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> cases h1.symm.trans h2
  · have hr : S.Ledger.Ripe img os Q T s V k := by
      refine ripe_at (u := { (T.tale k).line with over := true }) hO H.tagged h.rated C.up (fun h1 => ?_)
        (shut_over rfl) (fun {_ _ _ _ _ _ _ _} h1 => nomatch congrArg Mid.over h1)
        (fun {_ _ _ _ _ _ _} h1 => nomatch congrArg Mid.over h1)
      rcases C.due with ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> cases h1.symm.trans h2
    obtain ⟨e, s', h1, h2, h3, h4⟩ := hP.pick (ev := []) (P₀ := False) (b := 0) H.home H.tagged H.host h.rated
      (H.room _ _ h.run h.quiet) hr C.mate.count nofun nofun
    refine ⟨e, s', h1, h2, h3, fun T' V' D' B' h5 h6 h7 => ?_⟩
    exact C.strides O h.rated.kept.few H.home.apart hP.leaves h1 h2
      (on_strides h.rated.kept h5.rated.kept h1 h2 h6 h7) h3 h4

/-- **The run goes on by a line**, where the script lets it come next and a new room has a place. -/
theorem Stands.does (H : S.Ledger.Going img os hw Q (Z.trail img os Q) Tale.ctx (Z.start 0)) (O : Z.Ok img os hw Q)
    (hw' : ∀ c, ¬ (Z.img c).waits) (hO : Refusing os) (hP : Plans os plan)
    (h : Reached tr img os hw Q (Z.trail img os Q) Tale.ctx T V D B s) (C : Stands Z img os X L E K N tr T.tale V B s)
    (hc : X.live c = true) (hX : X.lines c = bare R (.atom a kk) Ks) (hd : a.Does R ev W) (hn : a ≠ .stop)
    (hs : Shut (L c)) (hF : X.Free c ev) (hp : ∀ x, tried ev = [x] → plan N = x)
    (hb : (∃ x y z, a = .allocS x y z) → ∀ m, ev = [.room m true] → Maps b m ∧
      (∀ q ∈ os.loaded, 8 * b + 8 * m ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) ∧
        ∀ d, X.live d = true → ∀ r ∈ (L d).rooms, b + m ≤ r.1 ∨ r.1 + r.2 ≤ b) :
    ∃ tr' T' V' D' B' s' B₁ L₁, Reached tr' img os hw Q (Z.trail img os Q) Tale.ctx T' V' D' B' s' ∧
      Stored (Z.img c) b (L c) ⟨W, B₁, L₁, kk, Ks, false⟩ ∧
        Stands Z img os (X.next c ev (bare W kk Ks)) (upd L c ⟨W, B₁, L₁, kk, Ks, false⟩) (E ++ saidBy c ev)
          (upd K c (K c ++ toldBy R a ev)) (N + (tried ev).length) tr' T'.tale V' B' s' := by
  have hu := Alike.bare (hX ▸ C.mate.alike c)
  generalize hB₀ : (L c).base = B₀ at hu
  generalize hL₀ : (L c).rooms = L₀ at hu
  obtain ⟨k, t, h1, h2⟩ := C.mate.each c hc
  have ho : (L c).over = false := by rw [hu]
  have start : Nears Z img os ev c k X L E K N tr T.tale V B s :=
    ⟨C.mate, ⟨t, h1, by rw [C.mate.over k t h1, h2, ho]⟩, h2, .inl (C.calm k t h1).1, fun j _ => C.calm j⟩
  have free : Free X c (L c) := by
    refine ⟨fun {R' B' L' l n on k' K'} he => ?_, fun {R' B' L' x on k' K'} he => ?_⟩
    · cases hu.symm.trans he
      cases hd with
      | more hd => cases hd with | lock => exact hF.1
    · cases hu.symm.trans he
      cases hd with
      | more hd => cases hd with | join => exact hF.2
  obtain ⟨tr₁, T₁, V₁, D₁, B₁, s₁, h3, B₂, L₂, h4, h5⟩ := H.drives (k := k)
    (I := fun tr T V B s => Nears Z img os ev c k X L E K N tr T.tale V B s)
    (A := fun tr T V B s => ∃ B₁ L₁, Stored (Z.img c) b (L c) ⟨W, B₁, L₁, kk, Ks, false⟩ ∧
      (Stands Z img os (X.next c ev (bare W kk Ks)) (upd L c ⟨W, B₁, L₁, kk, Ks, false⟩) (E ++ saidBy c ev)
          (upd K c (K c ++ toldBy R a ev)) (N + (tried ev).length) tr T.tale V B s ∨
        Owes Z img os k (X.next c ev (bare W kk Ks)) (upd L c ⟨W, B₁, L₁, kk, Ks, false⟩) (E ++ saidBy c ev)
          (upd K c (K c ++ toldBy R a ev)) (N + (tried ev).length) tr T.tale V B s))
    (fun h C => C.ripe hO H.tagged h.rated .refl hs free)
    (fun {tr T V D B s} h C => by
      have hr := C.ripe hO H.tagged h.rated .refl hs free
      obtain ⟨e, s', h1, h2, h3, h4⟩ := hP.pick (ev := ev) (P₀ := ∃ x y z, a = .allocS x y z) (b := b) H.home H.tagged
        H.host h.rated (H.room _ _ h.run h.quiet) hr C.mate.count
        (fun h1 m h2 => let ⟨h3, h4, h5⟩ := hb h1 m h2; ⟨h3, C.apart h4 h5⟩) (fun p w h1 => by
          subst h1
          cases hd with
          | take h => exact h w rfl
          | more hd => cases hd)
      refine ⟨e, s', h1, h2, h3, fun T' V' D' B' h5 h6 h7 => ?_⟩
      have few := h.rated.kept.few
      rcases C.strides O few H.home.apart hP.leaves h1 h2 (on_strides h.rated.kept h5.rated.kept h1 h2 h6 h7) h3 h4
        .refl hs ho with h8 | ⟨o, ν, t, t', tr₁, ⟨A, h8, _⟩ | ⟨_, _, _, h8, _⟩⟩
      · exact .inl h8
      · exact C.lands O hw' few H.home.apart hP.leaves A h4 hu h8 hs hd hn hF hp fun m h1 h2 => (hb h2 m h1).1
      · cases ho.symm.trans h8) h start
  rcases h5 with h5 | h5
  · exact ⟨tr₁, T₁, V₁, D₁, B₁, s₁, B₂, L₂, h3, h4, h5⟩
  · obtain ⟨tr₂, T₂, V₂, D₂, B₃, s₂, h6, h7⟩ := h5.settled H O hO hP h3
    exact ⟨tr₂, T₂, V₂, D₂, B₃, s₂, B₂, L₂, h6, h4, h7⟩

/-- **The run ends a context.** -/
theorem Stands.stops (H : S.Ledger.Going img os hw Q (Z.trail img os Q) Tale.ctx (Z.start 0)) (O : Z.Ok img os hw Q)
    (hO : Refusing os) (hP : Plans os plan) (h : Reached tr img os hw Q (Z.trail img os Q) Tale.ctx T V D B s)
    (C : Stands Z img os X L E K N tr T.tale V B s) (hc : X.live c = true)
    (hX : X.lines c = bare R (.atom .stop kk) Ks) : ∃ tr' T' V' D' B' s',
      Reached tr' img os hw Q (Z.trail img os Q) Tale.ctx T' V' D' B' s' ∧
        Stands Z img os { X with lines := upd X.lines c (bare R kk Ks true) }
          (upd L c ⟨R, (L c).base, (L c).rooms, kk, Ks, true⟩) E K N tr' T'.tale V' B' s' := by
  have hu := Alike.bare (hX ▸ C.mate.alike c)
  generalize (L c).base = B₀ at hu ⊢
  generalize (L c).rooms = L₀ at hu ⊢
  obtain ⟨k, t, h1, h2⟩ := C.mate.each c hc
  have ho : (L c).over = false := by rw [hu]
  have start : Nears Z img os [] c k X L E K N tr T.tale V B s :=
    ⟨C.mate, ⟨t, h1, by rw [C.mate.over k t h1, h2, ho]⟩, h2, .inl (C.calm k t h1).1, fun j _ => C.calm j⟩
  have hu' : Relation.ReflTransGen Hush (L c) ⟨R, B₀, L₀, kk, Ks, true⟩ := by
    rw [hu]
    exact .single (.quiet .stop trivial)
  have hs : Shut ⟨R, B₀, L₀, kk, Ks, true⟩ := shut_over rfl
  have free : Free X c ⟨R, B₀, L₀, kk, Ks, true⟩ := ⟨nofun, nofun⟩
  exact H.drives (k := k) (I := fun tr T V B s => Nears Z img os [] c k X L E K N tr T.tale V B s)
    (A := fun tr T V B s => Stands Z img os { X with lines := upd X.lines c (bare R kk Ks true) }
      (upd L c ⟨R, B₀, L₀, kk, Ks, true⟩) E K N tr T.tale V B s)
    (fun h C => C.ripe hO H.tagged h.rated hu' hs free)
    (fun {tr T V D B s} h C => by
      have hr := C.ripe hO H.tagged h.rated hu' hs free
      obtain ⟨e, s', h1, h2, h3, h4⟩ := hP.pick (ev := []) (P₀ := False) (b := 0) H.home H.tagged H.host h.rated
        (H.room _ _ h.run h.quiet) hr C.mate.count nofun nofun
      refine ⟨e, s', h1, h2, h3, fun T' V' D' B' h5 h6 h7 => ?_⟩
      have few := h.rated.kept.few
      rcases C.strides O few H.home.apart hP.leaves h1 h2 (on_strides h.rated.kept h5.rated.kept h1 h2 h6 h7) h3 h4
        hu' hs ho with h8 | ⟨o, ν, t, t', tr₁, ⟨_, _, h8⟩ | ⟨A, rfl, h8, _, h9, h10⟩⟩
      · exact .inl h8
      · cases h8
      · refine .inr (C.ends O few H.home.apart hP.leaves A h8 h10 h9 fun h11 => ?_)
        rcases C.due with h12 | ⟨_, h12⟩
        · rw [h11] at h12
          rcases h12 with h12 | h12 | h12 <;> cases h12
        · cases h12) h start

/-- A step of the lines no instruction shows moves no thread. -/
theorem Stands.hush (C : Stands Z img os X L E K N tr γ V B s) (hc : X.live c = true) (h : Hush (L c) w)
    (h1 : X'.live = X.live) (h2 : X'.left = X.left) (h3 : ∀ d, d ≠ c → X'.lines d = X.lines d)
    (h4 : Alike (X'.lines c) w) (h5 : w.over = false) : Stands Z img os X' (upd L c w) E K N tr γ V B s := by
  obtain ⟨M, C⟩ := C
  have hself : upd L c w c = w := if_pos rfl
  have hne : ∀ {d}, d ≠ c → upd L c w d = L d := fun h => if_neg h
  refine ⟨⟨M.shown, h1 ▸ M.marks, M.told, M.count, M.keyed, h2 ▸ M.left, M.housed, M.filled, M.tied, M.mem, h1 ▸ M.live,
    fun k u hk => ?_, M.one, h1 ▸ M.each, h1 ▸ M.kids, fun d => ?_, fun d hd => ?_, fun k u hk hd => ?_⟩, C⟩
  · rw [M.over k u hk]
    by_cases hd : (γ k).ctx = c
    · rw [hd, hself, h5]
      exact hush_source h
    · rw [hne hd]
  · by_cases hd : d = c
    · subst hd
      rw [hself]
      exact h4
    · rw [h3 d hd, hne hd]
      exact M.alike d
  · rw [h1] at hd
    by_cases hd' : d = c
    · subst hd'
      cases hd.symm.trans hc
    · rw [hne hd']
      exact M.first d hd
  · obtain ⟨x, h6, h7⟩ := M.meets k u hk hd
    by_cases hd' : (γ k).ctx = c
    · rw [hd'] at h7 ⊢
      rw [hself]
      rcases Hush.both h7 (.single h) with h8 | h8
      · exact ⟨w, h6.trans h8, .refl⟩
      · exact ⟨x, h6, h8⟩
    · rw [hne hd']
      exact ⟨x, h6, h7⟩

end Gabbro.Core.Lang.M0a.OnS.Forward
