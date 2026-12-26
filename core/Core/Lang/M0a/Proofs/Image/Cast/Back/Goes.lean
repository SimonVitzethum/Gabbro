module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Along
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Held
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Locks

/-
  An instruction of a thread on machine S that shows something is a run of machine A that shows the same
  (`Cast.Acts.goes`). Machine A may lag behind the lines the thread told (`Lags`): it goes on where an instruction
  shows a
  step of them, and makes a room only where the thread marks it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight)

/-- Machine A is at the line `m`, and the thread of machine S told `u`, where the mark `d` is due. -/
def Lags : Due → Mid → Mid → Prop
  | .room b n, m, u => ∃ v u', Relation.ReflTransGen Hush m v ∧ v.Step (some (.room b n)) u' ∧
      Relation.ReflTransGen Hush u' u
  | _, m, u => Relation.ReflTransGen Hush m u

variable {d : Due} {m u v : Mid}

theorem Lags.on (h : Lags d m u) (h' : Relation.ReflTransGen Hush u v) : Lags d m v := by
  cases d with
  | room b n => exact let ⟨x, y, h1, h2, h3⟩ := h; ⟨x, y, h1, h2, h3.trans h'⟩
  | _ => exact Relation.ReflTransGen.trans h h'

theorem Lags.of (hd : ∀ b n, d ≠ .room b n) (h : Relation.ReflTransGen Hush m u) : Lags d m u := by
  cases d with
  | room b n => exact absurd rfl (hd b n)
  | _ => exact h

theorem Lags.hush (hd : ∀ b n, d ≠ .room b n) (h : Lags d m u) : Relation.ReflTransGen Hush m u := by
  cases d with
  | room b n => exact absurd rfl (hd b n)
  | _ => exact h

/-- A lagging line has no room the thread does not have. -/
theorem Lags.rooms (h : Lags d m u) : ∀ r ∈ m.rooms, r ∈ d.rooms u.rooms := by
  intro r hr
  cases d with
  | room b n =>
    obtain ⟨x, y, h1, h2, h3⟩ := h
    show r ∈ u.rooms
    rw [hushes_rooms h3, h2.rooms_eq]
    exact List.mem_cons_of_mem _ (hushes_rooms h1 ▸ hr)
  | gone b n =>
    refine List.mem_cons_of_mem _ ?_
    rw [hushes_rooms (show Relation.ReflTransGen Hush m u from h)]
    exact hr
  | _ =>
    show r ∈ u.rooms
    rw [hushes_rooms (show Relation.ReflTransGen Hush m u from h)]
    exact hr

/-- A lagging line holds the locks the thread told. -/
theorem Lags.mine (h : Lags d m u) : u.regs.mine = m.regs.mine := by
  cases d with
  | room b n =>
    obtain ⟨x, y, h1, h2, h3⟩ := h
    rw [hushes_mine h3, h2.mine, hushes_mine h1]
  | _ => exact hushes_mine (show Relation.ReflTransGen Hush m u from h)

/-- A room that is due is apart from all the lagging line has. -/
theorem Lags.off {b n : Nat} (h : Lags (.room b n) m u) (h1 : u.rooms.Pairwise Off) : ∀ r ∈ m.rooms, Off (b, n) r := by
  intro r hr
  obtain ⟨x, y, h2, h3, h4⟩ := h
  rw [hushes_rooms h4, h3.rooms_eq] at h1
  exact (List.pairwise_cons.mp h1).1 r (hushes_rooms h2 ▸ hr)

/-- A step an instruction shows does not come to the end. -/
theorem Mid.Step.goes_on {e : Deed} (h : u.Step (some e) v) : v.over = false := by cases h <;> rfl

theorem Notes.goes_on {I : Img} {p : Pt} {o : Gabbro.Core.S.SOp} (h : Notes I p u o v) : v.over = false := by
  cases h with
  | more hd hs => cases hs <;> cases hd <;> rfl
  | free => rfl

/-- The rig is that of the images: the lines and the places each context is given. And who gives back an array whose
    handle it took up gives back the place of a lock. -/
structure Cast.Fits (Z : Cast) (G : Rig) : Prop where
  tree : G.tree = Z.tree
  gifts : G.gifts = Z.gifts
  crew : ∀ c, c ∈ G.crew ↔ Z.mem c
  keys : ∀ c ∈ G.crew, ∀ {t : List Exchange} {a : Nat} {S : Regs}, Spot (.begin (G.gifts c)) (G.tree c) t (.free a) S →
    S.key a = true → (Z.img c).cell a ≠ none

namespace ByA

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hs : S.SHw} {Q : Sites} {G : Rig} {code : Code} {decl : Decl} {hw
    : Hw}
  {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {w a : CSys} {X : Ctx → List Exchange} {L : Ctx → Mid}
  {σ : Shelf} {μ ν : Sight} {o : How} {g g' : Tale}

/-- No context whose lines hold the lock, and it is free. -/
theorem Stage.unheld {l : Nat} (h : Stage G code decl hw ρ t W P w X L σ a)
    (h1 : ∀ c, a.ref.started c = true → (L c).over = false → (L c).regs.mine l = none) : a.ref.locks l = none := by
  cases h2 : a.ref.locks l with
  | none => rfl
  | some x =>
    obtain ⟨c, r⟩ := x
    obtain ⟨hs, he, _⟩ := h.scene.alive.elim fun _ hx => hx.queue.holder l c r h2
    have ho := (h.scene.over c hs).symm.trans he
    by_cases hg : G.AtGate X c
    · obtain ⟨_, hc⟩ := h.scene.crew
      exact absurd h2 (((hc.idle c (.inr hg)).2 (hc.member c hs)).1.locks l r)
    · have h3 := (((h.scene.here c hs hg ho).carries.locks rfl).mine l r).mp h2
      cases (h1 c hs ho).symm.trans h3

/-- An instruction that gives lock `l` back is that line. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.gives {l : Nat} (h : Z.Acts img Q μ ν o g g')
    (hr : img.ann μ.t.rip = some (.release l)) : ∃ c J R V B N x on k K, l ∈ Z.locks ∧ Bears img μ (.release l) ∧
      (Extra.unlock l).Does R [.unlock l x] V ∧ (∀ v ∈ x, S.wordOf μ.val (Z.latch (.cell l)) = v) ∧ o = .on ∧
        g = ⟨c, J, ⟨R, B, N, .atom (.more (.unlock l) on) k, K, false⟩, .no⟩ ∧
          g' = ⟨c, J, ⟨V, B, N, k, K, false⟩, .no⟩ := by
  cases h with
  | unlock h1 h2 h3 h4 =>
    cases h2.ann.symm.trans hr
    exact ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, h3, h4, rfl, rfl, rfl⟩
  | noted h1 _ h2 => exact absurd (Option.some.inj (h1.ann.symm.trans hr)) h2.no_release
  | held h1 | drop h1 | given h1 | enter h1 | leave h1 | lent h1 | lock _ h1 => cases h1.ann.symm.trans hr
  | map h1 | noRoom h1 | asked h1 | denied h1 | unmap h1 | send h1 | look h1 | miss h1 | wait h1 | intr h1 | exit h1 =>
    cases h1.ann.symm.trans hr
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => cases h1.ann.symm.trans hr

/-- An instruction that shows something of the lines and gives no lock back is a run of machine A that shows the same.
    A lock it takes is free, and what was left there is what the thread finds. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.keeps (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P)
    (hpw : hw.pageWords = 512) (F : Z.Fits G) (H : Hosted img os hs) (hr : ∀ l, img.ann μ.t.rip ≠ some (.release l))
    (h : Stage G code decl hw ρ t W P w X L σ a) (hst : a.ref.started g.ctx = true)
    (hov : (L g.ctx).over = false) (hl : Lags g.due (L g.ctx) g.line)
    (ha : Z.Acts img Q μ ν o g g')
    (h1 : ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, r.1 + r.2 ≤ mapWords)
    (h2 : ∀ b n, g.due = .room b n → ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, Off (b, n) r)
    (h3 : ∀ x j N, Asks img μ (some (.join .rcx)) 11 j → μ.deal.kids j = some N → N.entry = (Z.entry x, 0) → Z.mem x →
      x ≠ 0 → a.ref.started x = true ∧ (L x).over = true)
    (hk : ∀ l, Bears img μ (.acquire l (Q.rank l)) → l ∈ Z.locks →
      (∀ c, a.ref.started c = true → (L c).over = false → c ≠ g.ctx → (L c).regs.mine l = none) ∧
        ∀ x, σ.left l = some x → S.wordOf ν.val (Z.latch (.cell l)) = x) :
    ∃ sh mk v st, Follows G code decl hw ρ t W P w X L g.ctx a sh mk st v (·.left = σ.left) ∧
      (v.over = true ↔ o = .gone) ∧
      Lags g'.due v g'.line ∧ g'.ctx = g.ctx ∧ g'.kids = g.kids ++ st ∧ Reveals img os hs μ ν o g.ctx sh mk := by
  have nofree : ∀ {u v : Mid} {e : Deed}, u.Step (some e) v → (∀ b s, e ≠ .drop b s) → ∀ g k,
      u.now = .atom (.free g) k → u.regs.key g = false := fun hu he g k hn => by
    cases hu <;> first | exact absurd rfl (he _ _) | nomatch hn
  have go : ∀ {u v : Mid} {e : Deed}, Relation.ReflTransGen Hush (L g.ctx) u → u.Step (some e) v →
      (∀ b s, e ≠ .drop b s) → (∀ b n, e ≠ .room b n) → Follows G code decl hw ρ t W P w X L g.ctx a
        (showsOf g.ctx (some e)) (marksOf (some e)) [] v (·.left = σ.left) := fun hh hu h4 h5 =>
    h.goes hG hO hP hpw hst hh hu (fun b n he => absurd (Option.some.inj he) (h5 b n)) (nofree hu h4)
      (fun hv => by cases hu.goes_on.symm.trans hv)
  have stay : (L g.ctx).over = true ↔ How.on = How.gone := ⟨fun h => (by cases hov.symm.trans h), nofun⟩
  have on : ∀ {v : Mid}, v.over = false → ∀ {o : How}, o ≠ .gone → (v.over = true ↔ o = .gone) := fun hv _ ho =>
    ⟨fun h => (by cases hv.symm.trans h), fun h => absurd h ho⟩
  have rest := h.rests g.ctx
  have none_ : ∀ J : List Nat, J = J ++ [] := fun J => (List.append_nil J).symm
  cases ha with
  | @held c J u v r hb hr hu =>
    refine ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, ?_⟩
    have : Reveals img os hs μ ν .on c [] _ := hb.reveals
    rwa [show sMarkOf ((Gabbro.Core.S.SOp.clause r).read μ.t) = some (7, 1) from
      congrArg (fun x : Bool => some (7, if x then 1 else 0)) (decide_eq_true hr)] at this
  | @drop c J u v r b s hb hr hm hu hc =>
    refine ⟨_, _, v, [], h.goes hG hO hP hpw hst hl hu nofun (fun x k hn => ?_)
      (fun hv => by cases hu.goes_on.symm.trans hv), on hu.goes_on nofun, .refl, rfl, none_ _, hb.reveals⟩
    have hm := h.member hst
    obtain ⟨_, h4⟩ := hushes_obey hl hu.source (h.told c hm hov)
    rw [hn] at h4
    exact Bool.eq_false_iff.mpr fun hk => F.keys c hm h4.here hk (hc x k hn)
  | @given c J u r l b s hb hr hs' =>
    obtain ⟨x, y, h4, h5, h6⟩ := hl
    refine ⟨_, _, y, [], h.goes hG hO hP hpw hst h4 h5 (fun b' n he => ?_) (nofree h5 nofun)
      (fun hv => by cases h5.goes_on.symm.trans hv), on h5.goes_on nofun, h6, rfl, none_ _, ?_⟩
    · cases he
      exact h2 b s rfl
    · have : Reveals img os hs μ ν .on c [] _ := hb.reveals
      rwa [room_read hs'] at this
  | @enter c J u r l hb =>
    refine ⟨_, _, _, [], rest, stay, hl, rfl, none_ _, ?_⟩
    have : Reveals img os hs μ ν .on c [] _ := hb.reveals
    rwa [show sMarkOf ((Gabbro.Core.S.SOp.alloc r l 0 Gabbro.Core.S.privateKind 0).read μ.t) = none from if_pos rfl] at
        this
  | leave hb => exact ⟨_, _, _, [], rest, stay, hl, rfl, none_ _, hb.reveals⟩
  | lent hb => exact ⟨_, _, _, [], rest, stay, hl, rfl, none_ _, hb.reveals⟩
  | @noted c J u v d p q hb hp hu hd =>
    have hl : Relation.ReflTransGen Hush (L c) u := hl.hush (hd ▸ dueAt_room)
    refine ⟨[], (sMarkOf (q.read μ.t)).toList, v, [], ?_, on (Notes.goes_on hu) nofun, .refl, rfl, none_ _, hb.reveals⟩
    refine h.follows hG hO hP hpw hst hl hu.keeps.1 fun {X σ' b} h4 h5 h0 => ?_
    obtain ⟨m, ev, h6, h7, h8, k9, h9⟩ := h4.notes hG hP hpw ((h5 c).mpr hst) (upd_at ..) hu hp fun e he ho r hr => by
      by_cases hec : e = c
      · subst hec
        rw [upd_at] at hr
        exact h1 e hst hov r (hushes_rooms hl ▸ hr)
      · rw [show upd L c u e = L e from if_neg hec] at ho hr
        exact h1 e ((h5 e).mp he) ho r hr
    rw [h6]
    exact h8 ▸ (Follows.of k9 fair_nil (h7 ▸ h9)).mono fun _ h => h.trans h0
  | @map c J u v b n h4 _ hu => exact ⟨_, _, _, [], rest, stay, ⟨u, v, hl, hu, .refl⟩, rfl, none_ _, h4.plain H (.inl
      rfl)⟩
  | @noRoom c J u v n h4 _ hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.plain H (.inl rfl)⟩
  | asked h4 => exact ⟨_, _, _, [], rest, stay, hl, rfl, none_ _, h4.plain H (.inr (.inr (.inr (.inr rfl))))⟩
  | @denied c d J u v h4 _ hu =>
    refine ⟨[], [], v, [], ?_, on hu.keeps.2.1 nofun, .refl, rfl, none_ _, h4.plain H (.inr (.inr (.inr (.inr rfl))))⟩
    refine h.follows hG hO hP hpw hst hl hu.keeps.1 fun {X σ' b} h5 h6 h0 => ?_
    exact (Follows.of (ev := [.room 1 false]) (stays_one nofun) fair_nil
      (h5.refuses hG ((h6 c).mpr hst) (upd_at ..) hu)).mono fun _ h => h.trans h0
  | unmap h4 => exact ⟨_, _, _, [], rest, stay, hl, rfl, none_ _, h4.plain H (.inr (.inr (.inl rfl)))⟩
  | @send c J u v q x h4 h5 h6 _ h7 hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.sends H h5 h6 h7⟩
  | @look c J u v q h4 h5 hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.hears H (.inr ⟨rfl, h5⟩)⟩
  | @miss c J u v q h4 _ hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.quiet H (.inl rfl)⟩
  | @wait c J u v q h4 hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.hears H (.inl rfl)⟩
  | @intr c J u v q h4 hu =>
    exact ⟨_, _, v, [], go hl hu nofun nofun, on hu.goes_on nofun, .refl, rfl, none_ _, h4.quiet H (.inr (.inl rfl))⟩
  | @unlock c J R V B N l x on k K _ h5 => exact absurd h5.ann (hr l)
  | @lock c J R V B N l x on' k K h5 h6 h7 h8 =>
    obtain ⟨g1, g2⟩ := hk l h6 h5
    refine ⟨[], [(4, Nat.pair l (Q.rank l))], _, [], h.follows hG hO hP hpw hst hl rfl fun {X σ' b} k1 k2 k3 =>
      (Follows.of (ev := [.lock l x]) (stays_one nofun) fair_nil (k1.takes hG ((k2 c).mpr hst) (upd_at ..) h7
        (k1.unheld fun e he ho => ?_)
        fun x' y' hx hy => ?_)).mono fun _ h => h.trans k3, on rfl nofun, .refl, rfl, none_ _, h6.reveals⟩
    · by_cases hec : e = c
      · subst hec
        rw [upd_at]
        cases h7 with
        | lock h9 => exact h9
      · rw [show upd L c _ e = L e from if_neg hec] at ho ⊢
        exact g1 e ((k2 e).mp he) ho hec
    · rw [k3] at hx
      exact (g2 x' hx).symm.trans (h8 y' hy)
  | @started J R B N s x n ov k K _ _ _ h4 =>
    refine ⟨_, _, _, [R.num x], h.follows hG hO hP hpw hst hl rfl fun {X σ' b} h5 h6 h0 =>
      (Follows.of (ev := [.start (R.num x) true]) (stays_one nofun) fair_nil ?_).mono fun _ h => h.trans h0,
      on rfl nofun, .refl, rfl, rfl, h4.plain H (.inr (.inl rfl))⟩
    have hst' := (h6 0).mpr hst
    have hg : ¬ G.AtGate X 0 := h5.off hG hst' (upd_at ..) nofun
    exact h5.does hst' (upd_at ..) (.more .started)
      ((h5.at_ hst' hg (upd_at ..) rfl).starts hG (h5.lawful hG hst' (upd_at ..)) rfl hg)
  | @refused J R B N s x n ov k K _ _ _ h4 =>
    refine ⟨_, _, _, [], h.follows hG hO hP hpw hst hl rfl fun {X σ' b} h5 h6 h0 =>
      (Follows.of (ev := [.start (R.num x) false]) (stays_one nofun) fair_nil ?_).mono fun _ h => h.trans h0,
      on rfl nofun, .refl, rfl, none_ _, h4.plain H (.inr (.inl rfl))⟩
    have hst' := (h6 0).mpr hst
    have hg : ¬ G.AtGate X 0 := h5.off hG hst' (upd_at ..) nofun
    exact h5.does hst' (upd_at ..) (.more .notStarted)
      ((h5.at_ hst' hg (upd_at ..) rfl).startsNot hG (h5.lawful hG hst' (upd_at ..)) rfl hg)
  | @joined J R B N x j K' ov k K h4 h5 _ h6 h7 h8 h9 =>
    obtain ⟨g1, g2⟩ := h3 _ _ _ h6 h8 h9 h4 h5
    refine ⟨[], [(12, R.num x)], _, [], h.follows hG hO hP hpw hst hl rfl fun {X σ' b} h5' h6' h0 =>
      (Follows.of (ev := [.wait (R.num x)]) (stays_one nofun) fair_nil ?_).mono fun _ h => h.trans h0,
      on rfl nofun, .refl, rfl, none_ _, ?_⟩
    · have hst' := (h6' 0).mpr hst
      have hg : ¬ G.AtGate X 0 := h5'.off hG hst' (upd_at ..) nofun
      refine h5'.does hst' (upd_at ..) (.more .join)
        ((h5'.at_ hst' hg (upd_at ..) rfl).joins hG (h5'.lawful hG hst' (upd_at ..)) rfl hg ?_)
      rw [h5'.scene.over _ ((h6' _).mpr g1), show upd L 0 _ (R.num x) = L (R.num x) from if_neg h5]
      exact g2
    · have : Reveals img os hs μ ν .on 0 [] _ := h6.plain H (.inr (.inr (.inr (.inl rfl))))
      rwa [show ((some (Gabbro.Core.S.SOp.join .rcx)).map fun o => o.read μ.t).bind sMarkOf = some (12, R.num x) from
        congrArg (fun x => some (12, x)) h7] at this
  | @exit c J u v d h4 h5 h6 _ hu hv =>
    have hd : ∀ b n, d ≠ .room b n := fun b n he => by
      subst he
      exact h5.elim nofun fun h => nomatch h.1
    exact ⟨_, _, v, [], h.goes hG hO hP hpw hst (hl.hush hd) hu nofun (fun g k hn => by cases hu <;> nomatch hn)
      (fun _ => h6), ⟨fun _ => rfl, fun _ => hv⟩, .of hd .refl, rfl, none_ _, h4.quiet H (.inr (.inr rfl))⟩

/-- **An instruction that shows something of the lines is a run of machine A** that shows the same, and leaves in the
    place of a lock what the thread leaves there. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Cast.Acts.goes (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P)
    (hpw : hw.pageWords = 512) (F : Z.Fits G) (H : Hosted img os hs)
    (h : Stage G code decl hw ρ t W P w X L σ a) (hst : a.ref.started g.ctx = true)
    (hov : (L g.ctx).over = false) (hl : Lags g.due (L g.ctx) g.line)
    (ha : Z.Acts img Q μ ν o g g')
    (h1 : ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, r.1 + r.2 ≤ mapWords)
    (h2 : ∀ b n, g.due = .room b n → ∀ c, a.ref.started c = true → (L c).over = false → ∀ r ∈ (L c).rooms, Off (b, n) r)
    (h3 : ∀ x j N, Asks img μ (some (.join .rcx)) 11 j → μ.deal.kids j = some N → N.entry = (Z.entry x, 0) → Z.mem x →
      x ≠ 0 → a.ref.started x = true ∧ (L x).over = true)
    (h4 : ∀ l, Bears img μ (.acquire l (Q.rank l)) → l ∈ Z.locks →
      (∀ c, a.ref.started c = true → (L c).over = false → c ≠ g.ctx → (L c).regs.mine l = none) ∧
        ∀ x, σ.left l = some x → S.wordOf ν.val (Z.latch (.cell l)) = x) :
    ∃ sh mk v st, Follows G code decl hw ρ t W P w X L g.ctx a sh mk st v (Passes Z img μ σ) ∧
      (v.over = true ↔ o = .gone) ∧ Lags g'.due v g'.line ∧ g'.ctx = g.ctx ∧ g'.kids = g.kids ++ st ∧
        Reveals img os hs μ ν o g.ctx sh mk := by
  by_cases hr : ∃ l, img.ann μ.t.rip = some (.release l)
  · obtain ⟨l, hr⟩ := hr
    obtain ⟨c, J, R, V, B, N, x, on, k, K, k1, k2, k3, k4, rfl, rfl, rfl⟩ := ha.gives hr
    refine ⟨[], [(5, l)], _, [], h.follows hG hO hP hpw hst hl rfl fun {X σ' b} g1 g2 g3 =>
      ⟨[.unlock l x], _, rfl, fair_nil, fun m y hy => ⟨fun hm => ?_, fun hm => ?_⟩,
        g1.leaves hG ((g2 c).mpr hst) (upd_at ..) k3⟩, ⟨nofun, nofun⟩, .refl, rfl, (List.append_nil _).symm, k2.reveals⟩
    · cases hr.symm.trans hm
      exact ⟨k1, k4 y ((upd_at ..).symm.trans hy)⟩
    · rw [← g3]
      exact (if_neg fun h => hm (by rw [h]; exact hr)).symm.trans hy
  · have hr := fun l h => hr ⟨l, h⟩
    obtain ⟨sh, mk, v, st, k1, k2⟩ := ha.keeps hG hO hP hpw F H hr h hst hov hl h1 h2 h3 h4
    exact ⟨sh, mk, v, st, k1.mono fun σ' h m y hy => ⟨fun h' => absurd h' (hr m), fun _ => h ▸ hy⟩, k2⟩

end ByA

end Gabbro.Core.Lang.M0a.OnS
