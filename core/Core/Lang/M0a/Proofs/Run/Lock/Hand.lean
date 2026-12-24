module

public import Core.Lang.M0a.Proofs.Run.Lock.Does

/-
  The place of a lock on its way to another context: context 0 shares the handle before the start, and the started
  context looks it up before it has a cell of its own.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange} {me : Ctx} {mo : Crowd} {l c i : Nat}

/-- A handle that opens the place of a lock names that lock. -/
theorem Opens.at_ {s : State} {cap : Cap} (h : Opens s l cap) : lockAt s cap = l := by
  obtain ⟨_, x, h1, _⟩ := h
  rw [lockAt, h1.1, Option.bind_some, h1.2.2]
  rfl

theorem Latched.opens {s : State} {cap : Reg → Cap} (h : Latched ρ W R s cap me) (hk : R.key l = true) :
    Opens s l (cap (ρ l)) :=
  let ⟨_, _, h1, h2⟩ := h.key l hk
  ⟨h1, h2⟩

/-- The handle of a place goes to another context of the program. -/
theorem share_step (hn : Names ρ t W) (hcw : c ∈ W) (hu : Carries decl hw ρ W R u me .many) (hk : R.key l = true)
    (ho : decl.outside (R.num c) = false) (hne : R.num c ≠ me) (h : Acts code hw u (.share (ρ l) (ρ c)) tr v me) :
    tr = [.hand l (R.num c)] ∧ Carries decl hw ρ W R v me .many ∧ (v.ctl me).pc = (u.ctl me).pc + 1 := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  generalize hl : v.ctl me = m at h1
  have hreg : (u.ctl me).reg (ρ c) = R.num c := hu.num c hcw
  cases h1
  refine ⟨?_, ?_, rfl⟩
  · rw [h3]
    show [Exchange.hand (lockAt u.ref ((u.ctl me).cap (ρ l))) ((u.ctl me).reg (ρ c))] = _
    rw [((hu.locks rfl).opens hk).at_, hreg]
  · have h2' : v.ref = Step.apply (Step.apply u.ref (.share me ((u.ctl me).reg (ρ c)) ((u.ctl me).cap (ρ l)) _))
      (.tick me d rd) := h2
    rw [hreg] at h2'
    refine hu.near hn (near_next (s := Step.apply u.ref (.share me (R.num c) ((u.ctl me).cap (ρ l)) _))
      (hu.world.same rfl rfl rfl rfl (fun e cap he hm => ?_) hu.world.cache hu.world.words)
      (Kept.same rfl rfl rfl) ⟨fun _ _ => id, .app ⟨[], ?_⟩, rfl, fun _ _ _ _ _ => id, fun _ _ _ _ => id,
        fun _ _ => Iff.rfl, id⟩ rfl h2' (by rw [hl]; rfl) (by rw [hl]; rfl) (by rw [hl]; rfl)) fun _ => False.elim
    · refine hu.world.held e cap he ?_
      have h4 : cap ∈ upd u.ref.held (R.num c) _ e := hm
      rw [upd, if_neg fun h => by rw [h, ho] at he; cases he] at h4
      exact h4
    · show upd u.ref.held (R.num c) _ me = _
      rw [upd, if_neg hne.symm, List.append_nil]

/-- A context finds the handle of a place it was given. -/
theorem pick_step (hn : Names ρ t W) (hlw : l ∈ W) (hiw : i ∈ W) (hu : Carries decl hw ρ W R u me .many)
    (hg : R.given[R.num i]? = some l) (ha : ∀ a, R.arr a = none) (h0 : ∀ b x, ¬ Mine u.ref b x me)
    (h : Acts code hw u (.pick (ρ l) (ρ i)) tr v me) :
    tr = [] ∧ Carries decl hw ρ W { R with key := upd R.key l true } v me .many ∧
      (v.ctl me).pc = (u.ctl me).pc + 1 := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  generalize hl : v.ctl me = m at h1
  have hreg : (u.ctl me).reg (ρ i) = R.num i := hu.num i hiw
  have hL := hu.locks rfl
  obtain ⟨h4, h5⟩ := hL.gifts fun he => by rw [he] at hg; cases hg
  obtain ⟨cap, h6, h7, h8, h9⟩ := h5.at_ h0 hg
  cases h1
  have hself : (v.ctl me).cap (ρ l) = cap := by
    rw [hl]
    show upd (u.ctl me).cap (ρ l) (((u.ref.held me)[(u.ctl me).reg (ρ i)]?).getD noCap) (ρ l) = cap
    rw [upd, if_pos rfl, hreg, h6]
    rfl
  have hoff : ∀ k ∈ W, k ≠ l → (v.ctl me).cap (ρ k) = (u.ctl me).cap (ρ k) := fun k hk hkl => by
    rw [hl]
    exact if_neg fun h => hkl (hn.inj k hk l hlw h)
  have hr : (v.ctl me).reg = (u.ctl me).reg ∧ (v.ctl me).msg = (u.ctl me).msg := by rw [hl]; exact ⟨rfl, rfl⟩
  refine ⟨h3, Carries.ticked hn (s := u.ref) ⟨hu.world, hu.ended, fun r hrw => ?_, hu.word, fun r hrw => ?_,
    fun a _ ws hs => ?_, fun a _ b _ _ h _ => absurd (ha a) h, fun a _ h => absurd (ha a) h, fun _ =>
      ⟨fun k hk => ?_, fun h => absurd h h4, hL.mine, fun a _ h => absurd (ha a) h, hL.on, fun _ => ⟨h4, h5⟩⟩⟩ h2, rfl⟩
  · show (v.ctl me).reg (ρ r) = _
    rw [hr.1]
    exact hu.num r hrw
  · show ((v.ctl me).msg (ρ r)).map _ = _
    rw [hr.2]
    exact hu.msg r hrw
  · replace hs : R.arr a = some ws := hs
    rw [ha a] at hs
    cases hs
  · by_cases hkl : k = l
    · subst hkl
      show k ∈ W ∧ (v.ctl me).cap (ρ k) ∈ _ ∧ _
      rw [hself]
      exact ⟨hlw, h7, h8, h9⟩
    · replace hk : upd R.key l true k = true := hk
      rw [upd, if_neg hkl] at hk
      obtain ⟨g1, g2⟩ := hL.key k hk
      show k ∈ W ∧ (v.ctl me).cap (ρ k) ∈ _ ∧ _
      rw [hoff k g1 hkl]
      exact ⟨g1, g2⟩

/-- Who gives a handle back loses this one, and nobody another one. -/
theorem grant_keeps {s : State} {c d e : Ctx} {cap cap' : Cap} {a : Option Msg} {sh : Label} (h : cap ∈ s.held c)
    (hne : c = d → cap ≠ cap') : cap ∈ (Step.apply s (.grant d e cap' a sh)).held c := by
  show _ ∈ upd (upd s.held d ((s.held d).filter fun x => decide (x ≠ cap'))) e (s.given d e cap') c
  rw [upd]
  split
  · rename_i he
    rw [State.given]
    split
    · exact .tail _ (he ▸ h)
    · exact List.mem_append_left _ (he ▸ h)
  · rw [upd]
    split
    · rename_i hd
      exact List.mem_filter.mpr ⟨hd ▸ h, decide_eq_true_iff.mpr (hne hd)⟩
    · exact h

theorem lose_entries {s : State} {cap : Cap} {e : Ctx × Loc × Nat × Nat} (h : e ∈ s.loseEntries c cap) : e.1 = c := by
  rw [State.loseEntries] at h
  split at h
  · split at h
    · rw [List.mem_singleton.mp h]
    · cases h
  · cases h

/-- A context gives the handle of a place back to context 0. -/
theorem give_step (hn : Names ρ t W) (hcw : c ∈ W) (hu : Carries decl hw ρ W R u me .many) (hk : R.key l = true)
    (ha : R.arr l = none) (h0 : R.num c = 0) (hne : me ≠ 0) (ho : decl.outside me = false)
    (h : Acts code hw u (.grant (ρ l) (ρ c) none) tr v me) :
    tr = [.back l] ∧ Carries decl hw ρ W (R.back l) v me .many ∧
      (v.ctl me).pc = (u.ctl me).pc + 1 := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  generalize hl : v.ctl me = m at h1
  have hreg : (u.ctl me).reg (ρ c) = 0 := (hu.num c hcw).trans h0
  have hL := hu.locks rfl
  have hop := hL.opens hk
  cases h1
  have hcap : (v.ctl me).cap = (u.ctl me).cap := by rw [hl]; rfl
  refine ⟨h3.trans (congrArg (fun k => [Exchange.back k]) hop.at_), ?_, rfl⟩
  have h2' : v.ref = Step.apply (Step.apply u.ref (.grant me ((u.ctl me).reg (ρ c)) ((u.ctl me).cap (ρ l)) none _))
      (.tick me d rd) := h2
  rw [hreg] at h2'
  -- what the context holds after it
  have hme' : (Step.apply u.ref (.grant me 0 ((u.ctl me).cap (ρ l)) none
      (joinLabel (joinLabel (cellLabel u.ref ((u.ctl me).cap (ρ l))) ((u.ctl me).capLab (ρ l)))
        ((u.ctl me).atJoin code).ctlLab))).held me =
      (u.ref.held me).filter fun x => decide (x ≠ (u.ctl me).cap (ρ l)) := by
    show upd (upd u.ref.held me _) 0 _ me = _
    rw [upd, if_neg hne, upd, if_pos rfl]
  have keep : ∀ cap : Cap, cap ∈ u.ref.held me → cap.loc ≠ ((u.ctl me).cap (ρ l)).loc → cap ∈
      (Step.apply u.ref (.grant me 0 ((u.ctl me).cap (ρ l)) none
        (joinLabel (joinLabel (cellLabel u.ref ((u.ctl me).cap (ρ l))) ((u.ctl me).capLab (ρ l)))
          ((u.ctl me).atJoin code).ctlLab))).held me := fun cap hm hne => by
    rw [hme']
    exact List.mem_filter.mpr ⟨hm, decide_eq_true_iff.mpr fun he => hne (congrArg Cap.loc he)⟩
  refine Carries.ticked (S := R.back l) hn (s := Step.apply u.ref (.grant me 0 ((u.ctl me).cap (ρ l)) none _))
    ⟨hu.world.same rfl rfl rfl
    rfl (fun e cap he hm => ?_) (fun e he h1 => (List.mem_append.mp he).elim (fun he => ?_) fun he =>
    hu.world.cache e he h1) hu.world.words, hu.ended, fun r hrw => ?_, hu.word, fun r hrw => ?_,
    fun a haw ws hs => ?_, fun a haw b hb hab h h' => ?_, fun a haw h => ?_, fun _ =>
      ⟨fun k hk' => ?_, fun h => absurd h hne, hL.mine, fun a haw h k x hx => ?_, hL.on, fun h =>
        absurd (rfl : ([] : List Nat) = []) h⟩⟩ h2'
  · have he0 : e ≠ 0 := fun h => by rw [h, hu.world.main] at he; cases he
    have hem : e ≠ me := fun h => by rw [h, ho] at he; cases he
    refine hu.world.held e cap he ?_
    have hm : cap ∈ upd (upd u.ref.held me _) 0 _ e := hm
    rw [upd, if_neg he0, upd, if_neg hem] at hm
    exact hm
  · rw [lose_entries he, ho] at h1
    cases h1
  · rw [hl]
    exact hu.num r hrw
  · rw [hl]
    exact hu.msg r hrw
  · rw [hcap]
    exact (hu.arr a haw ws hs)
  · rw [hcap]
    exact hu.apart a haw b hb hab h h'
  · have hg := hu.grip a haw h
    rw [hcap]
    refine ⟨keep _ hg.held fun he => ?_, hg.write, hg.gen⟩
    obtain ⟨_, x, hx, _⟩ := hop
    rw [← he] at hx
    exact h ((hL.tied a haw h l x hx).1 ▸ ha)
  · replace hk' : upd R.key l false k = true := hk'
    rw [upd] at hk'
    split at hk'
    · cases hk'
    · rename_i hkl
      obtain ⟨g1, g2, g3, x, g4, g5⟩ := hL.key k hk'
      rw [hcap]
      refine ⟨g1, keep _ g2 fun he => ?_, g3, x, g4, g5⟩
      obtain ⟨_, y, hy, _⟩ := hop
      rw [he] at g4
      have := g4.1.symm.trans hy.1
      cases this
      exact hkl (Option.some.inj (g4.2.2.symm.trans hy.2.2))
  · rw [hcap] at hx
    obtain ⟨g1, g2⟩ := hL.tied a haw h k x hx
    refine ⟨g1, ?_⟩
    show upd R.key l false a = true
    rw [upd, if_neg fun he : a = l => h (by rw [he]; exact ha)]
    exact g2

end Gabbro.Core.Lang.M0a
