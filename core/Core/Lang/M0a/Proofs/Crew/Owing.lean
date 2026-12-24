module

public import Core.Lang.M0a.Proofs.A.Mild
public import Core.Lang.M0a.Proofs.Crew.Team

/-
  What the contexts owe of the places of the locks, and what holds of the locks between the steps of a run: each step of
  the stage keeps both, where the lines of the program are in order.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {outside : Ctx → Bool} {cs qs locks : List Nat} {ranks : Nat → Nat} {s : State} {r : Step} {T : Team}
  {tr tr' : Ctx → List Exchange}

/-- A handle of a cell of context 0 that another context holds is one of the places it was given, and it did not give it
    back yet; and it runs. -/
def Owing (T : Team) (s : State) (tr : Ctx → List Exchange) : Prop :=
  ∀ c, c ≠ 0 → ∀ cap ∈ s.held c, s.creator cap.loc cap.gen = 0 → s.started c = true ∧ s.ended c = false ∧
    ∃ l ∈ T.gifts c, Opens s l cap ∧ .back l ∉ tr c

/-- Each lock has its rank, each place is of a lock that may have one, and who holds a lock has started. -/
structure Sealed (ranks : Nat → Nat) (locks : List Nat) (s : State) : Prop where
  ranks : ∀ l r, s.lockRank l = some r → r = ranks l
  places : ∀ l b x, LockPlace s l b x → l ∈ locks
  holders : ∀ l h, s.locks l = some h → s.started h.1 = true

/-- What the lines of the program say of a step on a lock or its place: the lock has its rank, the place is of a lock
    that may have one, it is given up when all others ended, and handed to a context that relies on it. -/
def Orderly (T : Team) (ranks : Nat → Nat) (locks : List Nat) (s : State) (tr : Ctx → List Exchange) : Step → Prop
  | .lockAcquire c l n => n = ranks l ∧ s.started c = true
  | .alloc c _ _ _ _ l _ _ _ _ => c = 0 → l ≠ 0 → l ∈ locks
  | .free c via _ _ => c = 0 → ∀ l x, LockPlace s l via.loc x → ∀ d, d ≠ 0 → s.started d = true → s.ended d = true
  | .share c d cap _ => c = 0 → ∃ l ∈ T.gifts d, Opens s l cap ∧ .back l ∉ tr d
  | _ => True

/-- Every step keeps what the contexts owe; `tr'` are the exchanges with those of the step. -/
theorem Owing.step (h : Owing T s tr) (ht : Tidy outside s) (hm : Mild outside cs qs s r)
    (h1 : ∀ l b d x y, LockPlace s l b x → LockPlace s l d y → b = d) (ho : Orderly T ranks locks s tr r)
    (hb : ∀ c l, .back l ∈ tr' c → .back l ∈ tr c ∨ ∃ d cap a sh, r = .grant c d cap a sh ∧ l = lockAt s cap) :
    Owing T (r.apply s) tr' := by
  have hno : (∀ c d cap a sh, r ≠ .grant c d cap a sh) → ∀ c l, .back l ∈ tr' c → .back l ∈ tr c := fun hn c l hl =>
    (hb c l hl).resolve_right fun ⟨_, _, _, _, h, _⟩ => hn _ _ _ _ _ h
  have same : ∀ {t : State} {l cap}, t.cells = s.cells → t.creator = s.creator → Opens s l cap → Opens t l cap :=
    fun g1 g2 ⟨h2, x, h3, h4⟩ => ⟨h2, x, (place_same g1 g2).mpr h3, h4⟩
  have pass : ∀ {t : State}, t.cells = s.cells → t.creator = s.creator →
    (∀ c, s.started c = true → t.started c = true) →
      (∀ c, ∀ cap ∈ t.held c, cap ∈ s.held c ∧ t.ended c = s.ended c) →
      (∀ c l, .back l ∈ tr' c → .back l ∈ tr c) → Owing T t tr' := fun g1 g2 g3 g4 g5 c hc cap hcap h0 => by
    obtain ⟨g6, g7⟩ := g4 c cap hcap
    rw [g2] at h0
    obtain ⟨h2, h3, l, h4, h5, h6⟩ := h c hc cap g6 h0
    exact ⟨g3 c h2, g7.trans h3, l, h4, same g1 g2 h5, fun hl => h6 (g5 c l hl)⟩
  have off : ∀ {c : Ctx}, c = 0 → outside c = true → False := fun h2 h3 => by
    rw [h2, ht.own] at h3
    cases h3
  cases r with
  | alloc c b n lb kd pu k ly ex sh =>
    have hno := hno nofun
    intro e he cap hcap h0
    have hcap : cap ∈ upd s.held c (⟨b, (s.cells b).elim 0 fun x => x.gen + 1, true⟩ :: s.held c) e := hcap
    have h0 : (if cap.loc = b ∧ cap.gen = (s.cells b).elim 0 fun x => x.gen + 1 then c else
      s.creator cap.loc cap.gen) = 0 := h0
    have hold : cap ∈ s.held e := by
      rw [upd] at hcap
      split at hcap
      · rename_i hec
        rcases List.mem_cons.mp hcap with rfl | hcap
        · rw [if_pos ⟨rfl, rfl⟩] at h0
          exact absurd (hec.trans h0) he
        · exact hec ▸ hcap
      · exact hcap
    obtain ⟨x, k1, k2, _⟩ := ht.known e cap hold
    rw [if_neg fun hx => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_of_le k2) (by
      rw [hx.2, ← hx.1, k1]
      exact Nat.le_refl _))] at h0
    obtain ⟨h2, h3, l, h4, ⟨h5, y, h6, h7⟩, h8⟩ := h e he cap hold h0
    have hne : cap.loc ≠ b := fun hx => by
      have := hm.2.1 y (hx ▸ h6.1)
      rw [h6.2.1] at this
      cases this
    refine ⟨h2, h3, l, h4, ⟨h5, y, ⟨(if_neg hne).trans h6.1, h6.2.1, (lockOf_eq ?_).trans h6.2.2⟩, h7⟩, fun hl =>
      h8 (hno e l hl)⟩
    exact if_neg fun hx => hne hx.1
  | free c via k sh =>
    have hno := hno nofun
    intro e he cap hcap h0
    have hcap : cap ∈ upd s.held c ((s.held c).filter fun x => x ≠ via) e := hcap
    have hold : cap ∈ s.held e := by
      rw [upd] at hcap
      split at hcap
      · rename_i hec
        exact hec ▸ (List.mem_filter.mp hcap).1
      · exact hcap
    obtain ⟨h2, h3, l, h4, ⟨h5, y, h6, h7⟩, h8⟩ := h e he cap hold h0
    have hne : cap.loc ≠ via.loc := fun hx => by
      obtain ⟨_, ⟨_, z, k1, _, k2⟩, _, k3, _⟩ := hm
      have k4 : y = z := Option.some.inj ((hx ▸ h6.1).symm.trans k1)
      have k5 := (lockOf_some h6.2.2).2.2
      rw [hx, k4, ← k2, k3] at k5
      rw [ho k5 l y (hx ▸ h6) e he h2] at h3
      cases h3
    exact ⟨h2, h3, l, h4, ⟨h5, y, ⟨(if_neg hne).trans h6.1, h6.2⟩, h7⟩, fun hl => h8 (hno e l hl)⟩
  | grant c d cap' a sh =>
    intro e he cap hcap h0
    obtain ⟨_, _, _, ⟨g1, g2⟩ | ⟨g1, g2, g3, g4, g5⟩⟩ := hm
    · have hold : cap ∈ s.held e := (given_mem hcap).resolve_right fun hx => by
        rw [hx.2] at h0
        exact off h0 g2
      obtain ⟨h2, h3, l, h4, h5, h6⟩ := h e he cap hold h0
      refine ⟨h2, h3, l, h4, same rfl rfl h5, fun hl => ?_⟩
      rcases hb e l hl with hl | ⟨_, _, _, _, hx, _⟩
      · exact h6 hl
      · cases hx
        rw [ht.hired c h2] at g1
        cases g1
    · subst g3
      have hcap : cap ∈ upd s.held c ((s.held c).filter fun x => decide (x ≠ cap')) e := by
        have hcap : cap ∈ upd (upd s.held c _) 0 _ e := hcap
        rw [upd, if_neg he] at hcap
        exact hcap
      have hold : cap ∈ s.held e ∧ (e = c → cap ≠ cap') := by
        rw [upd] at hcap
        split at hcap
        · rename_i hec
          have := List.mem_filter.mp hcap
          exact ⟨hec ▸ this.1, fun _ => decide_eq_true_iff.mp this.2⟩
        · exact ⟨hcap, fun hx => absurd hx ‹_›⟩
      obtain ⟨h2, h3, l, h4, h5, h6⟩ := h e he cap hold.1 h0
      refine ⟨h2, h3, l, h4, same rfl rfl h5, fun hl => ?_⟩
      rcases hb e l hl with hl | ⟨_, _, _, _, hx, hl⟩
      · exact h6 hl
      · cases hx
        obtain ⟨_, _, l', _, k1, _⟩ := h c g2 cap' ‹Usable s c cap'›.1 g5
        rw [k1.at_] at hl
        subst hl
        obtain ⟨k2, x, k3, k4⟩ := k1
        obtain ⟨k5, y, k6, k7⟩ := h5
        have k8 := h1 _ _ _ _ _ k3 k6
        have k9 : x = y := Option.some.inj (k3.1.symm.trans (k8 ▸ k6.1))
        refine hold.2 rfl ?_
        cases cap
        cases cap'
        cases k8
        cases k2
        cases k5
        rw [k9, ← k7] at k4
        cases k4
        rfl
  | share c d cap' sh =>
    have hback := hno nofun
    intro e he cap hcap h0
    rcases passed_mem hcap with hold | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3, l, h4, h5, h6⟩ := h e he cap hold h0
      exact ⟨h2, h3, l, h4, same rfl rfl h5, fun hl => h6 (hback e l hl)⟩
    · obtain ⟨_, _, ⟨_, g2⟩ | ⟨g1, _, g3, g4, _⟩⟩ := hm
      · exact (off h0 g2).elim
      · obtain ⟨l, h4, h5, h6⟩ := ho g1
        exact ⟨g3, g4, l, h4, same rfl rfl h5, fun hl => h6 (hback e l hl)⟩
  | endCtx c sh =>
    refine pass rfl rfl (fun _ => id) (fun e cap hcap => ?_) (hno nofun)
    have hcap : cap ∈ upd s.held c [] e := hcap
    show _ ∧ upd s.ended c true e = _
    rw [upd] at hcap ⊢
    split at hcap
    · cases hcap
    · exact ⟨hcap, if_neg ‹_›⟩
  | spawn a c d =>
    refine pass rfl rfl (fun e he => ?_) (fun _ _ hcap => ⟨hcap, rfl⟩) (hno nofun)
    show upd s.started c true e = true
    rw [upd]
    split
    · rfl
    · exact he
  | crash => exact fun _ _ _ hcap => by cases hcap
  | access | send | ask | clause | recv | allocFail | tick | touch | flushDev | writeBack | spec | noise | clockJump
  | spawnFail | join | mark | require | lockAcquire | lockWait | lockRelease =>
    exact pass rfl rfl (fun _ => id) (fun _ _ hcap => ⟨hcap, rfl⟩) (hno nofun)
  | _ => exact hm.elim

/-- Every step keeps what holds of the locks. -/
theorem Sealed.step (h : Sealed ranks locks s) (hm : Mild outside cs qs s r) (ho : Orderly T ranks locks s tr r) :
    Sealed ranks locks (r.apply s) := by
  have same : ∀ {t : State}, t.cells = s.cells → t.creator = s.creator → t.locks = s.locks → t.lockRank = s.lockRank →
      (∀ c, s.started c = true → t.started c = true) → Sealed ranks locks t := fun g1 g2 g3 g4 g5 =>
    ⟨by rw [g4]; exact h.ranks, fun l b x hx => h.places l b x ((place_same g1 g2).mp hx),
      by rw [g3]; exact fun l k hk => g5 _ (h.holders l k hk)⟩
  cases r with
  | alloc c b n lb kd pu k ly ex sh =>
    refine ⟨h.ranks, fun l d x hx => ?_, h.holders⟩
    by_cases hb : d = b
    · subst hb
      cases (if_pos rfl).symm.trans hx.1
      obtain ⟨g1, g2, g3⟩ := lockOf_some hx.2.2
      have g1 : pu = l := g1
      exact g1 ▸ ho ((if_pos ⟨rfl, rfl⟩).symm.trans g3) (g1 ▸ g2)
    · have hc : (Step.apply s (.alloc c b n lb kd pu k ly ex sh)).creator d x.gen = s.creator d x.gen :=
        if_neg fun h => hb h.1
      exact h.places l d x ⟨(if_neg hb).symm.trans hx.1, hx.2.1, (lockOf_eq hc).symm.trans hx.2.2⟩
  | free c via k sh =>
    refine ⟨h.ranks, fun l b x hx => ?_, h.holders⟩
    by_cases hb : b = via.loc
    · subst hb
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp ((if_pos rfl).symm.trans hx.1)
      cases hx.2.1
    · exact h.places l b x ⟨(if_neg hb).symm.trans hx.1, hx.2⟩
  | crash =>
    refine ⟨h.ranks, fun l b x hx => ?_, nofun⟩
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx.1
    cases hx.2.1
  | lockAcquire c l n =>
    refine ⟨fun k m hk => ?_, h.places, fun k p hk => ?_⟩
    · have hk : upd s.lockRank l (some n) k = some m := hk
      rw [upd] at hk
      split at hk
      · rename_i hkl
        cases hk
        rw [hkl]
        exact ho.1
      · exact h.ranks k m hk
    · have hk : upd s.locks l (some (c, n)) k = some p := hk
      rw [upd] at hk
      split at hk
      · cases hk
        exact ho.2
      · exact h.holders k p hk
  | lockRelease c l =>
    refine ⟨h.ranks, h.places, fun k p hk => ?_⟩
    have hk : (if k = l ∧ (s.locks l).map Prod.fst = some c then none else s.locks k) = some p := hk
    split at hk
    · cases hk
    · exact h.holders k p hk
  | spawn a c d =>
    refine same rfl rfl rfl rfl fun e he => ?_
    show upd s.started c true e = true
    rw [upd]
    split
    · rfl
    · exact he
  | access | send | ask | clause | recv | allocFail | tick | touch | flushDev | writeBack | spec | noise | clockJump
  | spawnFail | join | mark | require | lockWait | grant | share | endCtx => exact same rfl rfl rfl rfl fun _ => id
  | _ => exact hm.elim

end Gabbro.Core.Lang.M0a
