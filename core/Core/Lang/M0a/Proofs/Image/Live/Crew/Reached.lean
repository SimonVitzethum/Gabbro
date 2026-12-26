module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Able
public import Core.Trusted.Proofs.Platform.S.Stalls

/-
  A run of a text whose threads come to their end, with their ranks at its last state (`Reached`): every run of the
  image comes to one (`Going.reached`), and from there it can go on until a given thread has ended (`Going.ends`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- What the runs of a text need for each of its threads to come to its end: the text begins with threads that do, the
    host obliges, and there is always room for one thread more. -/
structure Going {Γ : Type} (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat) (g : Γ) :
    Prop where
  home : Home img os hw W
  tagged : Tagged img os hw W G tag
  host : Obliging os
  begins : ∀ r fl σ, Meets σ (Place.begin os W r fl) → Ends img os hw W G ⟨g, 0⟩ σ
  entry : img.decl.ctxOf (0, 0) = some (tag g)
  room : ∀ tr s, SRun img os hw (SState.start os) tr s → (∀ q ∈ tr, q.2 = .crash ∨ Tame q.2) →
    ∃ j < 2 ^ 64 - 1, s.threads j = none

/-- A run from the start, with the ranks of its threads. -/
structure Reached {Γ : Type} (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat)
    (R : Rates Γ) (S : Nat → Sight) (D : Nat → Deal) (B : Book) (s : SState) : Prop where
  run : SRun img os hw (SState.start os) tr s
  quiet : ∀ q ∈ tr, q.2 = .crash ∨ Tame q.2
  rated : Rated tr img os hw W G tag R S D B s

variable {Γ : Type} {tr tr' : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S : Nat → Sight} {D : Nat → Deal} {B : Book} {s s' : SState} {e : SEv} {k j : Nat} {g : Γ}

/-- A run whose steps are crashes and tame ones keeps what is agreed with the outside. -/
theorem quiet_keeps (h : ∀ q ∈ tr, q.2 = .crash ∨ Tame q.2) : OutsideKeeps tr img hw hw.confined :=
  ⟨fun _ _ _ _ _ h1 => ((h _ (List.mem_of_getElem? h1)).elim nofun id : False).elim,
    fun _ _ _ _ h1 => ((h _ (List.mem_of_getElem? h1)).elim nofun id : False).elim⟩

theorem quiet_snoc (h : ∀ q ∈ tr, q.2 = .crash ∨ Tame q.2) (he : e = .crash ∨ Tame e) :
    ∀ q ∈ tr ++ [(s, e)], q.2 = .crash ∨ Tame q.2 := fun q hq => by
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · cases List.mem_singleton.mp hq
    exact he

theorem run_snoc {u : SState} (h : SRun img os hw u tr s) (hs : SStep img.code os hw s e s') :
    SRun img os hw u (tr ++ [(s, e)]) s' := by
  induction h with
  | nil => exact .cons hs (.nil _)
  | cons h1 _ ih => exact .cons h1 (ih hs)

/-- The only thread after a start of the machine tells the first tale and has a rank. -/
theorem Going.fresh (H : Going img os hw W G tag g) {r : GReg → Nat} {fl : Flags} (h : Kept tr img os W S D B s)
    (h1 : Fresh.Alone os W S s r fl) : ∃ R : Rates Γ, (∀ k, R.tale k = g) ∧
      Rated tr img os hw W G tag R S D B s := by
  obtain ⟨q, f, h2⟩ := H.begins r fl _ h1.meets
  refine ⟨⟨fun _ => g, fun _ => q, fun _ => f⟩, fun _ => rfl, h, fun k ⟨t, h3, _⟩ => ?_, fun k t h3 _ => ?_⟩
  · obtain ⟨rfl, _⟩ := h1.only k t h3
    exact h2
  · obtain ⟨_, rfl⟩ := h1.only k t h3
    exact H.entry

/-- A tame step takes the ranks of a run on. -/
theorem Reached.next (H : Going img os hw W G tag g) (h : Reached tr img os hw W G tag R S D B s)
    (hs : SStep img.code os hw s e s') (he : Tame e) : ∃ R' S' D' B',
      Reached (tr ++ [(s, e)]) img os hw W G tag R' S' D' B' s' ∧
      (Drops (2 ^ 64 - 1) (R'.of s') (R.of s) ∨ R' = R ∧ Rests R os s e s' S S') ∧
      Carried G img os s e s' R.tale S S' R'.tale ∧ Booked tr img os W B s e B' s' :=
  let ⟨R', S', D', B', h1, h2⟩ := h.rated.goes H.home H.tagged hs he
  ⟨R', S', D', B', ⟨run_snoc h.run hs, quiet_snoc h.quiet (.inr he), h1⟩, h2⟩

/-- And so does a crash, after which one thread is there, which tells the first tale. -/
theorem Reached.fell (H : Going img os hw W G tag g) (h : Reached tr img os hw W G tag R S D B s)
    (hs : SStep img.code os hw s .crash s') : ∃ (R' : Rates Γ) (S' : Nat → Sight) (D' : Nat → Deal) (B' : Book)
      (r : GReg → Nat) (fl : Flags),
      Reached (tr ++ [(s, .crash)]) img os hw W G tag R' S' D' B' s' ∧ (∀ k, R'.tale k = g) ∧
        Fresh.Alone os W S' s' r fl :=
  let ⟨S', D', B', h1, h2⟩ := h.rated.kept.crash H.home hs
  let ⟨R', h4, h3⟩ := H.fresh h1 h2
  ⟨R', S', D', B', _, _, ⟨run_snoc h.run hs, quiet_snoc h.quiet (.inl rfl), h3⟩, h4, h2⟩

theorem Reached.fall (H : Going img os hw W G tag g) (h : Reached tr img os hw W G tag R S D B s)
    (hs : SStep img.code os hw s .crash s') : ∃ R' S' D' B',
      Reached (tr ++ [(s, .crash)]) img os hw W G tag R' S' D' B' s' :=
  let ⟨R', S', D', B', _, _, h1, _⟩ := h.fell H hs
  ⟨R', S', D', B', h1⟩

/-- Every step of the image is tame or a crash. -/
theorem Reached.tame (H : Going img os hw W G tag g) (h : Reached tr img os hw W G tag R S D B s)
    (hout : OutsideKeeps (tr ++ (s, e) :: tr') img hw hw.confined) (hc : (tr ++ (s, e) :: tr').Cold)
    (hs : SStep img.code os hw s e s') : Tame e ∨ e = .crash := by
  have h1 : Onward tr s (tr ++ (s, e) :: tr') := ⟨⟨_, _, rfl⟩, hc⟩
  have h2 := h.rated.kept.crew (P := fun k τ => τ = S k ∧ Up s k) h1 fun k t h2 h3 => ⟨rfl, t, h2, h3⟩
  refine h2.tame (Q := fun k _ => Fates img os hw W G R S k) H.home.firm (h.rated.kept.lasting' h1) hout
    (fun k σ ⟨h3, h4⟩ _ => ?_) (by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) hs
  subst h3
  exact (h.rated.fates H.tagged h4).1

/-- **At the start** one thread is there, which tells the first tale. -/
theorem Going.begun (H : Going img os hw W G tag g) : ∃ (R : Rates Γ) (S : Nat → Sight) (D : Nat → Deal) (B : Book)
    (r : GReg → Nat) (fl : Flags), Reached [] img os hw W G tag R S D B (SState.start os) ∧ (∀ k, R.tale k = g) ∧
      Fresh.Alone os W S (SState.start os) r fl :=
  let ⟨S, D, B, h1, h2⟩ := Kept.first H.home
  let ⟨R, h4, h3⟩ := H.fresh h1 h2
  ⟨R, S, D, B, _, _, ⟨.nil _, nofun, h3⟩, h4, h2⟩

theorem Going.first (H : Going img os hw W G tag g) : ∃ R S D B,
    Reached [] img os hw W G tag R S D B (SState.start os) :=
  let ⟨R, S, D, B, _, _, h1, _⟩ := H.begun
  ⟨R, S, D, B, h1⟩

/-- **Every run of the image has ranks for its threads.** -/
theorem Going.reached (H : Going img os hw W G tag g) (hr : SRun img os hw (SState.start os) tr s)
    (hout : OutsideKeeps tr img hw hw.confined) : ∃ R S D B, Reached tr img os hw W G tag R S D B s := by
  have hc := run_cold H.home.firm hr
  have key : ∀ (rest pre : STrace) (u : SState), tr = pre ++ rest → SRun img os hw u rest s →
      (∃ R S D B, Reached pre img os hw W G tag R S D B u) → ∃ R S D B, Reached tr img os hw W G tag R S D B s := by
    intro rest
    induction rest with
    | nil =>
      intro pre u h1 h2 h3
      cases h2
      rw [List.append_nil] at h1
      exact h1 ▸ h3
    | cons q rest ih =>
      intro pre u h1 h2 ⟨R, S, D, B, h3⟩
      cases h2 with
      | @cons _ v _ e _ h4 h5 =>
        refine ih (pre ++ [(u, e)]) v (h1.trans (List.append_assoc pre [(u, e)] rest).symm) h5 ?_
        rcases h3.tame H (h1 ▸ hout) (h1 ▸ hc) h4 with h6 | rfl
        · obtain ⟨R', S', D', B', h7, _⟩ := h3.next H h4 h6
          exact ⟨R', S', D', B', h7⟩
        · exact h3.fall H h4
  exact key tr [] _ rfl hr H.first

/-- A tame step after which a ripe thread is nearer to its next step. -/
theorem Reached.nearer (H : Going img os hw W G tag g) (h : Reached tr img os hw W G tag R S D B s)
    (hk : Ripe img os W R s S k) : ∃ e s', SStep img.code os hw s e s' ∧ Tame e ∧
      ((∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) := by
  by_cases h1 : bufOf s k = []
  · obtain ⟨e, s', h2, _, h3, h4⟩ := h.rated.able H.home H.tagged H.host (H.room _ _ h.run h.quiet) hk h1
    exact ⟨e, s', h2, h3, .inr h4⟩
  · obtain ⟨t, h2, _⟩ := hk.1
    rw [bufOf_some h2] at h1
    obtain ⟨p, rest, h3⟩ := List.exists_cons_of_ne_nil h1
    exact ⟨_, _, .drain h2 h3, trivial, .inl ⟨p, rfl⟩⟩

/-- How far a thread is from the next step that takes a rank down. -/
def far (R : Rates Γ) (s : SState) (S : Nat → Sight) (k : Nat) : Nat :=
  (bufOf s k).length + lapse (R.lap k) (S k).t.rip

/-- **From every state the run can go on until a given thread has ended**, by tame steps alone. -/
theorem Going.ends (H : Going img os hw W G tag g) : ∀ {tr R S D B s}, Reached tr img os hw W G tag R S D B s → Up s k →
    ∃ tr' s', SRun img os hw s tr' s' ∧ (∀ q ∈ tr', Tame q.2) ∧ ¬ Up s' k := by
  suffices h : ∀ (f : Nat → Option Ordinal.{0}) {tr R S D B s}, Reached tr img os hw W G tag R S D B s → R.of s = f →
      Up s k → ∃ tr' s', SRun img os hw s tr' s' ∧ (∀ q ∈ tr', Tame q.2) ∧
          ¬ Up s' k by
    intro tr R S D B s h1
    exact h _ h1 rfl
  intro f
  induction f using (Drops.wf (α := Ordinal.{0}) (2 ^ 64 - 1)).induction with
  | _ f ih =>
    suffices h : ∀ (n : Nat) {tr R S D B s j}, Reached tr img os hw W G tag R S D B s → R.of s = f → Up s k →
        Ripe img os W R s S j → far R s S j = n → ∃ tr' s', SRun img os hw s tr' s' ∧ (∀ q ∈ tr', Tame q.2) ∧
          ¬ Up s' k by
      intro tr R S D B s h1 h2 h3
      obtain ⟨_, h4⟩ := h1.rated.someone H.tagged h3
      exact h _ h1 h2 h3 h4 rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro tr R S D B s j h1 h2 h3 h4 h5
      obtain ⟨e, s', h6, h7, h8⟩ := h1.nearer H h4
      by_cases h9 : Up s' k
      · have go : (∃ tr' s'', SRun img os hw s' tr' s'' ∧ (∀ q ∈ tr', Tame q.2) ∧ ¬ Up s'' k) →
            ∃ tr' s', SRun img os hw s tr' s' ∧ (∀ q ∈ tr', Tame q.2) ∧ ¬ Up s' k := fun ⟨tr', s'', g1, g2, g3⟩ =>
          ⟨_, s'', .cons h6 g1, fun q hq => by
            rcases List.mem_cons.mp hq with rfl | hq
            · exact h7
            · exact g2 q hq, g3⟩
        obtain ⟨R', S', D', B', h10, h11 | ⟨rfl, h11⟩, _⟩ := h1.next H h6 h7
        · exact go (ih _ (h2 ▸ h11) h10 rfl h9)
        · obtain ⟨g1, g2, g3, g4, g5⟩ := h1.rated.stays h6 h7 h10.rated h11 h4
          have g6 : far R' s' S' j < n := by
            rw [← h5]
            rcases h8 with h8 | h8
            · exact Nat.add_lt_add_of_lt_of_le (g4 h8) g3
            · exact Nat.add_lt_add_of_le_of_lt g2 (g5 h8)
          refine go (ihn _ g6 h10 ?_ h9 g1 rfl)
          rw [← h2]
          funext i
          by_cases h12 : Up s i
          · rw [Rates.of_up h12, Rates.of_up ((h11.up i).mpr h12)]
          · rw [Rates.of_down h12, Rates.of_down fun h13 => h12 ((h11.up i).mp h13)]
      · exact ⟨_, s', .cons h6 (.nil _), fun q hq => by
          cases List.mem_singleton.mp hq
          exact h7, h9⟩

end Gabbro.Core.S.Ledger
