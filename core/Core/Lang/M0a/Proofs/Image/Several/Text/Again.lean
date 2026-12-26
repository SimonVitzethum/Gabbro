module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Runs
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Firm

/-
  The runs of a text that is safe from each start of the machine on, the first and every one after a crash
  (`From.follows`, `From.runs`, `Team.legs`): whatever the host answers and the parties do, however often the machine
  crashes, and with every trap the machine has.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {n : Nat} {tr : STrace} {s s' : SState} {r :
    GReg → Nat}
  {fl : Flags} {P : Nat → Sight → Prop} {D : Nat → Deal} {B : Book} {Γ : Type} {G : Trail Γ}

/-- The place at which the machine starts with the registers `r` and the flags `fl`, and memory is zero: the
    thread owns every byte of the image but those of the locks. -/
def Place.begin (os : Os) (W : Sites) (r : GReg → Nat) (fl : Flags) : Place where
  at_ := 0
  reg q := word (r q)
  flags := (· = fl)
  own b := Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
  val _ := 0
  stand _ := .out
  clean := True
  alone := True
  deal := ⟨fun _ _ => True, fun _ => none⟩

/-- **The machine at a start fits the books of a start**, whatever was accessed before a crash. -/
theorem Crew.begin (h : ∀ σ, Meets σ (Place.begin os W r fl) → P 0 σ)
    (ht : s.threads = fun k => if k = 0 then some (Thread.start r fl) else none) (hm : ∀ b, s.mem b = 0)
    (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b) (hl : s.mapped = os.loaded)
    (hb : ∀ i < n, ∀ b, Hits tr img i b → CrashBetween tr i n) :
    Crew tr img os W P (fun _ => ⟨fun _ _ => True, fun _ => none⟩) n (Book.first os W) s := by
  have only : ∀ {k t}, s.threads k = some t → k = 0 ∧ t = Thread.start r fl := fun {k t} h1 => by
    rw [ht] at h1
    change (if k = 0 then some _ else none) = _ at h1
    split at h1
    · cases h1
      exact ⟨by assumption, rfl⟩
    · cases h1
  refine ⟨fun j hj => ?_, fun k t h1 _ => ?_, ⟨fun _ _ _ _ _ _ h1 => (nomatch h1),
    fun k k' _ _ _ h1 _ h2 _ _ _ => (only h1).1.trans (only h2).1.symm⟩, fun _ _ =>
      ⟨fun _ h1 => hl ▸ h1, fun b hlt => ?_⟩⟩
  · rw [ht]
    refine if_neg fun h1 => ?_
    rw [h1] at hj
    exact absurd hj (Nat.not_le.mpr (Nat.sub_pos_of_lt (small_word (by decide))))
  · obtain ⟨rfl, rfl⟩ := only h1
    refine ⟨⟨_, fun b => Covered os.loaded b ∧ ∀ l, ¬ W.Of l b, mask _ s.mem, fun _ => .out, True, True,
      ⟨fun _ _ => True, fun _ => none⟩⟩, ⟨rfl, fun b => ⟨fun h1 => first_in h1, fun h1 =>
        Classical.byContradiction fun h2 => by cases (first_out h2).symm.trans h1⟩, rfl,
        fun _ h1 => (nomatch h1), fun _ => rfl, fun _ j => Iff.rfl⟩, h _ ?_, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, fun _ => Iff.rfl, fun b h1 => (mask_in h1).trans (hm b), rfl, id, id, rfl⟩
  · by_cases h1 : Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
    · exact .inl (hl ▸ h1.1)
    · by_cases h3 : Covered os.loaded b
      · exact .inl (hl ▸ h3)
      refine .inr ⟨first_out h1, fun l h4 => h3 (hw' l b h4 hlt), fun i hi h2 => .inl (hb i hi b h2),
        fun _ _ h2 => (nomatch h2)⟩

theorem run_cold (hF : Firm img os hw) (hr : SRun img os hw s tr s') : tr.Cold := fun i u h => by
  obtain ⟨v, hs, _⟩ := hr.at_ h
  cases hs with
  | crashWarm hg =>
    have h1 := hg.2
    rw [hF.noPartialReset] at h1
    cases h1

theorem crash_untouched (h : tr[n]? = some (s, .crash)) (b : Nat) : ¬ Hits tr img n b := fun ⟨x, h1, _⟩ => by
  have h2 : tr.access img n = none := by rw [STrace.access, h]
  rw [STrace.touches, h] at h1
  change x ∈ (tr.access img n).toList.map _ at h1
  rw [h2] at h1
  cases h1

/-- The event `e` takes the tales `γ` of the threads to others: that of the thread that steps goes on as its instruction
    shows, a started thread gets the one it is born with, and every other one stays. -/
inductive Retold (G : Trail Γ) (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (n : Nat) (B : Book)
    (s : SState) (e : SEv) (B' : Book) (s' : SState) (γ : Nat → Γ) : (Nat → Γ) → Prop
  | idle : howOf os e = none → (∀ k a, e ≠ .flush k a) → Retold G tr img os hw W n B s e B' s' γ γ
  | step {γ' : Nat → Γ} {k : Nat} {t : Thread} {σ : Sight} {w : How} : howOf os e = some (k, w) →
      s.threads k = some t → t.done = false → Sees tr img W n B s k t σ → Kin s σ → Safe img os hw W G ⟨γ k, k⟩ σ →
      (∀ j, j ≠ k → s.threads j ≠ none → γ' j = γ j) → (w = .gone → G.link (γ k) σ .gone σ (γ' k)) →
      (w ≠ .gone → ∀ t', s'.threads k = some t' → t'.done = false → ∃ τ, Sees tr img W (n + 1) B' s' k t' τ ∧
        Safe img os hw W G ⟨γ' k, k⟩ τ ∧
          (G.link (γ k) σ w τ (γ' k) ∨ G.Rests img (γ k) σ ∧ w = .on ∧ γ' k = γ k)) →
      (∀ j t', j ≠ k → s.threads j = none → s'.threads j = some t' → t'.done = false →
        ∃ τ, Sees tr img W (n + 1) B' s' j t' τ ∧ Safe img os hw W G ⟨γ' j, j⟩ τ ∧ G.born (γ k) σ j τ (γ' j)) →
      Retold G tr img os hw W n B s e B' s' γ γ'

/-- All threads that run are safe, each with its tale. -/
abbrev Tales (G : Trail Γ) (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (γ : Nat → Γ) (D : Nat → Deal)
    (n : Nat) (B : Book) (s : SState) : Prop :=
  Crew tr img os W (fun k τ => Safe img os hw W G ⟨γ k, k⟩ τ) D n B s

/-- A thread that ended by the event `e` runs no more. -/
theorem gone_done {k : Nat} {t : Thread} {e : SEv} (hs : SStep img.code os hw s e s') (he : Tame e)
    (h : howOf os e = some (k, .gone)) (h1 : s'.threads k = some t) : t.done = true := by
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from he)
    obtain ⟨u, h2, h3, h4, h5, rfl, _⟩ := step_call hs
    have h6 : (j, if os.exits nn then How.gone else .on) = (k, .gone) := Option.some.inj h
    cases h7 : os.exits nn with
    | false =>
      rw [h7] at h6
      cases h6
    | true =>
      cases congrArg Prod.fst h6
      rw [h4] at h7
      cases (if_pos rfl).symm.trans h1
      exact h7
  | _ => cases h

/-- **A tame step takes the tales of the threads on.** -/
theorem Tales.goes {γ : Nat → Γ} {e : SEv} (hI : Tales G.shut tr img os hw W γ D n B s) (hP : Tame e)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os)
    (hw' : World tr img W n B s) (ho : Ordered tr img W n B) (hn : tr[n]? = some (s, e))
    (hs : SStep img.code os hw s e s') : ∃ B' D' γ', Act tr img os W n B s e s' B' ∧
      Tales G.shut tr img os hw W γ' D' (n + 1) B' s' ∧ Retold G.shut tr img os hw W n B s e B' s' γ γ' := by
  obtain ⟨B', D', P', h1, h2, h3⟩ := Crew.goes hI
    (Q := fun k σ w j τ => G.shut.Past img (Safe img os hw W G.shut) ⟨γ k, k⟩ σ w j τ)
    hmap hun hdis (fun k σ h hd => h.goes hd) hw' ho hn hs hP
  cases h3 with
  | idle h3 h4 => exact ⟨B', D', γ, h1, h2, .idle h3 h4⟩
  | @step k t σ w a1 a2 a3 a4 a0 a5 a6 =>
    have each : ∀ j, ∃ g : Γ, (j ≠ k → s.threads j ≠ none → g = γ j) ∧
        (j = k → w = .gone → G.shut.link (γ k) σ .gone σ g) ∧
        ∀ t', s'.threads j = some t' → t'.done = false → ∃ τ, Sees tr img W (n + 1) B' s' j t' τ ∧
          Safe img os hw W G.shut ⟨g, j⟩ τ ∧ τ.deal = D' j ∧
          (j = k → G.shut.link (γ k) σ w τ g ∨ G.shut.Rests img (γ k) σ ∧ w = .on ∧ g = γ k) ∧
          (j ≠ k → s.threads j = none → G.shut.born (γ k) σ j τ g) := fun j => by
      by_cases hj : j = k
      · subst hj
        by_cases hw : w = .gone
        · subst hw
          obtain ⟨g, _, ⟨_, h4 | ⟨_, h4, _⟩⟩ | ⟨h4, _⟩⟩ := a6 rfl
          · exact ⟨g, fun h => absurd rfl h, fun _ _ => h4, fun t' h5 h6 => by
              cases (gone_done hs hP a1 h5).symm.trans h6⟩
          · cases h4
          · exact absurd rfl h4
        · by_cases hl : ∃ t', s'.threads j = some t' ∧ t'.done = false
          · obtain ⟨t', h5, h6⟩ := hl
            obtain ⟨τ, h7, h8, h9⟩ := h2.each j t' h5 h6
            rcases h8 with ⟨_, g, h10, ⟨_, h11⟩ | ⟨h11, _⟩⟩ | ⟨h8, _⟩ | ⟨h8, _⟩
            · refine ⟨g, fun h => absurd rfl h, fun _ h => absurd h hw, fun u h12 _ => ?_⟩
              cases h5.symm.trans h12
              exact ⟨τ, h7, h10 hw, h9, fun _ => h11, fun h => absurd rfl h⟩
            · exact absurd rfl h11
            · exact absurd rfl h8
            · exact absurd rfl h8
          · exact ⟨γ j, fun _ _ => rfl, fun _ h => absurd h hw, fun t' h5 h6 => absurd ⟨t', h5, h6⟩ hl⟩
      · cases h4 : s.threads j with
        | some u =>
          refine ⟨γ j, fun _ _ => rfl, fun h => absurd h hj, fun t' h5 h6 => ?_⟩
          obtain ⟨τ, h7, h8, h9⟩ := h2.each j t' h5 h6
          rcases h8 with ⟨h8, _⟩ | ⟨_, h8, _⟩ | ⟨_, _, h8⟩
          · exact absurd h8 hj
          · cases h8.symm.trans h4
          · exact ⟨τ, h7, h8, h9, fun h => absurd h hj, fun _ h => nomatch h⟩
        | none =>
          by_cases hl : ∃ t', s'.threads j = some t' ∧ t'.done = false
          · obtain ⟨t', h5, h6⟩ := hl
            obtain ⟨τ, h7, h8, h9⟩ := h2.each j t' h5 h6
            rcases h8 with ⟨h8, _⟩ | ⟨_, _, g, h10, ⟨h11, _⟩ | ⟨_, h11⟩⟩ | ⟨_, h8, _⟩
            · exact absurd h8 hj
            · exact absurd h11 hj
            · refine ⟨g, fun _ h => absurd rfl h, fun h => absurd h hj, fun u h12 _ => ?_⟩
              cases h5.symm.trans h12
              exact ⟨τ, h7, h10 nofun, h9, fun h => absurd h hj, fun _ _ => h11⟩
            · exact absurd h4 h8
          · exact ⟨γ j, fun _ _ => rfl, fun h => absurd h hj, fun t' h5 h6 => absurd ⟨t', h5, h6⟩ hl⟩
    choose γ' h4 h5 h6 using each
    refine ⟨B', D', γ', h1, ⟨h2.few, fun j t' h7 h8 => ?_, h2.bound, h2.land⟩,
      .step a1 a2 a3 a4 a0 a5 h4 (h5 k rfl) (fun _ t' h7 h8 => ?_) fun j t' h7 h9 h10 h11 => ?_⟩
    · obtain ⟨τ, h9, h10, h11, _⟩ := h6 j t' h7 h8
      exact ⟨τ, h9, h10, h11⟩
    · obtain ⟨τ, h9, h10, _, h11, _⟩ := h6 k t' h7 h8
      exact ⟨τ, h9, h10, h11 rfl⟩
    · obtain ⟨τ, h12, h13, _, _, h14⟩ := h6 j t' h10 h11
      exact ⟨τ, h12, h13, h14 h7 h9⟩

/-- **A text whose every start is safe runs with books, and each thread follows its tale**, under all the image admits:
    what holds of the tales at every start, and is kept by every step that takes them on, holds at the end. -/
theorem From.follows (hF : Firm img os hw) (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b)
    (γ₀ : (GReg → Nat) → Flags → Γ) (h : ∀ r fl, From img os hw W G.shut ⟨γ₀ r fl, 0⟩ (Place.begin os W r fl))
    {R : Nat → (Nat → Γ) → Book → SState → Prop}
    (hstart : R 0 (fun _ => γ₀ os.startRegs os.startFlags) (Book.first os W) (SState.start os))
    (hstep : ∀ n γ D B s e B' γ' s', R n γ B s → Tales G.shut tr img os hw W γ D n B s → World tr img W n B s →
      Ordered tr img W n B → tr[n]? = some (s, e) → SStep img.code os hw s e s' → Tame e →
      Act tr img os W n B s e s' B' → Retold G.shut tr img os hw W n B s e B' s' γ γ' → R (n + 1) γ' B' s')
    (hcrash : ∀ n γ D B s s', R n γ B s → Tales G.shut tr img os hw W γ D n B s → World tr img W n B s →
      tr[n]? = some (s, .crash) → SStep img.code os hw s .crash s' →
      R (n + 1) (fun _ => γ₀ (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1))) (Book.first os W) s')
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) :
    (∃ K, Books tr img W K) ∧ s'.stopping = [] ∧
      ∃ γ D B, R tr.length γ B s' ∧ Tales G.shut tr img os hw W γ D tr.length B s' := by
  have hcase : ∀ (γ : Nat → Γ) k σ, Safe img os hw W G.shut ⟨γ k, k⟩ σ → σ.t.done = false →
      Case img os hw W (G.shut.Past img (Safe img os hw W G.shut) ⟨γ k, k⟩ σ) k σ := fun _ _ _ h1 hd => h1.goes hd
  have zero : ∀ (x : Bytes) b, (if os.persistent b = true then x b else 0) = 0 := fun x b => by
    rw [hF.persistent]
    rfl
  have h0 : Tales G.shut tr img os hw W (fun _ => γ₀ os.startRegs os.startFlags) _ 0 (Book.first os W)
      (SState.start os) :=
    Crew.begin (P := fun k τ => Safe img os hw W G.shut ⟨_, k⟩ τ) (h os.startRegs os.startFlags) rfl
      (fun b => zero (fun b => os.startDurable b % 256) b) hw' rfl
      fun i hi => absurd hi (Nat.not_lt_zero i)
  have h0m : ∀ b, (SState.start os).mem b = 0 := zero (fun b => os.startDurable b % 256)
  obtain ⟨K, h1, _, B, ⟨γ, D, h2, h3⟩, h4⟩ := SRun.books hr (run_cold hF hr) hmap hun (first_fresh h0m)
    (I := fun n B s => (∃ γ D, Tales G.shut tr img os hw W γ D n B s ∧ R n γ B s) ∧ Lasting tr img n s)
    ⟨⟨_, _, h0, hstart⟩, fun g hg => absurd hg (Nat.not_lt_zero g), rfl, hF.loaded⟩
    fun n B s e s'' ⟨⟨γ, D, h1, hR⟩, h2⟩ h3 h4 h5 h6 => by
      rcases h1.tame hF h2 hout (hcase γ) h5 h6 with h7 | rfl
      · obtain ⟨B', D', γ', h8, h9, h10⟩ := h1.goes h7 hmap hun hdis h3 h4 h5 h6
        exact ⟨B', h8, ⟨γ', D', h9, hstep n γ D B s e B' γ' s'' hR h1 h3 h4 h5 h6 h7 h8 h10⟩,
          h2.goes hF h1 (hcase γ) h5 h6 h7⟩
      · have hR' := hcrash n γ D B s s'' hR h1 h3 h5 h6
        cases h6 with
        | crash =>
          refine ⟨Book.first os W, .crash rfl first_book (fun _ => Iff.rfl) (first_words (zero s.durable)), ⟨_, _,
              Crew.begin
            (P := fun k τ => Safe img os hw W G.shut ⟨_, k⟩ τ) (h (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1))) rfl (zero s.durable) hw' rfl
              fun i hi b h7 => ?_, hR'⟩, fun g hg u k nn args r ps h7 => ?_, rfl, hF.loaded⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact ⟨n, s, hi, Nat.lt_succ_self n, h5⟩
            · exact absurd h7 (crash_untouched h5 b)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hg with hg | rfl
            · exact h2.calls g hg _ _ _ _ _ _ h7
            · cases h5.symm.trans h7
  exact ⟨⟨K, h1⟩, h4.still, γ, D, B, h3, h2⟩

/-- **A text whose every start is safe runs with books**, under all the image admits. -/
theorem From.runs {g : Γ} (hF : Firm img os hw) (hw' : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b)
    (h : ∀ r fl, From img os hw W G.shut ⟨g, 0⟩ (Place.begin os W r fl))
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) : ∃ K, Books tr img W K :=
  (From.follows (R := fun _ _ _ _ => True) hF hw' (fun _ _ => g) h trivial (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      trivial)
    (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) hr hout hmap hun hdis).1

/-- **No run of the text of two contexts has a race, also at what context 1 left; the lock has one holder at a time, and
    the discipline of the locks holds**, whatever the bodies are, under all the image admits. -/
theorem Team.legs {π : Plan} (h : Team img os hw W Never π) (g : π.Sound img os W) (hF : Firm img os hw)
    (hr : SRun img os hw (SState.start os) tr s') (hout : OutsideKeeps tr img hw hw.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : Apart os) :
    RaceFree tr img ∧ LockExclusive tr img ∧ LockDiscipline tr img :=
  let ⟨_, h1⟩ := From.runs (G := Trail.free Never) (g := ()) hF g.locks (fun r fl => h.first_safe g (p := Place.begin
      os W r fl) rfl g.loaded
    (fun _ => rfl) rfl) hr hout hmap hun hdis
  ⟨h1.raceFree, h1.lockExclusive, h1.lockDiscipline⟩

end Gabbro.Core.S.Ledger
