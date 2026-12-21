module

public import Core.Trusted.Proofs.Ref.Independent.CrashEffect

/-
  Crash consistency follows from crash images in a memory-safe run from the start. Along the run every word
  keeps three sources: its durable contents come from an update that set it or a write a persist after it
  made durable, and no later update is certainly durable; its contents come from the last update since the
  last crash, or are its durable contents; every value a cache may write back comes from a write after which
  nothing set or persisted the word. So every contents a crash falls back to in machine A, durable or written
  back, is a crash image.
-/

@[expose] public section

namespace Gabbro.Core.Ref

section
variable (init : State) (run : Run)

/-- The durable contents of `l` at step `n` have a source. -/
def DurSrc (n : Nat) (l : Loc) : Prop :=
  (∃ u r, run[u]? = some r ∧ u < n ∧ r.updateValue (init.after (run.take u)) l ((init.after (run.take n)).durable l) ∧
    (r.setsWord (init.after (run.take u)) l ∨
      (r.writesWord l ∧ ∃ p, PersistsStep init run p l ∧ u < p ∧ p < n ∧ NoCrashStep run u p)) ∧
    ∀ u', u < u' → u' < n → UpdatesStep init run u' l → MustPersistStep init run u' l n → False) ∨
  ((init.after (run.take n)).durable l = 0 ∧
    ∀ u, u < n → UpdatesStep init run u l → MustPersistStep init run u l n → False)

/-- The contents of `l` at step `n` come from the last update since the last crash, or are its durable
    contents and every update lies before a crash. -/
def WordSrc (n : Nat) (l : Loc) : Prop :=
  (∃ w r, run[w]? = some r ∧ w < n ∧ (r.writesWord l ∨ r.setsWord (init.after (run.take w)) l) ∧
    r.updateValue (init.after (run.take w)) l ((init.after (run.take n)).word l) ∧ NoCrashStep run w n ∧
    ∀ u', w < u' → u' < n → UpdatesStep init run u' l → False) ∨
  ((init.after (run.take n)).word l = (init.after (run.take n)).durable l ∧
    ∀ u, u < n → UpdatesStep init run u l → ∃ c, u < c ∧ c < n ∧ (run[c]? = some Step.crash ∨ run[c]? = some Step.crashWarm))

/-- The value `v` a cache may write back to `l` at step `n` comes from a write after which nothing set or
    persisted the word and no crash came. -/
def DirtyWit (n : Nat) (l : Loc) (v : Nat) : Prop :=
  ∃ w r, run[w]? = some r ∧ w < n ∧ r.writesWord l ∧ r.updateValue (init.after (run.take w)) l v ∧ NoCrashStep run w n ∧
    ∀ u', w < u' → u' < n → (¬ ∃ r', run[u']? = some r' ∧ r'.setsWord (init.after (run.take u')) l) ∧
      ¬ PersistsStep init run u' l

end

theorem noCrash_succ {run : Run} {a n : Nat} {r : Step} (h : NoCrashStep run a n) (hk : run[n]? = some r)
    (hr : r ≠ Step.crash ∧ r ≠ Step.crashWarm) : NoCrashStep run a (n + 1) := by
  intro k hk' h1 h2
  rcases Nat.lt_or_ge k n with hlt | hge
  · exact h k hk' h1 hlt
  · have e : k = n := by omega
    rw [e, hk] at hk'
    rcases hk' with hk' | hk'
    · exact hr.1 (Option.some.inj hk')
    · exact hr.2 (Option.some.inj hk')

theorem noCrash_next {run : Run} {n : Nat} : NoCrashStep run n (n + 1) := fun _ _ h1 h2 => by omega

theorem mustPersist_down {init : State} {run : Run} {u n : Nat} {l : Loc}
    (h : MustPersistStep init run u l (n + 1)) :
    MustPersistStep init run u l n ∨ (PersistsStep init run n l ∧ NoCrashStep run u n) := by
  obtain ⟨p, hp, hb, hpn, hnc⟩ := h
  rcases Nat.lt_or_ge p n with hlt | hge
  · exact Or.inl ⟨p, hp, hb, hlt, hnc⟩
  · have e : p = n := by omega
    rw [e] at hp hnc
    exact Or.inr ⟨hp, hnc⟩

theorem mustPersist_self {init : State} {run : Run} {n : Nat} {l : Loc}
    (h : MustPersistStep init run n l (n + 1)) :
    ∃ r, run[n]? = some r ∧ r.setsWord (init.after (run.take n)) l := by
  obtain ⟨p, _, hb, hpn, _⟩ := h
  have := stepHb_lt hb
  omega

theorem dur_keep {init : State} {run : Run} {n : Nat} {l : Loc} {r : Step} (hk : run[n]? = some r)
    (hdur : (init.after (run.take (n + 1))).durable l = (init.after (run.take n)).durable l)
    (hns : ¬ r.setsWord (init.after (run.take n)) l)
    (hp : ∀ u, u < n → UpdatesStep init run u l → PersistsStep init run n l → NoCrashStep run u n → False)
    (hd : DurSrc init run n l) : DurSrc init run (n + 1) l := by
  have hsup' : ∀ u', u' < n + 1 → UpdatesStep init run u' l → MustPersistStep init run u' l (n + 1) →
      u' < n ∧ MustPersistStep init run u' l n := by
    intro u' h1 hu hmp
    rcases Nat.lt_or_ge u' n with hlt | hge
    · rcases mustPersist_down hmp with h | ⟨hpp, hnc⟩
      · exact ⟨hlt, h⟩
      · exact (hp u' hlt hu hpp hnc).elim
    · have e : u' = n := by omega
      rw [e] at hmp
      obtain ⟨r', hr', hs⟩ := mustPersist_self hmp
      rw [hk] at hr'
      cases hr'
      exact (hns hs).elim
  rcases hd with ⟨u, r0, hu, hun, hval, hsrc, hsup⟩ | ⟨h0, hsup⟩
  · refine Or.inl ⟨u, r0, hu, by omega, by rw [hdur]; exact hval, ?_, fun u' h1 h2 hu' hmp => ?_⟩
    · rcases hsrc with h | ⟨hw, p, hpp, h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨hw, p, hpp, h1, by omega, h3⟩
    · obtain ⟨hlt, hmp'⟩ := hsup' u' h2 hu' hmp
      exact hsup u' h1 hlt hu' hmp'
  · refine Or.inr ⟨by rw [hdur]; exact h0, fun u' h1 hu' hmp => ?_⟩
    obtain ⟨hlt, hmp'⟩ := hsup' u' h1 hu' hmp
    exact hsup u' hlt hu' hmp'

theorem word_keep {init : State} {run : Run} {n : Nat} {l : Loc} {r : Step} (hk : run[n]? = some r)
    (hr : r ≠ Step.crash ∧ r ≠ Step.crashWarm)
    (hword : (init.after (run.take (n + 1))).word l = (init.after (run.take n)).word l)
    (hwd : (init.after (run.take n)).word l = (init.after (run.take n)).durable l →
      (init.after (run.take (n + 1))).word l = (init.after (run.take (n + 1))).durable l)
    (hnu : ¬ UpdatesStep init run n l) (hw : WordSrc init run n l) : WordSrc init run (n + 1) l := by
  rcases hw with ⟨w, r0, hw0, hwn, hupd, hval, hnc, hnone⟩ | ⟨heq, hcr⟩
  · refine Or.inl ⟨w, r0, hw0, by omega, hupd, by rw [hword]; exact hval, noCrash_succ hnc hk hr,
      fun u' h1 h2 hu => ?_⟩
    rcases Nat.lt_or_ge u' n with hlt | hge
    · exact hnone u' h1 hlt hu
    · have e : u' = n := by omega
      rw [e] at hu
      exact hnu hu
  · refine Or.inr ⟨hwd heq, fun u h1 hu => ?_⟩
    rcases Nat.lt_or_ge u n with hlt | hge
    · obtain ⟨c, h2, h3, h4⟩ := hcr u hlt hu
      exact ⟨c, h2, by omega, h4⟩
    · have e : u = n := by omega
      rw [e] at hu
      exact (hnu hu).elim

theorem dirty_ext {init : State} {run : Run} {n : Nat} {l : Loc} {r : Step} {v : Nat} (hk : run[n]? = some r)
    (hr : r ≠ Step.crash ∧ r ≠ Step.crashWarm) (hns : ¬ r.setsWord (init.after (run.take n)) l)
    (hnp : ¬ r.persistsWord (init.after (run.take n)) l) (h : DirtyWit init run n l v) :
    DirtyWit init run (n + 1) l v := by
  obtain ⟨w, r0, hw0, hwn, hww, hval, hnc, hno⟩ := h
  refine ⟨w, r0, hw0, by omega, hww, hval, noCrash_succ hnc hk hr, fun u' h1 h2 => ?_⟩
  rcases Nat.lt_or_ge u' n with hlt | hge
  · exact hno u' h1 hlt
  · have e : u' = n := by omega
    rw [e]
    refine ⟨fun ⟨r', hr', hs⟩ => ?_, fun ⟨r', hr', hp⟩ => ?_⟩
    · rw [hk] at hr'
      cases hr'
      exact hns hs
    · rw [hk] at hr'
      cases hr'
      exact hnp hp

theorem dirty_new {init : State} {run : Run} {n : Nat} {l : Loc} {r : Step} {v : Nat} (hk : run[n]? = some r)
    (hww : r.writesWord l) (hval : r.updateValue (init.after (run.take n)) l v) : DirtyWit init run (n + 1) l v :=
  ⟨n, r, hk, Nat.lt_succ_self n, hww, hval, noCrash_next, fun _ h1 h2 => absurd h2 (by omega)⟩

/-- Every step of a memory-safe run keeps the three sources of every word. -/
theorem src_step {init : State} {run : Run} {n : Nat} {r : Step} {l : Loc} (hk : run[n]? = some r)
    (hres : ∀ snap : Snap, Step.restore snap ∉ run)
    (hm : memorySafeAt (init.after (run.take n)) r) (hd : DurSrc init run n l) (hw : WordSrc init run n l)
    (hy : ∀ v, (l, v) ∈ (init.after (run.take n)).dirty → DirtyWit init run n l v) :
    DurSrc init run (n + 1) l ∧ WordSrc init run (n + 1) l ∧
      ∀ v, (l, v) ∈ (init.after (run.take (n + 1))).dirty → DirtyWit init run (n + 1) l v := by
  have he := effect_of hm (fun snap heq => hres snap (heq ▸ List.mem_of_getElem? hk)) l
  rw [after_take_succ hk] at he
  have hupd : UpdatesStep init run n l → r.writesWord l ∨ r.setsWord (init.after (run.take n)) l := by
    rintro ⟨r', h, h'⟩
    rw [hk] at h
    cases h
    exact h'
  have hper : PersistsStep init run n l → r.persistsWord (init.after (run.take n)) l := by
    rintro ⟨r', h, h'⟩
    rw [hk] at h
    cases h
    exact h'
  cases he with
  | none hword hdur hdirty hnw hns hnp hnc =>
    have hnu : ¬ UpdatesStep init run n l := fun h => (hupd h).elim hnw hns
    refine ⟨dur_keep hk hdur hns (fun _ _ _ hp _ => hnp (hper hp)) hd,
      word_keep hk hnc hword (fun e => by rw [hword, hdur]; exact e) hnu hw,
      fun v hv => dirty_ext hk hnc hns hnp (hy v (hdirty v hv))⟩
  | write v hword hdur hdirty hww hval hns hnp hnc =>
    refine ⟨dur_keep hk hdur hns (fun _ _ _ hp _ => hnp (hper hp)) hd,
      Or.inl ⟨n, r, hk, Nat.lt_succ_self n, Or.inl hww, by rw [hword]; exact hval, noCrash_next,
        fun _ h1 h2 _ => by omega⟩, fun v' hv => ?_⟩
    rcases hdirty v' hv with e | hv'
    · rw [e]
      exact dirty_new hk hww hval
    · exact dirty_ext hk ⟨hnc, fun he => by subst he; cases hww⟩ hns hnp (hy v' hv')
  | set v hword hdur hdirty hs hval hnp hnc =>
    exact ⟨Or.inl ⟨n, r, hk, Nat.lt_succ_self n, by rw [hdur]; exact hval, Or.inl hs, fun _ h1 h2 _ _ => by omega⟩,
      Or.inl ⟨n, r, hk, Nat.lt_succ_self n, Or.inr hs, by rw [hword]; exact hval, noCrash_next,
        fun _ h1 h2 _ => by omega⟩, fun v' hv => absurd hv (hdirty v')⟩
  | persist hword hdur hdirty hnw hns hp hnc =>
    have hnu : ¬ UpdatesStep init run n l := fun h => (hupd h).elim hnw hns
    have hperN : PersistsStep init run n l := ⟨r, hk, hp⟩
    refine ⟨?_, word_keep hk ⟨hnc, fun he => by subst he; cases hp⟩ hword (fun _ => by rw [hword, hdur]) hnu hw, fun v' hv => absurd hv (hdirty v')⟩
    rcases hw with ⟨w, r0, hw0, hwn, hupd0, hval, hnc0, hnone⟩ | ⟨heq, hcr⟩
    · refine Or.inl ⟨w, r0, hw0, by omega, by rw [hdur]; exact hval, ?_, fun u' h1 h2 hu' _ => ?_⟩
      · rcases hupd0 with hww | hs
        · exact Or.inr ⟨hww, n, hperN, hwn, Nat.lt_succ_self n, hnc0⟩
        · exact Or.inl hs
      · rcases Nat.lt_or_ge u' n with hlt | hge
        · exact hnone u' h1 hlt hu'
        · have e : u' = n := by omega
          rw [e] at hu'
          exact hnu hu'
    · refine dur_keep hk (by rw [hdur, heq]) hns (fun u hu hupdu _ hncu => ?_) hd
      obtain ⟨c, h1, h2, h3⟩ := hcr u hu hupdu
      exact hncu c h3 h1 h2
  | crash hr hword hdur hdirty =>
    rcases hr with hr | hr <;> subst hr
    · refine ⟨dur_keep hk hdur (fun h => h) (fun _ _ _ hp _ => hper hp) hd,
        Or.inr ⟨by rw [hword, hdur], fun u hu hupdu => ?_⟩, fun v hv => ?_⟩
      · rcases Nat.lt_or_ge u n with hlt | hge
        · exact ⟨n, hlt, Nat.lt_succ_self n, Or.inl hk⟩
        · have e : u = n := by omega
          rw [e] at hupdu
          rcases hupd hupdu with h | h <;> exact h.elim
      · rw [hdirty] at hv
        cases hv
    · refine ⟨dur_keep hk hdur (fun h => h) (fun _ _ _ hp _ => hper hp) hd,
        Or.inr ⟨by rw [hword, hdur], fun u hu hupdu => ?_⟩, fun v hv => ?_⟩
      · rcases Nat.lt_or_ge u n with hlt | hge
        · exact ⟨n, hlt, Nat.lt_succ_self n, Or.inr hk⟩
        · have e : u = n := by omega
          rw [e] at hupdu
          rcases hupd hupdu with h | h <;> exact h.elim
      · rw [hdirty] at hv
        cases hv

/-- In a memory-safe run from the start every word keeps its three sources at every step. -/
theorem src_all {dom : Ctx → Domain} {run : Run} (hm : MemorySafe (State.empty dom) run)
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    ∀ n, n ≤ run.length → ∀ l, DurSrc (State.empty dom) run n l ∧ WordSrc (State.empty dom) run n l ∧
      ∀ v, (l, v) ∈ ((State.empty dom).after (run.take n)).dirty → DirtyWit (State.empty dom) run n l v := by
  intro n
  induction n with
  | zero =>
    intro _ l
    exact ⟨Or.inr ⟨rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩,
      Or.inr ⟨rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩, fun v hv => by cases hv⟩
  | succ n ih =>
    intro hn l
    have hst : run[n]? = some run[n] := List.getElem?_eq_getElem (by omega)
    obtain ⟨hd, hw, hy⟩ := ih (by omega) l
    exact src_step hst hres (hm n _ hst) hd hw hy

/-- In a memory-safe run from the start, crash images imply crash consistency: every contents a crash falls
    back to in machine A, durable or written back by a cache, is a crash image. -/
theorem crashConsistent_of_images {decl : Decl} {dom : Ctx → Domain} {run : Run}
    (hm : MemorySafe (State.empty dom) run) (h : CrashImages decl (State.empty dom) run true)
    (hres : ∀ snap : Snap, Step.restore snap ∉ run) :
    CrashConsistent decl (State.empty dom) run true := by
  intro k st hk
  cases st with
  | crash =>
    intro img himg
    have hkl := lt_of_getElem?_some hk
    refine h k (Or.inl hk) img fun l => ?_
    obtain ⟨hd, _, hy⟩ := src_all hm hres k (Nat.le_of_lt hkl) l
    rcases himg l with e | e
    · rcases hd with ⟨u, r0, hu, huk, hval, hs, hsup⟩ | ⟨h0, hsup⟩
      · refine Or.inl ⟨u, r0, hu, ?_, by rw [e]; exact hval, huk, ?_,
          fun u' hu' hb hlt hmp => hsup u' (stepHb_lt hb) hlt hu' hmp⟩
        · rcases hs with hs | ⟨hw, _⟩
          · exact ⟨r0, hu, Or.inr hs⟩
          · exact ⟨r0, hu, Or.inl hw⟩
        · cases hs with
          | inl hs =>
            exact Or.inl ⟨r0, hu, hs⟩
          | inr hs =>
            obtain ⟨_, p, hp, hup, hpk, hnc⟩ := hs
            exact Or.inr (Or.inl ⟨p, hp, fun hb => absurd (stepHb_lt hb) (by omega), hpk, hnc, hup⟩)
      · exact Or.inr (Or.inl ⟨by rw [e]; exact h0, fun u hu hlt hmp => hsup u hlt hu hmp⟩)
    · obtain ⟨w, r0, hw0, hwk, hww, hval, hnc, hno⟩ := hy (img l) e
      refine Or.inl ⟨w, r0, hw0, ⟨r0, hw0, Or.inl hww⟩, hval, hwk, Or.inr (Or.inr (Or.inl ⟨r0, hw0, hww, fun k' hk' h1 h2 => hnc k' hk' h1 h2⟩)),
        fun u' _ hb hlt hmp => ?_⟩
      have hwu := stepHb_lt hb
      obtain ⟨p, hp, hb', hpk, _⟩ := hmp
      exact (hno p (Nat.lt_trans hwu (stepHb_lt hb')) hpk).2 hp
  | crashWarm =>
    intro img himg
    have hkl := lt_of_getElem?_some hk
    refine h k (Or.inr hk) img fun l => ?_
    obtain ⟨hd, _, hy⟩ := src_all hm hres k (Nat.le_of_lt hkl) l
    rcases himg l with e | e
    · rcases hd with ⟨u, r0, hu, huk, hval, hs, hsup⟩ | ⟨h0, hsup⟩
      · refine Or.inl ⟨u, r0, hu, ?_, by rw [e]; exact hval, huk, ?_,
          fun u' hu' hb hlt hmp => hsup u' (stepHb_lt hb) hlt hu' hmp⟩
        · rcases hs with hs | ⟨hw, _⟩
          · exact ⟨r0, hu, Or.inr hs⟩
          · exact ⟨r0, hu, Or.inl hw⟩
        · cases hs with
          | inl hs =>
            exact Or.inl ⟨r0, hu, hs⟩
          | inr hs =>
            obtain ⟨_, p, hp, hup, hpk, hnc⟩ := hs
            exact Or.inr (Or.inl ⟨p, hp, fun hb => absurd (stepHb_lt hb) (by omega), hpk, hnc, hup⟩)
      · exact Or.inr (Or.inl ⟨by rw [e]; exact h0, fun u hu hlt hmp => hsup u hlt hu hmp⟩)
    · obtain ⟨w, r0, hw0, hwk, hww, hval, hnc, hno⟩ := hy (img l) e
      refine Or.inl ⟨w, r0, hw0, ⟨r0, hw0, Or.inl hww⟩, hval, hwk, Or.inr (Or.inr (Or.inl ⟨r0, hw0, hww, fun k' hk' h1 h2 => hnc k' hk' h1 h2⟩)),
        fun u' _ hb hlt hmp => ?_⟩
      have hwu := stepHb_lt hb
      obtain ⟨p, hp, hb', hpk, _⟩ := hmp
      exact (hno p (Nat.lt_trans hwu (stepHb_lt hb')) hpk).2 hp
  | _ => exact True.intro

end Gabbro.Core.Ref
