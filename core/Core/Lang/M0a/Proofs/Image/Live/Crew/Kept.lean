module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Agree
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The threads of a run at its end, whatever comes later (`Kept`): each sees its sight, and the books hold for every run
  that goes on from here. Each step takes this on (`Kept.goes`, `Kept.crash`), and it holds at the start (`Kept.first`).
  So it can be followed along a run without end.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The trace `tr'` goes on, from the state `s`, where `tr` ends. -/
def Onward (tr : STrace) (s : SState) (tr' : STrace) : Prop := (∃ e rest, tr' = tr ++ (s, e) :: rest) ∧ tr'.Cold

/-- What an image asks of its host and of the machine, for the sites `W` of its locks. -/
structure Home (img : SImage) (os : Os) (hw : SHw) (W : Sites) : Prop where
  firm : Firm img os hw
  maps : ∀ n args r, os.maps n args r = img.io.maps n args r
  unmaps : ∀ n args, os.unmaps n args = img.io.unmaps n args
  apart : Apart os
  loaded : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b

/-- Before every step after `tr`, thread `k` that runs sees `S k` and has the agreements `D k`, and `B` are the books.
    No flush is under way, and no thread waits in a call. -/
structure Kept (tr : STrace) (img : SImage) (os : Os) (W : Sites) (S : Nat → Sight) (D : Nat → Deal)
    (B : Book) (s : SState) : Prop where
  cold : tr.Cold
  few : Few s
  bound : Bound D B s
  deal : ∀ k t, s.threads k = some t → t.done = false → (S k).deal = D k
  flushed : s.flushing = []
  awake : ∀ k t, s.threads k = some t → t.blocked = false
  lasting : Lasting tr img tr.length s
  world : ∀ tr', Onward tr s tr' → World tr' img W tr.length B s
  ordered : ∀ tr', Onward tr s tr' → Ordered tr' img W tr.length B
  land : ∀ tr', Onward tr s tr' → Land tr' img os W tr.length B s
  sees : ∀ tr', Onward tr s tr' → ∀ k t, s.threads k = some t → t.done = false → Sees tr' img W tr.length B s k t (S k)

/-- Where the event `e` takes the threads that see `S`: the one that steps goes where `T` says, and so does one it
    starts; the others stay. -/
inductive Moves (os : Os) (T : Nat → How → Nat → Sight → Prop) (S : Nat → Sight) (s : SState) (e : SEv) (s' : SState)
    (S' : Nat → Sight) : Prop
  | idle : howOf os e = none → (∀ j t', s'.threads j = some t' → t'.done = false → S' j = S j ∧
      ∃ t, s.threads j = some t ∧ t.done = false) → Moves os T S s e s' S'
  | step {k : Nat} {t : Thread} {w : How} : howOf os e = some (k, w) → s.threads k = some t → t.done = false →
      (w = .gone → T k .gone k (S k)) → (∀ j t', s'.threads j = some t' → t'.done = false →
        After (fun j τ => τ = S j) (T k) s k w j (S' j)) → Moves os T S s e s' S'

variable {tr tr' tr'' : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {S : Nat → Sight} {D : Nat → Deal}
  {B B' : Book} {s s' : SState} {e : SEv} {P : Nat → Sight → Prop} {T : Nat → How → Nat → Sight → Prop} {k n : Nat}

theorem Onward.at_ (h : Onward tr s tr') : ∃ e, tr'[tr.length]? = some (s, e) := by
  obtain ⟨⟨e, rest, rfl⟩, _⟩ := h
  exact ⟨e, by rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl⟩

theorem Onward.back (h : Onward (tr ++ [(s, e)]) s' tr') :
    Onward tr s tr' ∧ tr'[tr.length]? = some (s, e) ∧ ∃ e', tr'[tr.length + 1]? = some (s', e') := by
  obtain ⟨⟨e', rest, rfl⟩, hc⟩ := h
  rw [show tr ++ [(s, e)] ++ (s', e') :: rest = tr ++ (s, e) :: (s', e') :: rest from List.append_assoc ..] at hc ⊢
  refine ⟨⟨⟨e, _, rfl⟩, hc⟩, ?_, e', ?_⟩
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (Nat.le_succ _), show tr.length.succ - tr.length = 1
    from Nat.add_sub_cancel_left (n := tr.length) (m := 1)]
    rfl

theorem Onward.agree (h : Onward (tr ++ [(s, e)]) s' tr') (h' : Onward (tr ++ [(s, e)]) s' tr'') :
    Agree tr' tr'' (tr.length + 1) := by
  obtain ⟨_, _, _, h1⟩ := h.back
  obtain ⟨_, _, _, h2⟩ := h'.back
  refine ⟨fun i hi => ?_, fun k => by rw [STrace.threadAt, STrace.threadAt, h1, h2]; rfl⟩
  obtain ⟨⟨_, _, rfl⟩, _⟩ := h
  obtain ⟨⟨_, _, rfl⟩, _⟩ := h'
  have hi : i < (tr ++ [(s, e)]).length := by rw [List.length_append]; exact hi
  rw [List.getElem?_append_left hi, List.getElem?_append_left hi]

theorem cold_append (h : tr.Cold) (h1 : ∀ p ∈ tr', p.2 ≠ SEv.crashWarm) : (tr ++ tr').Cold := fun i u h2 => by
  rcases List.mem_append.mp (List.mem_of_getElem? h2) with h3 | h3
  · obtain ⟨j, h4⟩ := List.getElem?_of_mem h3
    exact h j u h4
  · exact h1 _ h3 rfl

/-- After every step the run may go on. -/
theorem Onward.some_ (h : tr.Cold) (he : e ≠ .crashWarm) : ∃ tr', Onward (tr ++ [(s, e)]) s' tr' :=
  ⟨tr ++ [(s, e)] ++ [(s', .crash)], ⟨_, _, rfl⟩, cold_append (cold_append h fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact he) fun p hp => by
    rw [List.mem_singleton.mp hp]
    exact nofun⟩

theorem Kept.crew (h : Kept tr img os W S D B s) (h' : Onward tr s tr')
    (hP : ∀ k t, s.threads k = some t → t.done = false → P k (S k)) : Crew tr' img os W P D tr.length B s :=
  ⟨h.few, fun k t h1 h2 => ⟨S k, h.sees tr' h' k t h1 h2, hP k t h1 h2, h.deal k t h1 h2⟩, h.bound,
    fun _ _ => h.land tr' h'⟩

theorem Kept.lasting' (h : Kept tr img os W S D B s) (h' : Onward tr s tr') : Lasting tr' img tr.length s := by
  refine ⟨fun g hg u k nn args r ps h1 => h.lasting.calls g hg u k nn args r ps ?_, h.lasting.still, h.lasting.whole⟩
  obtain ⟨⟨_, _, rfl⟩, _⟩ := h'
  rwa [List.getElem?_append_left hg] at h1

/-- The books after a step hold for every run that goes on, if they hold for one. -/
theorem Kept.grown (E : Home img os hw W) (h : Kept tr img os W S D B s) (h' : Onward (tr ++ [(s, e)]) s' tr')
    (hs : SStep img.code os hw s e s') (ha : Act tr' img os W tr.length B s e s' B') :
    ∀ tr'', Onward (tr ++ [(s, e)]) s' tr'' → Act tr'' img os W tr.length B s e s' B' ∧
      World tr'' img W (tr.length + 1) B' s' ∧ Ordered tr'' img W (tr.length + 1) B' := by
  intro tr'' h''
  obtain ⟨h1, hn, e', hn1⟩ := h''.back
  have hw' := h.world _ h1
  have ho := h.ordered _ h1
  have ha' := (h'.agree h'').act (Nat.le_refl _) (fun j x hx => ((h.ordered _ h'.back.1).pend j x hx).1) ha
  obtain ⟨g1, g2, g3⟩ := ha'.goes E.maps E.unmaps ho hw' hn hn1 hs
  exact ⟨ha', g3, ho.goes (ha'.uses h''.2 ho hw' hn hs) g1 g2⟩

/-- No thread waits in a call after a step, if no thread that runs comes to a call that lets it wait. -/
theorem awake_next (hs : SStep img.code os hw s e s') (he : Tame e)
    (h : ∀ k t, s.threads k = some t → t.blocked = false)
    (h1 : ∀ k t, s.threads k = some t → t.done = false → img.code t.rip = some .syscall →
      os.blocks (t.reg .rax) t.args = false) : ∀ k t, s'.threads k = some t → t.blocked = false := by
  have upd : ∀ {j : Nat} {u' : Thread} {z : SState},
      z.threads = (fun x => if x = j then some u' else s.threads x) → u'.blocked = false →
      ∀ k t, z.threads k = some t → t.blocked = false := by
    intro j u' z h3 h2 k t h4
    rw [h3] at h4
    change (if k = j then _ else _) = _ at h4
    split at h4
    · cases h4
      exact h2
    · exact h k t h4
  cases hs with
  | exec a1 _ a3 _ _ a6 =>
    refine upd rfl (Eq.trans ?_ a3)
    cases a6 <;> first | rfl | exact Thread.locked_blocked
  | drain a1 => have a2 := h _ _ a1; exact upd rfl a2
  | @call j r t' ps a1 =>
    intro k t h4
    change (if k = j then _ else _) = _ at h4
    split at h4
    · cases h4
      rfl
    · split at h4
      · split at h4
        · cases h4
          rfl
        · exact h k t h4
      · exact h k t h4
  | miss a1 => have a2 := h _ _ a1; exact upd rfl a2
  | flush a1 => have a2 := h _ _ a1; exact upd rfl a2
  | wait a1 a2 a3 a4 => cases (h1 _ _ a1 a2 a3).symm.trans a4
  | intr a1 => exact upd rfl rfl
  | _ => first | exact he.elim | exact h

/-- Nothing starts a flush but the instruction. -/
theorem flushed_next (hs : SStep img.code os hw s e s') (he : Tame e) (h : s.flushing = [])
    (h1 : ∀ k a, e ≠ .flush k a) :
    s'.flushing = [] := by
  cases hs with
  | flush => exact absurd rfl (h1 _ _)
  | flushDone a1 | flushTorn _ a1 =>
    rw [h] at a1
    cases a1
  | _ => first | exact he.elim | exact h

/-- The books go on from `B` to `B'` by the event `e` in every run that goes on from here, and no flush begins. -/
structure Booked (tr : STrace) (img : SImage) (os : Os) (W : Sites) (B : Book) (s : SState) (e : SEv) (B' : Book)
    (s' : SState) : Prop where
  act : ∀ tr', Onward (tr ++ [(s, e)]) s' tr' → Act tr' img os W tr.length B s e s' B'
  still : ∀ k a, e ≠ .flush k a

/-- **A step takes the threads on.** -/
theorem Kept.goes (E : Home img os hw W) (h : Kept tr img os W S D B s) (hs : SStep img.code os hw s e s') (he : Tame e)
    (hcase : ∀ k t, s.threads k = some t → t.done = false → Case img os hw W (T k) k (S k))
    (hb : ∀ k t, s.threads k = some t → t.done = false → img.code t.rip = some .syscall →
      os.blocks (t.reg .rax) t.args = false) :
    ∃ S' D' B', Kept (tr ++ [(s, e)]) img os W S' D' B' s' ∧ Moves os T S s e s' S'
      ∧ Booked tr img os W B s e B' s' := by
  classical
  obtain ⟨tr₀, h0⟩ := Onward.some_ (s := s) (s' := s') h.cold fun h1 : e = .crashWarm => by subst h1; exact he
  obtain ⟨h1, hn, e₁, hn1⟩ := h0.back
  have hI : Crew tr₀ img os W (fun k τ => τ = S k ∧ Case img os hw W (T k) k τ) D tr.length B s :=
    h.crew h1 fun k t h2 h3 => ⟨rfl, hcase k t h2 h3⟩
  have hc : ∀ k σ, (σ = S k ∧ Case img os hw W (T k) k σ) → σ.t.done = false → Case img os hw W (T k) k σ :=
    fun _ _ h _ => h.2
  obtain ⟨B', D', P', a1, a2, a3⟩ := hI.goes (Q := fun k _ => T k) E.maps E.unmaps E.apart hc (h.world _ h1)
    (h.ordered _ h1) hn hs he
  have key : ∀ k, ∃ σ, ∀ t', s'.threads k = some t' → t'.done = false →
      Sees tr₀ img W (tr.length + 1) B' s' k t' σ ∧ P' k σ ∧ σ.deal = D' k := fun k => by
    by_cases h2 : ∃ t', s'.threads k = some t' ∧ t'.done = false
    · obtain ⟨t', h3, h4⟩ := h2
      obtain ⟨σ, h5⟩ := a2.each k t' h3 h4
      exact ⟨σ, fun u h6 _ => by cases h3.symm.trans h6; exact h5⟩
    · exact ⟨S k, fun t' h3 h4 => absurd ⟨t', h3, h4⟩ h2⟩
  choose S' hS' using key
  have hlen : (tr ++ [(s, e)]).length = tr.length + 1 := List.length_append ..
  have hcr : e ≠ .crash := fun h2 => by subst h2; exact he
  have hg := h.grown E h0 hs a1
  have hl := (h.lasting' h1).goes E.firm hI hc hn hs he
  have hf : ∀ k a, e ≠ .flush k a := by
    cases a3 with
    | idle _ h2 => exact h2
    | step h2 =>
      rintro k a rfl
      cases h2
  refine ⟨S', D', B', ⟨?_, a2.few, a2.bound, fun k t h2 h3 => (hS' k t h2 h3).2.2, flushed_next hs he h.flushed hf,
    awake_next hs he h.awake hb, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun tr' h' => (hg tr' h').1, hf⟩
  · refine cold_append h.cold fun p hp h2 => ?_
    rw [List.mem_singleton.mp hp] at h2
    change e = _ at h2
    subst h2
    exact he
  · rw [hlen]
    refine ⟨fun g hg u k nn args r ps h2 => hl.calls g hg u k nn args r ps ?_, hl.still, hl.whole⟩
    obtain ⟨⟨_, _, rfl⟩, _⟩ := h0
    rwa [List.getElem?_append_left (hlen.symm ▸ hg)]
  · rw [hlen]
    exact fun tr' h' => (hg tr' h').2.1
  · rw [hlen]
    exact fun tr' h' => (hg tr' h').2.2
  · rw [hlen]
    intro tr' h'
    obtain ⟨b1, b2, e₂, b3⟩ := h'.back
    exact (h.crew (P := fun _ _ => True) b1 fun _ _ _ _ => trivial).lands (hg tr' h').1 (h.world _ b1) (h.ordered _ b1)
      E.unmaps b2 hs hcr b3
  · rw [hlen]
    intro tr' h' k t h2 h3
    have b := (hS' k t h2 h3).1
    exact ⟨b.self, b.own, b.val, fun l => (h0.agree h').stands (Nat.le_refl _) (b.stand l), b.clean, b.alone⟩
  · cases a3 with
    | idle h2 _ =>
      refine .idle h2 fun j t' h3 h4 => ⟨(hS' j t' h3 h4).2.1.1, ran_before hs he.calm (fun h5 => ?_) h3 h4⟩
      obtain ⟨_, _, _, _, _, rfl, _⟩ := calm_none hs he.calm h5 (by rw [h3]; exact nofun)
      cases h2
    | @step k t σ w h2 h3 h4 _ _ h5 h6 =>
      obtain ⟨rfl, _⟩ := h5
      exact .step h2 h3 h4 h6
        fun j t' h7 h8 => (hS' j t' h7 h8).2.1.imp id (Or.imp id fun h9 => ⟨h9.1, h9.2.1, h9.2.2.1⟩)

/-- The first thread starts with the registers `r` and the flags `fl`, and is the only one that runs. -/
structure Fresh.Alone (os : Os) (W : Sites) (S : Nat → Sight) (s : SState) (r : GReg → Nat) (fl : Flags) : Prop where
  only : ∀ k t, s.threads k = some t → k = 0 ∧ t = Thread.start r fl
  there : s.threads 0 = some (Thread.start r fl)
  meets : Meets (S 0) (Place.begin os W r fl)

theorem alone_of {r : GReg → Nat} {fl : Flags}
    (h : s.threads = fun k => if k = 0 then some (Thread.start r fl) else none)
    (hS : Meets (S 0) (Place.begin os W r fl)) : Fresh.Alone os W S s r fl := by
  refine ⟨fun k t h1 => ?_, by rw [h]; exact if_pos rfl, hS⟩
  rw [h] at h1
  change (if k = 0 then some _ else none) = _ at h1
  split at h1
  · cases h1
    exact ⟨by assumption, rfl⟩
  · cases h1

/-- **A crash of the machine takes them back to the start.** -/
theorem Kept.crash (E : Home img os hw W) (h : Kept tr img os W S D B s) (hs : SStep img.code os hw s .crash s') :
    ∃ S' D' B', Kept (tr ++ [(s, .crash)]) img os W S' D' B' s' ∧
      Fresh.Alone os W S' s' (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)) := by
  have zero : ∀ (x : Bytes) b, (if os.persistent b = true then x b else 0) = 0 := fun x b => by
    rw [E.firm.persistent]
    rfl
  obtain ⟨tr₀, h0⟩ := Onward.some_ (s := s) (s' := s') (e := .crash) h.cold nofun
  have hlen : (tr ++ [(s, SEv.crash)]).length = tr.length + 1 := List.length_append ..
  have hs2 := hs
  have ha : Act tr₀ img os W tr.length B s .crash s' (Book.first os W) := by
    cases hs2 with
    | crash => exact .crash rfl first_book (fun _ => Iff.rfl) (first_words (zero s.durable))
  have hI : ∀ tr', Onward (tr ++ [(s, SEv.crash)]) s' tr' → Crew tr' img os W
      (fun k τ => k = 0 ∧ Meets τ (Place.begin os W (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1))))
      (fun _ => ⟨fun _ _ => True, fun _ => none⟩) (tr.length + 1) (Book.first os W) s' := fun tr' h' => by
    have h9 : ∀ i < tr.length + 1, ∀ b, Hits tr' img i b → CrashBetween tr' i (tr.length + 1) := fun i hi b h7 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ⟨tr.length, s, hi, Nat.lt_succ_self _, h'.back.2.1⟩
      · exact absurd h7 (crash_untouched h'.back.2.1 b)
    cases hs2 with
    | crash => exact Crew.begin (fun _ h1 => ⟨rfl, h1⟩) rfl (zero s.durable) E.loaded rfl h9
  have hr : (s'.threads = fun k => if k = 0 then
      some (Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1))) else none) ∧
      s'.flushing = [] ∧ s'.mapped = os.loaded ∧ s'.stopping = [] := by
    cases hs2 with
    | crash => exact ⟨rfl, rfl, rfl, rfl⟩
  have hg := h.grown E h0 hs2 ha
  obtain ⟨σ, a1, ⟨_, a2⟩, a3⟩ := (hI tr₀ h0).each 0 (Thread.start _ _)
    (by rw [hr.1]; exact if_pos rfl) rfl
  have hal := alone_of (S := fun _ => σ) hr.1 a2
  refine ⟨fun _ => σ, _, _, ⟨?_, (hI tr₀ h0).few, (hI tr₀ h0).bound, fun k t h2 h3 => ?_, hr.2.1, fun k t h2 => ?_, ?_,
    ?_, ?_, ?_, ?_⟩, hal⟩
  · exact cold_append h.cold fun p hp h2 => by
      rw [List.mem_singleton.mp hp] at h2
      cases h2
  · exact a3
  · rw [(hal.only k t h2).2]
    rfl
  · rw [hlen]
    refine ⟨fun g hg' u k nn args r ps h7 => ?_, hr.2.2.2, by rw [hr.2.2.1]; exact E.firm.loaded⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg' with hg' | rfl
    · rw [List.getElem?_append_left hg'] at h7
      exact h.lasting.calls g hg' _ _ _ _ _ _ h7
    · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h7
      cases h7
  · rw [hlen]
    exact fun tr' h' => (hg tr' h').2.1
  · rw [hlen]
    exact fun tr' h' => (hg tr' h').2.2
  · rw [hlen]
    exact fun tr' h' => let ⟨_, h1⟩ := h'.back.2.2; (hI tr' h').land _ h1
  · rw [hlen]
    intro tr' h' k t h2 h3
    obtain ⟨rfl, rfl⟩ := hal.only k t h2
    exact ⟨a1.self, a1.own, a1.val, fun l => (h0.agree h').stands (Nat.le_refl _) (a1.stand l), a1.clean, a1.alone⟩

/-- **They stand so at the start of the machine.** -/
theorem Kept.first (E : Home img os hw W) : ∃ S D B, Kept [] img os W S D B (SState.start os) ∧
    Fresh.Alone os W S (SState.start os) os.startRegs os.startFlags := by
  have zero : ∀ b, (SState.start os).mem b = 0 := fun b => by
    show (if os.persistent b = true then _ else 0) = 0
    rw [E.firm.persistent]
    rfl
  have h0 : Onward [] (SState.start os) [(SState.start os, .crash)] :=
    ⟨⟨_, _, rfl⟩, cold_append (tr := []) nofun fun p hp h2 => by
      rw [List.mem_singleton.mp hp] at h2
      cases h2⟩
  have hf := first_fresh (W := W) zero
  have hI : ∀ tr', Crew tr' img os W
      (fun k τ => k = 0 ∧ Meets τ (Place.begin os W os.startRegs os.startFlags))
      (fun _ => ⟨fun _ _ => True, fun _ => none⟩) 0 (Book.first os W) (SState.start os) := fun tr' =>
    Crew.begin (fun _ h1 => ⟨rfl, h1⟩) rfl zero E.loaded rfl fun i hi => absurd hi (Nat.not_lt_zero i)
  obtain ⟨σ, a1, ⟨_, a2⟩, a3⟩ := (hI [(SState.start os, .crash)]).each 0 _ rfl rfl
  have hal := alone_of (S := fun _ => σ) (s := SState.start os) rfl a2
  refine ⟨fun _ => σ, _, _, ⟨nofun, (hI []).few, (hI []).bound, fun k t h2 h3 => a3, rfl, fun k t h2 => ?_,
    ⟨fun g hg => absurd hg (Nat.not_lt_zero g), rfl, E.firm.loaded⟩, fun _ _ => hf.world, fun _ _ => hf.ordered,
    fun tr' h' => let ⟨_, h1⟩ := h'.at_; (hI tr').land _ h1, fun tr' h' k t h2 h3 => ?_⟩, hal⟩
  · rw [(hal.only k t h2).2]
    rfl
  · obtain ⟨rfl, rfl⟩ := hal.only k t h2
    have h1 : Agree [(SState.start os, .crash)] tr' 0 := by
      refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun k => ?_⟩
      obtain ⟨_, h4⟩ := h'.at_
      rw [STrace.threadAt, show tr'[0]? = _ from h4]
      rfl
    exact ⟨a1.self, a1.own, a1.val, fun l => h1.stands (Nat.le_refl _) (a1.stand l), a1.clean, a1.alone⟩

end Gabbro.Core.S.Ledger
