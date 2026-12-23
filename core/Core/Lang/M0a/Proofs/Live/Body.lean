module

public import Core.Lang.M0a.Proofs.Live.Loops
public import Core.Lang.M0a.Proofs.Keep.Program
public import Core.Lang.M0a.Proofs.Sound.Place
public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  Every loop in the lines of an accepted program ends, whatever the registers were at its start.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Name → Nat} {vs : Homes} {n : Nat} {P : Nat → Prop}

/-- The registers of the variables are none of `P`. -/
def Homes.Clear (vs : Homes) (P : Nat → Prop) : Prop := ∀ v ∈ vs, ∀ c ∈ v.2.cells, ¬ P c.2

theorem Homes.Clear.cons {v : Name × Home} (h : vs.Clear P) (hv : ∀ c ∈ v.2.cells, ¬ P c.2) : Homes.Clear (v :: vs) P :=
  fun w hw => (List.mem_cons.mp hw).elim (fun e => e ▸ hv) (h w)

theorem Homes.Clear.word (h : vs.Clear P) (h0 : ¬ P 0) (x : Name) : ¬ P (vs.word x) := by
  rw [Homes.word]
  split
  · rename_i r hx
    obtain ⟨v, hv, he⟩ := find_mem hx
    exact h v hv (false, r) (by rw [he]; exact List.mem_cons_self)
  · exact h0

theorem Homes.Clear.len (h : vs.Clear P) (h0 : ¬ P 0) (x : Name) : ¬ P (vs.len x) := by
  rw [Homes.len]
  split
  · rename_i m r hx
    obtain ⟨v, hv, he⟩ := find_mem hx
    exact h v hv (false, r) (by rw [he]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact h0

theorem looks_leaves (hn : ∀ r, n ≤ r → ¬ P r) (i p : Nat) {k : KCode} (hk : k.Leaves P) :
    (looks i p n k).Leaves P := by
  rw [looks_app]
  exact ((looks_soft i p).leaves hn).app hk

theorem test_leaves (hn : ∀ r, n ≤ r → ¬ P r) (c : Cond) {r : Nat} (hr : n ≤ r) {k : KCode} (hk : k.Leaves P) :
    (c.test vs r k).Leaves P := by
  rw [test_app]
  exact ((test_soft c hr).leaves hn).app hk

theorem asserts_leaves (hn : ∀ r, n ≤ r → ¬ P r) (cs : List Cond) {r : Nat} (hr : n ≤ r) {k : KCode} (hk : k.Leaves P) :
    (assertAll vs r cs k).Leaves P := by
  rw [assertAll_app]
  exact ((assertAll_soft cs hr).leaves hn).app hk

theorem start_leaves (hn : ∀ r, n ≤ r → ¬ P r) (m : Num) {r : Nat} (hr : n ≤ r) {k : KCode} (hk : k.Leaves P) :
    (measureStart vs m r k).Leaves P := by
  rw [measureStart_app]
  exact ((measureStart_soft m hr).leaves hn).app hk

/-- A block writes only the registers of its variables and those from `n` on. -/
theorem low_leaves (h0 : ¬ P 0) : ∀ (b : Body) {vs : Homes} {n : Nat}, vs.Clear P → (∀ r, n ≤ r → ¬ P r) →
    (b.low num vs n).1.Leaves P := by
  have up : ∀ {n m : Nat}, n ≤ m → (∀ r, n ≤ r → ¬ P r) → ∀ r, m ≤ r → ¬ P r :=
    fun h hn r hr => hn r (Nat.le_trans h hr)
  intro b
  induction b with
  | done | ret => exact fun _ _ => by first | exact trivial | exact ⟨trivial, trivial⟩
  | letNum x mu t e k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), ih (hv.cons fun c hc => by
      rw [List.mem_singleton.mp hc]; exact hn _ (Nat.le_refl _)) (up (Nat.le_succ _) hn)⟩
  | setNum x e k ih => exact fun hv hn => ⟨hv.word h0 x, ih hv hn⟩
  | letLoad x mu a e k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), hn _ (Nat.le_succ _), ih (hv.cons fun c hc => by
      rw [List.mem_singleton.mp hc]; exact hn _ (Nat.le_succ _)) (up (Nat.le_add_right _ 2) hn)⟩
  | setLoad x a e k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), hv.word h0 x, ih hv (up (Nat.le_succ _) hn)⟩
  | store a e v k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), hn _ (Nat.le_succ _), trivial, ih hv (up (Nat.le_add_right _ 2) hn)⟩
  | alloc a mu e b k ihb ih =>
    intro vs n hv hn
    have hl := low_le num b vs (n + 5)
    refine ⟨hn _ (Nat.le_refl _), hn _ (Nat.le_succ _), hn _ (Nat.le_add_right _ 3), hn _ (Nat.le_add_right _ 4),
      ihb hv (up (Nat.le_add_right _ 5) hn), ih (hv.cons fun c hc => ?_)
          (up (Nat.le_trans (Nat.le_add_right _ 5) hl) hn)⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hn _ (Nat.le_add_right _ 2)
    · rw [List.mem_singleton.mp hc]
      exact hn _ (Nat.le_refl _)
  | free a k ih => exact fun hv hn => ⟨trivial, ih hv hn⟩
  | send c e k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), hn _ (Nat.le_succ _), trivial, ih hv (up (Nat.le_add_right _ 2) hn)⟩
  | ask q c e k ih =>
    exact fun hv hn => ⟨hn _ (Nat.le_refl _), hn _ (Nat.le_succ _), trivial, trivial, ih (hv.cons fun c hc => by
      rw [List.mem_singleton.mp hc]; exact hn _ (Nat.le_succ _)) (up (Nat.le_add_right _ 2) hn)⟩
  | poll x mu a i b k ihb ih =>
    intro vs n hv hn
    have hl := Nat.le_trans (Nat.le_add_right _ 5) (low_le num b vs (n + 5))
    exact looks_leaves hn _ _ ⟨hn _ (Nat.le_add_right _ 4), ihb hv (up (Nat.le_add_right _ 5) hn), hn _ hl,
      ih (hv.cons fun c hc => by rw [List.mem_singleton.mp hc]; exact hn _ hl) (up (Nat.le_succ_of_le hl) hn)⟩
  | ite c t k iht ih =>
    intro vs n hv hn
    have hl := Nat.le_trans (Nat.le_succ _) (low_le num t vs (n + 1))
    exact test_leaves hn c (Nat.le_refl _) ⟨iht hv (up (Nat.le_succ _) hn), ih hv (up hl hn)⟩
  | alt c t e k iht ihe ih =>
    intro vs n hv hn
    have hl := Nat.le_trans (Nat.le_succ _) (low_le num t vs (n + 1))
    have hl' := Nat.le_trans hl (low_le num e vs _)
    exact test_leaves hn c (Nat.le_refl _) ⟨iht hv (up (Nat.le_succ _) hn), ihe hv (up hl hn), ih hv (up hl' hn)⟩
  | loop c invs m b k ihb ih =>
    intro vs n hv hn
    have hg : n ≤ n + invs.length := Nat.le_add_right _ _
    have hl := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    have hl' : n ≤ (b.low num vs (n + invs.length + 1 + m.measureRegs)).2 := by omega
    refine asserts_leaves hn invs (Nat.le_refl _) (test_leaves hn c hg ⟨start_leaves hn m (Nat.le_succ_of_le hg)
      ((ihb hv (up (by omega) hn)).app ?_), ih hv (up ?_ hn)⟩)
    · split
      · trivial
      · exact (tail_soft c invs m hg hl').leaves hn
    · split
      · exact hl'
      · dsimp only
        omega
  | more f on xs es b e k _ ihe ih =>
    intro vs n hv hn
    unfold Body.low
    split
    · have hl := Nat.le_trans (Nat.le_add_right _ 3) (low_le num e vs (n + 3))
      exact ⟨hn _ (Nat.le_refl _), fun r hr => by rw [List.mem_singleton.mp hr]; exact hn _ (Nat.le_succ _),
        hn _ (Nat.le_add_right _ 2), ihe hv (up (Nat.le_add_right _ 3) hn), ih (hv.cons fun c hc => by
          rw [List.mem_singleton.mp hc]; exact hn _ (Nat.le_refl _)) (up hl hn)⟩
    · exact ⟨nofun, ih hv hn⟩
    · exact ⟨trivial, trivial⟩
  | assert c k ih => exact fun hv hn => test_leaves hn c (Nat.le_refl _) ⟨trivial, ih hv (up (Nat.le_succ _) hn)⟩

/-- The lines of a block whose last statement never lets the control pass never come to their end. -/
theorem low_never : ∀ (b : Body) {vs : Homes} {n : Nat}, b.ends = true → (b.low num vs n).1.Never := by
  have test : ∀ {vs : Homes} {n : Nat} {c : Cond} {k : KCode}, k.Never → (c.test vs n k).Never := fun {vs n c k} h => by
    rw [test_app]
    exact h.app _
  intro b
  induction b with
  | done => exact fun h => by cases h
  | ret =>
    intro _ _ _ _ _ _ h
    cases h with
    | atom hd => cases hd
  | letNum x mu t e k ih | setNum x e k ih => exact fun h => (ih h).set
  | letLoad x mu a e k ih | setLoad x a e k ih => exact fun h => (ih h).atom.set
  | store a e v k ih | send c e k ih => exact fun h => (ih h).atom.set.set
  | alloc a mu e b k _ ih => exact fun h => (ih h).cond.set.atom.set.set
  | free a k ih => exact fun h => (ih h).atom
  | ask q c e k ih => exact fun h => (ih h).atom.atom.set.set
  | poll x mu a i b k _ ih =>
    intro vs n h
    show (looks _ _ _ _).Never
    rw [looks_app]
    exact (ih h).atom.cond.set.app _
  | ite c t k _ ih => exact fun h => test (ih h).cond
  | alt c t e k iht ihe ih =>
    intro vs n h
    rcases ends_cont h with ⟨_, h1, h2⟩ | h
    · exact test ((iht h1).both (ihe h2))
    · exact test (ih h).alt
  | loop c invs m b k _ ih =>
    intro vs n h
    show (assertAll _ _ _ _).Never
    rw [assertAll_app]
    exact (test (ih h).loop).app _
  | more f on xs es b e k _ _ ih =>
    intro vs n h
    unfold Body.low
    split
    · exact (ih h).cond.set.atom.set
    · exact (ih h).atom
    · rintro _ _ _ (_ | h)
      cases ‹Atom.Does ..›
  | assert c k ih => exact fun h => test (ih h).atom

theorem more_stops (r : Nat) {k : KCode} (hk : k.Stops) : ∀ cs, (testMore vs r k cs).Stops
  | [] => hk
  | _ :: cs => ⟨trivial, more_stops r hk cs⟩

theorem test_stops (c : Cond) (r : Nat) {k : KCode} (hk : k.Stops) : (c.test vs r k).Stops := more_stops r hk _

theorem asserts_stops {k : KCode} (hk : k.Stops) : ∀ (cs : List Cond) (n : Nat), (assertAll vs n cs k).Stops
  | [], _ => hk
  | c :: cs, n => test_stops c n (k := .atom _ _) (asserts_stops hk cs (n + 1))

theorem start_stops {k : KCode} (hk : k.Stops) (m : Num) (x : Nat) : (measureStart vs m x k).Stops := by
  rw [measureStart]
  show KCode.Stops (match m.measure.2 with | none => k | some b => .set (x + 1) (b.low vs) k)
  split
  · exact hk
  · exact hk

theorem tail_stops (c : Cond) (invs : List Cond) (m : Num) (g l : Nat) : (loopTail vs c invs m g l).Stops := by
  refine asserts_stops ?_ invs l
  rw [measureEnd]
  split
  · exact test_stops c g (k := .done) trivial
  · exact test_stops c g (k := .done) trivial

/-- The variables of a number are below the free registers. -/
theorem num_under (h0 : 0 < n) (hv : vs.Below n) : ∀ e : Num, ∀ r ∈ (e.low vs).regs, r < n
  | .lit _, _, hr => by cases hr
  | .var x, r, hr => by
    rw [List.mem_singleton.mp hr]
    exact Nat.not_le.mp (Homes.Clear.word (P := (n ≤ ·)) (fun v hm c hc => Nat.not_le.mpr (hv v hm c hc))
      (Nat.not_le.mpr h0) x)
  | .len x, r, hr => by
    rw [List.mem_singleton.mp hr]
    exact Nat.not_le.mp (Homes.Clear.len (P := (n ≤ ·)) (fun v hm c hc => Nat.not_le.mpr (hv v hm c hc))
      (Nat.not_le.mpr h0) x)
  | .paren e, r, hr | .cast e _, r, hr => num_under h0 hv e r hr
  | .bin _ a b, r, hr => (List.mem_append.mp hr).elim (num_under h0 hv a r) (num_under h0 hv b r)

/-- Without variables a statement assigns and frees nothing, and a measure names nothing. -/
def Body.Rooted : Body → Prop
  | .setNum .. | .free .. => False
  | .loop _ _ m _ _ => m.Under [] 0
  | .more f .. => f ≠ .wait
  | _ => True

/-- Every loop in the lines of a block ends. -/
theorem low_stops : ∀ (b : Body) {vs : Homes} {n : Nat}, vs.Below n → (0 < n ∨ vs = [] ∧ n = 0 ∧ b.Rooted) →
    (b.low num vs n).1.Stops := by
  have up : ∀ {vs : Homes} {n m : Nat} {v : Name × Home}, vs.Below n → n ≤ m → (∀ c ∈ v.2.cells, c.2 < m) →
      Homes.Below (v :: vs) m := fun hv hn hc w hw =>
    (List.mem_cons.mp hw).elim (fun e => e ▸ hc) (hv.mono hn w)
  intro b
  induction b with
  | done | ret => exact fun _ _ => trivial
  | letNum x mu t e k ih =>
    exact fun hv _ => ih (up hv (Nat.le_succ _) fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.lt_succ_self _)
      (.inl (Nat.succ_pos _))
  | setNum x e k ih | free x k ih => exact fun hv h => ih hv (h.imp_right fun h => h.2.2.elim)
  | letLoad x mu a e k ih =>
    exact fun hv _ => ih (up hv (Nat.le_add_right _ 2) fun c hc => by
      rw [List.mem_singleton.mp hc]; exact Nat.lt_succ_self _) (.inl (Nat.succ_pos _))
  | more f on xs es b e k _ ihe ih =>
    intro vs n hv h
    unfold Body.low
    split
    · have hl := low_le num e vs (n + 3)
      exact ⟨ihe (hv.mono (Nat.le_add_right _ 3)) (.inl (Nat.succ_pos _)), ih (up hv (by omega) fun c hc => by
        rw [List.mem_singleton.mp hc]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hl) (.inl (by omega))⟩
    · exact ih hv (h.imp_right fun h => absurd rfl h.2.2)
    · trivial
  | setLoad x a e k ih | assert c k ih =>
    exact fun hv _ => by
      first
      | exact ih (hv.mono (Nat.le_succ _)) (.inl (Nat.succ_pos _))
      | exact test_stops c _ (k := .atom _ _) (ih (hv.mono (Nat.le_succ _)) (.inl (Nat.succ_pos _)))
  | store a e v k ih | send c e k ih => exact fun hv _ => ih (hv.mono (Nat.le_add_right _ 2)) (.inl (Nat.succ_pos _))
  | alloc a mu e b k ihb ih =>
    intro vs n hv _
    have hl := low_le num b vs (n + 5)
    refine ⟨ihb (hv.mono (Nat.le_add_right _ 5)) (.inl (Nat.succ_pos _)), ih (up hv (by omega) fun c hc => ?_)
      (.inl (by omega))⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · show n + 2 < _
      omega
    · rw [List.mem_singleton.mp hc]
      show n < _
      omega
  | ask q c e k ih =>
    exact fun hv _ => ih (up hv (Nat.le_add_right _ 2) fun c hc => by
      rw [List.mem_singleton.mp hc]; exact Nat.lt_succ_self _) (.inl (Nat.succ_pos _))
  | poll x mu a i b k ihb ih =>
    intro vs n hv _
    have hl := low_le num b vs (n + 5)
    exact ⟨looks_fall _ _, trivial, ihb (hv.mono (Nat.le_add_right _ 5)) (.inl (Nat.succ_pos _)),
      ih (up hv (by omega) fun c hc => by rw [List.mem_singleton.mp hc]; exact Nat.lt_succ_self _)
        (.inl (Nat.succ_pos _))⟩
  | ite c t k iht ih =>
    intro vs n hv _
    have hl := low_le num t vs (n + 1)
    exact test_stops c n (k := .cond _ _ _) ⟨iht (hv.mono (Nat.le_succ _)) (.inl (Nat.succ_pos _)),
      ih (hv.mono (by omega)) (.inl (by omega))⟩
  | alt c t e k iht ihe ih =>
    intro vs n hv _
    have hl := low_le num t vs (n + 1)
    have hl' := low_le num e vs (t.low num vs (n + 1)).2
    exact test_stops c n (k := .alt _ _ _ _) ⟨iht (hv.mono (Nat.le_succ _)) (.inl (Nat.succ_pos _)),
      ihe (hv.mono (by omega)) (.inl (by omega)), ih (hv.mono (by omega)) (.inl (by omega))⟩
  | loop c invs m b k ihb ih =>
    intro vs n hv h
    have hl := low_le num b vs (n + invs.length + 1 + m.measureRegs)
    have hu : m.Under vs n := by
      rcases h with h | ⟨rfl, rfl, h⟩
      · exact ⟨num_under h hv _, fun b _ => num_under h hv b⟩
      · exact h
    refine asserts_stops (test_stops c _ (k := .loop _ _ _) ⟨?_, ?_, ih (hv.mono ?_) (.inl ?_)⟩) invs n
    · refine measure_falls (n := n) (l := (b.low num vs (n + invs.length + 1 + m.measureRegs)).2) (ends := b.ends)
        (c := c) (invs := invs) hu (Nat.le_add_right _ _) hl ?_ (fun he => low_never b he) ?_
      · refine low_leaves (fun h => Nat.not_succ_le_zero _ h.1) b (fun v hm c hc h => ?_) fun r hr h =>
          Nat.not_le.mpr h.2 hr
        have := hv v hm c hc
        omega
      · split <;> rfl
    · refine start_stops ((ihb (hv.mono (by omega)) (.inl (by omega))).app ?_) m _
      split
      · trivial
      · exact tail_stops c invs m _ _
    · split
      · dsimp only
        omega
      · dsimp only
        omega
    · split
      · dsimp only
        omega
      · dsimp only
        omega

theorem named_none : ∀ {e : Num}, e.Named [] → ∀ r ∈ (e.low []).regs, r < 0
  | .lit _, _, _, hr => by cases hr
  | .var _, h, _, _ => absurd rfl h
  | .len _, h, _, _ => absurd rfl h
  | .paren e, h, r, hr | .cast e _, h, r, hr => named_none (e := e) h r hr
  | .bin _ a b, h, r, hr => (List.mem_append.mp hr).elim (named_none (e := a) h.1 r) (named_none (e := b) h.2 r)

/-- The body of an accepted program begins without variables. -/
theorem Prog.Ok.rooted {p : Prog} (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) : (p.bodyOf c).Rooted := by
  obtain ⟨g, ways, h1, h2, _⟩ := hp.contextChecked hc
  have hs := hp.sound hc
  have h3 := @start_of
  unfold Prog.Sound at hs
  revert hs h1
  cases p.bodyOf c with
  | setNum x e k => exact fun _ hs => hs [] (.wrong (.inr rfl))
  | free a k => exact fun _ hs => hs [] (.wrong rfl)
  | loop c invs m b k =>
    intro hc _
    rw [Body.check] at hc
    obtain ⟨q, h4, _⟩ := bind_ok hc
    obtain ⟨σ, hp⟩ := h3 (M := g.memory) (num := p.number)
    obtain ⟨_, _, ⟨t, ht⟩, _, h5, h6⟩ := head_sound hp h4
    obtain ⟨_, h7⟩ := h6 _ h5
    obtain ⟨h8, h9⟩ := measure_named (ty_named h7.vars m ht)
    exact ⟨named_none h8, fun b hb => named_none (h9 b hb)⟩
  | more f on xs es b e k =>
    rintro _ hs rfl
    refine hs [] (.wrong ?_)
    match xs with
    | [] => trivial
    | [_] => rfl
    | _ :: _ :: _ => trivial
  | _ => exact fun _ _ => trivial

theorem KCode.Points.stops : ∀ {k : KCode}, k.Points → k.Stops
  | .done, _ => trivial
  | .atom (.more _ _) _, h => h.2.stops

/-- Every loop in the code of a context ends. -/
theorem Prog.Ok.stops {p : Prog} (hp : p.Ok) {c : Ref.Ctx} (hc : c ∈ p.contexts) : (p.codeOf c).Stops := by
  obtain ⟨a, ⟨ha, _⟩, he⟩ := p.codeOf_eq c
  rw [he]
  exact ha.stops.app
    ((low_stops (p.bodyOf c) (fun _ h => (by cases h)) (.inr ⟨rfl, rfl, hp.rooted hc⟩)).app trivial)

theorem Prog.Ok.stopsEntry {p : Prog} (hp : p.Ok) : p.code.Stops := by
  have h := hp.stops p.zero_context
  rwa [p.codeOf_zero] at h

end Gabbro.Core.Lang.M0a
