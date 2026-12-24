module

public import Core.Lang.M0a.Proofs.Run.Carries

/-
  The arrays of the program in the memory of machine A: a store into one, its end, and a new one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys} {s : State}
  {me : Ctx} {mo : Crowd}

theorem Mine.live {b : Loc} {x : Ref.Cell} {me : Owner} (h : Mine s b x me) : x.state ≠ .freed := live_ne h.2.1

/-- The words of a living array lie below the end of the address space. -/
theorem Filled.addr {pw : Nat} {b i : Nat} {ws : List Nat} (hw : World decl pw s mo) (h : Filled s b ws me)
    (hi : i < ws.length) : wrapLoc (b + i) = b + i := by
  obtain ⟨x, h1, h2, _⟩ := h
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (h2 ▸ hi) b) (hw.inside b x h1.1 h1.live))

theorem Filled.set {b i v : Nat} {ws : List Nat} (h : Filled s b ws me) {t : State} (h1 : t.cells = s.cells)
    (h2 : t.creator = s.creator) (h3 : t.word = upd s.word (b + i) v)
    (h9 : t.locks = s.locks := by rfl) : Filled t b (ws.set i v) me := by
  obtain ⟨x, h4, h5, h6⟩ := h
  refine ⟨x, (mine_same h1 h2 h9).mpr h4, by rw [List.length_set]; exact h5, fun j w hj => ?_⟩
  rw [h3, upd]
  rw [List.getElem?_set] at hj
  by_cases he : i = j
  · rw [if_pos he] at hj
    rw [if_pos (by rw [he])]
    split at hj
    · exact Option.some.inj hj
    · cases hj
  · rw [if_neg he] at hj
    rw [if_neg fun h => he (Nat.add_left_cancel h).symm]
    exact h6 j w hj

theorem Filled.other {pw : Nat} {b c i v : Nat} {ws ws' : List Nat} (hw : World decl pw s mo) (h : Filled s b ws me)
    (h' : Filled s c ws' me) (hn : c ≠ b) (hi : i < ws.length) {t : State} (h1 : t.cells = s.cells)
    (h2 : t.creator = s.creator) (h3 : t.word = upd s.word (b + i) v)
    (h9 : t.locks = s.locks := by rfl) : Filled t c ws' me := by
  obtain ⟨x, h4, h5, _⟩ := h
  obtain ⟨y, h6, h7, h8⟩ := h'
  refine ⟨y, (mine_same h1 h2 h9).mpr h6, h7, fun j w hj => ?_⟩
  have hj' : j < y.size := h7 ▸ (List.getElem?_eq_some_iff.mp hj).1
  rw [← h5] at hi
  rw [h3, upd, if_neg fun he => ?_]
  · exact h8 j w hj
  · rcases hw.apart c b y x h6.1 h4.1 h6.live h4.live hn with h | h
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj' c)
        (Nat.le_trans h (Nat.le_trans (Nat.le_add_right b i) (Nat.le_of_eq he.symm))))
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi b)
        (Nat.le_trans h (Nat.le_trans (Nat.le_add_right c j) (Nat.le_of_eq he))))

/-- The places after the end of a cell. -/
theorem place_freed {d l b : Nat} {sh : Label} {cap : Cap} {y : Ref.Cell}
    (h : LockPlace (Step.apply s (.free me cap d sh)) l b y) : b ≠ cap.loc ∧ LockPlace s l b y := by
  by_cases hb : b = cap.loc
  · obtain ⟨z, _, rfl⟩ := Option.map_eq_some_iff.mp ((if_pos hb).symm.trans h.1)
    exact absurd h.2.1 nofun
  · exact ⟨hb, (if_neg hb).symm.trans h.1, h.2⟩

/-- The end of an array of the program. -/
theorem free_world {pw d : Nat} {sh : Label} {cap : Cap} {x : Ref.Cell} (h : World decl pw s mo)
    (hc : decl.outside me = false)
    (hm : Mine s cap.loc x me) : World decl pw (Step.apply s (.free me cap d sh)) mo ∧
      ∀ b ws, b ≠ cap.loc → Filled s b ws me → Filled (Step.apply s (.free me cap d sh)) b ws me := by
  have hcell : ∀ b, b ≠ cap.loc → (Step.apply s (.free me cap d sh)).cells b = s.cells b := fun b hb => if_neg hb
  have hold : ∀ b y, (Step.apply s (.free me cap d sh)).cells b = some y → y.state ≠ .freed →
      s.cells b = some y := fun b y hy hs => by
    by_cases hb : b = cap.loc
    · have hy : ((s.cells cap.loc).map fun (cell : Ref.Cell) => { cell with state := .freed }) = some y :=
        (if_pos hb).symm.trans hy
      rw [hm.1] at hy
      cases hy
      exact absurd rfl hs
    · exact (hcell b hb).symm.trans hy
  have ht : ∀ b g, Theirs decl pw s b g → Theirs decl pw (Step.apply s (.free me cap d sh)) b g := fun b g hg => by
    have hb : b ≠ cap.loc := fun hb => hm.not_theirs h.main (ctx_out hc) (hb ▸ hg)
    obtain ⟨y, h1, h2⟩ := hg
    exact ⟨y, (hcell b hb).trans h1, h2⟩
  refine ⟨⟨h.main, h.started, h.durable, ?_, ?_, ?_, ?_, h.words, h.guard,
    fun l b e y z hy hz => h.single l b e y z (place_freed hy).2 (place_freed hz).2,
    fun l b y hy => h.small l b y (place_freed hy).2⟩, ?_⟩
  · exact fun b e y z hy hz hys hzs => h.apart b e y z (hold b y hy hys) (hold e z hz hzs) hys hzs
  · exact fun b y hy hys => h.inside b y (hold b y hy hys) hys
  · intro e c he hx
    replace hx : c ∈ upd s.held me _ e := hx
    rw [upd, if_neg fun h0 => by rw [h0, hc] at he; cases he] at hx
    exact ht _ _ (h.held e c he hx)
  · intro e he ho
    replace he : e ∈ (match s.cells cap.loc with
          | some cell => if cell.gen = cap.gen ∧ cell.state = CellState.live then s.staleEntries cap cell.size ++
            s.devCache
            else s.devCache
          | none => s.devCache) := he
    have hs : e ∈ s.staleEntries cap x.size ∨ e ∈ s.devCache := by
      rw [hm.1] at he
      dsimp only at he
      split at he
      · exact List.mem_append.mp he
      · exact .inr he
    rcases hs with hs | hs
    · obtain ⟨c, _, h1⟩ := List.mem_filterMap.mp hs
      split at h1
      · rename_i ha
        cases h1
        obtain ⟨z, h2, h3⟩ := List.any_eq_true.mp ha
        rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h3
        have := h.held c z ho h2
        rw [h3.1] at this
        exact (hm.not_theirs h.main (ctx_out hc) this).elim
      · cases h1
    · exact ht _ _ (h.cache e hs ho)
  · rintro b ws hb ⟨y, h1, h2, h3⟩
    exact ⟨y, ⟨(hcell b hb).trans h1.1, h1.2⟩, h2, h3⟩

/-- The end of an array leaves the handles of the others. -/
theorem free_grip {d : Nat} {sh : Label} {via c : Cap} (h : Grip s c me) (hn : c.loc ≠ via.loc) :
    Grip (Step.apply s (.free me via d sh)) c me := by
  refine ⟨?_, h.write, fun x hx => h.gen x ⟨(if_neg hn).symm.trans hx.1, hx.2⟩⟩
  show c ∈ upd s.held me _ me
  rw [upd_self]
  exact List.mem_filter.mpr ⟨h.held, decide_eq_true fun he => hn (congrArg Cap.loc he)⟩

/-- So does a new one, whose handle context 0 holds. -/
theorem alloc_grip {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label} {c : Cap}
    (h : Grip s c me) (hn : c.loc ≠ b) : Grip (Step.apply s (.alloc me b n lb kd pu d ly ex sh)) c me := by
  refine ⟨?_, h.write, fun x hx => h.gen x ⟨(if_neg hn).symm.trans hx.1, hx.2.1,
    (owner_new hn).symm.trans hx.2.2⟩⟩
  show c ∈ upd s.held me _ me
  rw [upd_self]
  exact List.mem_cons_of_mem _ h.held

theorem new_grip {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label} :
    Grip (Step.apply s (.alloc me b n lb kd pu d ly ex sh)) ⟨b, (s.cells b).elim 0 fun cell => cell.gen + 1, true⟩ me
        := by
  refine ⟨?_, rfl, fun x hx => ?_⟩
  · show _ ∈ upd s.held me _ me
    rw [upd_self]
    exact List.mem_cons_self
  · have := (if_pos rfl).symm.trans hx.1
    cases this
    rfl

/-- The arrays after a change of the one behind handle register `a`, with the numbers `N`. -/
theorem Carries.arrays {pw d : Nat} {rd : Bool} {a : Nat} {ws : Option (List Nat)} {N : Nat → Nat}
    (hu : Carries decl hw ρ W R u me mo)
    (hp : pw = hw.pageWords) (hw' : World decl pw s mo) (hv : v.ref = Step.apply s (.tick me d rd))
    (he : s.ended = u.ref.ended) (h1 : (v.ctl me).msg = (u.ctl me).msg)
    (h2 : ∀ r ∈ W, (v.ctl me).reg (ρ r) = N r) (hN : ∀ r, N r < wordBound)
    (h3 : ∀ b ∈ W, b ≠ a → (v.ctl me).cap (ρ b) = (u.ctl me).cap (ρ b))
    (h4 : ∀ b ∈ W, b ≠ a → ∀ l, R.arr b = some l → Filled s ((u.ctl me).cap (ρ b)).loc l me)
    (h5 : ∀ l, ws = some l → Filled s ((v.ctl me).cap (ρ a)).loc l me)
    (h6 : ws ≠ none → ∀ b ∈ W, b ≠ a → ∀ l, R.arr b = some l → ((u.ctl me).cap (ρ b)).loc ≠ ((v.ctl me).cap (ρ a)).loc)
    (h7 : ∀ b ∈ W, b ≠ a → R.arr b ≠ none → Grip s ((u.ctl me).cap (ρ b)) me)
    (h8 : ws ≠ none → Grip s ((v.ctl me).cap (ρ a)) me) {K : Nat → Bool}
    (hl : mo = .many → Latched ρ W { R.setArr a ws with key := K } s (v.ctl me).cap me) :
    Carries decl hw ρ W { R.setArr a ws with num := N, key := K } v me mo := by
  subst hp
  obtain ⟨h9, h10⟩ := tick_world (d := d) (rd := rd) hw'
  rw [← hv] at h9 h10
  have hself : (R.setArr a ws).arr a = ws := if_pos rfl
  have hne : ∀ b, b ≠ a → (R.setArr a ws).arr b = R.arr b := fun b hb => if_neg hb
  refine ⟨h9, by rw [hv]; exact (congrFun he me).trans hu.ended, h2, hN,
    by rw [h1]; exact hu.msg, ?_, ?_, ?_, fun hm => ?_⟩
  · intro b hb l hl
    by_cases hba : b = a
    · rw [hba] at hl ⊢
      exact h10.filled (h5 l (hself.symm.trans hl))
    · rw [h3 b hb hba]
      exact h10.filled (h4 b hb hba l ((hne b hba).symm.trans hl))
  · intro b hb c hc hbc hnb hnc
    by_cases hba : b = a
    · have hca : c ≠ a := fun h => hbc (hba.trans h.symm)
      rw [hba] at hnb ⊢
      rw [hself] at hnb
      rw [hne c hca] at hnc
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hnc
      rw [h3 c hc hca]
      exact (h6 hnb c hc hca l hl).symm
    · rw [hne b hba] at hnb
      rw [h3 b hb hba]
      by_cases hca : c = a
      · rw [hca] at hnc ⊢
        rw [hself] at hnc
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hnb
        exact h6 hnc b hb hba l hl
      · rw [hne c hca] at hnc
        rw [h3 c hc hca]
        exact hu.apart b hb c hc hbc hnb hnc
  · intro b hb hr
    refine (Firm.of_tick hv).grip ?_
    by_cases hba : b = a
    · rw [hba] at hr ⊢
      exact h8 fun h => hr (hself.trans h)
    · rw [h3 b hb hba]
      exact h7 b hb hba fun h => hr ((hne b hba).trans h)
  · refine (hl hm).firm (Firm.of_tick hv) h10 ((congrFun he me).trans hu.ended) rfl fun b hb hr => ?_
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hr
    by_cases hba : b = a
    · rw [hba] at hl ⊢
      obtain ⟨x, hx, _⟩ := h5 l (hself.symm.trans hl)
      exact ⟨x, hx⟩
    · rw [h3 b hb hba]
      obtain ⟨x, hx, _⟩ := h4 b hb hba l ((hne b hba).symm.trans hl)
      exact ⟨x, hx⟩

/-- A new array of the program, all of its words zero. -/
theorem alloc_filled {b n lb pu d : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : s.durRegion = none) (hp : Grants s me pu) : Filled (Step.apply s (.alloc me b n lb kd pu d ly ex sh))
      b (List.replicate n 0) me := by
  have hk : s.keeps me b n lb kd ex = false := by rw [State.keeps, h]
  refine ⟨_, ⟨if_pos rfl, rfl, owner_got hp (if_pos rfl)⟩, List.length_replicate.symm, fun i w hi => ?_⟩
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.length_replicate] at h1
  rw [List.getElem_replicate] at h2
  exact (if_pos ⟨hk, Nat.le_add_right _ _, Nat.add_lt_add_left h1 b⟩).trans h2

end Gabbro.Core.Lang.M0a
