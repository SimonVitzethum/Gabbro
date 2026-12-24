module

public import Core.Lang.M0a.Proofs.Crew.Starts
public import Core.Lang.M0a.Proofs.Flow.Check
public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  A context that was started is waited for before the one that started it ends: its handle is a value that lives until
  then, and no value lives at the end of a body.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {g : Decls} {num : Numbers} {vars vars' : List Slot} {s s1 s' : Vals} {b e h k t : Body} {p q : Place}
  {ws : List Place} {tr t1 t2 : List Exchange} {o : Outcome} {x : Name}

/-- The variables of the check beside those of the run: a value that is a context stands at a variable for one. -/
structure Shapes (vars : List Slot) (s : Vals) : Prop where
  at_ : List.Forall₂ (fun (x : Slot) (v : Name × Val) => x.name = v.1 ∧ ∀ c, v.2 = .ctx c → x.shape = .ctx) vars s
  once : (vars.map Slot.name).Nodup

namespace Shapes

theorem start : Shapes [] [] := ⟨.nil, .nil⟩

theorem length (hs : Shapes vars s) : vars.length = s.length := hs.at_.length_eq

theorem cons (hs : Shapes vars s) {y : Slot} {v : Val} {u : Unit} (hn : newName g vars y.name = .ok u)
    (hv : ∀ c, v = .ctx c → y.shape = .ctx) : Shapes (y :: vars) ((y.name, v) :: s) :=
  ⟨.cons ⟨rfl, hv⟩ hs.at_, List.nodup_cons.mpr ⟨newName_ok hn, hs.once⟩⟩

theorem congr (hs : Shapes vars s) (hk : skeleton vars' = skeleton vars) : Shapes vars' s := by
  refine ⟨?_, by rw [skeleton_names hk]; exact hs.once⟩
  have h1 := hs.at_
  clear hs
  induction h1 generalizing vars' with
  | nil => cases vars' with | nil => exact .nil | cons => cases hk
  | cons h _ ih =>
    cases vars' with
    | nil => cases hk
    | cons y l =>
      rw [skeleton, skeleton, List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hk
      exact .cons ⟨hk.1.1.trans h.1, fun c hc => hk.1.2.trans (h.2 c hc)⟩ (ih hk.2)

/-- A variable gets a value that is no context. -/
theorem put (hs : Shapes vars s) {u : Slot → Slot} {v : Val} (hu : ∀ l, (u l).name = l.name) (hv : ∀ c, v ≠ .ctx c) :
    Shapes (updateSlot vars x u) (s.put x v) := by
  refine ⟨?_, by rw [updateSlot_names hu]; exact hs.once⟩
  obtain ⟨h1, h2⟩ := hs
  induction h1 with
  | nil => exact .nil
  | @cons y w l s h _ ih =>
    obtain ⟨hn, h2⟩ := List.nodup_cons.mp h2
    rw [updateSlot, List.map_cons, Vals.put]
    by_cases he : y.name = x
    · have h3 := updateSlot_other (u := u) (he ▸ hn)
      rw [updateSlot] at h3
      rw [if_pos (beq_iff_eq.mpr he), if_pos (beq_iff_eq.mpr (h.1.symm.trans he)), h3]
      exact .cons ⟨(hu y).trans h.1, fun c hc => absurd hc (hv c)⟩ (by assumption)
    · rw [if_neg (fun h' => he (beq_iff_eq.mp h')), if_neg (fun h' => he (h.1.trans (beq_iff_eq.mp h')))]
      exact .cons h (ih h2)

/-- The word or the array `x` changes. -/
theorem same (hs : Shapes vars s) {v : Val} (hv : ∀ c, v ≠ .ctx c) : Shapes vars (s.put x v) := by
  have := hs.put (x := x) (u := id) (fun _ => rfl) hv
  rwa [updateSlot, show (fun s : Slot => if (s.name == x) = true then id s else s) = id from funext fun s => by
    split <;> rfl, List.map_id] at this

theorem drop (hs : Shapes vars s) (n : Nat) : Shapes (vars.drop n) (s.drop n) := by
  refine ⟨?_, by rw [List.map_drop]; exact hs.once.sublist (List.drop_sublist _ _)⟩
  have h1 := hs.at_
  clear hs
  induction h1 generalizing n with
  | nil => rw [List.drop_nil, List.drop_nil]; exact .nil
  | cons h h2 ih =>
    cases n with
    | zero => exact .cons h h2
    | succ n => exact ih n

/-- What is dropped of a run is dropped of the check. -/
theorem dead (hs : Shapes vars s) {n : Nat} (hl : ((vars.take n).all fun s => !s.living) = true) {c : Nat}
    (hv : (x, .ctx c) ∈ s) : (x, .ctx c) ∈ s.drop n := by
  have h1 := hs.at_
  clear hs
  induction h1 generalizing n with
  | nil => cases hv
  | @cons y w l s h _ ih =>
    cases n with
    | zero => exact hv
    | succ n =>
      obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp hl
      rcases List.mem_cons.mp hv with rfl | hv
      · have h5 := h.2 c rfl
        dsimp only [Slot.living] at h3
        rw [h5] at h3
        cases h3
      · exact ih h4 hv

/-- A block is left: no context is lost. -/
theorem leave (hs : Shapes p.vars s) {n : Nat} (hl : p.leave n = .ok q) : Shapes q.vars (s.leave n) ∧
    ∀ x c, (x, .ctx c) ∈ s → (x, .ctx c) ∈ s.leave n := by
  obtain ⟨_, h1, hl⟩ := bind_ok hl
  cases hl
  rw [Vals.leave, ← hs.length]
  exact ⟨hs.drop _, fun x c hv => hs.dead (need_ok h1) hv⟩

end Shapes

/-- Each context a variable stood for or the exchanges started was waited for, or a variable stands for it. -/
def Rejoined (s : Vals) (tr : List Exchange) (s' : Vals) : Prop :=
  ∀ c, (∃ x, (x, .ctx c) ∈ s) ∨ c ∈ startsOf tr → .wait c ∈ tr ∨ ∃ x, (x, .ctx c) ∈ s'

namespace Rejoined

theorem of_sub (hs : ∀ x c, (x, .ctx c) ∈ s → (x, .ctx c) ∈ s') (h0 : startsOf tr = []) : Rejoined s tr s' :=
  fun c h => h.elim (fun ⟨x, h⟩ => .inr ⟨x, hs x c h⟩) fun h => by rw [h0] at h; cases h

theorem seq (h1 : Rejoined s t1 s1) (h2 : Rejoined s1 t2 s') : Rejoined s (t1 ++ t2) s' := fun c h => by
  have h3 : .wait c ∈ t1 ∨ (∃ x, (x, .ctx c) ∈ s1) ∨ c ∈ startsOf t2 := by
    rw [startsOf_append, List.mem_append] at h
    rcases h with h | h | h
    · exact (h1 c (.inl h)).imp_right .inl
    · exact (h1 c (.inr h)).imp_right .inl
    · exact .inr (.inr h)
  exact h3.elim (fun h => .inl (List.mem_append_left _ h)) fun h => (h2 c h).imp_left (List.mem_append_right _)

theorem left (h1 : Rejoined s t1 s1) (hs : ∀ x c, (x, .ctx c) ∈ s1 → (x, .ctx c) ∈ s') : Rejoined s t1 s' := fun c h =>
  (h1 c h).imp_right fun ⟨x, h⟩ => ⟨x, hs x c h⟩

end Rejoined

/-- What the block did with contexts, from a place of the check to the places at its end. -/
def After2 (ws : List Place) (s : Vals) (tr : List Exchange) (o : Outcome) : Prop :=
  (∀ s', o = .fin s' → ∃ q ∈ ws, Shapes q.vars s' ∧ Rejoined s tr s') ∧ (o = .ret → Rejoined s tr [])

/-- The block waits for its contexts. -/
def JoinsAll (g : Decls) (num : Numbers) (b : Body) : Prop := ∀ {p ws s tr o}, b.check g p = .ok ws → Shapes p.vars s →
  Run num s b tr o → After2 ws s tr o

theorem After2.seq (h1 : Rejoined s t1 s1) (h2 : After2 ws s1 t2 o) : After2 ws s (t1 ++ t2) o :=
  ⟨fun s' he => let ⟨q, hq, h3, h4⟩ := h2.1 s' he; ⟨q, hq, h3, h1.seq h4⟩, fun he => h1.seq (h2.2 he)⟩

/-- A step without a context, and the rest. -/
theorem After2.next (hs : ∀ x c, (x, .ctx c) ∈ s → (x, .ctx c) ∈ s1) (h0 : startsOf t1 = [])
    (h2 : After2 ws s1 t2 o) : After2 ws s (t1 ++ t2) o := .seq (.of_sub hs h0) h2

theorem mem_put {v w : Val} {y : Name} : ∀ {s : Vals}, (y, w) ∈ s → (y, w) ∈ s.put x v ∨ s.find x = some w
  | a :: s, h => by
    rw [Vals.put, Vals.find, List.find?_cons]
    by_cases ha : (a.1 == x) = true
    · rw [if_pos ha]
      rcases List.mem_cons.mp h with rfl | h
      · refine .inr ?_
        rw [ha]
        rfl
      · exact .inl (List.mem_cons_of_mem _ h)
    · rw [if_neg ha]
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl List.mem_cons_self
      · refine (mem_put h).imp (List.mem_cons_of_mem _) fun h1 => ?_
        rw [Bool.eq_false_iff.mpr ha]
        exact h1

/-- A variable that stands for no context changes. -/
theorem kept_put {v w : Val} (hf : s.find x = some w) (hw : ∀ c, w ≠ .ctx c) :
    ∀ y c, (y, .ctx c) ∈ s → (y, .ctx c) ∈ s.put x v := fun _ c h =>
  (mem_put h).resolve_right fun h1 => hw c (Option.some.inj (hf.symm.trans h1))

theorem kept_cons {v : Name × Val} : ∀ y c, (y, .ctx c) ∈ s → (y, .ctx c) ∈ v :: s := fun _ _ => List.mem_cons_of_mem _

theorem kept_trans {s s1 s' : Vals} (h1 : ∀ y c, (y, .ctx c) ∈ s → (y, .ctx c) ∈ s1)
    (h2 : ∀ y c, (y, .ctx c) ∈ s1 → (y, .ctx c) ∈ s') : ∀ y c, (y, .ctx c) ∈ s → (y, .ctx c) ∈ s' :=
  fun y c h => h2 y c (h1 y c h)

theorem Rejoined.nil : Rejoined s [] s := .of_sub (fun _ _ => id) rfl

/-- A run that is only watched, or wrong. -/
theorem after2_no (h1 : ∀ s', o ≠ .fin s') (h2 : o ≠ .ret) : After2 ws s tr o :=
  ⟨fun s' he => absurd he (h1 s'), fun he => absurd he h2⟩

theorem renumber_shape : ∀ (n : Nat) (vars : List Slot), skeleton (renumber n vars) = skeleton vars
  | _, [] => rfl
  | n, l :: vars => by
    have := renumber_shape (n + 1) vars
    rw [skeleton, skeleton] at this
    rw [renumber, skeleton, skeleton, List.map_cons, List.map_cons, this]

/-- All ways a merge joins have the same shapes. -/
theorem Shapes.merge {m : Place} (hm : merge p ws = .ok m) (hq : q = p ∨ q ∈ ws) (hs : Shapes q.vars s) :
    Shapes m.vars s := by
  obtain ⟨_, h1, hm⟩ := bind_ok hm
  cases hm
  refine hs.congr ((renumber_shape _ _).trans ?_)
  rcases hq with rfl | hq
  · rfl
  · have := List.all_eq_true.mp (need_ok h1) q hq
    rw [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1.symm

/-- The rest behind a merge, from one of its ways. -/
theorem after2_ways {m : Place} {ps : List Place} (ih : JoinsAll g num k)
    (hc : (if k.isDone then .ok ws else k.check g m : Res (List Place)) = .ok ps)
    (hm : ∀ q ∈ ws, ∀ s, Shapes q.vars s → Shapes m.vars s) (hq : ∃ q ∈ ws, Shapes q.vars s) (hr : Run num s k tr o) :
    After2 ps s tr o := by
  obtain ⟨q, hq, hs⟩ := hq
  split at hc
  · rename_i hd
    cases hc
    rw [isDone_eq hd] at hr
    cases hr with
    | cut => exact after2_no nofun nofun
    | wrong hb => exact hb.elim
    | done => exact ⟨fun s' he => by cases he; exact ⟨q, hq, hs, .nil⟩, nofun⟩
  · exact ih hc (hm q hq _ hs) hr

/-- A block that is left. -/
theorem joins_leave {ws' : List Place} {u : Vals} (ih : JoinsAll g num b) (hc : b.check g q = .ok ws)
    (hs : Shapes q.vars s) (hl : ws.mapM (Place.leave s.length) = .ok ws') (hr : Run num s b tr (.fin u)) :
    (∃ w ∈ ws', Shapes w.vars (u.leave s.length)) ∧ Rejoined s tr (u.leave s.length) := by
  obtain ⟨w, hw, h1, h2⟩ := (ih hc hs hr).1 u rfl
  obtain ⟨w', hw', h3⟩ := mapM_there hl w hw
  exact ⟨⟨w', hw', (h1.leave h3).1⟩, h2.left (h1.leave h3).2⟩

section cases

theorem joins_done : JoinsAll g num .done := by
  intro p ws s tr o hc hs hr
  cases hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong hb => exact hb.elim
  | done => exact ⟨fun s' he => by cases he; exact ⟨p, List.mem_cons_self, hs, .nil⟩, nofun⟩

theorem joins_ret : JoinsAll g num .ret := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ | retCut => exact after2_no nofun nofun
  | ret =>
    refine ⟨nofun, fun _ c h => ?_⟩
    rcases h with ⟨x, h⟩ | h
    · have := hs.dead (n := p.vars.length) (by rw [List.take_length]; exact need_ok h1) h
      rw [hs.length, List.drop_length] at this
      cases this
    · rw [startsOf_ends (closing_end (List.prefix_refl _))] at h
      cases h

/-- A block for a refusal never comes to its end. -/
theorem joins_never (ih : JoinsAll g num h) (hc : h.check g p = .ok ws) (hw : ws.isEmpty = true) (hs : Shapes p.vars s)
    (hr : Run num s h tr o) : After2 ws' s tr o := by
  rw [List.isEmpty_iff.mp hw] at hc
  exact ⟨fun s' he => (nomatch ((ih hc hs hr).1 s' he).choose_spec.1), (ih hc hs hr).2⟩

/-- A number stands at a new variable. -/
theorem Shapes.word (hs : Shapes vars s) {y : Slot} {w : Nat} {u : Unit} (hn : newName g vars y.name = .ok u) :
    Shapes (y :: vars) ((y.name, .word w) :: s) := hs.cons hn fun _ h => by cases h

theorem joins_letNum {mu : Bool} {t : Option Ty} {e : Num} (ih : JoinsAll g num k) :
    JoinsAll g num (.letNum x mu t e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | letNum _ hr => exact .next (t1 := []) kept_cons rfl (ih hc (hs.word (y := ⟨x, _, _⟩) h1) hr)

theorem joins_setNum {e : Num} (ih : JoinsAll g num k) : JoinsAll g num (.setNum x e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | setNum hx _ hr =>
    exact .next (t1 := []) (kept_put (find_word hx) nofun) rfl (ih hc (hs.put (fun _ => rfl) fun _ h => by cases h) hr)

theorem joins_letLoad {a : Name} {mu : Bool} {e : Num} (ih : JoinsAll g num k) :
    JoinsAll g num (.letLoad x mu a e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | letLoad _ _ _ hr => exact .next (t1 := []) kept_cons rfl (ih hc (hs.word (y := ⟨x, _, _⟩) h1) hr)

theorem joins_setLoad {a : Name} {e : Num} (ih : JoinsAll g num k) : JoinsAll g num (.setLoad x a e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | setLoad hx _ _ _ hr =>
    exact .next (t1 := []) (kept_put (find_word hx) nofun) rfl (ih hc (hs.put (fun _ => rfl) fun _ h => by cases h) hr)

theorem joins_store {a : Name} {e f : Num} (ih : JoinsAll g num k) : JoinsAll g num (.store a e f k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | store ha _ _ _ hr =>
    exact .next (t1 := []) (kept_put (find_array ha) nofun) rfl (ih hc (hs.same fun _ h => by cases h) hr)

theorem joins_free {a : Name} (ih : JoinsAll g num k) : JoinsAll g num (.free a k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | free ha hr =>
    exact .next (t1 := []) (kept_put (find_array ha) nofun) rfl (ih hc (hs.put (fun _ => rfl) fun _ h => by cases h) hr)

theorem joins_send {e : Num} (ih : JoinsAll g num k) : JoinsAll g num (.send x e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | send _ hr => exact .next (t1 := [_]) (fun _ _ => id) rfl (ih hc hs hr)

theorem joins_ask {q : Name} {e : Num} (ih : JoinsAll g num k) : JoinsAll g num (.ask x q e k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, h1, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | askSent _ => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | ask _ hr =>
    exact .next (t1 := [_, _]) kept_cons rfl (ih hc (hs.cons (y := ⟨x, _, _⟩) h1 fun _ h => by cases h) hr)

theorem joins_assert {c : Cond} (ih : JoinsAll g num k) : JoinsAll g num (.assert c k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | assert _ hr => exact ih hc hs hr

theorem joins_alloc {a : Name} {mu : Bool} {e : Num} (ihh : JoinsAll g num h) (ih : JoinsAll g num k) :
    JoinsAll g num (.alloc a mu e h k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨us, h1, hc⟩ := bind_ok hc
  obtain ⟨_, h2, hc⟩ := bind_ok hc
  obtain ⟨_, h3, hc⟩ := bind_ok hc
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | granted _ hr =>
    exact .next (t1 := [_]) kept_cons rfl (ih hc (hs.cons (y := ⟨a, _, _⟩) h3 fun _ h => by cases h) hr)
  | refused _ hr => exact .next (t1 := [_]) (fun _ _ => id) rfl (joins_never ihh h1 (need_ok h2) hs hr)
  | refusedOn _ hr => exact after2_no nofun nofun

theorem joins_poll {a : Name} {mu : Bool} {n : Nat} (ihh : JoinsAll g num h) (ih : JoinsAll g num k) :
    JoinsAll g num (.poll x mu a n h k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check] at hc
  have hc : ∃ us, h.check g { p with vars := goneSlot p.vars a } = .ok us ∧ us.isEmpty = true ∧ ∃ f y,
      newName g p.vars x = .ok () ∧
        k.check g { p with facts := f, vars := ⟨x, .word mu .u64, y⟩ :: goneSlot p.vars a } = .ok ws := by
    split at hc
    · obtain ⟨_, _, hc⟩ := bind_ok hc
      obtain ⟨_, _, hc⟩ := bind_ok hc
      obtain ⟨us, h1, hc⟩ := bind_ok hc
      obtain ⟨_, h2, hc⟩ := bind_ok hc
      obtain ⟨_, h3, hc⟩ := bind_ok hc
      exact ⟨us, h1, need_ok h2, _, _, h3, hc⟩
    · cases hc
    · cases hc
  obtain ⟨us, h1, h2, f, y, h3, hc⟩ := hc
  have hg : Shapes (goneSlot p.vars a) (s.put a .gone) := hs.put (fun _ => rfl) nofun
  have hn : x ∉ (goneSlot p.vars a).map Slot.name := by
    rw [show (goneSlot p.vars a).map Slot.name = p.vars.map Slot.name from
      updateSlot_names (u := fun s => { s with shape := .gone, term := .const 0 }) fun _ => rfl]
    exact newName_ok h3
  have quiet : ∀ {q : Nat}, s.quest a = some q → ∀ y c, (y, Val.ctx c) ∈ s → (y, .ctx c) ∈ s.put a .gone := fun hq =>
    kept_put (find_quest hq) nofun
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | looking => exact after2_no nofun nofun
  | lateOn => exact after2_no nofun nofun
  | late hq hr => exact .next (quiet hq) (startsOf_missed _ _) (joins_never ihh h1 h2 hg hr)
  | answered hq _ _ hr =>
    refine .next (fun _ _ => id) (startsOf_missed _ _) (.next (t1 := [_]) (kept_trans (quiet hq) kept_cons) rfl
      (ih hc ?_ hr))
    exact ⟨.cons ⟨rfl, fun _ h => by cases h⟩ hg.at_, List.nodup_cons.mpr ⟨hn, hg.once⟩⟩

theorem joins_ite {c : Cond} (iht : JoinsAll g num t) (ih : JoinsAll g num k) : JoinsAll g num (.ite c t k) := by
  intro p ws s tr o hc hs hr
  rw [Body.check, hs.length] at hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨_, _, hc⟩ := bind_ok hc
  obtain ⟨us, h1, hc⟩ := bind_ok hc
  obtain ⟨vs, h2, hc⟩ := bind_ok hc
  obtain ⟨f, _, hc⟩ := bind_ok hc
  obtain ⟨m, h3, hc⟩ := bind_ok hc
  have rest : ∀ {s1 : Vals} {t2 : List Exchange}, (∃ q ∈ { p with facts := f } :: vs, Shapes q.vars s1) →
      Run num s1 k t2 o → After2 ws s1 t2 o := fun hq hr =>
    after2_ways ih hc (fun q hq s h => h.merge h3 (List.mem_cons.mp hq)) hq hr
  cases hr with
  | cut => exact after2_no nofun nofun
  | wrong _ => exact after2_no nofun nofun
  | @ite _ _ _ b _ _ _ _ _ _ hr hk =>
    cases b with
    | true =>
      obtain ⟨⟨w, hw, h4⟩, h5⟩ := joins_leave iht h1 hs h2 hr
      exact .seq h5 (rest ⟨w, List.mem_cons_of_mem _ hw, h4⟩ hk)
    | false =>
      cases hr
      rw [leave_self] at hk
      exact rest ⟨_, List.mem_cons_self, hs⟩ hk
  | @iteStop _ _ b _ _ _ _ _ hr ho =>
    cases b with
    | true => exact ⟨fun s' he => by rw [he] at ho; exact ho.elim, (iht h1 hs hr).2⟩
    | false => exact ⟨fun s' he => by rw [he] at ho; exact ho.elim, fun he => by rw [he] at hr; cases hr⟩

end cases

end Gabbro.Core.Lang.M0a
