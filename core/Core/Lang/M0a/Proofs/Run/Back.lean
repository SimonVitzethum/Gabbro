module

public import Core.Lang.M0a.Proofs.Run.Covers

/-
  Every run of machine A over the instructions of a tree does what the lines of the tree do, with their exchanges.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The code has the instruction of the pair at the address. -/
def Holding (code : Code) (a : Nat) (x : Instr × Option Nat) : Prop := code.instr a = some x.1

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v : CSys}
  {tr : List Exchange} {M : Nat}
  {me : Ctx} {mo : Crowd}

theorem regs_set (r : Nat) (e : KExpr) (k : KCode) : (KCode.set r e k).regs = r :: (e.regs ++ k.regs) := rfl

theorem regs_atom (a : Atom) (k : KCode) : (KCode.atom a k).regs = (a.writes ++ a.reads) ++ k.regs := rfl

theorem regs_cond (r : Nat) (x k : KCode) : (KCode.cond r x k).regs = r :: (x.regs ++ k.regs) := by
  simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
    List.nil_append]

theorem regs_alt (r : Nat) (x e k : KCode) : (KCode.alt r x e k).regs = r :: (x.regs ++ (e.regs ++ k.regs)) := by
  simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
    List.nil_append]

theorem regs_loop (r : Nat) (x k : KCode) : (KCode.loop r x k).regs = r :: (x.regs ++ k.regs) := by
  simp only [KCode.regs, KCode.lines, List.cons_append, List.flatMap_cons, List.flatMap_append, KLine.regs,
    List.nil_append]

/-- The registers of a line a run comes to are among those of the tree. -/
theorem Spot.regs {R S : Regs} {k : KCode} {tr : List Exchange} {a : Atom} (h : Spot R k tr a S) :
    ∀ r ∈ a.writes ++ a.reads, r ∈ k.regs := by
  have pick : ∀ {R : Regs} {r : Nat} {x y : KCode} {P : List Nat → Prop}, P x.regs → P y.regs →
      P (if R.num r = 0 then x else y).regs := fun h1 h2 => by split <;> assumption
  induction h with
  | here => exact fun r h => List.mem_append_left _ h
  | set _ ih => exact fun r h => .tail _ (List.mem_append_right _ (ih r h))
  | atom _ _ ih => exact fun r h => List.mem_append_right _ (ih r h)
  | @condIn R _ r x k _ _ _ ih =>
    intro s h
    rw [regs_cond]
    refine .tail _ (List.mem_append_left _ ?_)
    have := ih s h
    split at this
    · cases this
    · exact this
  | condPast _ _ ih => intro s h; rw [regs_cond]; exact .tail _ (List.mem_append_right _ (ih s h))
  | @altIn R _ r x e k _ _ _ ih =>
    intro s h
    rw [regs_alt]
    refine .tail _ ?_
    have := ih s h
    split at this
    · exact List.mem_append_right _ (List.mem_append_left _ this)
    · exact List.mem_append_left _ this
  | altPast _ _ ih =>
    intro s h; rw [regs_alt]; exact .tail _ (List.mem_append_right _ (List.mem_append_right _ (ih s h)))
  | loopPast _ _ ih => intro s h; rw [regs_loop]; exact .tail _ (List.mem_append_right _ (ih s h))
  | loopIn _ _ ih => intro s h; rw [regs_loop]; exact .tail _ (List.mem_append_left _ (ih s h))
  | loopPass _ _ _ ih => exact ih

theorem thru_jump {Q : CSys → Prop} {q : Nat} (hM : ∀ v, Near decl hw (fun _ => False) u v me mo → Idle code v me → Q v)
    (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo) (he : u.ref.ended me = false)
    (hi : code.instr (u.ctl me).pc = some (.jump q)) :
    Thru (me := me) (mo := mo) code decl hw Q u fun w => Near decl hw (fun _ => False) u w me mo ∧
        (w.ctl me).pc = q := by
  refine thru_act (i := .jump q) hM trivial hc hu he hi ⟨_, fun _ _ => .jump q⟩
    fun u' tr w hn hp ⟨d, tl, r, rd, h1, h2, h3⟩ => ?_
  generalize hl : w.ctl me = l at h1
  cases h1
  refine ⟨h3.1, hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_) (fun _ => id) fun _ => id, rfl⟩
    <;>
    (rw [hl]; rfl)

/-- The beginning of an `if` or `while`: a branch into the block and a jump over it. -/
theorem thru_open {Q : CSys → Prop} {a q r : Nat} (hM : ∀ v, Near decl hw
    (fun _ => False) u v me mo → Idle code v me → Q v)
    (hc : Calm decl hw) (hu : Carries decl hw ρ W R u me mo) (hr : r ∈ W)
    (hp : (u.ctl me).pc = a) (h1 : code.instr a = some (.branch (ρ r) (a + 2)))
    (h2 : code.instr (a + 1) = some (.jump q)) :
    Thru (me := me) (mo := mo) code decl hw Q u fun w => Near decl hw (fun _ => False) u w me mo ∧
      (w.ctl me).pc = if R.num r = 0 then q else a + 2 := by
  have hreg := hu.num r hr
  have hb : Thru (me := me) (mo := mo) code decl hw Q u fun w => Near decl hw (fun _ => False) u w me mo ∧
      (w.ctl me).pc = if R.num r = 0 then a + 1 else a + 2 := by
    refine thru_act (i := .branch (ρ r) (a + 2)) hM trivial hc hu.world hu.ended (by rw [hp]; exact h1) ?_
      fun u' tr w hn hp' ⟨d, tl, o, rd, h1, h2, h3⟩ => ?_
    · by_cases h : R.num r = 0
      · exact ⟨_, fun _ _ => .branchNext _ _ (hreg.trans h)⟩
      · exact ⟨_, fun _ _ => .branchTaken _ _ fun h' => h (hreg.symm.trans h')⟩
    · generalize hl : w.ctl me = l at h1
      have hreg' : (u'.ctl me).reg (ρ r) = R.num r := (hn.reg _ id).trans hreg
      cases h1 with
      | branchTaken _ _ hne =>
        refine ⟨h3.1, hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl)) (fun _ => id) fun _ => id, ?_⟩
        rw [if_neg fun h => hne (hreg'.trans h)]
        rfl
      | branchNext _ _ hz =>
        refine ⟨h3.1, hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 (by rw [hl]; rfl) (by rw [hl]; rfl)
          (by rw [hl]; rfl)) (fun _ => id) fun _ => id, ?_⟩
        rw [if_pos (hreg'.symm.trans hz)]
        exact congrArg (· + 1) (hp'.trans hp)
  by_cases h : R.num r = 0
  · rw [if_pos h] at hb ⊢
    refine hb.trans fun w hw => ?_
    exact (thru_jump (fun v h => hM v (hw.1.trans h (fun _ => id) fun _ => id)) hc hw.1.world
      (hw.1.ended.trans hu.ended) (by rw [hw.2]; exact h2)).mono fun x hx =>
        ⟨hw.1.trans hx.1 (fun _ => id) fun _ => id, hx.2⟩
  · rw [if_neg h] at hb ⊢
    exact hb

/-- The state of machine A holds the registers of the text, and no other cell of the program. -/
def Whole (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (M : Nat) (R : Regs) (u : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) : Prop :=
  Carries decl hw ρ W R u me mo ∧ Covers ρ W M R u me

theorem Whole.near {D : Reg → Prop} (hn : Names ρ t W) (h : Whole decl hw ρ W M R u me mo)
    (h' : Near decl hw D u v me mo)
    (hd : ∀ q, D q → t ≤ q) : Whole decl hw ρ W M R v me mo := ⟨h.1.near hn h' hd, h.2.near h'⟩

theorem Whole.still (hn : Names ρ t W) (h : Whole decl hw ρ W M R u me mo)
    (h' : Near decl hw (fun _ => False) u v me mo) :
    Whole decl hw ρ W M R v me mo := h.near hn h' fun _ => False.elim

/-- No line the lines `k` come to from `R` breaks a guarantee, and its arrays are in hand. -/
def Sure (M : Nat) (me : Ctx) (R : Regs) (k : KCode) : Prop := ∀ {tr a S}, Spot R k tr a S → ¬ a.Breaks S ∧
    InHand M me a S

/-- At every line the lines `k` come to from `R`, `P` holds of the registers and the line. -/
def Through (P : Regs → Atom → Prop) (R : Regs) (k : KCode) : Prop := ∀ {tr a S}, Spot R k tr a S → P S a

/-- The line breaks no guarantee, its arrays are in hand, and the crowd is one it can run in. -/
def Lawful (decl : Decl) (mo : Crowd) (me : Ctx) (M : Nat) (S : Regs) (a : Atom) : Prop :=
  (¬ a.Breaks S ∧ InHand M me a S) ∧ a.Fit decl mo me S

/-- After the exchanges `ev` the lines `m` from `R` go on as `k` from `S`. -/
structure Rest (R : Regs) (m : KCode) (ev : List Exchange) (S : Regs) (k : KCode) : Prop where
  lines : ∀ {tr o}, Lines S k tr o → Lines R m (ev ++ tr) o
  spot : ∀ {tr a T}, Spot S k tr a T → Spot R m (ev ++ tr) a T

/-- The lines `m` begin with the block `x`. -/
structure Inner (R : Regs) (m x : KCode) : Prop where
  lines : ∀ {tr o}, Lines R x tr o → o.stops → Lines R m tr o
  spot : ∀ {tr a T}, Spot R x tr a T → Spot R m tr a T

section parts

variable {x e k m : KCode} {r : Nat} {ev : List Exchange}

theorem Rest.safe (h : Rest R m ev S k) (hs : Sure M me R m) : Sure M me S k := fun hl => hs (h.spot hl)
theorem Rest.all {P : Regs → Atom → Prop} (h : Rest R m ev S k) (hs : Through P R m) : Through P S k :=
  fun hl => hs (h.spot hl)
theorem Inner.all {P : Regs → Atom → Prop} (h : Inner R m x) (hs : Through P R m) : Through P R x :=
  fun hl => hs (h.spot hl)
theorem Inner.safe (h : Inner R m x) (hs : Sure M me R m) : Sure M me R x := fun hl => hs (h.spot hl)

theorem Rest.set {e : KExpr} : Rest R (.set r e k) [] (R.set r (e.val R)) k := ⟨.set, .set⟩
theorem Rest.atom {a : Atom} (h : a.Does R ev S) : Rest R (.atom a k) ev S k := ⟨.atom h, .atom h⟩

theorem Rest.skip (h : R.num r = 0) : Rest R (.cond r x k) [] R k :=
  ⟨.cond (by rw [if_pos h]; exact .done R), .condPast (by rw [if_pos h]; exact .done R)⟩
theorem Rest.cond (h : R.num r ≠ 0) (hl : Lines R x ev (.fin S)) : Rest R (.cond r x k) ev S k :=
  ⟨.cond (by rw [if_neg h]; exact hl), .condPast (by rw [if_neg h]; exact hl)⟩
theorem Inner.cond (h : R.num r ≠ 0) : Inner R (.cond r x k) x :=
  ⟨fun hl => .condStop (by rw [if_neg h]; exact hl), fun hl => .condIn (by rw [if_neg h]; exact hl)⟩

theorem Rest.alt (hl : Lines R (if R.num r = 0 then e else x) ev (.fin S)) : Rest R (.alt r x e k) ev S k :=
  ⟨.alt hl, .altPast hl⟩
theorem Inner.alt : Inner R (.alt r x e k) (if R.num r = 0 then e else x) := ⟨.altStop, .altIn⟩

theorem Rest.over (h : R.num r = 0) : Rest R (.loop r x k) [] R k := ⟨.loopEnd h, .loopPast h⟩
theorem Rest.pass (h : R.num r ≠ 0) (hl : Lines R x ev (.fin S)) : Rest R (.loop r x k) ev S (.loop r x k) :=
  ⟨.loopPass h hl, .loopPass h hl⟩
theorem Inner.loop (h : R.num r ≠ 0) : Inner R (.loop r x k) x := ⟨.loopStop h, .loopIn h⟩

end parts

/-- Where the program is inside the lines `k` that began at `R`: it has ended and none of its cells is left,
  or the state
    holds registers of the text, at an instruction that computes, or at that of a line. -/
def Stand (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (M : Nat) (R : Regs) (k : KCode)
    (tr : List Exchange) (v : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) : Prop :=
  (v.ref.ended me = true ∧ World decl hw.pageWords v.ref mo ∧ (∀ b x, ¬ Mine v.ref b x me) ∧ Lines R k tr .ret) ∨
    ∃ S, Whole decl hw ρ W M S v me mo ∧ ((Idle code v me ∧ Lines R k tr .cut) ∨
      ∃ a, Spot R k tr a S ∧ code.instr (v.ctl me).pc = some (a.instr ρ))

/-- A run of machine A follows the lines of a tree: it stays inside them, or it goes on behind them at address `e` with
    at most `n` more steps. -/
def Follows (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (W : List Nat) (M : Nat) (R : Regs) (k : KCode)
    (e n : Nat) (tr : List Exchange) (v : CSys)
    (me : Ctx := 0) (mo : Crowd := .alone) : Prop :=
  Stand code decl hw ρ W M R k tr v me mo ∨
    ∃ S m w t1 t2, tr = t1 ++ t2 ∧ Lines R k t1 (.fin S) ∧ m ≤ n ∧ Walk code decl hw me mo m w t2 v ∧
      Whole decl hw ρ W M S w me mo ∧ (w.ctl me).pc = e

theorem Follows.lift {S : Regs} {k m : KCode} {e n n' : Nat} {ev : List Exchange}
    (h : Follows code decl hw ρ W M S k e n tr v me mo) (hn : n ≤ n') (hl : Rest R m ev S k) :
    Follows code decl hw ρ W M R m e n' (ev ++ tr) v me mo := by
  rcases h with (⟨h1, h2, h3, h4⟩ | ⟨T, h1, h2 | ⟨a, h2, h3⟩⟩) | ⟨T, l, w, t1, t2, rfl, h1, h2, h3⟩
  · exact .inl (.inl ⟨h1, h2, h3, hl.lines h4⟩)
  · exact .inl (.inr ⟨T, h1, .inl ⟨h2.1, hl.lines h2.2⟩⟩)
  · exact .inl (.inr ⟨T, h1, .inr ⟨a, hl.spot h2, h3⟩⟩)
  · exact .inr ⟨T, l, w, _, t2, (List.append_assoc ..).symm, hl.lines h1, Nat.le_trans h2 hn, h3⟩

/-- The lines of a block, then those behind it. -/
theorem Follows.block {x m : KCode} {e e' n n' : Nat} (h : Follows code decl hw ρ W M R x e n tr v me mo) (hn : n ≤ n')
    (hx : Inner R m x) (h' : ∀ S l w t t', l ≤ n → Lines R x t' (.fin S) → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = e →
      Walk code decl hw me mo l w t v → Follows code decl hw ρ W M R m e' n' (t' ++ t) v me mo) :
    Follows code decl hw ρ W M R m e' n' tr v me mo := by
  rcases h with (⟨h1, h2, h3, h4⟩ | ⟨T, h1, h2 | ⟨a, h2, h3⟩⟩) | ⟨T, l, w, t1, t2, rfl, h4, h5, h6, h7, h8⟩
  · exact .inl (.inl ⟨h1, h2, h3, hx.lines h4 trivial⟩)
  · exact .inl (.inr ⟨T, h1, .inl ⟨h2.1, hx.lines h2.2 trivial⟩⟩)
  · exact .inl (.inr ⟨T, h1, .inr ⟨a, hx.spot h2, h3⟩⟩)
  · exact h' T l w t2 t1 h5 h4 h7 h8 h6

/-- Instructions that show nothing come first. -/
theorem Follows.via {k : KCode} {e n : Nat} {P : CSys → Prop}
    (h : Thru code decl hw (fun v => Whole decl hw ρ W M R v me mo ∧ Idle code v me) u P me mo)
    (hg : Walk code decl hw me mo n u tr v)
    (h' : ∀ m w, m < n → P w → Walk code decl hw me mo m w tr v → Follows code decl hw ρ W M R k e n tr v me mo) :
    Follows code decl hw ρ W M R k e n tr v me mo := by
  rcases h.2 n tr v hg with ⟨rfl, _, h1, h2⟩ | ⟨m, w, h1, h2, h3⟩
  · exact .inl (.inr ⟨R, h1, .inl ⟨h2, .cut R k⟩⟩)
  · exact h' m w h1 h3 h2

/-- After its end the program changes nothing more. -/
theorem ended_firm {n : Nat} (h : Walk code decl hw me mo n u tr v) : World decl hw.pageWords u.ref mo →
    u.ref.ended me = true → tr = [] ∧ v.ref.ended me = true ∧ World decl hw.pageWords v.ref mo ∧ Firm u.ref v.ref me
        := by
  induction h with
  | refl => exact fun hu he => ⟨rfl, he, hu, .refl _⟩
  | rest h _ ih =>
    intro hu he
    obtain ⟨h1, _⟩ := h hu
    obtain ⟨h4, h5, h6, h7⟩ := ih h1.world (h1.ended.trans he)
    exact ⟨h4, h5, h6, h1.firm.trans h7⟩
  | act h1 =>
    intro _ he
    rw [he] at h1
    cases h1

theorem stopped {n : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (h : Acts code hw u .stop tr v me) {w : CSys} {tr' : List Exchange} (hg : Walk code decl hw me mo n v tr' w)
    (hme : decl.outside me = false := by first | assumption | exact Calm.main (by assumption)) :
    tr = [] ∧ tr' = [] ∧ w.ref.ended me = true ∧ World decl hw.pageWords w.ref mo ∧
      ∀ b x, Mine w.ref b x me → Mine u.ref b x me := by
  obtain ⟨d, tl, r, rd, h1, h2, h3, _⟩ := h
  generalize hl : v.ctl me = l at h1
  cases h1
  have hw' : World decl hw.pageWords (Step.apply u.ref (.endCtx me ((u.ctl me).atJoin code).ctlLab)) mo := by
    refine hu.same rfl rfl rfl rfl (fun c cap hc' hx => ?_) (fun e he ho => ?_) hu.words
    · replace hx : cap ∈ upd u.ref.held me [] c := hx
      rw [upd] at hx
      split at hx
      · cases hx
      · exact hu.held c cap hc' hx
    · replace he : e ∈ (u.ref.held me).flatMap (u.ref.loseEntries me) ++ u.ref.devCache := he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨cap, _, he⟩ := List.mem_flatMap.mp he
        rw [State.loseEntries] at he
        split at he
        · split at he
          · rw [List.mem_singleton.mp he, hme] at ho
            cases ho
          · cases he
        · cases he
      · exact hu.cache e he ho
  obtain ⟨h4, h5, h6, h7⟩ := ended_firm hg (by rw [h2]; exact (tick_world hw').1)
    (by rw [h2]; show upd u.ref.ended me true me = true; exact if_pos rfl)
  exact ⟨h3, h4, h5, h6, fun b x hx => by
    have := h7.mine b x hx
    rw [h2] at this
    exact this⟩

theorem lines_through (hc : Calm decl hw) (hme : decl.outside me = false) (hn : Names ρ t W)
    (k : KCode) : ∀ {j a n : Nat}
        {R : Regs} {u v : CSys}
    {tr : List Exchange}, AllAt (Holding code) a (k.instrs ρ t j a) → (∀ r ∈ k.regs, r ∈ W) → Through
        (Lawful decl mo me M) R k →
    Whole decl hw ρ W M R u me mo → (u.ctl me).pc = a → Walk code decl hw me mo n u tr v →
    Follows code decl hw ρ W M R k (a + k.size) n tr v me mo := by
  -- over the jump behind a block
  have jump : ∀ {k : KCode} {S : Regs} {l q b : Nat} {w v : CSys} {t : List Exchange} {e n : Nat},
      Whole decl hw ρ W M S w me mo → (w.ctl me).pc = b → code.instr b = some
          (.jump q) → Walk code decl hw me mo l w t v → l ≤ n →
      (∀ m w, m < l → Whole decl hw ρ W M S w me mo → (w.ctl me).pc = q → Walk code decl hw me mo m w t v →
        Follows code decl hw ρ W M S k e m t v me mo) → Follows code decl hw ρ W M S k e n t v me mo := by
    intro k S l q b w v t e n hS hp hb hg hln h
    have : Follows code decl hw ρ W M S k e l t v me mo :=
      .via (thru_jump (fun v h h' => ⟨hS.still hn h, h'⟩) hc hS.1.world hS.1.ended (by rw [hp]; exact hb)) hg
        fun m w hm hw hg => (h m w hm (hS.still hn hw.1) hw.2 hg).lift (ev := []) (Nat.le_of_lt hm) ⟨id, id⟩
    exact this.lift (ev := []) hln ⟨id, id⟩
  induction k with
  | done =>
    intro j a n R u v tr _ _ _ hu hp hg
    exact .inr ⟨R, n, u, [], tr, rfl, .done R, Nat.le_refl n, hg, hu, hp⟩
  | set r e k ih =>
    intro j a n R u v tr hl hr hs hu hp hg
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    refine .via (expr_thru hc hn e (fun v h h' => ⟨hu.near hn h fun _ => id, h'⟩) h1
      (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hu.1 hp) hg fun m w hm hw hg => ?_
    have := ih h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (Rest.set.all hs)
      ⟨hu.1.set (x := e.val R) hn hw.1 (hr r (.head _)) (fun q => id)
        (by rw [hw.2.2, Nat.mod_eq_of_lt (val_lt hu.1.word e)]), (hu.2.near hw.1).same (fun _ _ => id) (fun _ _ => id)
          fun _ _ _ => rfl⟩ hw.2.1 hg
    rw [Nat.add_assoc] at this
    exact this.lift (ev := []) (Nat.le_of_lt hm) .set
  | atom s k ih =>
    intro j a n R u v tr hl hr hs hu hp hg
    have spot : Spot R (.atom s k) [] s R := .here R s k
    rcases first_act hg hu.1.world (by rw [hp]; exact hl.1) with ⟨rfl, h', h''⟩ |
      ⟨u', w, t, t', m, h1, h2, h3, h4, h5, rfl⟩
    · exact .inl (.inr ⟨R, hu.still hn h', .inr ⟨s, spot, by rw [h'', hp]; exact hl.1⟩⟩)
    · have hu' := hu.still hn h2
      by_cases hst : s = .stop
      · subst hst
        obtain ⟨rfl, rfl, h6, h7, h8⟩ := stopped hc hu'.1.world h4 h5
        exact .inl (.inl ⟨h6, h7, fun b x hx => hu'.2.bare (hs spot).1.2.1 b x (h8 b x hx), .stop R k⟩)
      · have hrs : ∀ r ∈ s.writes ++ s.reads, r ∈ W := fun r h => hr r (List.mem_append_left _ h)
        rcases did hc hn hst hrs hu'.1 h4 hme (hs spot).2 (fun _ => hu'.2.bare) with ⟨S, h6, h7, h8⟩ | h6
        · have := ih hl.2 (fun r h => hr r (List.mem_append_right _ h)) ((Rest.atom h6).all hs)
            ⟨h7, did_covers hc hn hrs hu'.1 hu'.2 (hs spot).1.2 h6 h4 (hs spot).2⟩ (by rw [h8, h3, hp]) h5
          rw [Nat.add_assoc, Nat.add_comm 1] at this
          exact this.lift (Nat.le_of_lt h1) (.atom h6)
        · exact absurd h6 (hs spot).1.1
  | cond r x k ihx ihk =>
    intro j a n R u v tr hl hr hs hu hp hg
    rw [regs_cond] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    have hk : ∀ {S m w t}, Through (Lawful decl mo me M) S k → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + x.size + 3 →
        Walk code decl hw me mo m w t v → Follows code decl hw ρ W M S k (a + (KCode.cond r x k).size) m t v me mo :=
      fun {S m w t} hs hw hp hg => by
        have := ihk (j := j + x.len + 2) (a := a + x.size + 3)
          (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
          (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hs hw hp hg
        rwa [show a + x.size + 3 + k.size = a + (KCode.cond r x k).size by rw [KCode.size]; omega] at this
    refine .via (thru_open (fun v h h' => ⟨hu.still hn h, h'⟩) hc hu.1 (hr r (.head _)) hp h1 h2) hg
      fun m w hm hw hg => ?_
    have hu := hu.still hn hw.1
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw
      exact (hk ((Rest.skip hz).all hs) hu hw.2 hg).lift (ev := []) (Nat.le_of_lt hm) (.skip hz)
    · rw [if_neg hz] at hw
      refine (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) ((Inner.cond hz).all hs) hu hw.2 hg).block
        (Nat.le_of_lt hm) (.cond hz) fun S l w t t' hlm h hS hp hg => ?_
      exact (jump hS hp h4 hg (Nat.le_refl l) fun m w _ => hk ((Rest.cond hz h).all hs)).lift
        (Nat.le_trans hlm (Nat.le_of_lt hm)) (.cond hz h)
  | alt r x e k ihx ihe ihk =>
    intro j a n R u v tr hl hr hs hu hp hg
    rw [regs_alt] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h6, h7⟩ := (AllAt.append (l := x.instrs ρ t (j + 1) (a + 2)
      ++ (.jump (a + x.size + e.size + 3), none) ::
      e.instrs ρ t (j + x.len + 2) (a + x.size + 3))).mp h3
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    rw [List.length_append, List.length_cons, length_instrs_code, length_instrs_code] at h6 h7
    have h6' : ∀ {b}, b = a + 1 + 1 + (x.size + (e.size + 1)) → code.instr b = some (.jump (a + x.size + e.size + 4)) :=
      fun hb => hb ▸ h6
    have hk : ∀ {S m w t}, Through (Lawful decl mo me M) S k → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + x.size + e.size + 4 →
        Walk code decl hw me mo m w t v → Follows code decl hw ρ W M S k (a + (KCode.alt r x e k).size) m t v me mo :=
      fun {S m w t} hs hw hp hg => by
        have := ihk (j := j + x.len + e.len + 3) (a := a + x.size + e.size + 4)
          (by rw [show a + 1 + 1 + (x.size + (e.size + 1)) + 1 = a + x.size + e.size + 4 by omega] at h7; exact h7)
          (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs)))) hs hw hp hg
        rwa [show a + x.size + e.size + 4 + k.size = a + (KCode.alt r x e k).size by rw [KCode.size]; omega] at this
    have hj : ∀ {S l w t b}, Through (Lawful decl mo me M) S k → Whole decl hw ρ W M S w me mo → (w.ctl me).pc = b →
        code.instr b = some (.jump (a + x.size + e.size + 4)) → Walk code decl hw me mo l w t v →
        Follows code decl hw ρ W M S k (a + (KCode.alt r x e k).size) l t v me mo := fun {S l w t b} hs hS hp hb hg =>
      jump hS hp hb hg (Nat.le_refl l) fun m w _ => hk hs
    have hi : Inner R (.alt r x e k) (if R.num r = 0 then e else x) := .alt
    have hrest := fun {S t} => Rest.alt (R := R) (S := S) (r := r) (x := x) (e := e) (k := k) (ev := t)
    refine .via (thru_open (fun v h h' => ⟨hu.still hn h, h'⟩) hc hu.1 (hr r (.head _)) hp h1 h2) hg
      fun m w hm hw hg => ?_
    have hu := hu.still hn hw.1
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw hi
      rw [if_pos hz] at hrest
      exact (ihe (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs)))) (hi.all hs) hu hw.2 hg).block
        (Nat.le_of_lt hm) hi fun S l w t t' hlm h hS hp hg =>
          (hj ((hrest h).all hs) hS hp (h6' (by omega)) hg).lift (Nat.le_trans hlm (Nat.le_of_lt hm)) (hrest h)
    · rw [if_neg hz] at hw hi
      rw [if_neg hz] at hrest
      exact (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (hi.all hs) hu hw.2 hg).block
        (Nat.le_of_lt hm) hi fun S l w t t' hlm h hS hp hg =>
          (jump hS hp h4 hg (Nat.le_refl l) fun m w _ hw hp hg =>
            hj ((hrest h).all hs) hw hp (h6' (by omega)) hg).lift (Nat.le_trans hlm (Nat.le_of_lt hm)) (hrest h)
  | loop r x k ihx ihk =>
    intro j a n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro R u v tr hl hr hs hu hp hg
      have hl' := hl
      have hr' := hr
      rw [regs_loop] at hr
      obtain ⟨h1, h2, h3⟩ := hl
      obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
      rw [length_instrs_code] at h4 h5
      refine .via (thru_open (fun v h h' => ⟨hu.still hn h, h'⟩) hc hu.1 (hr r (.head _)) hp h1 h2) hg
        fun m w hm hw hg => ?_
      have hu := hu.still hn hw.1
      by_cases hz : R.num r = 0
      · rw [if_pos hz] at hw
        have := ihk (j := j + x.len + 2) (a := a + x.size + 3)
          (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
          (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) ((Rest.over hz).all hs) hu hw.2 hg
        rw [show a + x.size + 3 + k.size = a + (KCode.loop r x k).size by rw [KCode.size]; omega] at this
        exact this.lift (ev := []) (Nat.le_of_lt hm) (.over hz)
      · rw [if_neg hz] at hw
        refine (ihx h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs)))
            ((Inner.loop hz).all hs) hu hw.2 hg).block
          (Nat.le_of_lt hm) (.loop hz) fun S l w t t' hlm h hS hp hg => ?_
        exact (jump hS hp h4 hg (Nat.le_refl l) fun m' w hm' hw hp hg =>
          ih m' (Nat.lt_trans (Nat.lt_of_lt_of_le hm' hlm) hm) hl' hr' ((Rest.pass hz h).all hs) hw hp hg).lift
            (Nat.le_trans hlm (Nat.le_of_lt hm)) (.pass hz h)

/-- Every run of machine A over the instructions of a tree does what the lines of the tree do, where no line breaks a
    guarantee. -/
theorem lines_back (hc : Calm decl hw) (hme : decl.outside me = false) (hn : Names ρ t W) (k : KCode) {j a n : Nat}
    {R : Regs} {u v : CSys} {tr : List Exchange} : AllAt (Holding code) a (k.instrs ρ t j a) →
        (∀ r ∈ k.regs, r ∈ W) → Sure M me R k →
    Through (fun S a => a.Fit decl mo me S) R k →
    Whole decl hw ρ W M R u me mo → (u.ctl me).pc = a → Walk code decl hw me mo n u tr v →
    Follows code decl hw ρ W M R k (a + k.size) n tr v me mo :=
  fun hl hr hs hf => lines_through hc hme hn k hl hr fun {_ _ _} h => ⟨hs h, hf h⟩

end Gabbro.Core.Lang.M0a
