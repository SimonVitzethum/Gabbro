module

public import Core.Lang.M0a.Proofs.Keep.Blocks

/-
  The lines of a block do what the block does: a start and a wait.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Name → Nat} {vs : Homes} {n c d : Nat} {s : Vals} {R : Regs} {f j w : Name} {b e k : Body}
  {es : List Num} {tr : List Exchange} {o : Outcome}

theorem Homes.Hold.context {q : Nat} (h : vs.Hold s R) (hs : s.context j = some q) :
    vs.find j = some (.ctx (vs.context j)) ∧ R.num (vs.context j) = q := by
  rw [Vals.context] at hs
  split at hs
  · rename_i hf
    cases hs
    obtain ⟨o, h1, h2⟩ := h.find hf
    cases o with
    | ctx r => exact (show vs.context j = r by rw [Homes.context, h1]) ▸ ⟨h1, h2⟩
    | _ => cases h2
  · cases hs

theorem run_start {on : Form.start.on = true} (hn : ∀ tr s', ¬ Run num s e tr (.fin s')) :
    Run num s (.more .start on [j, f] es b e k) tr o ↔
      Pre (.cut s) (.start (num j) true) (Run num ((j, .ctx (num j)) :: s) k) tr o ∨
        Pre (.cut s) (.start (num j) false) (Run num s e) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl (.inl ⟨rfl, rfl⟩)
    | wrong hs => exact hs.elim
    | started h => exact .inl (.inr ⟨_, rfl, h⟩)
    | startRefused h _ => exact .inr (.inr ⟨_, rfl, h⟩)
    | startRefusedOn h => exact absurd h (hn _ _)
  · rintro ((⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩) | (⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩))
    · exact .cut _ _
    · exact .started h
    · exact .cut _ _
    · refine .startRefused h ?_
      cases o with
      | fin s' => exact absurd h (hn _ _)
      | _ => exact trivial

theorem run_wait {on : Form.wait.on = true} (hc : s.context j = some c) :
    Run num s (.more .wait on [j] es b e k) tr o ↔ Pre (.cut s) (.wait c) (Run num (s.put j .gone) k) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => cases hc.symm.trans hs
    | waited h1 h => cases hc.symm.trans h1; exact .inr ⟨_, rfl, h⟩
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, h⟩)
    · exact .cut _ _
    · exact .waited hc h

theorem lines_start {a : Nat} {h : (Extra.spawn a c d).on = true} {k : KCode} {o : End} :
    Lines R (.atom (.more (.spawn a c d) h) k) tr o ↔
      Pre .cut (.start (R.num c) true) (Lines (R.set a 1) k) tr o ∨
        Pre .cut (.start (R.num c) false) (Lines (R.set a 0) k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl (.inl ⟨rfl, rfl⟩)
    | atom hd hl =>
      cases hd with
      | more hd =>
        cases hd with
        | started => exact .inl (.inr ⟨_, rfl, hl⟩)
        | notStarted => exact .inr (.inr ⟨_, rfl, hl⟩)
    | breaks hb => exact hb.elim
  · rintro ((⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩) | (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩))
    · exact .cut _ _
    · exact .atom (.more .started) hl
    · exact .cut _ _
    · exact .atom (.more .notStarted) hl

theorem lines_wait {h : (Extra.join c).on = true} {k : KCode} {o : End} :
    Lines R (.atom (.more (.join c) h) k) tr o ↔ Pre .cut (.wait (R.num c)) (Lines R k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | atom hd hl =>
      cases hd with
      | more hd => cases hd; exact .inr ⟨_, rfl, hl⟩
    | breaks hb => exact hb.elim
  · rintro (⟨rfl, rfl⟩ | ⟨tr, rfl, hl⟩)
    · exact .cut _ _
    · exact .atom (.more .join) hl

theorem keeps_start (hn : ∀ x, num x < wordBound) {on : Form.start.on = true} (ihe : Keeps num e) (ih : Keeps num k) :
    Keeps num (.more .start on [j, w] es b e k) := by
  intro vs n s R hf hs
  have hnf : ∀ tr s', ¬ Run num s e tr (.fin s') := fun tr s' h => hs _ (.startRefusedOn h)
  let R1 := R.set n (num j)
  have e1 : R1.num n = num j := set_val _ (hn j)
  have hf1 : ∀ st : Bool, Fit vs (n + 3) s ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))) := fun st =>
    ((hf.word (w := num j) (Nat.le_refl n)).word (Nat.le_refl _)).word (Nat.le_refl _)
  have hk : ∀ (st : Bool) r, r < n + 1 → ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))).num r = R1.num r :=
    fun st r hr => (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
  have hk' : ∀ (st : Bool) r, r < n → ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))).num r = R.num r :=
    fun st r hr => (hk st r (Nat.lt_succ_of_lt hr)).trans (set_num_ne R _ (Nat.ne_of_lt hr))
  have hlow := low_le num e vs (n + 3)
  have hg := (hf1 true).consFrom hf.below (x := j) (v := .ctx (num j)) (o := .ctx n) (m := (e.low num vs (n + 3)).2)
    ((hk _ _ (Nat.lt_succ_self n)).trans e1) hlow fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨Nat.le_refl n, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hlow⟩
  have bk := ((ih _ _ _ _ hg fun tr h => hs _ (.started h)).mono (J' := After vs n R) fun s' S h =>
    h.tail (Nat.le_trans (Nat.le_add_right n 3) hlow) (fun c hc => by
      rw [List.mem_singleton.mp hc]) fun r hr _ => hk' _ r hr)
  have bh := (ihe _ _ _ _ (hf1 false) fun tr h => hs _ (.startRefused h trivial)).never (J' := After vs n R) hnf
    fun S => Lines S (k.low num ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2).1
  refine ((bk.pre (.start (num j) true)).or (bh.pre (.start (num j) false))).congr (fun tr o => run_start hnf)
    fun tr o => ?_
  have o1 := onto_set R n (.lit (num j)) (.atom (.more (.spawn (n + 1) n 0) (Form.start_spawn on _ _ _))
    (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2) (e.low num vs (n + 3)).1
      (k.low num ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2).1)))
  rw [show (KExpr.lit (num j)).val R = num j from Nat.mod_eq_of_lt (hn j)] at o1
  refine (o1 tr o).trans (lines_start.trans ?_)
  rw [e1]
  have o2 : ∀ (st : Bool) k', Onto (R1.set (n + 1) (bit st)) (.set (n + 2) (KExpr.reg (n + 1)).isZero k')
      ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))) k' := by
    intro st k'
    have := onto_set (R1.set (n + 1) (bit st)) (n + 2) (KExpr.reg (n + 1)).isZero k'
    rw [isZero_val (e := .reg (n + 1)) (set_val _ (bit_lt st))] at this
    exact this
  refine or_congr (pre_iff fun tr o => ?_) (pre_iff fun tr o => ?_)
  · exact ((o2 true _).trans (onto_skip (set_false_eq _ _) _ _)) tr o
  · refine (o2 false _ tr o).trans ?_
    have hz : ((R1.set (n + 1) (bit false)).set (n + 2) (bit (!false))).num (n + 2) ≠ 0 := set_true_ne _ (n + 2)
    rw [lines_cond, if_neg hz]

theorem keeps_wait {on : Form.wait.on = true} (ih : Keeps num k) : Keeps num (.more .wait on [j] es b e k) := by
  intro vs n s R hf hs
  obtain ⟨c, hc⟩ := of_none hs.ok
  obtain ⟨hx, hr⟩ := hf.hold.context hc
  have hf' := hf.put (S := R) (v := .gone) hx trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) hf.words
  refine ((ih _ _ _ _ hf' fun tr h => hs _ (.waited hc h)).pre (.wait c)).congr (fun tr o => run_wait hc) fun tr o => ?_
  refine lines_wait.trans ?_
  rw [hr]

theorem stuck_more {f : Form} {on : f.on = true} {xs : List Name} : Body.stuck s (.more f on xs es b e k) =
    match f, xs with
    | .start, [_, _] => False
    | .wait, [j] => s.context j = none
    | _, _ => True := rfl

/-- A statement of a thin form that never goes wrong is one the stage knows. -/
theorem keeps_more (hn : ∀ x, num x < wordBound) {f : Form} {on : f.on = true} {xs : List Name} (ihe : Keeps num e)
    (ih : Keeps num k) : Keeps num (.more f on xs es b e k) := by
  intro vs n s R hf hs
  have h := hs.ok
  rw [stuck_more] at h
  split at h
  · exact keeps_start hn ihe ih vs n s R hf hs
  · exact keeps_wait ih vs n s R hf hs
  · exact absurd trivial h

end Gabbro.Core.Lang.M0a
