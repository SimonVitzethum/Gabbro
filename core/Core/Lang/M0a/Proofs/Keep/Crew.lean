module

public import Core.Lang.M0a.Proofs.Keep.App
public import Core.Lang.M0a.Proofs.Keep.Gate
public import Core.Lang.M0a.Proofs.Keep.Lock

/-
  The lines of a block do what the block does: a start, a wait and a lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

variable {num : Numbers} {vs : Homes} {n c d : Nat} {s : Vals} {R : Regs} {f j w : Name} {b e k : Body}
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

theorem run_start {on : Form.start.on = true} (hn : ∀ tr s', ¬ Run num s e tr (.fin s'))
    (hh : num.gifts (num j) = [] ∨ s.cells = []) : Run num s (.more .start on [j, f] es b e k) tr o ↔
      Preface (.cut s) (num.began (num j) true) (Run num ((j, .ctx (num j)) :: s) k) tr o ∨
        Preface (.cut s) (num.began (num j) false) (Run num s e) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl (.inl ⟨List.nil_prefix, rfl⟩)
    | wrong hs => exact hs.elim
    | started h => exact .inl (.inr ⟨_, rfl, h⟩)
    | startRefused h _ => exact .inr (.inr ⟨_, rfl, h⟩)
    | startRefusedOn h => exact absurd h (hn _ _)
    | @startCut _ _ _ _ _ _ _ _ ok _ h =>
      cases ok with
      | true => exact .inl (.inl ⟨h, rfl⟩)
      | false => exact .inr (.inl ⟨h, rfl⟩)
    | startHeld h1 h2 => exact (hh.elim h1 h2).elim
  · rintro ((⟨h, rfl⟩ | ⟨tr, rfl, h⟩) | (⟨h, rfl⟩ | ⟨tr, rfl, h⟩))
    · exact .startCut h
    · exact .started h
    · exact .startCut h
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

theorem keeps_start (hn : num.Small) {on : Form.start.on = true} (ihe : Keeps num e) (ih : Keeps num k) :
    Keeps num (.more .start on [j, w] es b e k) := by
  intro vs n s R hf hs
  have hnf : ∀ tr s', ¬ Run num s e tr (.fin s') := fun tr s' h => hs _ (.startRefusedOn h)
  have hh : num.gifts (num j) = [] ∨ vs.cells = [] := by
    by_cases hg : num.gifts (num j) = []
    · exact .inl hg
    · exact .inr (hf.hold.cells ▸ not_not.mp fun hc => hs _ (.startHeld hg hc))
  let R1 := R.set n (num j)
  have e1 : R1.num n = num j := set_val _ (hn.word j)
  have hf1 : ∀ st : Bool, Fit num vs (n + 3) s ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))) := fun st =>
    ((hf.word (w := num j) (Nat.le_refl n)).word (Nat.le_refl _)).word (Nat.le_refl _)
  have hk : ∀ (st : Bool) r, r < n + 1 → ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))).num r = R1.num r :=
    fun st r hr => (set_num_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hr))).trans (set_num_ne _ _ (Nat.ne_of_lt hr))
  have hk' : ∀ (st : Bool) r, r < n → ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))).num r = R.num r :=
    fun st r hr => (hk st r (Nat.lt_succ_of_lt hr)).trans (set_num_ne R _ (Nat.ne_of_lt hr))
  have hlow := low_le num e vs (n + 3)
  have hg := (hf1 true).consFrom hf.below hf.low (x := j) (v := .ctx (num j)) (o := .ctx n)
    (m := (e.low num vs (n + 3)).2)
    ((hk _ _ (Nat.lt_succ_self n)).trans e1) hlow fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact ⟨Nat.le_refl n, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 2)) hlow⟩
  have bk := ((ih _ _ _ _ hg fun tr h => hs _ (.started h)).mono (J' := After num vs n R) fun s' S h =>
    h.tail (Nat.le_trans (Nat.le_add_right n 3) hlow) (fun c hc => by
      rw [List.mem_singleton.mp hc]) fun r hr _ => hk' _ r hr)
  have bh := (ihe _ _ _ _ (hf1 false) fun tr h => hs _ (.startRefused h trivial)).never (J' := After num vs n R) hnf
    fun S => Lines S (k.low num ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2).1
  refine ((bk.preface (num.began (num j) true)).or (bh.preface (num.began (num j) false))).congr
    (fun tr o => run_start hnf (hf.hold.cells ▸ hh)) fun tr o => ?_
  have o1 := onto_set R n (.lit (num j)) (spawnLines num (num j) n (Form.start_spawn on _ _ _)
    (.set (n + 2) (KExpr.reg (n + 1)).isZero (.cond (n + 2) (e.low num vs (n + 3)).1
      (k.low num ((j, .ctx n) :: vs) (e.low num vs (n + 3)).2).1)))
  rw [show (KExpr.lit (num j)).val R = num j from Nat.mod_eq_of_lt (hn.word j)] at o1
  refine (o1 tr o).trans ((lines_begin e1 (hf.keys.set _ _) (hn.gifts _) hh).trans ?_)
  have o2 : ∀ (st : Bool) k', Onto (R1.set (n + 1) (bit st)) (.set (n + 2) (KExpr.reg (n + 1)).isZero k')
      ((R1.set (n + 1) (bit st)).set (n + 2) (bit (!st))) k' := by
    intro st k'
    have := onto_set (R1.set (n + 1) (bit st)) (n + 2) (KExpr.reg (n + 1)).isZero k'
    rw [isZero_val (e := .reg (n + 1)) (set_val _ (bit_lt st))] at this
    exact this
  refine or_congr (preface_iff fun tr o => ?_) (preface_iff fun tr o => ?_)
  · exact ((o2 true _).trans (onto_skip (set_false_eq _ _) _ _)) tr o
  · refine (o2 false _ tr o).trans ?_
    have hz : ((R1.set (n + 1) (bit false)).set (n + 2) (bit (!false))).num (n + 2) ≠ 0 := set_true_ne _ (n + 2)
    rw [lines_cond, if_neg hz]

theorem keeps_wait {on : Form.wait.on = true} (ih : Keeps num k) : Keeps num (.more .wait on [j] es b e k) := by
  intro vs n s R hf hs
  obtain ⟨c, hc⟩ := of_none hs.ok
  obtain ⟨hx, hr⟩ := hf.hold.context hc
  have hf' := hf.put (S := R) (v := .gone) hx trivial (fun _ _ => ⟨fun _ => rfl, fun _ => rfl⟩) hf.words hf.keys
  refine ((ih _ _ _ _ hf' fun tr h => hs _ (.waited hc h)).pre (.wait c)).congr (fun tr o => run_wait hc) fun tr o => ?_
  refine lines_wait.trans ?_
  rw [hr]

/-- Watched up to here, or lock `l` is taken with a word in its place, and then a run of `A` for the word. -/
def Got {ω : Type} (cut : ω) (l : Nat) (A : Nat → List Exchange → ω → Prop) (tr : List Exchange) (o : ω) : Prop :=
  (tr = [] ∧ o = cut) ∨ ∃ w t, w < wordBound ∧ tr = .lock l (some w) :: t ∧ A w t o

theorem Both.got {A : Nat → List Exchange → Outcome → Prop} {B : Nat → List Exchange → End → Prop}
    {J : Vals → Regs → Prop} {l : Nat} (h : ∀ w, w < wordBound → Both (A w) (B w) J) :
    Both (Got (.cut s) l A) (Got .cut l B) J := by
  constructor
  · rintro tr o (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h'⟩)
    · exact ⟨.cut, .inl ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨e, h1, h2⟩ := (h w hw).there t o h'
      exact ⟨e, .inr ⟨w, t, hw, rfl, h1⟩, h2⟩
  · rintro tr e (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, h'⟩)
    · exact ⟨.cut _, .inl ⟨rfl, rfl⟩, trivial⟩
    · obtain ⟨o, h1, h2⟩ := (h w hw).back t e h'
      exact ⟨o, .inr ⟨w, t, hw, rfl, h1⟩, h2⟩

/-- What follows the block of lock `l`, which came to its end with the values `u`: the lock is given back. -/
def Release (num : Numbers) (s : Vals) (l : Nat) (k : Body) (u : Vals) (tr : List Exchange) (o : Outcome) : Prop :=
  (tr = [] ∧ o = .cut s) ∨ ∃ (y : Name) (v : Nat) (c : Name × Val) (t : List Exchange), tr = .unlock l (some v) :: t ∧
    u.leave (s.length + 2) = (y, .word v) :: c :: u.leave s.length ∧ Run num (u.leave s.length) k t o

theorem run_lock {on : Form.lock.on = true} {z x : Name} (hx : num x ∈ num.locks ∧ ∀ r ∈ s.cells, r < num x) :
    Run num s (.more .lock on [z, x] es b e k) tr o ↔ Got (.cut s) (num x) (fun w =>
      Seqs (Run num ((guarded z, .word w) :: (z, .cell (num x)) :: s) b) (Release num s (num x) k)) tr o := by
  constructor
  · intro hr
    cases hr with
    | cut => exact .inl ⟨rfl, rfl⟩
    | wrong hs => exact hs.elim
    | lockWrong h => exact absurd hx h
    | locked hw h1 h2 h3 => exact .inr ⟨_, _, hw, rfl, .inl ⟨_, _, _, rfl, h1, .inr ⟨_, _, _, _, rfl, h2, h3⟩⟩⟩
    | lockedStop hw h1 h2 => exact .inr ⟨_, _, hw, rfl, .inr ⟨h1, h2⟩⟩
    | lockedCut hw h1 => exact .inr ⟨_, _, hw, rfl, .inl ⟨_, _, _, (List.append_nil _).symm, h1, .inl ⟨rfl, rfl⟩⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, ⟨_, _, u, rfl, h1, ⟨rfl, rfl⟩ | ⟨_, v, _, _, rfl, h2, h3⟩⟩ | ⟨h1, h2⟩⟩)
    · exact .cut _ _
    · rw [List.append_nil]
      exact .lockedCut hw h1
    · exact .locked hw h1 h2 h3
    · exact .lockedStop hw h1 h2

theorem lines_lock {l r : Nat} {k : KCode} {o : End} (hk : R.key l = true) (hm : R.mine l = none)
    (hr : ∀ i q, R.mine i = some q → q < r) : Lines R (.atom (.more (.lock l r) rfl) k) tr o ↔
      Got .cut l (fun w => Lines (R.took l r (some w)) k) tr o := by
  constructor
  · intro hl
    cases hl with
    | cut => exact .inl ⟨rfl, rfl⟩
    | atom hd hl =>
      cases hd with
      | more hd =>
        cases hd with
        | @lock _ _ w _ _ hw =>
          cases w with
          | none => exact absurd (hw.1.trans hk) nofun
          | some w => exact .inr ⟨w, _, hw.2 w rfl, rfl, hl⟩
    | breaks hb => exact (hb.elim (· hm) (· hr)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨w, t, hw, rfl, hl⟩)
    · exact .cut _ _
    · exact .atom (ev := [_]) (.more (.lock hm hr ⟨hk.symm, fun v hv => by cases hv; exact hw⟩)) hl

theorem lines_unlock {l y : Nat} {k : KCode} {o : End} (hk : R.key l = true) (hm : R.mine l ≠ none)
    (ha : R.arr l = some [y]) : Lines R (.atom (.more (.unlock l) rfl) k) tr o ↔
      Pre .cut (.unlock l (some y)) (Lines (R.gave l (some y)) k) tr o := by
  refine (lines_one (ev := [.unlock l (some y)]) (.more (.unlock hm (w := some y) ⟨hk, ha⟩)) (fun ev S hd => ?_)
    (fun hb => ?_) nofun (Nat.le_refl 1)).trans (pre_preface (.cut _ _)).symm
  · cases hd with
    | more hd =>
      cases hd with
      | @unlock _ w _ hw =>
        cases w with
        | none => exact absurd (hk.symm.trans hw) nofun
        | some w =>
          cases ha.symm.trans hw.2
          exact ⟨rfl, rfl⟩
  · exact hb.elim hm fun h => h (some y) ⟨hk, ha⟩

theorem keeps_lock {on : Form.lock.on = true} {z x : Name} (ihb : Keeps num b) (ih : Keeps num k) :
    Keeps num (.more .lock on [z, x] es b e k) := by
  intro vs n s R hf hs
  have hx : num x ∈ num.locks ∧ ∀ r ∈ s.cells, r < num x := not_not.mp fun h => hs _ (.lockWrong h)
  have hw0 : num x ∉ vs.cells := fun h => Nat.lt_irrefl _ (hx.2 _ (hf.hold.cells ▸ h))
  have hkey := hf.keys.key _ hx.1
  refine Both.congr (Both.got fun w hw => ?_) (fun tr o => run_lock hx) fun tr o =>
    lines_lock hkey (by rw [hf.keys.mine, if_neg hw0]) (hf.ranks hx.2)
  obtain ⟨hf', hT⟩ := hf.taken z hx.1 hw0 hw
  let l := num x
  let vs' : Homes := (guarded z, .word (n + 1)) :: (z, .cell l) :: vs
  let T := R.took l l (some w)
  have harr : T.arr l = some [w] := if_pos rfl
  have hb := ihb _ _ _ _ hf' fun tr h => hs _ (.lockedStop hw h trivial)
  let m := (b.low num vs' (n + 2)).2
  have hm : n + 2 ≤ m := low_le num b vs' (n + 2)
  have hsq := hb.seq (K := Release num s l k) (L := fun S => Lines S (.set m (.lit 0) (.atom (.store l m (n + 1))
    (.atom (.more (.unlock l) rfl) (k.low num vs (m + 1)).1)))) (J' := After num vs n R) fun tr u S hrun ha => ?_
  case refine_1 =>
    -- the block came to its end: its word goes back into the place
    obtain ⟨y, c, w', hr1, hw', hy, hm2, hk2, hfk, hkeep⟩ := hf.given hx.1 hw0 hT ha hm
    have e0 : (S.set m 0).num m = 0 := set_val _ word_pos
    have e1 : (S.set m 0).num (n + 1) = y := (set_num_ne _ _ (by omega)).trans hy
    have o1 := onto_set S m (.lit 0) (.atom (.store l m (n + 1))
      (.atom (.more (.unlock l) rfl) (k.low num vs (m + 1)).1))
    rw [show (KExpr.lit 0).val S = 0 from Nat.zero_mod _] at o1
    have o2 := onto_store (R := S.set m 0) (a := l) (i := m) (v := n + 1) (ws := [w']) hw' (by
      rw [e0]; exact Nat.zero_lt_one) (.atom (.more (.unlock l) rfl) (k.low num vs (m + 1)).1)
    rw [e0, e1, show [w'].set 0 y = [y] from rfl] at o2
    have hk := ih _ _ _ _ hfk fun tr h => hs _ (.locked hw hrun hr1 h)
    refine ((hk.mono fun s' T3 h => h.weaken (n := n) (R := R) (by omega) hkeep).pre (s := s)
      (.unlock l (some y))).congr (fun tr o => ?_) fun tr o => ((o1.trans o2) tr o).trans
        (lines_unlock hk2 hm2 (if_pos rfl))
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y', v, c', t, rfl, h1, h2⟩
      rw [hr1] at h1
      cases h1
      exact ⟨t, rfl, h2⟩
    · rintro ⟨t, rfl, h2⟩
      exact ⟨_, y, c, t, rfl, hr1, h2⟩
  refine hsq.congr (fun _ _ => Iff.rfl) fun tr o => ?_
  have o1 := onto_set T n (.lit 0) (.atom (.load (n + 1) l n) ((b.low num vs' (n + 2)).1.app (.set m (.lit 0)
    (.atom (.store l m (n + 1)) (.atom (.more (.unlock l) rfl) (k.low num vs (m + 1)).1)))))
  rw [show (KExpr.lit 0).val T = 0 from Nat.zero_mod _] at o1
  have o2 := onto_load (R := T.set n 0) (x := n + 1) (a := l) (i := n) (w := w) harr (by
    rw [set_val n word_pos]; rfl) ((b.low num vs' (n + 2)).1.app (.set m (.lit 0)
    (.atom (.store l m (n + 1)) (.atom (.more (.unlock l) rfl) (k.low num vs (m + 1)).1))))
  exact ((o1.trans o2) tr o).trans (lines_app _ _ _ _ _)

theorem stuck_more {f : Form} {on : f.on = true} {xs : List Name} : Body.stuck s (.more f on xs es b e k) =
    match f, xs with
    | .start, [_, _] => False
    | .wait, [j] => s.context j = none
    | .lock, [_, _] => False
    | _, _ => True := rfl

/-- A statement of a thin form that never goes wrong is one the stage knows. -/
theorem keeps_more (hn : num.Small) {f : Form} {on : f.on = true} {xs : List Name} (ihb : Keeps num b)
    (ihe : Keeps num e) (ih : Keeps num k) : Keeps num (.more f on xs es b e k) := by
  intro vs n s R hf hs
  have h := hs.ok
  rw [stuck_more] at h
  split at h
  · exact keeps_start hn ihe ih vs n s R hf hs
  · exact keeps_wait ih vs n s R hf hs
  · exact keeps_lock ihb ih vs n s R hf hs
  · exact absurd trivial h

end Gabbro.Core.Lang.M0a
