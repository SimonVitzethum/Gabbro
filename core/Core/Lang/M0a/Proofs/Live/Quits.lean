module

public import Core.Lang.M0a.Proofs.Run.Back
public import Core.Lang.M0a.Proofs.Live.Stops

/-
  Machine A over the instructions of a tree whose loops end executes only finitely many of them, whatever the outside
  and the hardware do between them.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {R : Regs} {u v w : CSys}
  {tr : List Exchange} {M : Nat} {me : Ctx} {mo : Crowd}

/-- The event is an instruction of a context. -/
def IsAct (e : Option CEv) : Prop := ∃ c r v d cell x rd, e = some (.act c r v d cell x rd)

theorem IsAct.calm {e : Option CEv} (h : IsAct e) : ¬ Crash e := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h
  rintro (h | h) <;> cases h

/-- A run without a crash goes from `u` to `v`, and its last step is an instruction of the program. -/
def Onward (code : Code) (decl : Decl) (hw : Hw) (v u : CSys) : Prop :=
  ∃ n tr w e, Goes code decl hw n u tr w ∧ CStep code decl hw w e v ∧ IsAct e

/-- Every run without a crash from `u` executes only finitely many instructions. -/
def Quits (code : Code) (decl : Decl) (hw : Hw) (u : CSys) : Prop := Acc (Onward code decl hw) u

theorem Quits.goes {n : Nat} (h : Quits code decl hw u) (hg : Goes code decl hw n u tr v) : Quits code decl hw v := by
  refine .intro _ fun x hx => ?_
  obtain ⟨m, tr', w, e, h1, h2, h3⟩ := hx
  obtain ⟨k, hk⟩ := hg.trans h1
  exact h.inv ⟨k, _, w, e, hk, h2, h3⟩

/-- An instruction is one of context 0, at its address. -/
theorem act_acts {e : Option CEv} (hu : World decl hw.pageWords u.ref) (h : CStep code decl hw u e v) (ha : IsAct e) :
    ∃ i tr, u.ref.ended 0 = false ∧ code.instr (u.ctl 0).pc = some i ∧ Acts code hw u i tr v := by
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    have h0 : c = 0 := by
      rw [hu.started] at h3
      exact decide_eq_true_eq.mp h3
    subst h0
    exact ⟨i, _, h4, h5, _, (u.ref.clockTicks hw.isolated 0), r, i.readsArrival,
      exec_eq h6 (by show upd u.ctl 0 l 0 = l; exact upd_self ..), rfl, rfl⟩
  | _ =>
    obtain ⟨_, _, _, _, _, _, _, h⟩ := ha
    cases h

/-- As context `me` sees it, a run goes from `u` to `v`, and its last step is an instruction of `me`. -/
def Ahead (code : Code) (decl : Decl) (hw : Hw) (me : Ctx) (mo : Crowd) (v u : CSys) : Prop :=
  ∃ n tr w i ev, Walk code decl hw me mo n u tr w ∧ w.ref.ended me = false ∧ code.instr (w.ctl me).pc = some i ∧
    Acts code hw w i ev v me

/-- Every run from `u` has only finitely many instructions of context `me`. -/
def Halts (code : Code) (decl : Decl) (hw : Hw) (me : Ctx) (mo : Crowd) (u : CSys) : Prop :=
  Acc (Ahead code decl hw me mo) u

theorem Halts.walk {n : Nat} (h : Halts code decl hw me mo u) (hg : Walk code decl hw me mo n u tr v) :
    Halts code decl hw me mo v := by
  refine .intro _ fun x hx => ?_
  obtain ⟨m, tr', w, i, ev, h1, h2⟩ := hx
  obtain ⟨k, hk⟩ := hg.trans h1
  exact h.inv ⟨k, _, w, i, ev, hk, h2⟩

/-- Where context 0 runs alone, its instructions are all there are. -/
theorem Halts.quits (hc : Calm decl hw) (h : Halts code decl hw 0 .alone u)
    (hs : ∀ {n tr w}, Goes code decl hw n u tr w → World decl hw.pageWords w.ref) : Quits code decl hw u := by
  induction h with
  | intro u _ ih =>
    refine .intro _ fun x hx => ?_
    obtain ⟨m, tr', w, e, h1, h2, h3⟩ := hx
    obtain ⟨i, ev, h4, h5, h6⟩ := act_acts (hs h1) h2 h3
    refine ih x ⟨m, tr', w, i, ev, h1.walk hc, h4, h5, h6⟩ fun hg => ?_
    obtain ⟨k, hk⟩ := h1.trans (.step h2 h3.calm hg)
    exact hs hk

/-- After its end the context executes nothing. -/
theorem quits_ended (hu : World decl hw.pageWords u.ref mo) (he : u.ref.ended me = true) :
    Halts code decl hw me mo u := by
  refine .intro _ fun x hx => ?_
  obtain ⟨m, tr', w, i, ev, h1, h2, _⟩ := hx
  obtain ⟨_, h4, _⟩ := ended_firm h1 hu he
  rw [h4] at h2
  cases h2

/-- The context at an instruction stops where it stops after it. -/
theorem quits_act {i : Instr} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some i)
    (h : ∀ u' tr w, Near decl hw (fun _ => False) u u' me mo → (u'.ctl me).pc =
        (u.ctl me).pc → Acts code hw u' i tr w me →
      Halts code decl hw me mo w) : Halts code decl hw me mo u := by
  refine .intro _ fun x hx => ?_
  obtain ⟨m, tr', w, j, ev, h1, h2, h3, h8⟩ := hx
  rcases first_act h1 hu hi with ⟨_, h4, h5⟩ | ⟨u', w', t, t', n', _, h4, h5, h6, h7, _⟩
  · rw [h5, hi] at h3
    cases h3
    exact h w ev x h4 h5 h8
  · exact (h u' t w' h4 h5 h6).inv ⟨_, _, w, j, ev, h7, h2, h3, h8⟩

theorem quits_set {i : Instr} {r : Reg} {x : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some i)
    (hx : ∀ u', Near decl hw (fun _ => False) u u' me mo → ∀ d tl z m, Exec hw u'.ref me
        ((u'.ctl me).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u'.ctl me).atJoin code).set r x lb).next)
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 → (w.ctl me).reg r = x % wordBound →
      Halts code decl hw me mo w) : Halts code decl hw me mo u := by
  refine quits_act hc hu hi fun u' tr w hn hp ha => ?_
  obtain ⟨d, tl, z, rd, h1, h2, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx u' hn d tl z _ h1
  obtain ⟨h5, h6, h7⟩ := near_set hn.world (Kept.refl _) (.refl _) rfl h2 h4
  exact h w (hn.trans h5 (fun _ => False.elim) fun _ => id) (h6.trans (by rw [hp])) h7

theorem quits_const {r : Reg} {n : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.const r n))
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 → (w.ctl me).reg r = n % wordBound →
      Halts code decl hw me mo w) : Halts code decl hw me mo u :=
  quits_set hc hu hi (fun u' _ d tl z m h => by
    cases h
    exact ⟨rfl, _, rfl⟩) h

theorem quits_arith {o : ArithOp} {r a b : Reg} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.arith o r a b))
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 →
      (w.ctl me).reg r = o.eval ((u.ctl me).reg a) ((u.ctl me).reg b) % wordBound → Halts code decl hw me mo w) :
    Halts code decl hw me mo u :=
  quits_set hc hu hi (fun u' hn d tl z m h => by
    cases h
    refine ⟨rfl, joinLabel (joinLabel ((u'.ctl me).lab a) ((u'.ctl me).lab b)) ((u'.ctl me).atJoin code).ctlLab, ?_⟩
    rw [← hn.reg a id, ← hn.reg b id]
    rfl) h

theorem expr_quits (hc : Calm decl hw) (hn : Names ρ t W) (e : KExpr) :
    ∀ {dst tmp : Reg} {a : Nat} {u : CSys}, AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) →
    t ≤ tmp → Carries decl hw ρ W R u me mo → (u.ctl me).pc = a →
    (∀ w, Near decl hw (fun q => q = dst ∨ tmp ≤ q) u w me mo → (w.ctl me).pc = a + e.size →
        (w.ctl me).reg dst = e.val R →
      Halts code decl hw me mo w) → Halts code decl hw me mo u := by
  induction e with
  | lit n =>
    intro dst tmp a u hl _ _ hu hp h
    refine quits_const hc hu.world (by rw [hp]; exact hl.1) fun w h1 h2 h3 => ?_
    exact h w (h1.weaken fun _ => .inl) (by rw [h2, hp]; rfl) h3
  | reg r =>
    intro dst tmp a u hl hr _ hu hp h
    refine quits_arith hc hu.world (by rw [hp]; exact hl.1) fun w h1 h2 h3 => ?_
    refine h w (h1.weaken fun _ => .inl) (by rw [h2, hp]; rfl) ?_
    rw [h3, hu.num r (hr r (List.mem_singleton.mpr rfl))]
    show Nat.lor _ _ % _ = _
    rw [lor_self, Nat.mod_eq_of_lt (hu.word r)]
    rfl
  | bin o x y ihx ihy =>
    intro dst tmp a u hl hr ht hu hp h
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    refine ihx h1 (fun r h => hr r (List.mem_append_left _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu hp
      fun w1 n1 p1 v1 => ?_
    have hu1 := hu.near hn n1 fun q hq => Nat.le_trans ht (hb q hq)
    refine ihy h2 (fun r h => hr r (List.mem_append_right _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu1 p1
      fun w2 n2 p2 v2 => ?_
    have hu2 := hu1.near hn n2 fun q hq => Nat.le_trans ht (hb' q hq)
    refine quits_arith hc hu2.world (by rw [p2, Nat.add_assoc]; exact h3.1) fun w3 n3 p3 v3 => ?_
    have h4 : (w2.ctl me).reg tmp = x.val R := (n2.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans v1
    refine h w3 ((n1.trans n2 hb hb').trans n3 (fun _ => .inr) fun _ => .inl) ?_ ?_
    · rw [p3, p2]
      show _ = a + (x.size + y.size + 1)
      omega
    · rw [v3, h4, v2]
      rfl

theorem jump_quits {q : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.jump q))
    (h : ∀ w, Near decl hw (fun _ => False) u w me mo → (w.ctl me).pc = q → Halts code decl hw me mo w) : Halts code
        decl hw me mo u := by
  refine quits_act hc hu hi fun u' tr w hn _ ⟨d, tl, r, rd, h1, h2, _⟩ => ?_
  generalize hl : w.ctl me = l at h1
  cases h1
  refine h w (hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_) (fun _ => id) fun _ => id)
    (by rw [hl]) <;> (rw [hl]; rfl)

theorem open_quits {a q r : Nat} (hc : Calm decl hw) (hu : Carries decl hw ρ W R u me mo) (hr : r ∈ W)
    (hp : (u.ctl me).pc = a)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q))
    (h : ∀ w, Near decl hw (fun _ => False) u w me mo → (w.ctl me).pc = (if R.num r = 0 then q else a + 2) →
      Halts code decl hw me mo w) : Halts code decl hw me mo u := by
  have hreg := hu.num r hr
  refine quits_act (i := .branch (ρ r) (a + 2)) hc hu.world (by rw [hp]; exact h1) fun u' tr w hn hp'
      ⟨d, tl, o, rd, h3, h4, _⟩ => ?_
  generalize hl : w.ctl me = l at h3
  have hreg' : (u'.ctl me).reg (ρ r) = R.num r := (hn.reg _ id).trans hreg
  cases h3 with
  | branchTaken _ _ hne =>
    refine h w (hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h4 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)) (fun _ => id) fun _ => id) ?_
    rw [if_neg fun h => hne (hreg'.trans h), hl]
    rfl
  | branchNext _ _ hz =>
    have h5 := hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h4 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)) (fun _ => id) fun _ => id
    refine jump_quits hc h5.world (q := q) ?_ fun x h6 h7 => h x (h5.trans h6 (fun _ => id) fun _ => id) ?_
    · rw [hl]
      show code.instr ((u'.ctl me).pc + 1) = _
      rw [hp', hp]
      exact h2
    · rw [if_pos (hreg'.symm.trans hz), h7]

/-- The lines of a tree whose loops end: the program stops if it stops behind them. -/
theorem lines_halts (hc : Calm decl hw) (hme : decl.outside me = false) (hn : Names ρ t W)
    (k : KCode) : k.Stops → ∀ {j a : Nat} {R : Regs} {u : CSys},
    AllAt (Holding code) a (k.instrs ρ t j a) → (∀ r ∈ k.regs, r ∈ W) → Through
        (Lawful decl mo M) R k → Whole decl hw ρ W M R u me mo →
    (u.ctl me).pc = a → (∀ S w tr, Lines R k tr (.fin S) → Whole decl hw ρ W M S w me mo → (w.ctl me).pc = a + k.size →
      Halts code decl hw me mo w) → Halts code decl hw me mo u := by
  have jump : ∀ {S : Regs} {q b : Nat} {w : CSys}, Whole decl hw ρ W M S w me mo → (w.ctl me).pc = b →
      code.instr b = some (.jump q) → (∀ w, Whole decl hw ρ W M S w me mo →
          (w.ctl me).pc = q → Halts code decl hw me mo w) →
      Halts code decl hw me mo w := fun hS hp hb h =>
    jump_quits hc hS.1.world (by rw [hp]; exact hb) fun w hw hq => h w (hS.still hn hw) hq
  induction k with
  | done => exact fun _ {_ _ R _} _ _ _ hu hp h => h R _ [] (.done R) hu hp
  | set r e k ih =>
    intro ht j a R u hl hr hs hu hp h
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    refine expr_quits hc hn e h1 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hu.1 hp
      fun w n1 p1 v1 => ?_
    refine ih ht h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (Rest.set.all hs)
      ⟨hu.1.set (x := e.val R) hn n1 (hr r (.head _)) (fun q => id)
        (by rw [v1, Nat.mod_eq_of_lt (val_lt hu.1.word e)]), (hu.2.near n1).same (fun _ _ => id) (fun _ _ => id)
          fun _ _ _ => rfl⟩ p1 fun S w tr hS hw hq => h S w tr (.set hS) hw ?_
    rw [hq, Nat.add_assoc]
    rfl
  | atom s k ih =>
    intro ht j a R u hl hr hs hu hp h
    have spot : Spot R (.atom s k) [] s R := .here R s k
    refine quits_act hc hu.1.world (by rw [hp]; exact hl.1) fun u' tr w h2 h3 h4 => ?_
    have hu' := hu.still hn h2
    by_cases hst : s = .stop
    · subst hst
      obtain ⟨_, _, h6, h7, _⟩ := stopped hc hu'.1.world h4 (.refl w)
      exact quits_ended h7 h6
    · have hrs : ∀ r ∈ s.writes ++ s.reads, r ∈ W := fun r h => hr r (List.mem_append_left _ h)
      rcases did hc hn hst hrs hu'.1 h4 hme (hs spot).2 with ⟨S, h6, h7, h8⟩ | h6
      · refine ih ht hl.2 (fun r h => hr r (List.mem_append_right _ h)) ((Rest.atom h6).all hs)
          ⟨h7, did_covers hc hn hrs hu'.1 hu'.2 (hs spot).1.2 h6 h4⟩ (by rw [h8, h3, hp]) fun T x tr' hT hx hq =>
            h T x _ (.atom h6 hT) hx ?_
        rw [hq, Nat.add_assoc, Nat.add_comm 1]
        rfl
      · exact absurd h6 (hs spot).1.1
  | cond r x k ihx ihk =>
    intro ht j a R u hl hr hs hu hp h
    rw [regs_cond] at hr
    obtain ⟨h1, h2, hl⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp hl
    rw [length_instrs_code] at h4 h5
    have e1 : a + 1 + 1 + x.size + 1 = a + x.size + 3 := by omega
    rw [e1] at h5
    have hk : ∀ {S w}, Through (Lawful decl mo M) S k → Whole decl hw ρ W M S w me mo → (w.ctl me).pc = a + x.size + 3 →
        (∀ T y tr, Lines S k tr (.fin T) → Whole decl hw ρ W M T y me mo → (y.ctl me).pc = a + (x.size + k.size + 3) →
          Halts code decl hw me mo y) → Halts code decl hw me mo w := fun hs hw hp h =>
      ihk ht.2 h5 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hs hw hp fun T y tr hT hy hq =>
        h T y tr hT hy (by rw [hq]; omega)
    refine open_quits hc hu.1 (hr r (.head _)) hp h1 h2 fun w hw hq => ?_
    have hu := hu.still hn hw
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hq
      exact hk ((Rest.skip hz).all hs) hu hq fun T y tr hT => h T y tr ((Rest.skip hz).lines hT)
    · rw [if_neg hz] at hq
      refine ihx ht.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) ((Inner.cond hz).all hs) hu hq
        fun S w tr hS hw hq => ?_
      refine jump hw hq h4 fun w hw hq => ?_
      exact hk ((Rest.cond hz hS).all hs) hw hq fun T y tr hT => h T y _ ((Rest.cond hz hS).lines hT)
  | alt r x e k ihx ihe ihk =>
    intro ht j a R u hl hr hs hu hp h
    rw [regs_alt] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h6, h7⟩ := (AllAt.append
        (l := x.instrs ρ t (j + 1) (a + 2) ++ (.jump (a + x.size + e.size + 3), none) ::
      e.instrs ρ t (j + x.len + 2) (a + x.size + 3))).mp h3
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    rw [List.length_append, List.length_cons, length_instrs_code, length_instrs_code] at h6 h7
    rw [show a + 1 + 1 + (x.size + (e.size + 1)) = a + x.size + e.size + 3 by omega] at h6 h7
    rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5
    have hk : ∀ {S w}, Through (Lawful decl mo M) S k → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + x.size + e.size + 3 →
        (∀ T y tr, Lines S k tr (.fin T) → Whole decl hw ρ W M T y me mo →
          (y.ctl me).pc = a + (x.size + e.size + k.size + 4) → Halts code decl hw me mo y) → Halts code decl hw me mo
              w :=
      fun hs hw hp h => jump hw hp h6 fun w hw hp =>
        ihk ht.2.2 h7 (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs)))) hs hw hp
          fun T y tr hT hy hq => h T y tr hT hy (by rw [hq]; omega)
    have hi : Inner R (.alt r x e k) (if R.num r = 0 then e else x) := .alt
    have hrest := fun {S t} => Rest.alt (R := R) (S := S) (r := r) (x := x) (e := e) (k := k) (ev := t)
    refine open_quits hc hu.1 (hr r (.head _)) hp h1 h2 fun w hw hq => ?_
    have hu := hu.still hn hw
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hq hi
      rw [if_pos hz] at hrest
      refine ihe ht.2.1 h5 (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs))))
        (hi.all hs) hu hq fun S w tr hS hw hq => ?_
      exact hk ((hrest hS).all hs) hw (by rw [hq]; omega) fun T y tr hT => h T y _ ((hrest hS).lines hT)
    · rw [if_neg hz] at hq hi
      rw [if_neg hz] at hrest
      refine ihx ht.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (hi.all hs) hu hq
        fun S w tr hS hw hq => ?_
      exact jump hw hq h4 fun w hw hq =>
        hk ((hrest hS).all hs) hw hq fun T y tr hT => h T y _ ((hrest hS).lines hT)
  | loop r x k ihx ihk =>
    intro ht j a R
    induction R using ht.1.wf.induction with
    | _ R ih =>
      intro u hl hr hs hu hp h
      have hl' := hl
      have hr' := hr
      rw [regs_loop] at hr
      obtain ⟨h1, h2, hl⟩ := hl
      obtain ⟨h3, h4, h5⟩ := AllAt.append.mp hl
      rw [length_instrs_code] at h4 h5
      rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5
      refine open_quits hc hu.1 (hr r (.head _)) hp h1 h2 fun w hw hq => ?_
      have hu := hu.still hn hw
      by_cases hz : R.num r = 0
      · rw [if_pos hz] at hq
        refine ihk ht.2.2 h5 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) ((Rest.over hz).all hs) hu hq
          fun T y tr hT hy hq => h T y tr ((Rest.over hz).lines hT) hy (by rw [hq, KCode.size]; omega)
      · rw [if_neg hz] at hq
        refine ihx ht.2.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) ((Inner.loop hz).all hs) hu hq
          fun S w tr hS hw hq => ?_
        exact jump hw hq h4 fun w hw hq => ih S ⟨hz, _, hS⟩ hl' hr' ((Rest.pass hz hS).all hs) hw hq
          fun T y tr hT => h T y _ ((Rest.pass hz hS).lines hT)

end Gabbro.Core.Lang.M0a
