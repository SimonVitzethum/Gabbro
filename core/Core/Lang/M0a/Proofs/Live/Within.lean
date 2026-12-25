module

public import Core.Lang.M0a.Proofs.Live.Quits

/-
  How many instructions machine A executes of a tree whose loops end, whatever the outside and the hardware do between
  them: no more than a number that depends on the tree alone (`lines_within`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {M : Nat}
  {me : Ctx} {mo : Crowd}
variable {R : Regs} {u v w : CSys} {tr : List Exchange}

/-- Every run from `u` has at most `n` instructions of context `me` that are no wait for a lock. -/
def HaltsIn (code : Code) (decl : Decl) (hw : Hw) (me : Ctx) (mo : Crowd) : Nat → CSys → Prop
  | 0, u => ∀ v, ¬ Ahead code decl hw me mo v u
  | n + 1, u => ∀ v, Ahead code decl hw me mo v u → HaltsIn code decl hw me mo n v

theorem HaltsIn.succ {n : Nat} (h : HaltsIn code decl hw me mo n u) : HaltsIn code decl hw me mo (n + 1) u := by
  induction n generalizing u with
  | zero => exact fun v hv => (h v hv).elim
  | succ n ih => exact fun v hv => ih (h v hv)

theorem HaltsIn.mono {n m : Nat} (h : HaltsIn code decl hw me mo n u) (hle : n ≤ m) :
    HaltsIn code decl hw me mo m u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => rwa [Nat.add_zero]
  | succ k ih => rw [show n + (k + 1) = (n + k) + 1 by omega]; exact HaltsIn.succ (ih (Nat.le_add_right _ _))

theorem HaltsIn.pred {n : Nat} (h : HaltsIn code decl hw me mo n u) (ha : Ahead code decl hw me mo v u) :
    HaltsIn code decl hw me mo (n - 1) v := by
  cases n with
  | zero => exact (h v ha).elim
  | succ n => exact h v ha

theorem HaltsIn.step {n : Nat} (h : HaltsIn code decl hw me mo n u) (ha : Ahead code decl hw me mo v u) :
    HaltsIn code decl hw me mo n v :=
  h.pred ha |>.mono (Nat.sub_le n 1)

theorem HaltsIn.rest {n : Nat} (hnear : World decl hw.pageWords u.ref mo →
    Near decl hw (fun _ => False) u v me mo ∧ (v.ctl me).pc = (u.ctl me).pc)
    (h : HaltsIn code decl hw me mo n u) : HaltsIn code decl hw me mo n v := by
  cases n with
  | zero =>
    intro x hx
    obtain ⟨m, tr', y, i, ev, h1, h2, h3, h4⟩ := hx
    exact h x ⟨m + 1, tr', y, i, ev, .rest hnear h1, h2, h3, h4⟩
  | succ n =>
    intro x hx
    obtain ⟨m, tr', y, i, ev, h1, h2, h3, h4⟩ := hx
    exact h x ⟨m + 1, tr', y, i, ev, .rest hnear h1, h2, h3, h4⟩

/-- Along a walk the budget drops by at most the number of instructions in it. -/
theorem HaltsIn.of_walk {N L : Nat} (h : HaltsIn code decl hw me mo N u) (hg : Walk code decl hw me mo L u tr v) :
    ∃ a, a ≤ L ∧ HaltsIn code decl hw me mo (N - a) v := by
  induction hg generalizing N with
  | refl u => exact ⟨0, Nat.le_refl 0, by rwa [Nat.sub_zero]⟩
  | rest hnear _ ih =>
    obtain ⟨a, ha, hv⟩ := ih (h.rest hnear)
    exact ⟨a, Nat.le_succ_of_le ha, hv⟩
  | act hend hinstr hacts _ ih =>
    obtain ⟨a, ha, hv⟩ := ih (h.pred ⟨0, [], _, _, _, .refl _, hend, hinstr, hacts⟩)
    have heq : N - (a + 1) = (N - 1) - a := by omega
    exact ⟨a + 1, Nat.succ_le_succ ha, heq ▸ hv⟩

/-- After its end the context executes nothing. -/
theorem within_ended (hu : World decl hw.pageWords u.ref mo) (he : u.ref.ended me = true) :
    HaltsIn code decl hw me mo 0 u := by
  intro v hv
  obtain ⟨m, tr', y, i, ev, h1, h2, _, _⟩ := hv
  obtain ⟨_, h4, _⟩ := ended_firm h1 hu he
  rw [h4] at h2
  cases h2

/-- The context at an instruction stops where it stops after it, the instruction counted. -/
theorem within_act {i : Instr} {p : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some i)
    (h : ∀ u' tr w, Near decl hw (fun _ => False) u u' me mo → (u'.ctl me).pc =
        (u.ctl me).pc → Acts code hw u' i tr w me →
      HaltsIn code decl hw me mo p w) : HaltsIn code decl hw me mo (p + 1) u := by
  intro v hv
  obtain ⟨m, tr', y, j, ev, h1, h2, h3, h8⟩ := hv
  rcases first_act h1 hu hi with ⟨_, h4, h5⟩ | ⟨u', w', t, t', n', _, h4, h5, h6, h7, _⟩
  · rw [h5, hi] at h3
    cases h3
    exact h y ev v h4 h5 h8
  · exact (h u' t w' h4 h5 h6).step ⟨n', t', y, j, ev, h7, h2, h3, h8⟩

theorem within_set {i : Instr} {r : Reg} {x p : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some i)
    (hx : ∀ u', Near decl hw (fun _ => False) u u' me mo → ∀ d tl z m, Exec hw u'.ref me
        ((u'.ctl me).atJoin code) d tl i z m →
      z = none ∧ ∃ lb, m = (((u'.ctl me).atJoin code).set r x lb).next)
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 → (w.ctl me).reg r = x % wordBound →
      HaltsIn code decl hw me mo p w) : HaltsIn code decl hw me mo (p + 1) u := by
  refine within_act hc hu hi fun u' tr w hn hp ha => ?_
  obtain ⟨d, tl, z, rd, h1, h2, _⟩ := ha
  obtain ⟨rfl, lb, h4⟩ := hx u' hn d tl z _ h1
  obtain ⟨h5, h6, h7⟩ := near_set hn.world (Kept.refl _) (.refl _) rfl h2 h4
  exact h w (hn.trans h5 (fun _ => False.elim) fun _ => id) (h6.trans (by rw [hp])) h7

theorem within_const {r : Reg} {n p : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.const r n))
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 → (w.ctl me).reg r = n % wordBound →
      HaltsIn code decl hw me mo p w) : HaltsIn code decl hw me mo (p + 1) u :=
  within_set hc hu hi (fun u' _ d tl z m h => by
    cases h
    exact ⟨rfl, _, rfl⟩) h

theorem within_arith {o : ArithOp} {r a b : Reg} {p : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.arith o r a b))
    (h : ∀ w, Near decl hw (· = r) u w me mo → (w.ctl me).pc = (u.ctl me).pc + 1 →
      (w.ctl me).reg r = o.eval ((u.ctl me).reg a) ((u.ctl me).reg b) % wordBound → HaltsIn code decl hw me mo p w) :
    HaltsIn code decl hw me mo (p + 1) u :=
  within_set hc hu hi (fun u' hn d tl z m h => by
    cases h
    refine ⟨rfl, joinLabel (joinLabel ((u'.ctl me).lab a) ((u'.ctl me).lab b)) ((u'.ctl me).atJoin code).ctlLab, ?_⟩
    rw [← hn.reg a id, ← hn.reg b id]
    rfl) h

theorem within_expr (hc : Calm decl hw) (hn : Names ρ t W) (e : KExpr) :
    ∀ {dst tmp : Reg} {a p : Nat} {u : CSys}, AllAt (Has code) a (e.instrs ρ dst tmp) → (∀ r ∈ e.regs, r ∈ W) →
    t ≤ tmp → Carries decl hw ρ W R u me mo → (u.ctl me).pc = a →
    (∀ w, Near decl hw (fun q => q = dst ∨ tmp ≤ q) u w me mo → (w.ctl me).pc = a + e.size →
        (w.ctl me).reg dst = e.val R →
      HaltsIn code decl hw me mo p w) → HaltsIn code decl hw me mo (p + e.size) u := by
  induction e with
  | lit n =>
    intro dst tmp a p u hl _ _ hu hp h
    refine within_const hc hu.world (by rw [hp]; exact hl.1) fun w h1 h2 h3 => ?_
    exact h w (h1.weaken fun _ => .inl) (by rw [h2, hp]; rfl) h3
  | reg r =>
    intro dst tmp a p u hl hr _ hu hp h
    refine within_arith hc hu.world (by rw [hp]; exact hl.1) fun w h1 h2 h3 => ?_
    refine h w (h1.weaken fun _ => .inl) (by rw [h2, hp]; rfl) ?_
    rw [h3, hu.num r (hr r (List.mem_singleton.mpr rfl))]
    show Nat.lor _ _ % _ = _
    rw [lor_self, Nat.mod_eq_of_lt (hu.word r)]
    rfl
  | bin o x y ihx ihy =>
    intro dst tmp a p u hl hr ht hu hp h
    obtain ⟨hl, h3⟩ := AllAt.append.mp hl
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [length_instrs] at h2
    rw [List.length_append, length_instrs, length_instrs] at h3
    have hb : ∀ q, q = tmp ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim (fun h => Nat.le_of_eq h.symm) fun h =>
      Nat.le_trans (Nat.le_add_right _ 2) h
    have hb' : ∀ q, q = tmp + 1 ∨ tmp + 2 ≤ q → tmp ≤ q := fun q hq => hq.elim
      (fun h => h ▸ Nat.le_add_right _ 1) fun h => Nat.le_trans (Nat.le_add_right _ 2) h
    show HaltsIn code decl hw me mo (p + (x.size + y.size + 1)) u
    rw [show p + (x.size + y.size + 1) = (p + (y.size + 1)) + x.size by omega]
    refine ihx h1 (fun r h => hr r (List.mem_append_left _ h)) (Nat.le_trans ht (Nat.le_add_right _ 2)) hu hp
      fun w1 n1 p1 v1 => ?_
    have hu1 := hu.near hn n1 fun q hq => Nat.le_trans ht (hb q hq)
    refine HaltsIn.mono (ihy (p := p + 1) h2 (fun r h => hr r (List.mem_append_right _ h))
      (Nat.le_trans ht (Nat.le_add_right _ 2)) hu1 p1 fun w2 n2 p2 v2 => ?_) (by omega)
    have hu2 := hu1.near hn n2 fun q hq => Nat.le_trans ht (hb' q hq)
    have h4 : (w2.ctl me).reg tmp = x.val R := (n2.reg _ fun hq => hq.elim (fun h => Nat.succ_ne_self tmp h.symm)
      fun h => Nat.not_succ_le_self tmp (Nat.le_trans (Nat.le_succ _) h)).trans v1
    refine within_arith hc hu2.world (by rw [p2, Nat.add_assoc]; exact h3.1) fun w3 n3 p3 v3 => ?_
    refine h w3 ((n1.trans n2 hb hb').trans n3 (fun _ => .inr) fun _ => .inl) ?_ ?_
    · rw [p3, p2]
      show _ = a + (x.size + y.size + 1)
      omega
    · rw [v3, h4, v2]
      rfl

theorem jump_within {q p : Nat} (hc : Calm decl hw) (hu : World decl hw.pageWords u.ref mo)
    (hi : code.instr (u.ctl me).pc = some (.jump q))
    (h : ∀ w, Near decl hw (fun _ => False) u w me mo → (w.ctl me).pc = q →
      HaltsIn code decl hw me mo p w) : HaltsIn code decl hw me mo (p + 1) u := by
  refine within_act hc hu hi fun u' tr w hn _ ⟨d, tl, r, rd, h1, h2, _⟩ => ?_
  generalize hl : w.ctl me = l at h1
  cases h1
  refine h w (hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h2 ?_ ?_ ?_) (fun _ => id) fun _ => id)
    (by rw [hl]) <;> (rw [hl]; rfl)

theorem open_within {a q r p : Nat} (hc : Calm decl hw) (hu : Carries decl hw ρ W R u me mo) (hr : r ∈ W)
    (hp : (u.ctl me).pc = a)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q))
    (h : ∀ w, Near decl hw (fun _ => False) u w me mo → (w.ctl me).pc = (if R.num r = 0 then q else a + 2) →
      HaltsIn code decl hw me mo p w) : HaltsIn code decl hw me mo (p + 2) u := by
  have hreg := hu.num r hr
  refine within_act (i := .branch (ρ r) (a + 2)) (p := p + 1) hc hu.world (by rw [hp]; exact h1)
    fun u' tr w hn hp' ⟨d, tl, o, rd, h3, h4, _⟩ => ?_
  generalize hl : w.ctl me = l at h3
  have hreg' : (u'.ctl me).reg (ρ r) = R.num r := (hn.reg _ id).trans hreg
  cases h3 with
  | branchTaken _ _ hne =>
    refine HaltsIn.mono (h w (hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h4 (by rw [hl]; rfl)
      (by rw [hl]; rfl) (by rw [hl]; rfl)) (fun _ => id) fun _ => id) ?_) (Nat.le_succ p)
    rw [if_neg fun h => hne (hreg'.trans h), hl]
    rfl
  | branchNext _ _ hz =>
    have h5 := hn.trans (near_next hn.world (Kept.refl _) (.refl _) rfl h4 (by rw [hl]; rfl) (by rw [hl]; rfl)
      (by rw [hl]; rfl)) (fun _ => id) fun _ => id
    refine jump_within hc h5.world (q := q) ?_ fun x h6 h7 => h x (h5.trans h6 (fun _ => id) fun _ => id) ?_
    · rw [hl]
      show code.instr ((u'.ctl me).pc + 1) = _
      rw [hp', hp]
      exact h2
    · rw [if_pos (hreg'.symm.trans hz), h7]

/-- The lines of a tree whose loops end: a number of instructions that is the same from every place and every values of
    the registers brings the context behind them. -/
theorem lines_within (hc : Calm decl hw) (hme : decl.outside me = false) (hn : Names ρ t W) (k : KCode) :
    k.Stops → ∃ K, ∀ {m j a : Nat} {R : Regs} {u : CSys}, AllAt (Holding code) a (k.instrs ρ t j a) →
      (∀ r ∈ k.regs, r ∈ W) → Through (Lawful decl mo me M) R k → Whole decl hw ρ W M R u me mo →
      (u.ctl me).pc = a → (∀ S w tr, Lines R k tr (.fin S) → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + k.size → HaltsIn code decl hw me mo m w) → HaltsIn code decl hw me mo (m + K) u := by
  have jump : ∀ {S : Regs} {q b p : Nat} {w : CSys}, Whole decl hw ρ W M S w me mo → (w.ctl me).pc = b →
      code.instr b = some (.jump q) → (∀ w, Whole decl hw ρ W M S w me mo →
          (w.ctl me).pc = q → HaltsIn code decl hw me mo p w) →
      HaltsIn code decl hw me mo (p + 1) w := fun hS hp hb h =>
    jump_within hc hS.1.world (by rw [hp]; exact hb) fun w hw hq => h w (hS.still hn hw) hq
  induction k with
  | done =>
    intro _
    refine ⟨0, ?_⟩
    intro m j a R u _ _ _ hu hp h
    rw [Nat.add_zero]
    exact h R u [] (.done R) hu hp
  | set r e k ih =>
    intro ht
    obtain ⟨Kk, ih⟩ := ih ht
    refine ⟨e.size + Kk, ?_⟩
    intro m j a R u hl hr hs hu hp h
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    rw [show m + (e.size + Kk) = (m + Kk) + e.size by omega]
    refine within_expr hc hn e h1 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hu.1 hp
      fun w n1 p1 v1 => ?_
    refine ih h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (Rest.set.all hs)
      ⟨hu.1.set (x := e.val R) hn n1 (hr r (.head _)) (fun q => id)
        (by rw [v1, Nat.mod_eq_of_lt (val_lt hu.1.word e)]), (hu.2.near n1).same (fun _ _ => id) (fun _ _ => id)
          fun _ _ _ => rfl⟩ p1 fun S w tr hS hw hq => h S w tr (.set hS) hw ?_
    rw [hq, Nat.add_assoc]
    exact rfl
  | atom s k ih =>
    intro ht
    obtain ⟨Kk, ih⟩ := ih ht
    refine ⟨Kk + 1, ?_⟩
    intro m j a R u hl hr hs hu hp h
    have spot : Spot R (.atom s k) [] s R := .here R s k
    rw [show m + (Kk + 1) = (m + Kk) + 1 by omega]
    refine within_act hc hu.1.world (by rw [hp]; exact hl.1) fun u' tr w h2 h3 h4 => ?_
    have hu' := hu.still hn h2
    by_cases hst : s = .stop
    · subst hst
      obtain ⟨_, _, h6, h7, _⟩ := stopped hc hu'.1.world h4 (.refl w)
      exact HaltsIn.mono (within_ended h7 h6) (Nat.zero_le _)
    · have hrs : ∀ r ∈ s.writes ++ s.reads, r ∈ W := fun r hh => hr r (List.mem_append_left _ hh)
      rcases did hc hn hst hrs hu'.1 h4 hme (hs spot).2 (fun _ => hu'.2.bare) with ⟨S, h6, h7, h8⟩ | h6
      · refine ih hl.2 (fun r hh => hr r (List.mem_append_right _ hh)) ((Rest.atom h6).all hs)
          ⟨h7, did_covers hc hn hrs hu'.1 hu'.2 (hs spot).1.2 h6 h4 (hs spot).2⟩ (by rw [h8, h3, hp])
            fun T x tr' hT hx hq => h T x _ (.atom h6 hT) hx ?_
        rw [hq, Nat.add_assoc, Nat.add_comm 1]
        rfl
      · exact absurd h6 (hs spot).1.1
  | cond r x k ihx ihk =>
    intro ht
    obtain ⟨Kx, ihx⟩ := ihx ht.1
    obtain ⟨Kk, ihk⟩ := ihk ht.2
    refine ⟨(Kx + 1 + Kk) + 2, ?_⟩
    intro m j a R u hl hr hs hu hp h
    rw [regs_cond] at hr
    obtain ⟨h1, h2, hl⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp hl
    rw [length_instrs_code] at h4 h5
    have e1 : a + 1 + 1 + x.size + 1 = a + x.size + 3 := by omega
    rw [e1] at h5
    have hk : ∀ {S w}, Through (Lawful decl mo me M) S k → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + x.size + 3 →
        (∀ T y tr, Lines S k tr (.fin T) → Whole decl hw ρ W M T y me mo → (y.ctl me).pc = a + x.size + 3 + k.size →
          HaltsIn code decl hw me mo m y) → HaltsIn code decl hw me mo (m + Kk) w := fun hs hw hp hh =>
      ihk h5 (fun s hss => hr s (.tail _ (List.mem_append_right _ hss))) hs hw hp hh
    rw [show m + ((Kx + 1 + Kk) + 2) = (m + (Kx + 1 + Kk)) + 2 by omega]
    refine open_within hc hu.1 (hr r (.head _)) hp h1 h2 fun w hw hq => ?_
    have huw := hu.still hn hw
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hq
      refine HaltsIn.mono (hk ((Rest.skip hz).all hs) huw hq
        fun T y tr hT hy hq2 => h T y tr ((Rest.skip hz).lines hT) hy
          (by rw [hq2]; show a + x.size + 3 + k.size = a + (x.size + k.size + 3); omega)) (by omega)
    · rw [if_neg hz] at hq
      refine HaltsIn.mono (ihx (m := m + Kk + 1) h3 (fun s hss => hr s (.tail _ (List.mem_append_left _ hss)))
        ((Inner.cond hz).all hs) huw hq fun S w tr hS hw hq => ?_) (by omega)
      refine jump hw hq h4 fun w hw hq => ?_
      exact hk ((Rest.cond hz hS).all hs) hw hq
        fun T y tr hT hy hq2 => h T y _ ((Rest.cond hz hS).lines hT) hy
          (by rw [hq2]; show a + x.size + 3 + k.size = a + (x.size + k.size + 3); omega)
  | alt r x e k ihx ihe ihk =>
    intro ht
    obtain ⟨Kx, ihx⟩ := ihx ht.1
    obtain ⟨Ke, ihe⟩ := ihe ht.2.1
    obtain ⟨Kk, ihk⟩ := ihk ht.2.2
    refine ⟨(Kx + Ke + 2 + Kk) + 2, ?_⟩
    intro m j a R u hl hr hs hu hp h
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
    have hk : ∀ {S w}, Through (Lawful decl mo me M) S k → Whole decl hw ρ W M S w me mo →
        (w.ctl me).pc = a + x.size + e.size + 3 →
        (∀ T y tr, Lines S k tr (.fin T) → Whole decl hw ρ W M T y me mo →
          (y.ctl me).pc = a + (x.size + e.size + k.size + 4) → HaltsIn code decl hw me mo m y) →
        HaltsIn code decl hw me mo ((m + Kk) + 1) w := by
      intro S w hs hw hp hh
      refine jump hw hp h6 fun w hw hp => ?_
      refine ihk h7 (fun s hss => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hss)))) hs hw hp
        fun T y tr hT hy hq => hh T y tr hT hy (by rw [hq]; omega)
    rw [show m + ((Kx + Ke + 2 + Kk) + 2) = (m + (Kx + Ke + 2 + Kk)) + 2 by omega]
    refine open_within hc hu.1 (hr r (.head _)) hp h1 h2 fun w hn1 hq => ?_
    have huw := hu.still hn hn1
    have hi : Inner R (.alt r x e k) (if R.num r = 0 then e else x) := .alt
    have hrest := fun {S t} => Rest.alt (R := R) (S := S) (r := r) (x := x) (e := e) (k := k) (ev := t)
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hq hi
      rw [if_pos hz] at hrest
      have hcont : ∀ (S : Regs) (w : CSys) (tr : List Exchange), Lines R e tr (.fin S) →
          Whole decl hw ρ W M S w me mo → (w.ctl me).pc = a + x.size + 3 + e.size →
          HaltsIn code decl hw me mo (m + Kk + 1) w := by
        intro S w tr hS hw hq
        exact hk ((hrest hS).all hs) hw (by rw [hq]; omega)
          (fun T y tr hT hy hpc => h T y _ ((hrest hS).lines hT) hy hpc)
      have he := ihe (m := m + Kk + 1) h5
        (fun s hss => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hss)))) (hi.all hs) huw hq hcont
      exact HaltsIn.mono he (by omega)
    · rw [if_neg hz] at hq hi
      rw [if_neg hz] at hrest
      have hcont : ∀ (S : Regs) (w : CSys) (tr : List Exchange), Lines R x tr (.fin S) →
          Whole decl hw ρ W M S w me mo → (w.ctl me).pc = a + 2 + x.size →
          HaltsIn code decl hw me mo ((m + Kk + 1) + 1) w := by
        intro S w tr hS hw hq
        refine jump hw hq h4 fun w hw hq => ?_
        exact hk ((hrest hS).all hs) hw hq
          (fun T y tr hT hy hpc => h T y _ ((hrest hS).lines hT) hy hpc)
      have hx := ihx (m := (m + Kk + 1) + 1) h3
        (fun s hss => hr s (.tail _ (List.mem_append_left _ hss))) (hi.all hs) huw hq hcont
      exact HaltsIn.mono hx (by omega)
  | loop r x k ihx ihk =>
    intro ht
    obtain ⟨Kx, ihx⟩ := ihx ht.2.1
    obtain ⟨Kk, ihk⟩ := ihk ht.2.2
    obtain ⟨μ, B, hB, hμ⟩ := ht.1
    have inner : ∀ v : Nat, ∃ K, ∀ {m j a : Nat} {R : Regs} {u : CSys}, μ R < v →
        AllAt (Holding code) a ((KCode.loop r x k).instrs ρ t j a) →
        (∀ s ∈ (KCode.loop r x k).regs, s ∈ W) → Through (Lawful decl mo me M) R (.loop r x k) →
        Whole decl hw ρ W M R u me mo → (u.ctl me).pc = a →
        (∀ S w tr, Lines R (.loop r x k) tr (.fin S) → Whole decl hw ρ W M S w me mo →
          (w.ctl me).pc = a + (KCode.loop r x k).size → HaltsIn code decl hw me mo m w) →
        HaltsIn code decl hw me mo (m + K) u := by
      intro v
      induction v with
      | zero =>
        refine ⟨0, ?_⟩
        intro m j a R u hlt
        exact (Nat.not_lt_zero _ hlt).elim
      | succ v ihv =>
        obtain ⟨Kp, ihp⟩ := ihv
        refine ⟨Kp + Kx + 1 + Kk + 2, ?_⟩
        intro m j a R u hv hl hr hs hu hp h
        have hl' := hl
        have hr' := hr
        rw [regs_loop] at hr
        obtain ⟨h1, h2, hl⟩ := hl
        obtain ⟨h3, h4, h5⟩ := AllAt.append.mp hl
        rw [length_instrs_code] at h4 h5
        rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5
        rw [show m + (Kp + Kx + 1 + Kk + 2) = (m + (Kp + Kx + 1 + Kk)) + 2 by omega]
        refine open_within hc hu.1 (hr r (.head _)) hp h1 h2 fun w hw hq => ?_
        have huw := hu.still hn hw
        by_cases hz : R.num r = 0
        · rw [if_pos hz] at hq
          refine HaltsIn.mono (ihk h5 (fun s hss => hr s (.tail _ (List.mem_append_right _ hss)))
            ((Rest.over hz).all hs) huw hq
              fun T y tr hT hy hq2 => h T y tr ((Rest.over hz).lines hT) hy (by rw [hq2, KCode.size]; omega)) (by omega)
        · rw [if_neg hz] at hq
          refine HaltsIn.mono (ihx (m := (m + Kp + Kk) + 1) h3
            (fun s hss => hr s (.tail _ (List.mem_append_left _ hss))) ((Inner.loop hz).all hs) huw hq
              fun S w tr hS hw hq2 => ?_) (by omega)
          refine jump hw hq2 h4 fun w hw hq3 => ?_
          refine HaltsIn.mono (ihp (m := m + Kk) (by have h1 := hμ S R ⟨hz, _, hS⟩; omega) hl' hr'
            ((Rest.pass hz hS).all hs) hw hq3
              fun T y tr hT hy hpc => HaltsIn.mono (h T y _ ((Rest.pass hz hS).lines hT) hy hpc) (by omega)) (by omega)
    obtain ⟨K, hK⟩ := inner (B + 1)
    exact ⟨K, fun hl hr hs hu hp h => hK (Nat.lt_succ_of_le (hB _ hu.1.word)) hl hr hs hu hp h⟩

end Gabbro.Core.Lang.M0a
