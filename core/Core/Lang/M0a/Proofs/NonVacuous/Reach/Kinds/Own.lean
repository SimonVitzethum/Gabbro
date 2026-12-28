module

public import Core.Lang.M0a.Proofs.Live.Crew.Ends

/-
  The next step of a context of its own, in a program of several contexts on A: the others act before it and leave its
  place and its registers as they are. So a run follows the lines of one context as if it ran alone.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v w : CSys} {c d : Ctx}

/-- An instruction of one context leaves the place and the registers of the others. -/
theorem act_beside {e : Option CEv} (h : ActOf e d) (hs : CStep code decl hw u e v) (hn : c ≠ d) :
    v.ctl c = u.ctl c := by
  obtain ⟨r, a, n, cell, x, rd, rfl⟩ := h
  cases hs
  exact if_neg hn

/-- The first instruction of `c` in a run that has one. -/
theorem first_own {es : List (Option CEv)} {f : Option CEv} (H : ReachesBy (CStep code decl hw) u es w)
    (hq : ∀ e ∈ es, ∃ d, ActOf e d) (hf : CStep code decl hw w f v) (ho : ActOf f c) :
    ∃ es x e y, ReachesBy (CStep code decl hw) u es x ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧ x.ctl c = u.ctl c ∧
      CStep code decl hw x e y ∧ ActOf e c := by
  induction H with
  | refl => exact ⟨[], _, f, v, .refl _, fun _ h => absurd h List.not_mem_nil, rfl, hf, ho⟩
  | cons e h1 _ ih =>
    obtain ⟨d, hd⟩ := hq _ (.head _)
    rcases Classical.em (c = d) with rfl | hn
    · exact ⟨[], _, e, _, .refl _, fun _ h => absurd h List.not_mem_nil, rfl, h1, hd⟩
    · obtain ⟨es, x, e', y, k1, k2, k3, k4, k5⟩ := ih (fun e he => hq e (.tail _ he)) hf
      exact ⟨e :: es, x, e', y, .cons e h1 k1, List.forall_mem_cons.mpr ⟨⟨d, hd⟩, k2⟩,
        k3.trans (act_beside hd h1 hn), k4, k5⟩

variable (hG : G.Ok code decl hw ρ t W)

include hG

/-- **A context that has started and not ended acts next from the place where it stands.** -/
theorem Rig.Alive.own (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false) :
    ∃ es x e y, ReachesBy (CStep code decl hw) u es x ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧ x.ctl c = u.ctl c ∧
      CStep code decl hw x e y ∧ ActOf e c := by
  obtain ⟨es, w, sh, a, d, cell, x, rd, v, h1, h2, h3⟩ := h.goesOn hG hc he
  exact first_own h1 h2 h3 ⟨_, _, _, _, _, _, rfl⟩

omit hG in
/-- An instruction that computes or sends and goes on to the next. -/
def onwardLine : Instr → Bool
  | .const .. | .arith .. | .send .. => true
  | _ => false

omit hG in
/-- What such an instruction does. -/
theorem exec_plain {s : State} {l l' : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (h : Exec hw s c l n tl i r l') (hp : onwardLine i = true) :
    l'.pc = l.pc + 1 ∧ (r = none ∨ ∃ m ch b a, r = some (.send c m ch b a)) := by
  cases i with
  | const | arith => cases h; exact ⟨rfl, .inl rfl⟩
  | send => cases h; exact ⟨rfl, .inr ⟨_, _, _, _, rfl⟩⟩
  | _ => cases hp

omit hG in
/-- Such an instruction goes on, ends nothing and draws no ticket. -/
theorem plain_acts {e : Option CEv} {i : Instr} (h : ActOf e c) (hs : CStep code decl hw u e v)
    (hi : code.instr (u.ctl c).pc = some i) (hp : onwardLine i = true) :
    (v.ctl c).pc = (u.ctl c).pc + 1 ∧ v.ref.started = u.ref.started ∧ v.ref.ended = u.ref.ended ∧
      v.ref.ticket = u.ref.ticket := by
  obtain ⟨j, r, -, -, -, h4, d, tl, rd, h5, h6⟩ := h.takes hs
  obtain rfl := Option.some.inj (hi.symm.trans h4)
  obtain ⟨h7, h8⟩ := exec_plain h5 hp
  rw [h6]
  refine ⟨h7, ?_⟩
  rcases h8 with rfl | ⟨m, ch, b, a, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- **A context follows the lines that compute and send one after the other**, whatever the others do. -/
theorem Rig.Alive.straight : ∀ (k : Nat) {l : List (Instr × Option Nat)} {a : Nat} {see : Ctx → List Nat} {u : CSys},
    G.Alive code decl hw see u → u.ref.started c = true → u.ref.ended c = false → AllAt (Holding code) a l →
    (u.ctl c).pc = a → k < l.length → ((l.take k).all fun x => onwardLine x.1) = true →
    ∃ es see' v, ReachesBy (CStep code decl hw) u es v ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧ G.Alive code decl hw see' v ∧
      v.ref.started c = true ∧ v.ref.ended c = false ∧ (v.ctl c).pc = a + k ∧
      (0 < k ∨ (∀ n, u.ref.ticket c n = none) → ∀ n, v.ref.ticket c n = none)
  | 0, _, _, see, u, h, h1, h2, _, h4, _, _ =>
    ⟨[], see, u, .refl _, fun _ h => absurd h List.not_mem_nil, h, h1, h2, h4,
      fun h => h.resolve_left (Nat.lt_irrefl 0)⟩
  | _ + 1, [], _, _, _, _, _, _, _, _, h5, _ => absurd h5 (Nat.not_lt_zero _)
  | k + 1, i :: l, a, see, u, h, h1, h2, h3, h4, h5, h6 => by
    obtain ⟨hp, h6⟩ := Bool.and_eq_true_iff.mp h6
    have hp : onwardLine i.1 = true := hp
    obtain ⟨es, x, e, y, k1, k2, k3, k4, k5⟩ := h.own hG h1 h2
    obtain ⟨⟨sx, hx⟩, -⟩ := h.run hG k1
    obtain ⟨sy, hy⟩ := hx.next hG k4
    have hi : code.instr (x.ctl c).pc = some i.1 := by rw [k3, h4]; exact h3.1
    obtain ⟨p1, p2, p3, p4⟩ := plain_acts k5 k4 hi hp
    obtain ⟨-, -, -, q1, q2, -⟩ := k5.takes k4
    obtain ⟨es', s', v, m1, m2, m3, m4, m5, m6, m7⟩ := Rig.Alive.straight k hy (by rw [p2]; exact q1)
      (by rw [p3]; exact q2) h3.2 (by rw [p1, k3, h4]) (Nat.lt_of_succ_lt_succ h5) h6
    refine ⟨es ++ e :: es', s', v, reachesBy_append k1 (.cons e k4 m1), fun o ho => ?_, m3, m4, m5,
      by rw [m6]; omega, fun _ n => ?_⟩
    · rcases List.mem_append.mp ho with h | h
      · exact k2 o h
      · exact (List.mem_cons.mp h).elim (fun h => h ▸ ⟨c, k5⟩) (m2 o)
    · refine m7 (.inr fun n => ?_) n
      rw [p4]
      cases ht : x.ref.ticket c n with
      | none => rfl
      | some m =>
        obtain ⟨j, hj⟩ := hx.ticks c n m ht
        rw [hi] at hj
        rw [Option.some.inj hj] at hp
        cases hp

end Gabbro.Core.Lang.M0a
