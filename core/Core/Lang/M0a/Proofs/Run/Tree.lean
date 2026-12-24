module

public import Core.Lang.M0a.Proofs.Run.There

/-
  Every run of the lines of a tree is a run of machine A over its instructions, by induction on the run.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}

/-- What the induction shows of a run of a tree. -/
def Performs (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (R : Regs) (k : KCode)
    (tr : List Exchange) (o : End) : Prop :=
  ∀ {j a b : Nat} {A : Tale} {u : CSys}, AllAt (Holding code) a (k.instrs ρ t j a) → (∀ r ∈ k.regs, r ∈ W) →
    Carries decl hw ρ W R u → (u.ctl 0).pc = a → Ready b A u.ref → b + space hw.pageWords tr ≤ 2 ^ 64 → A.Fits tr →
    Gets code decl hw ρ W u tr o (a + k.size) b A

/-- A block, then what comes behind it. -/
theorem Gets.block {S : Regs} {u : CSys} {e e' b : Nat} {A : Tale} {o : End} {tr tr' : List Exchange}
    (h : Gets code decl hw ρ W u tr (.fin S) e b A) (hs : A.Fits (tr ++ tr'))
    (hf : b + space hw.pageWords (tr ++ tr') ≤ 2 ^ 64)
    (h' : ∀ w b' A', Carries decl hw ρ W S w → (w.ctl 0).pc = e → Ready b' A' w.ref →
      b' + space hw.pageWords tr' ≤ 2 ^ 64 → A'.Fits tr' → Gets code decl hw ρ W w tr' o e' b' A') :
    Gets code decl hw ρ W u (tr ++ tr') o e' b A := by
  obtain ⟨m, w, b', h1, h2, h3, h4, h5⟩ := h
  exact .after h1 h2 rfl (h' w b' _ h3 h4 h5 ((fits_append hf).2 b' h2) hs.append.2)

/-- Over a jump. -/
theorem Gets.jump {S : Regs} {u : CSys} {q e b : Nat} {A : Tale} {o : End} {tr : List Exchange}
    (hc : Calm decl hw) (hn : Names ρ t W) (hu : Carries decl hw ρ W S u) (hb : Ready b A u.ref)
    (hi : code.instr (u.ctl 0).pc = some (.jump q))
    (h : ∀ w, Carries decl hw ρ W S w → (w.ctl 0).pc = q → Ready b A w.ref → Gets code decl hw ρ W w tr o e b A) :
    Gets code decl hw ρ W u tr o e b A :=
  .via (Q := fun _ => True) (thru_jump (fun _ _ _ => trivial) hc hu.world hu.ended hi) hb fun w hw' hb => h w
      (hu.near hn hw'.1 fun _ => False.elim) hw'.2 hb

theorem open_carries {R : Regs} {u : CSys} {a q r : Nat} (hc : Calm decl hw) (hn : Names ρ t W)
    (hu : Carries decl hw ρ W R u) (hr : r ∈ W) (hp : (u.ctl 0).pc = a)
    (h1 : code.instr a = some (.branch (ρ r) (a + 2))) (h2 : code.instr (a + 1) = some (.jump q)) :
    Thru code decl hw (fun _ => True) u fun w => Carries decl hw ρ W R w ∧ (w.ctl 0).pc = if R.num r = 0 then q else a
        + 2 :=
  (thru_open (fun _ _ _ => trivial) hc hu hr hp h1 h2).mono fun _ hw => ⟨hu.near hn hw.1 fun _ => False.elim, hw.2⟩

theorem performs (hc : Calm decl hw) (hn : Names ρ t W) {R : Regs} {k : KCode} {tr : List Exchange} {o : End}
    (h : Lines R k tr o) : k.All Atom.Plain → Performs code decl hw ρ t W R k tr o := by
  induction h with
  | cut | breaks => exact fun _ {j a b A u} _ _ _ _ _ _ _ => ⟨0, u, b, .refl u, Nat.le_refl b, trivial⟩
  | done R => exact fun _ {j a b A u} _ _ hu hp hb _ _ => ⟨0, u, b, .refl u, Nat.le_refl b, hu, hp, hb⟩
  | stop R k =>
    intro hpl j a b A u hl _ hu hp _ _ _
    obtain ⟨v, h1, h2⟩ := stop_run hc hu (by rw [hp]; exact hl.1)
    exact ⟨1, v, b, h1, Nat.le_refl b, h2⟩
  | @set R r e k tr o _ ih =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    obtain ⟨h1, h2⟩ := AllAt.append.mp hl
    rw [List.length_map, length_instrs] at h2
    have h1 := (AllAt.map (·, (none : Option Nat))).mp h1
    refine .via (Q := fun _ => True) (expr_thru hc hn e (fun _ _ _ => trivial) h1 (fun s hs => hr s
        (.tail _ (List.mem_append_left _ hs))) (Nat.le_refl t) hu hp) hb
      fun w hw hb => ?_
    have := ih hpl h2 (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) (hu.set (x := e.val R) hn hw.1
      (hr r (.head _)) (fun q => id) (by rw [hw.2.2, Nat.mod_eq_of_lt (val_lt hu.word e)])) hw.2.1 hb hf hs
    rwa [Nat.add_assoc] at this
  | @atom R S s k ev tr o hd _ ih =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    obtain ⟨m, v, b', h1, h2, h3, h4, h5⟩ := atom_run hc hn (fun r h => hr r (List.mem_append_left _ h)) hu
      (by rw [hp]; exact hl.1) hd hb (fits_append hf).1 hs.append.1 hpl.1
    have := ih hpl.2 hl.2 (fun r h => hr r (List.mem_append_right _ h)) h2 (by rw [h3, hp]) h4
        ((fits_append hf).2 b' h5)
      hs.append.2
    rw [Nat.add_assoc, Nat.add_comm 1] at this
    exact .after h1 h5 rfl this
  | @cond R S r x k tr tr' o _ _ ihx ihk =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_cond] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    have hk : ∀ w b' A', Carries decl hw ρ W S w → (w.ctl 0).pc = a + x.size + 3 → Ready b' A' w.ref →
        b' + space hw.pageWords tr' ≤ 2 ^ 64 → A'.Fits tr' →
        Gets code decl hw ρ W w tr' o (a + (KCode.cond r x k).size) b' A' := fun w b' A' hw hp hb hf hs => by
      have := ihk hpl.2 (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hw hp hb hf hs
      rwa [show a + x.size + 3 + k.size = a + (KCode.cond r x k).size by rw [KCode.size]; omega] at this
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw ihx
      have := ihx trivial (j := 0) (a := a + x.size + 3) trivial nofun hw.1 hw.2 hb (fits_append hf).1 hs.append.1
      exact this.block hs hf hk
    · rw [if_neg hz] at hw ihx
      refine (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb (fits_append hf).1
        hs.append.1).block hs hf fun w b' A' hw hp hb hf hs => ?_
      exact .jump hc hn hw hb (by rw [hp]; exact h4) fun w hw hp hb => hk w b' A' hw hp hb hf hs
  | @condStop R r x k tr o _ ho ihx =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_cond] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, _⟩ := AllAt.append.mp h3
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw ihx
      exact (ihx trivial (j := 0) (a := a + x.size + 3) trivial nofun hw.1 hw.2 hb hf hs).stop ho
    · rw [if_neg hz] at hw ihx
      exact (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb hf hs).stop ho
  | @alt R S r x e k tr tr' o _ _ ihx ihk =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_alt] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h6, h7⟩ := (AllAt.append (l := x.instrs ρ t (j + 1) (a + 2) ++ (.jump (a + x.size + e.size + 3), none)
        ::
      e.instrs ρ t (j + x.len + 2) (a + x.size + 3))).mp h3
    obtain ⟨h3, h4, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4 h5
    rw [List.length_append, List.length_cons, length_instrs_code, length_instrs_code] at h6 h7
    have hk : ∀ w b' A', Carries decl hw ρ W S w → (w.ctl 0).pc = a + x.size + e.size + 3 → Ready b' A' w.ref →
        b' + space hw.pageWords tr' ≤ 2 ^ 64 → A'.Fits tr' →
        Gets code decl hw ρ W w tr' o (a + (KCode.alt r x e k).size) b' A' := fun w b' A' hw hp hb hf hs => by
      refine .jump (q := a + x.size + e.size + 4) hc hn hw hb (by
        rw [hp, show a + x.size + e.size + 3 = a + 1 + 1 + (x.size + (e.size + 1)) by omega]; exact h6)
        fun w hw hp hb => ?_
      have := ihk hpl.2.2 (j := j + x.len + e.len + 3) (a := a + x.size + e.size + 4)
        (by rw [show a + 1 + 1 + (x.size + (e.size + 1)) + 1 = a + x.size + e.size + 4 by omega] at h7; exact h7)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_right _ hs)))) hw hp hb hf hs
      rwa [show a + x.size + e.size + 4 + k.size = a + (KCode.alt r x e k).size by rw [KCode.size]; omega] at this
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw ihx
      refine (ihx hpl.2.1 (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs)))) hw.1 hw.2 hb
            (fits_append hf).1
        hs.append.1).block hs hf fun w b' A' hw hp hb hf hs => ?_
      exact hk w b' A' hw (by rw [hp]; omega) hb hf hs
    · rw [if_neg hz] at hw ihx
      refine (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb (fits_append hf).1
        hs.append.1).block hs hf fun w b' A' hw hp hb hf hs => ?_
      exact .jump hc hn hw hb (by rw [hp]; exact h4) fun w hw hp hb => hk w b' A' hw hp hb hf hs
  | @altStop R r x e k tr o _ ho ihx =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_alt] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, _⟩ := (AllAt.append (l := x.instrs ρ t (j + 1) (a + 2) ++ (.jump (a + x.size + e.size + 3), none) ::
      e.instrs ρ t (j + x.len + 2) (a + x.size + 3))).mp h3
    obtain ⟨h3, _, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h5
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    by_cases hz : R.num r = 0
    · rw [if_pos hz] at hw ihx
      exact (ihx hpl.2.1 (j := j + x.len + 2) (a := a + x.size + 3)
        (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
        (fun s hs => hr s (.tail _ (List.mem_append_right _ (List.mem_append_left _ hs)))) hw.1 hw.2 hb hf hs).stop ho
    · rw [if_neg hz] at hw ihx
      exact (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb hf hs).stop ho
  | @loopEnd R r x k tr o hz _ ihk =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_loop] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨_, _, h5⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h5
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    rw [if_pos hz] at hw
    have := ihk hpl.2 (j := j + x.len + 2) (a := a + x.size + 3)
      (by rw [show a + 1 + 1 + x.size + 1 = a + x.size + 3 by omega] at h5; exact h5)
      (fun s hs => hr s (.tail _ (List.mem_append_right _ hs))) hw.1 hw.2 hb hf hs
    rwa [show a + x.size + 3 + k.size = a + (KCode.loop r x k).size by rw [KCode.size]; omega] at this
  | @loopPass R S r x k tr tr' o hz _ _ ihx ihk =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    have hl' := hl
    have hr' := hr
    rw [regs_loop] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, h4, _⟩ := AllAt.append.mp h3
    rw [length_instrs_code] at h4
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    rw [if_neg hz] at hw
    refine (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb (fits_append hf).1
      hs.append.1).block hs hf fun w b' A' hw hp hb hf hs => ?_
    exact .jump hc hn hw hb (by rw [hp]; exact h4) fun w hw hp hb => ihk hpl hl' hr' hw hp hb hf hs
  | @loopStop R r x k tr o hz _ ho ihx =>
    intro hpl j a b A u hl hr hu hp hb hf hs
    rw [regs_loop] at hr
    obtain ⟨h1, h2, h3⟩ := hl
    obtain ⟨h3, _⟩ := AllAt.append.mp h3
    refine .via (open_carries hc hn hu (hr r (.head _)) hp h1 h2) hb fun w hw hb => ?_
    rw [if_neg hz] at hw
    exact (ihx hpl.1 h3 (fun s hs => hr s (.tail _ (List.mem_append_left _ hs))) hw.1 hw.2 hb hf hs).stop ho

end Gabbro.Core.Lang.M0a
