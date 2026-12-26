module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Line
public import Core.Lang.M0a.Proofs.Image.Forward.Script.Strolls
public import Core.Lang.M0a.Proofs.Image.Forward.Script.Events
public import Core.Lang.M0a.Proofs.Image.Forward.Along

/-
  Where one context of several is on machine A, and where the script is for it (`Where`): both have ended, both are on
  the way to a line, or an answer has arrived that the context is about to look at, and the script has looked already.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- Context `c` of the run `r` did the exchanges `X`; in the script it is at the line `m` and did the exchanges `Y`. -/
inductive Where (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (M : Nat) (r : Ref.Run)
    (c : Ctx) (m : Mid) (X Y : List Exchange) (u : CSys) : Prop where
  | over : u.ref.ended c = true → m.over = true → Y = X → Where code decl hw ρ t W M r c m X Y u
  | going {R : Regs} {k : KCode} {K : List KCode} : m = bare R k K →
      Soon code decl hw c .many (Line code decl hw ρ t W (bare R k K) · c .many M) u → Y = X →
      Where code decl hw ρ t W M r c m X Y u
  | ahead {R : Regs} {k : KCode} {K : List KCode} {n p w : Nat} : m = bare (R.setMsg n (some w)) k K →
      Line code decl hw ρ t W (bare R (.atom (.take n p) k) K) u c .many M →
      (shownAnswer u.ref c (R.num p)).map Msg.payload = some w → Opened c (R.num p) r = false →
      Y = X ++ [.look (R.num p) (some w)] → Where code decl hw ρ t W M r c m X Y u

variable {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {M : Nat} {r r' : Ref.Run}
  {c : Ctx} {m : Mid} {X Y : List Exchange} {u v : CSys} {i : Instr} {x : Option Step} {e : Option CEv}

theorem Where.ended (h : Where code decl hw ρ t W M r c m X Y u) : u.ref.ended c = m.over := by
  cases h with
  | over h1 h2 => rw [h1, h2]
  | going h1 h2 => rw [h1]; exact h2.ended fun _ h => h.ended
  | ahead h1 h2 => rw [h1]; exact h2.ended

/-- What the context does not notice leaves it where it is. -/
theorem Where.near (hn : Names ρ t W) (h : Where code decl hw ρ t W M r c m X Y u)
    (h1 : Calmly decl hw u v c .many) (h2 : (v.ctl c).pc = (u.ctl c).pc)
    (h3 : ∀ q, shownAnswer v.ref c q = shownAnswer u.ref c q)
    (h4 : ∀ q, Opened c q r = false → Opened c q (r ++ r') = false) :
    Where code decl hw ρ t W M (r ++ r') c m X Y v := by
  cases h with
  | over g1 g2 g3 => exact .over (h1.ended.trans g1) g2 g3
  | going g1 g2 g3 => exact .going g1 (g2.near (fun _ _ h => h.near hn) h1 h2) g3
  | ahead g1 g2 g3 g4 g5 => exact .ahead g1 (g2.near hn h1 h2) (by rw [h3]; exact g3) (h4 _ g4) g5

/-- An answer arrives at the look for it: the script looks. -/
theorem Where.hears (hn : Names ρ t W) (h : Where code decl hw ρ t W M r c m X Y u) (hq : Shut m) {g : Msg}
    (h1 : Calmly decl hw u v c .many) (h2 : (v.ctl c).pc = (u.ctl c).pc) (h3 : shownAnswer v.ref c g.qid = some g)
    (h4 : Opened c g.qid r = true) {b q : Reg} (h5 : code.instr (u.ctl c).pc = some (.take b q))
    (h6 : (u.ctl c).reg q = g.qid) (h7 : u.ref.ended c = false) :
    ∃ R k K n p, Strolls m (bare R (.atom (.take n p) k) K) ∧ R.num p = g.qid ∧ Y = X ∧
      Where code decl hw ρ t W M (r ++ [.recv c g]) c (bare (R.setMsg n (some g.payload)) k K) X
        (Y ++ [.look g.qid (some g.payload)]) v := by
  cases h with
  | over g1 => rw [h7] at g1; cases g1
  | @ahead R k K n p w g1 g2 g3 g4 =>
    cases h5.symm.trans g2.lies.atom.1
    obtain ⟨_, hl, R', L', hc, _, hs, hf⟩ := g2
    have g6 : (u.ctl c).reg (ρ p) = R.num p :=
      (hc.num p (hl.atom.2.1 p (List.mem_append_right _ (.head _)))).trans (hs.num p (hf.1.1 (.head _)))
    rw [← g6, h6, h4] at g4
    cases g4
  | going g1 g2 g3 =>
    subst g1 g3
    obtain ⟨S, m, N, g4, g5 | ⟨a, k, rfl, g5⟩⟩ := strolled hn hq g2
    · obtain ⟨j, hj, hsil⟩ := g5.next
      cases hj.symm.trans h5
      exact hsil.elim
    · have h8 := h5.symm.trans g5.lies.atom.1
      cases a with
      | take n p =>
        have h9 : S.num p = g.qid := by
          obtain ⟨_, hl, R', L', hc, _, hs, hf⟩ := id g5
          have g6 : (u.ctl c).reg (ρ p) = S.num p :=
            (hc.num p (hl.atom.2.1 p (List.mem_append_right _ (.head _)))).trans (hs.num p (hf.1.1 (.head _)))
          rw [← g6, ← h6]
          injection h8 with h8
          injection h8 with _ h8
          rw [h8]
        refine ⟨S, k, N, n, p, g4, h9, rfl, .ahead rfl (g5.near hn h1 h2) ?_ ?_ ?_⟩
        · rw [h9, h3]; rfl
        · rw [h9, Opened, List.foldl_append]
          exact if_pos ⟨rfl, rfl⟩
        · rw [h9]
      | more x on => rcases Extra.on_cases on with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
        | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
          cases h8
      | _ => cases h8

/-- What an instruction of the context is for the script. -/
inductive Acted (code : Code) (decl : Decl) (hw : Hw) (ρ : Nat → Reg) (t : Reg) (W : List Nat) (M : Nat) (c : Ctx)
    (m : Mid) (X Y : List Exchange) (u : CSys) (i : Instr) (x : Option Step) (v : CSys) : Prop where
  /-- It computes. -/
  | quiet {S : Regs} {k : KCode} {K : List KCode} : x = none → Silent i → Y = X → Strolls m (bare S k K) →
      Soon code decl hw c .many (Line code decl hw ρ t W (bare S k K) · c .many M) v →
      Acted code decl hw ρ t W M c m X Y u i x v
  /-- It is that of a line. -/
  | line {R V : Regs} {a : Atom} {k : KCode} {K : List KCode} : i = a.instr ρ → Y = X → a ≠ .stop →
      Strolls m (bare R (.atom a k) K) → Line code decl hw ρ t W (bare R (.atom a k) K) u c .many M →
      a.Does R (shown u.ref (u.ctl c) x i c) V → (∀ r, (false, r) ∈ a.gets → (u.ctl c).reg (ρ r) = R.num r) →
      Line code decl hw ρ t W (bare V k K) v c .many M →
      Acted code decl hw ρ t W M c m X Y u i x v
  /-- The context stops. -/
  | stop {R : Regs} {k : KCode} {K : List KCode} : i = .stop → Y = X → Strolls m (bare R (.atom .stop k) K) →
      Line code decl hw ρ t W (bare R (.atom .stop k) K) u c .many M →
      shown u.ref (u.ctl c) x i c = [] → v.ref.ended c = true → Acted code decl hw ρ t W M c m X Y u i x v
  /-- It takes the answer the script has looked at. -/
  | took {R : Regs} {k : KCode} {K : List KCode} {q w : Nat} : m = bare R k K → x = none →
      shown u.ref (u.ctl c) x i c = [.look q (some w)] →
      Line code decl hw ρ t W (bare R k K) v c .many M → Y = X ++ shown u.ref (u.ctl c) x i c →
      Acted code decl hw ρ t W M c m X Y u i x v

theorem Where.acts (hc : Calm decl hw) (hn : Names ρ t W) (hq : Shut m) (hme : decl.outside c = false)
    (hw' : World decl hw.pageWords u.ref .many) (hx : ¬ Waits x) (h : Where code decl hw ρ t W M r c m X Y u)
    (hd : Forward.Did code hw u i x e v c)
    (hl : Y = X → ∀ {S a k K}, Strolls m (bare S (.atom a k) K) → Lawful decl .many c M S a) :
    Acted code decl hw ρ t W M c m X Y u i x v := by
  cases h with
  | over g1 => rw [hd.ended] at g1; cases g1
  | going g1 g2 g3 =>
    subst g1
    obtain ⟨S, m, N, g4, g5 | ⟨a, k, rfl, g5⟩⟩ := strolled hn hq g2
    · obtain ⟨j, hj, hsil⟩ := g5.next
      cases hj.symm.trans hd.instr
      obtain ⟨d, tl, rd, h1, _⟩ := hd.acts
      exact .quiet (silent_step hsil h1) hsil g3 g4 (g5.leads _ u _ v hd.instr (Near.refl hw' _) rfl (hd.acts' hx))
    · have h1 := hl g3 g4
      by_cases hs : a = .stop
      · subst hs
        have hi : i = .stop := Option.some.inj (hd.instr.symm.trans g5.lies.atom.1)
        subst hi
        obtain ⟨h2, _, h3, _⟩ := stopped hc hw' (hd.acts' hx) (.refl v) hme
        exact .stop rfl g3 g4 g5 h2 h3
      · obtain ⟨V, h2, h3, h4, h5⟩ := next_line hc hn g5 hd hs h1.1.1 (fun _ => hx) hme
          (fun R h2 h3 h4 h5 => (lawful_like h1 h2 h3 h4 h5).imp id fun h _ => h) nofun
        exact .line h2 g3 hs g4 g5 h3 h5 (h4 _ _)
  | @ahead R k K n p w g1 g2 g3 g4 g5 =>
    obtain ⟨V, h2, h3, h4, h5⟩ := next_line hc hn g2 hd nofun id (fun _ => hx) hme (fun _ _ _ _ _ => ⟨trivial, fun _ =>
      trivial⟩) nofun
    subst h2
    obtain ⟨d', tl, rd, k1, _⟩ := hd.acts
    have hp := h5 p (.head _)
    generalize v.ctl c = l at k1
    cases k1
    replace h3 : (Atom.take n p).Does R [.look ((u.ctl c).reg (ρ p)) ((shownAnswer u.ref c ((u.ctl c).reg (ρ p))).map
      Msg.payload)] V := h3
    have h6 : shown u.ref (u.ctl c) none ((Atom.take n p).instr ρ) c = [.look ((u.ctl c).reg (ρ p))
      ((shownAnswer u.ref c ((u.ctl c).reg (ρ p))).map Msg.payload)] := rfl
    rw [hp, g3] at h3 h6
    cases h3
    exact .took g1 rfl h6 (h4 _ _) (g5.trans (congrArg _ h6.symm))

end Gabbro.Core.Lang.M0a.OnS.Script
