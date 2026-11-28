module

public import Core.Beobachtung.Unentscheidbar.Simulation.Bruecke
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.BleibtImBlock

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

/-- An instruction preserves the return value exactly. Every instruction the
    translator emits except `.ende` has this property. -/
def ErhaeltRueckgabe (b : Befehl) : Prop :=
  ∀ r, (b.auswerten r).rueckgabe = r.rueckgabe

/-- Every relocatable instruction other than `.ende` preserves the return
    value. -/
theorem verschiebbarNichtEndeErhaeltRueckgabe (b : Befehl)
    (hv : Verschiebbar b) (hne : b ≠ .ende) : ErhaeltRueckgabe b := by
  unfold ErhaeltRueckgabe
  intro r
  cases b <;> simp only [Verschiebbar] at hv
  all_goals
    first | contradiction | rfl

/-- One step of a program whose every instruction preserves the return value
    preserves it. -/
theorem schrittErhaeltRueckgabe (blk : List Befehl) (r r' : Rahmen)
    (h : Schritt blk (some r) = some r')
    (hall : ∀ b ∈ blk, ErhaeltRueckgabe b) : r'.rueckgabe = r.rueckgabe := by
  unfold Schritt at h
  cases hget : blk[r.pc]? with
  | none => simp only [hget] at h; cases h
  | some b =>
    simp only [hget] at h
    injection h with hr
    subst r'
    have hbmem : b ∈ blk := by
      exact List.mem_of_getElem? hget
    exact hall b hbmem r

/-- A whole run of such a program preserves the return value. -/
theorem laufErhaeltRueckgabe (blk : List Befehl) (r : Rahmen) (k : Nat) (rk : Rahmen)
    (hrk : (Schritt blk)^[k] (some r) = some rk)
    (hall : ∀ b ∈ blk, ErhaeltRueckgabe b) : rk.rueckgabe = r.rueckgabe := by
  induction k generalizing rk with
  | zero =>
    injection hrk with hr
    subst rk
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hrk
    cases hmid : (Schritt blk)^[k] (some r) with
    | none => simp only [hmid, laufKein] at hrk; cases hrk
    | some rm =>
      have hstep : Schritt blk (some rm) = some rk := by simpa only [hmid] using hrk
      exact (schrittErhaeltRueckgabe blk rm rk hstep hall).trans (ih rm hmid)


/-- A run of the closed program either still agrees with the standalone block
    or has reached its boundary and is in one of the three closing frames. -/
theorem abschlussLauf (blk tail : List Befehl) (aus : Nat) (hlocal : BleibtImBlock blk)
    (r : Rahmen) (hpc : r.pc = 0) (k : Nat) (s : Rahmen)
    (hrun : (Schritt (abschliessen blk aus ++ tail))^[k] (some r) = some s) :
    ((Schritt blk)^[k] (some r) = some s ∧ s.pc < blk.length) ∨
    ∃ j endFrame, (Schritt blk)^[j] (some r) = some endFrame ∧ endFrame.pc = blk.length ∧
      (s = endFrame ∨ s = frameBinden endFrame aus ∨ s = frameEnde (frameBinden endFrame aus)) := by
  let prog := abschliessen blk aus ++ tail
  induction k generalizing s with
  | zero =>
    have hs : r = s := Option.some.inj hrun
    subst s
    by_cases hlen : 0 < blk.length
    · exact Or.inl ⟨rfl, hpc ▸ hlen⟩
    · exact Or.inr ⟨0, r, rfl, by omega, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨middle, hmid⟩ := laufHatZwischen prog r (k + 1) k s hrun (Nat.le_succ k)
    have hstep : Schritt prog (some middle) = some s := by
      rw [Function.iterate_succ_apply', hmid] at hrun
      exact hrun
    rcases ih middle hmid with ⟨hm, hlt⟩ | ⟨j, bottom, hj, hbottom, hstate⟩
    · have hpre : Schritt prog (some middle) = Schritt blk (some middle) := by
        dsimp only [prog, abschliessen]
        rw [List.append_assoc]
        exact schrittAnhang _ _ _ hlt
      have hs : (Schritt blk)^[k + 1] (some r) = some s := by
        rw [Function.iterate_succ_apply', hm, ← hpre, hstep]
      have hle : s.pc ≤ blk.length := by
        rw [hpre] at hstep
        cases hget : blk[middle.pc]? with
        | none => simp only [Schritt, hget] at hstep; cases hstep
        | some b =>
          simp only [Schritt, hget] at hstep
          exact (Option.some.inj hstep) ▸ hlocal middle b hlt hget
      rcases Nat.lt_or_eq_of_le hle with hslt | hseq
      · exact Or.inl ⟨hs, hslt⟩
      · exact Or.inr ⟨k + 1, s, hs, hseq, Or.inl rfl⟩
    · obtain ⟨hbind, hreturn, hrepeat⟩ := abschlussSchritte blk tail aus bottom hbottom
      refine Or.inr ⟨j, bottom, hj, hbottom, ?_⟩
      rcases hstate with h | h | h
      · rw [h, hbind] at hstep
        exact Or.inr (Or.inl (Option.some.inj hstep).symm)
      · rw [h, hreturn] at hstep
        exact Or.inr (Or.inr (Option.some.inj hstep).symm)
      · rw [h, hrepeat] at hstep
        exact Or.inr (Or.inr (Option.some.inj hstep).symm)

/-- A return can only read the result of a completed block. Consequently every
    observed result determines a convergent source evaluation with that value. -/
theorem ausBlockHaeltMit (blk tail : List Befehl) (c : Nat.Partrec.Code) (ein aus frei : Nat)
    (hblk : BlockKorrekt blk c ein aus frei) (hlocal : BleibtImBlock blk)
    (hv : VerschiebbaresProgramm blk) (hno : .ende ∉ blk)
    (n : Nat) (r : Rahmen) (hpc : r.pc = 0) (hr : r.temp ein = some (natVal n))
    (hstart : r.rueckgabe = none) (a : Nat)
    (h : HaeltMit (abschliessen blk aus ++ tail) r a) : Nat.Partrec.Code.eval c n = Part.some a := by
  have hpreserved : ∀ b ∈ blk, ErhaeltRueckgabe b := by
    intro b hb
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hb
    obtain ⟨b', hget', hrel, _⟩ := hv i hi
    have heq : b' = b := by
      rw [List.getElem?_eq_getElem hi, hget] at hget'
      exact (Option.some.inj hget').symm
    subst b'
    exact verschiebbarNichtEndeErhaeltRueckgabe b hrel (fun he => hno (he ▸ hb))
  obtain ⟨s, ⟨k, hrun⟩, hout⟩ := h
  rcases abschlussLauf blk tail aus hlocal r hpc k s hrun with ⟨hprefix, _⟩ |
      ⟨j, endFrame, hEnd, hpcEnd, hstate⟩
  · rw [laufErhaeltRueckgabe blk r k s hprefix hpreserved, hstart] at hout
    cases hout
  · obtain ⟨result, heval, htemp, _, _, hret, _⟩ :=
      (hblk.2.2.2 n r hpc hr).2 j endFrame hEnd hpcEnd
    rcases hstate with rfl | rfl | rfl
    · rw [hret, hstart] at hout
      cases hout
    · change endFrame.rueckgabe.bind NatAusgabe = some a at hout
      rw [hret, hstart] at hout
      cases hout
    · rw [frameEnde_ausgabe endFrame aus result htemp] at hout
      exact Option.some.inj hout ▸ heval

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
