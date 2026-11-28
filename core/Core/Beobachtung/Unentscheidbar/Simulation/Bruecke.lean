module

public import Core.Beobachtung.Unentscheidbar.Simulation.Programm
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.BlockKette

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer

/-- Closing a translated block: bind its output slot into the local scope and
    end the program there. The block itself contains no `.ende`, so it stays
    relocatable; the bind is the only consumer of its result. -/
def abschliessen (blk : List Befehl) (aus : Nat) : List Befehl :=
  blk ++ [.binden nameX aus, .ende]

def frameBinden (rEnd : Rahmen) (aus : Nat) : Rahmen :=
  { rEnd with pc := rEnd.pc + 1, lokale := rEnd.temp aus :: rEnd.lokale }

def frameEnde (rB : Rahmen) : Rahmen :=
  { rB with rueckgabe := rB.lokale.head?.join, stopp := some .fertig }

/-- After the block the closing instructions bind the result and return it.
    Repeating the return leaves the frame unchanged, independently of the suffix. -/
theorem abschlussSchritte (blk tail : List Befehl) (aus : Nat) (r : Rahmen)
    (hpc : r.pc = blk.length) :
    let step := Schritt (abschliessen blk aus ++ tail)
    step (some r) = some (frameBinden r aus) ∧
    step (some (frameBinden r aus)) = some (frameEnde (frameBinden r aus)) ∧
    step (some (frameEnde (frameBinden r aus))) = some (frameEnde (frameBinden r aus)) := by
  let suffix := [.binden nameX aus, (.ende : Befehl)] ++ tail
  have hlen : 1 < suffix.length := by
    simp only [suffix, List.length_append, List.length_cons, List.length_nil]
    omega
  have hgetB : (blk ++ suffix)[r.pc]? = some (.binden nameX aus) := by
    rw [hpc]
    simpa only [Nat.add_zero, suffix, List.cons_append, List.getElem?_cons_zero] using
      (getNachPrefix blk suffix 0 (by omega))
  have hgetE : (blk ++ suffix)[r.pc + 1]? = some .ende := by
    rw [hpc]
    simpa only [suffix, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] using
      (getNachPrefix blk suffix 1 hlen)
  simp only [abschliessen, List.append_assoc]
  change Schritt (blk ++ suffix) (some r) = _ ∧
    Schritt (blk ++ suffix) (some (frameBinden r aus)) = _ ∧
    Schritt (blk ++ suffix) (some (frameEnde (frameBinden r aus))) = _
  simp only [Schritt, hgetB, frameBinden, frameEnde]
  rw [hgetE]
  exact ⟨rfl, rfl, rfl⟩

theorem frameEnde_ausgabe (r : Rahmen) (aus a : Nat) (h : r.temp aus = some (natVal a)) :
    (frameEnde (frameBinden r aus)).rueckgabe.bind NatAusgabe = some a := by
  change (r.temp aus).bind NatAusgabe = some a
  rw [h]
  exact natValAusgabe a

/-- A convergent source evaluation reaches the closing return with the same value. -/
theorem haeltMitAusBlock (blk : List Befehl) (c : Nat.Partrec.Code) (ein aus frei : Nat)
    (hblk : BlockKorrekt blk c ein aus frei)
    (n : Nat) (r : Rahmen) (hpc : r.pc = 0) (hr : r.temp ein = some (natVal n))
    (a : Nat) (ha : Nat.Partrec.Code.eval c n = Part.some a) (tail : List Befehl := []) :
    HaeltMit (abschliessen blk aus ++ tail) r a := by
  obtain ⟨k, rEnd, hrun, hpcE, htempE, _⟩ := (hblk.2.2.2 n r hpc hr).1 a ha
  have hbleib := laufBleibtVorEnde blk r k rEnd hrun hpcE
  have hprefix : (Schritt (abschliessen blk aus ++ tail))^[k] (some r) = some rEnd := by
    rw [abschliessen, List.append_assoc]
    exact (laufAnhang _ _ _ _ hbleib).trans hrun
  obtain ⟨hsB, hsE, _⟩ := abschlussSchritte blk tail aus rEnd hpcE
  refine ⟨_, ⟨2 + k, ?_⟩, frameEnde_ausgabe rEnd aus a htempE⟩
  rw [Function.iterate_add_apply, hprefix]
  change Schritt _ (Schritt _ (some rEnd)) = _
  rw [hsB, hsE]

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
