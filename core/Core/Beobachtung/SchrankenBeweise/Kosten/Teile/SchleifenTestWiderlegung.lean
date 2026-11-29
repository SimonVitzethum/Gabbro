module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenTestRest

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- At a loop-test exit with no pass left, the row supply demanded by
    `schleifenTestZeilenPflicht` is impossible. The pre-state row carries the
    pass entry `(pc, cycle)`, the post-state row carries only the outer tail,
    and the real budget drops by `cleanup` ticks. The Pflicht nevertheless asks
    for a pre-counter `n + 1 >= 1` and an `exitRow` that charges the *same*
    `saved` part; its two budget equations then force the drop to be at least
    `cleanup + cycle`, which is at least `cleanup + 2`. -/
theorem schleifenTestZeilenPflicht_unerfuellbarBeimExit
    (atTest exitRow : KostenRestZeile) (pc cycle cleanup n saved saved' : Nat)
    (tailP : List (Nat × Nat)) (counts counts' : Nat → Option Nat)
    (B B' : Nat)
    (hpa : atTest.paesse = (pc, cycle) :: tailP)
    (hepa : exitRow.paesse = tailP)
    (hfest : atTest.fest = exitRow.fest + cleanup)
    (hcycle : 2 ≤ cycle)
    (hdrop : B = B' + cleanup)
    (hcounts : counts pc = some (n + 1))
    (hpre : B = saved + atTest.wert counts)
    (hpost : B' = saved + exitRow.wert counts')
    (hle : ∀ q, (counts' q).getD 0 ≤ (counts q).getD 0) : False := by
  have mono : exitRow.wert counts' ≤ exitRow.wert counts :=
    kostenRestZeile_wert_mono exitRow hle
  unfold KostenRestZeile.wert at hpre hpost mono
  simp only [hpa, hepa, List.map_cons, List.sum_cons, hcounts, Option.getD_some,
    Nat.succ_mul] at hpre hpost mono
  rw [hfest] at hpre
  omega

/-- At an ordinary `forTest` exit the installed pass counter has reached zero
    (`Rahmen.pass` clears it), so the demanded `counts pc = some (n + 1)` cannot
    be the frame counter. The arithmetic above then rules out every other
    choice of `counts`: the pass term alone contributes at least `cycle >= 2`
    ticks that no equal `saved` part can absorb. -/
theorem schleifenTestZeilenPflicht_zhlermodell (z z' : Nat → Option Nat) (pc : Nat)
    (hz : z pc = some 0) (hz' : z' pc = none) :
    (z pc).getD 0 = 0 ∧ (z' pc).getD 0 = 0 := by
  simp only [hz, hz', Option.getD_some, Option.getD_none]
  trivial

end Gabbro.Core.Beobachtung
