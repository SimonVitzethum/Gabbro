module

public import Core.Trusted.Properties2
public import Core.Trusted.Runs.CodeOutside
public import Core.Trusted.Platform.S.Legs

/-
  What outside parties pass on among themselves never decides a guarantee the program owes: on A every step
  of the outside keeps the clearance and the confinement leg where the platform delivers no signals, a device taken
  over by its bus side included, and on S every open window
  rests on a grant of the program that no call has closed, so closing its own grants closes every window.
-/

public section

namespace Gabbro.Core.Ref

/-- No step of the outside breaks the clearance leg of A (a forced exit needs a platform with signals). -/
theorem outsideStep_clear {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {r : Step} (hs : hw.noSignals = true) (h : OutsideStep decl hw conf faults crashes s r) :
    outsideClearAt decl hw s r := by
  cases r with
  | grant c d cap a shp => exact fun hc => absurd (h.1.symm.trans hc) (by decide)
  | share c d cap shp => exact fun hc => absurd (h.1.symm.trans hc) (by decide)
  | preempt c c' shp =>
    rcases h.2.2.2 with ⟨_, hn, _⟩ | ⟨hd, hb, _⟩
    · exact absurd (hs.symm.trans hn) (by decide)
    · exact ⟨h.2.1, ⟨fun _ => hb, fun _ => hd⟩, fun hc => absurd (h.1.symm.trans hc) (by decide)⟩
  | spawn c c' d => exact h.elim
  | _ => exact True.intro

/-- No step of the outside breaks the confinement leg of A: what it passes on it can use, and it forces out only a
    device, as that device's bus side. -/
theorem outsideStep_confined {decl : Decl} {hw : Hw} {conf : Ctx → Bool} {faults crashes : Bool} {s : State}
    {r : Step} (hs : hw.noSignals = true) (h : OutsideStep decl hw conf faults crashes s r) :
    confinementAt s r := by
  cases r with
  | grant c d cap a shp => exact h.2.2.1
  | share c d cap shp => exact h.2.2.1
  | preempt c c' shp =>
    rcases h.2.2.2 with ⟨_, hn, _⟩ | ⟨_, hb, _⟩
    · exact absurd (hs.symm.trans hn) (by decide)
    · exact Or.inr hb
  | spawn c c' d => exact h.elim
  | join c c' => exact h.elim
  | _ => exact True.intro

end Gabbro.Core.Ref

namespace Gabbro.Core.S

/-- Every open window, handed on or not, rests on a grant of the program that covers the byte and that no call
    has closed since: a program that closes the grants it made leaves no window open. -/
theorem windowOpen_root {tr : STrace} {img : SImage} {hw : SHw} {party a i : Nat} {w : Bool}
    (h : WindowOpen tr img hw party a i w) :
    ∃ p g s k n args r ps base size w', g < i ∧ tr[g]? = some (s, SEv.call k n args r ps) ∧
      img.io.grants n args = some (p, base, size, w') ∧
      base / hw.pageBytes * hw.pageBytes ≤ a ∧
      a < (base + size + hw.pageBytes - 1) / hw.pageBytes * hw.pageBytes ∧ (w = true → w' = true) ∧
      ¬ CrashBetween tr g i ∧
      ∀ j s' k' n' args' r' ps', g < j → j ≤ i → tr[j]? = some (s', SEv.call k' n' args' r' ps') →
        img.io.revokes n' args' ≠ some (p, base) := by
  induction h with
  | program hg hev hgr hlo hhi hw' hnc hnr =>
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, hg, hev, hgr, hlo, hhi, hw', hnc, hnr⟩
  | transfer _ hg _ _ _ hww _ _ _ ih =>
    obtain ⟨p, g, s, k, n, args, r, ps, base, size, w', h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      ih _ (Nat.le_of_lt hg) (Nat.le_refl _)
    exact ⟨p, g, s, k, n, args, r, ps, base, size, w', h1, h2, h3, h4, h5, fun hw => h6 (hww hw), h7, h8⟩

end Gabbro.Core.S
