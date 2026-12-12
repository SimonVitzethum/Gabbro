module

public import Core.Trusted.Runs.Forms

@[expose] public section

namespace Gabbro.Core.Ref

theorem siteOfText_lt {text : String} {pc s : Nat} (h : siteOfText text pc = some s) :
    s < (sitesOf text).length := by
  have aux : ∀ (l : List (List Char)) (r : Nat) (hr : r < l.length),
      0 < (lineSites (l[r]'hr)).length →
      ((l.take r).map (fun x => (lineSites x).length)).sum < (l.map (fun x => (lineSites x).length)).sum := by
    intro l
    induction l with
    | nil => intro r hr; exact absurd hr (Nat.not_lt_zero _)
    | cons x xs ih =>
      intro r hr hpos
      cases r with
      | zero =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
        exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ _)
      | succ r =>
        have hr' : r < xs.length := Nat.lt_of_succ_lt_succ hr
        have hpos' : 0 < (lineSites (xs[r]'hr')).length := hpos
        have hlt := ih r hr' hpos'
        have htake : (x :: xs).take (r + 1) = x :: xs.take r := rfl
        rw [htake]
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_lt_add_left hlt _
  generalize hraw : splitCharsAll (· == '\n') (stripText 0 text.toList) = raw
  generalize hlines : progLinesOf text = lines
  have hdef : siteOfText text pc = (if pc < raw.length - lines.length then none
      else match lines[pc - (raw.length - lines.length)]? with
        | some line => if (lineSites line).isEmpty then none
          else some (((lines.take (pc - (raw.length - lines.length))).flatMap lineSites).length)
        | none => none) := by unfold siteOfText; rw [hraw, hlines]; try rfl
  rw [hdef] at h
  by_cases hpc : pc < raw.length - lines.length
  · rw [if_pos hpc] at h; cases h
  · rw [if_neg hpc] at h
    cases hget : lines[pc - (raw.length - lines.length)]? with
    | none =>
      rw [hget] at h; cases h
    | some line =>
      rw [hget] at h
      dsimp only at h
      by_cases he : (lineSites line).isEmpty
      · rw [if_pos he] at h; cases h
      · rw [if_neg he] at h
        have hs : s = ((lines.take (pc - (raw.length - lines.length))).flatMap lineSites).length :=
          (Option.some.inj h).symm
        have hrel : pc - (raw.length - lines.length) < lines.length :=
          (List.getElem?_eq_some_iff.mp hget).1
        have hgl : (lines[pc - (raw.length - lines.length)]'hrel) = line :=
          Option.some.inj ((List.getElem?_eq_getElem hrel).symm.trans hget)
        have hpos : 0 < (lineSites (lines[pc - (raw.length - lines.length)]'hrel)).length := by
          rw [hgl]
          cases hls : lineSites line with
          | nil => rw [hls] at he; exact False.elim (he rfl)
          | cons y ys => exact Nat.succ_pos _
        rw [hs]
        have hgoal : ((lines.take (pc - (raw.length - lines.length))).flatMap lineSites).length =
            ((lines.take (pc - (raw.length - lines.length))).map (fun x => (lineSites x).length)).sum :=
          List.length_flatMap
        rw [hgoal]
        have hgoal2 : (sitesOf text).length = (lines.map (fun x => (lineSites x).length)).sum := by
          unfold sitesOf
          rw [hlines]
          exact List.length_flatMap
        rw [hgoal2]
        exact aux lines _ hrel hpos

end Gabbro.Core.Ref
