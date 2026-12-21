module

public import Core.Trusted.Code
public import Core.Trusted.Goal.Legs2

/- A declared-isolated domain is isolated in the hardware rows a catalogue-conformant choice holds:
   the `isolated n` declaration selects row `32n + 1` (`timingPartitioned`), and that row's catalogue
   clause says the hardware flags `n` isolated. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Under rows that hold, every domain the text declares `isolated` is isolated in the hardware. -/
theorem isolated_hw_of_rowsHold {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    ∀ d, DeclLine.isolated d ∈ declLines p → h.isolated d = true := by
  obtain ⟨hcat0, -, -⟩ := hrows
  intro d hd
  have hmem : 32 * d + 1 ∈ rowsOfText p := by
    have h1 : 32 * d + 1 ∈ (declLines p).flatMap (fun l => match l with
        | .row i => [i] | .constTime n => [32 * n + 6] | .isolated n => [32 * n + 1, 32 * n + 2, 14]
        | _ => []) :=
      List.mem_flatMap.mpr ⟨.isolated d, hd, List.mem_cons_self⟩
    exact List.mem_append_left _ h1
  have hcat := hcat0 _ hmem
  have hmod : (32 * d + 1) % 32 = 1 := by
    rw [Nat.add_comm (32 * d) 1, Nat.add_mul_mod_self_left]
  have hdiv : (32 * d + 1) / 32 = d := by
    rw [Nat.add_comm (32 * d) 1, Nat.add_mul_div_left 1 d (Nat.succ_pos 31)]
    exact Nat.zero_add d
  simp only [catalogue, hmod, hdiv] at hcat
  exact hcat.1

end Gabbro.Core.Ref
