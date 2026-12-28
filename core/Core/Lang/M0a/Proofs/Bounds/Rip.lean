module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Reached

/-
  Where the instruction pointer of a thread of a run goes: to an address the instruction names (`next_rip`), never from
  a jump to that jump again (`Near.no_spin`); and every event of a thread is a step of it (`Reached.how`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R R' : Rates Γ} {S S' : Nat → Sight} {D D' : Nat → Deal} {B B' : Book} {s s' : SState} {e : SEv} {k : Nat}
  {t t' : Thread} {σ : Sight} {w : How} {r : Ordinal.{0}} {f : Option Lap} {x : Walk Γ}

theorem exec_rip {n : Nat} {m m' : Bytes} {i : SInstr} (h : Exec hw n m t i t' m') : t'.rip ∈ i.succsClosed t.rip := by
  cases h with
  | @locked l => cases l <;> exact .head _
  | _ => first | exact .head _ | exact .tail _ (.head _)

/-- A thread that comes to its end is at no jump to itself. -/
theorem Near.no_spin (h : Near img os hw W G r f x σ) : img.code σ.t.rip ≠ some (.jmp σ.t.rip) := by
  induction h with
  | @loop _ _ _ σ L _ _ h1 h2 =>
    intro h3
    rcases h1.code h2 with h4 | h4 | h4 <;> cases h3.symm.trans h4
  | @goes _ P y σ _ _ h1 _ _ ih =>
    intro h3
    have h4 := h1.case
    cases h4 with
    | @step i h5 _ _ _ _ h6 =>
      cases h3.symm.trans h5
      obtain ⟨g, h7, _⟩ := h6 0 _ _ (.jmp σ.t.rip)
      exact ih _ _ (h7 nofun) h3
    | @take l i h5 _ _ _ _ _ _ h6 =>
      cases h3.symm.trans h5
      obtain ⟨g, h7, _⟩ := h6 0 _ _ σ.val (.jmp σ.t.rip) fun _ _ => rfl
      exact ih _ _ (h7 nofun) h3
    | spawn _ _ h5 => cases h3.symm.trans h5
    | _ h5 => cases h3.symm.trans h5

theorem Case.no_flush {P : How → Nat → Sight → Prop} (h : Case img os hw W P k σ) (o : Mem) :
    img.code σ.t.rip ≠ some (.clflush o) := by
  intro h3
  cases h with
  | step h5 h6 =>
    cases h3.symm.trans h5
    exact h6.2.2 o rfl
  | take h5 h6 =>
    cases h3.symm.trans h5
    exact h6.2.2 o rfl
  | spawn _ _ h5 => cases h3.symm.trans h5
  | _ h5 => cases h3.symm.trans h5

/-- Every event of a thread is a step of it. -/
theorem Reached.how (T : Tagged img os hw W G tag) (h : Reached tr img os hw W G tag R S D B s)
    (h' : Reached (tr ++ [(s, e)]) img os hw W G tag R' S' D' B' s') (hs : SStep img.code os hw s e s') (he : Tame e)
    (hk : e.thread = some k) : ∃ w, howOf os e = some (k, w) := by
  cases hs with
  | exec | call => cases hk; exact ⟨_, rfl⟩
  | miss => cases hk; exact ⟨_, rfl⟩
  | @flush j t o h1 h2 _ h3 =>
    have h4 := (h.rated.fates T ⟨t, h1, h2⟩).1.no_flush o
    have h5 := (h.rated.kept.sees _ ⟨⟨_, _, rfl⟩, h'.rated.kept.cold⟩ j t h1 h2).self
    rw [h5] at h4
    exact absurd h3 h4
  | @wait j t h1 =>
    have h2 := h'.rated.kept.awake j { t with blocked := true } (if_pos rfl)
    cases h2
  | _ => first | exact he.elim | cases hk

/-- A step takes its thread to an address its instruction names. -/
theorem next_rip (hs : SStep img.code os hw s e s') (he : howOf os e = some (k, w)) (hb : w ≠ .intr)
    (h : s.threads k = some t) (h' : s'.threads k = some t') :
    ∃ i, img.code t.rip = some i ∧ t'.rip ∈ i.succsClosed t.rip := by
  cases hs with
  | @exec _ u u' i _ h1 _ _ h2 _ h3 =>
    cases he
    cases h.symm.trans h1
    cases ((if_pos rfl).symm.trans h' : some u' = some t')
    exact ⟨i, h2, exec_rip h3⟩
  | call h1 _ h2 =>
    cases he
    cases h.symm.trans h1
    cases (if_pos rfl).symm.trans h'
    exact ⟨_, h2, .head _⟩
  | miss h1 _ h2 =>
    cases he
    cases h.symm.trans h1
    cases (if_pos rfl).symm.trans h'
    exact ⟨_, h2, .head _⟩
  | intr => cases he; exact absurd rfl hb
  | _ => cases he

end Gabbro.Core.S.Ledger
