module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Spec
public import Core.Trusted.Proofs.Ideal.MoveS.Shadow

/-
  Every buffer a core may sample holds a word in a run of an accepted text, and shows it to a party that shares the
  core.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- A word from the source is sampled in a run of an accepted text. -/
def SourceSeen (src : S.Src) : Prop :=
  ∃ p os hw, ∃ tr : S.STrace, ∃ (i : Nat) (st : S.SState) (src' : S.Src), stage.accepts p ∧
    stage.hwOkS p hw ∧ S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧
    src'.ctorIdx = src.ctorIdx ∧
    ((∃ v, tr[i]? = some (st, .sampled src' v)) ∨
      ∃ k t sc obs, tr[i]? = some (st, .spec k (.sample src' :: sc) obs) ∧ st.threads k = some t ∧
        (S.SpecStep.sample src').Fits (stage.simage p).code hw (st.sampleOf hw k) st.starts t st.mem)

section source

variable {p : String} {tr : S.STrace} {s : S.SState} {src : S.Src} {v : Nat}

/-- A sample at the end of a run. -/
theorem source_end (ha : stage.accepts p)
    (h : S.SRun (stage.simage p) (textHost p) (openHw p) (S.SState.start (textHost p)) tr s)
    (hi : (tr.all fun q => innerEv q.2) = true) (hv : v < 2 ^ 64)
    (hs : s.sampleOf (openHw p) 0 none src = some v) {t : S.Thread} (ht : s.threads 0 = some t) (hd : t.done = false)
    (hr : ∀ j r, src = .reg j r → j = 0) (hf : ∀ j, src = .flags j → j = 0) : SourceSeen src := by
  refine ⟨p, _, _, _, tr.length, s, src, ha, open_ok ha, host_ok stage p, ⟨⟨_, h.append (.cons (.sampled (.inl rfl)
    ⟨fun j r h1 => ⟨t, ?_⟩, fun j h1 => ⟨t, ?_⟩⟩ hv hs) (.nil _))⟩, inner_keeps ?_⟩, rfl,
    .inl ⟨v, List.getElem?_concat_length ..⟩⟩
  · rw [hr j r h1]
    exact ⟨ht, hd⟩
  · rw [hf j h1]
    exact ⟨ht, hd⟩
  · rw [List.all_append, hi]
    rfl

/-- A sample at the start. -/
theorem source_start (hv : v < 2 ^ 64)
    (hs : (S.SState.start (textHost Prog.asker.text)).sampleOf (openHw Prog.asker.text) 0 none src = some v)
    (hr : ∀ j r, src = .reg j r → j = 0) (hf : ∀ j, src = .flags j → j = 0) : SourceSeen src :=
  source_end Prog.asker_ok.accepts (.nil _) rfl hv hs rfl rfl hr hf

end source

/-- The store of `Prog.asker` leaves a word in its buffer, and the drain leaves the word it overwrites. -/
theorem source_store : SourceSeen (.stale 0) ∧ SourceSeen (.buf 0 0 0) := by
  obtain ⟨tr, s, u, m, x, M, H, h⟩ := asker_leads.sees (k := askerTree) (n := 41) (F := fun u _ => (u.rip, u.reg .rbp))
    (y := (41, 4294967296)) rfl
  obtain ⟨hr, hb⟩ := Prod.mk.inj h
  have ha := Prog.asker_ok.accepts
  have hc : (stage.simage Prog.asker.text).code u.rip = some (.store ⟨.rbp, 0⟩ .rax) := by
    rw [hr]
    exact (asker_leads 41 _ none rfl).1
  have hx := S.Exec.store (hw := tidyHw) (start := s.starts) (m := s.mem) (t := u) ⟨.rbp, 0⟩ .rax
  obtain ⟨s', h1, h2, h3, h4, h5, h6⟩ := H.exec (u := stored u ⟨.rbp, 0⟩ .rax) (m' := m) hc rfl (H.mem ▸ hx) rfl rfl
    (by rw [stored, H.dry]; exact Nat.le_refl _) rfl
  have R := (run_open (p := Prog.asker.text) H.run M.plain).append (.cons (step_open h1 rfl) (.nil _))
  have hi : ((tr ++ [(s, S.SEv.exec 0 u.rip)]).all fun q => innerEv q.2) = true := by
    rw [List.all_append, M.inner]
    rfl
  rw [stored, H.dry] at h2
  have hw : S.wordsOf (u.addr ⟨.rbp, 0⟩) 8 = [4294967296] := by
    have h7 : u.addr ⟨.rbp, 0⟩ = 4294967296 := by
      show S.word (u.reg .rbp + 0) = _
      rw [hb]
      rfl
    rw [h7]
    rfl
  constructor
  · have hd := S.SStep.drain (code := (stage.simage Prog.asker.text).code) (os := textHost Prog.asker.text)
      (hw := openHw Prog.asker.text) h2 rfl
    refine source_end (v := S.read64 s'.mem 4294967296) ha (R.append (.cons hd (.nil _))) ?_ (S.read64_lt _ _) ?_ rfl
      H.runs nofun nofun
    · rw [List.all_append, hi]
      rfl
    · show ((S.staleOf 0 ⟨u.addr ⟨.rbp, 0⟩, S.bytesOf (u.reg .rax)⟩ s'.mem ++ s'.stale)[0]?).bind _ = _
      rw [S.staleOf, show (S.bytesOf (u.reg .rax)).length = 8 from rfl, hw]
      rfl
  · refine source_end (v := S.read64 (S.Pending.apply ⟨u.addr ⟨.rbp, 0⟩, S.bytesOf (u.reg .rax)⟩ s'.mem) 4294967296)
      ha R
      hi (S.read64_lt _ _) ?_ h2 H.runs nofun nofun
    show ((s'.threads 0).bind _).bind _ = _
    rw [h2]
    show ((S.wordsOf (u.addr ⟨.rbp, 0⟩) (S.bytesOf (u.reg .rax)).length)[0]?).bind _ = _
    rw [show (S.bytesOf (u.reg .rax)).length = 8 from rfl, hw]
    rfl

/-- **Every source is sampled in a run of an accepted text.** -/
theorem sources_seen (src : S.Src) : SourceSeen src := by
  have zero : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  have own : ∀ {src' : S.Src}, SourceSeen src' → src'.ctorIdx = src.ctorIdx → SourceSeen src := fun h he => by
    rw [SourceSeen, ← he]
    exact h
  cases src with
  | stale => exact own source_store.1 rfl
  | buf => exact own source_store.2 rfl
  | reg => exact own (source_start (src := .reg 0 .rax) zero rfl (fun _ _ h => by cases h; rfl) nofun) rfl
  | key => exact own (source_start (src := .key 0 0) zero rfl nofun nofun) rfl
  | zero => exact own (source_start (src := .zero) zero rfl nofun nofun) rfl
  | env => exact own (source_start (src := .env 0) zero rfl nofun nofun) rfl
  | quot => exact own (source_start (src := .quot) zero rfl nofun nofun) rfl
  | rem => exact own (source_start (src := .rem) zero rfl nofun nofun) rfl
  | mem => exact own (source_start (src := .mem 0) (S.read64_lt _ _) rfl nofun nofun) rfl
  | flags =>
    exact own (source_start (src := .flags 0) (v := 514) (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)) rfl nofun
      (fun _ h => by cases h; rfl)) rfl

end Gabbro.Core.Lang.M0a
