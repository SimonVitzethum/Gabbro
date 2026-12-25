module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Runs

/-
  The labels before every step of a run with several threads (`Crowded.labelled`), and what follows: what a thread
  stores, calls with or marks has no label.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {τ : S.Taint} {I : Img} {img : S.SImage} {os : S.Os} {hw : S.SHw} {t : S.Thread} {s s' f : S.SState}
  {k i : Nat} {e : S.SEv} {tr : S.STrace}

/-- A step that is of no instruction and of no call leaves every thread where it was. -/
theorem faint_threads (hs : S.SStep img.code os hw s e s') (he : Faint e) (hf : ∀ k a, e ≠ .flush k a) {j : Nat}
    {t' : S.Thread} (h : s'.threads j = some t') : ∃ t, s.threads j = some t ∧ t'.rip = t.rip := by
  have upd : ∀ {k : Nat} {u u' : S.Thread} {z : S.SState}, s.threads k = some u →
      z.threads = (fun x => if x = k then some u' else s.threads x) → u'.rip = u.rip → z.threads j = some t' →
      ∃ t, s.threads j = some t ∧ t'.rip = t.rip := fun {k u u' z} h1 h3 h2 h4 => by
    rw [h3] at h4
    by_cases hj : j = k
    · subst hj
      cases (if_pos rfl).symm.trans h4
      exact ⟨u, h1, h2⟩
    · exact ⟨t', (if_neg hj).symm.trans h4, rfl⟩
  cases hs with
  | exec | call | crash | intr | miss => exact he.elim
  | flush => exact absurd rfl (hf _ _)
  | drain h1 => exact upd h1 (by rfl) (by rfl) h
  | wait h1 => exact upd h1 (by rfl) (by rfl) h
  | evict | spec | outsideOffer | sampled | flushDone | evictTorn | flushTorn | giveWin | clockJump =>
    exact ⟨_, h, rfl⟩
  | _ => exact absurd he id

/-- **One step.** -/
theorem Labelled.step (h : Labelled I τ s) (H : Standing I img) (hd : ∀ l i, img.code l = some i → dry i = true)
    (hl : ∀ q, img.decl.qlabel q = 0) (h0 : Wiping I S.Taint.start 0) (hs : S.SStep img.code os hw s e s')
    (he : e = .crash ∨ S.Ledger.Tame e) : Labelled I (S.Taint.step0 img τ (s, e)) s' := by
  have call : ∀ {k t}, s.threads k = some t → img.code t.rip = some .syscall → Spotless τ k := fun ht hc =>
    h.spotless H ht hc nofun nofun
  have upd : ∀ {k : Nat} {u' : S.Thread} {z : S.SState} {j : Nat} {t' : S.Thread}, j ≠ k →
      z.threads = (fun x => if x = k then some u' else s.threads x) → z.threads j = some t' → s.threads j = some t' :=
    fun hj h3 h4 => by
      rw [h3] at h4
      exact (if_neg hj).symm.trans h4
  by_cases hf : Faint e
  · refine h.goes (h.faint hf).1 fun j t' ht => .inr ?_
    obtain ⟨t, h1, h2⟩ := faint_threads hs hf (fun k a h => by
      subst h
      cases hs with
      | flush _ _ _ hc => cases hd _ _ hc) ht
    exact ⟨t, h1, h2, (h.faint hf).2 j⟩
  · cases hs with
    | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact h.exec (os := os) (hw := hw) H hd (.exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    | crash =>
      refine ⟨⟨fun _ => h0.buf, fun x => ite_blank (h.dur x) rfl, h.dur, h.shape⟩, fun k t ht => ?_, fun k t ht => ?_⟩
      · exact h0.pcs
      · replace ht : (if k = 0 then some _ else none) = some t := ht
        split at ht
        · next hk =>
          subst hk
          cases ht
          exact h0.wipes
        · cases ht
    | @call k r t ps ht h2 hc h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      cases he.elim nofun (id : ps = [] → _)
      have hk := call ht hc
      have hs := S.SStep.call (code := img.code) (hw := hw) ht h2 hc h4 h5 h6 h7 h8 h9 h10 h11 h12
      obtain ⟨h13, h14⟩ := hk.called h.toStainless hl ht (t.reg .rax) r t.args
      refine h.goes h13 fun j t' ht' => ?_
      by_cases hj : j = k
      · exact .inl (h14 j (.inl hj))
      · cases h15 : s.threads j with
        | none => exact .inl (h14 j (.inr h15))
        | some u =>
          have h16 := S.Ledger.other_thread hs (S.Ledger.Tame.calm (e := .call k _ _ _ []) rfl)
              (S.Ledger.alone_else (e := .call k _ _ _ []) rfl j hj) h15
          cases ht'.symm.trans h16
          exact .inr ⟨t', rfl, rfl, call_unstirred hj (by rw [h15]; exact nofun)⟩
    | @miss k t ht _ hc =>
      have hk := call ht hc
      refine h.goes ⟨h.buf, h.mem, h.dur, h.shape⟩ fun j t' ht' => ?_
      by_cases hj : j = k
      · subst hj
        exact .inl hk.missed
      · exact .inr ⟨t', upd hj (by rfl) ht', rfl, miss_unstirred hj⟩
    | @intr k t ht _ _ hc =>
      have hk := call ht hc
      refine h.goes ⟨h.buf, h.mem, h.dur, h.shape⟩ fun j t' ht' => ?_
      by_cases hj : j = k
      · subst hj
        exact .inl (hk.broken ht)
      · exact .inr ⟨t', upd hj (by rfl) ht', rfl, intr_unstirred hj⟩
    | _ => first | exact absurd trivial hf | exact absurd (he.resolve_left nofun) id | exact absurd he.elim hf

/-- What a start found of a durable region has its label; there is none. -/
theorem Labelled.found (h : Labelled I (S.Taint.step0 img τ (s, e)) s') (hD : ∀ x, S.Taint.inDurable img x = false) :
    Labelled I (S.Taint.step img τ (s, e)) s' := by
  refine ⟨⟨h.buf, fun x => ?_, h.dur, h.shape⟩, h.pcs, h.wipes⟩
  show S.Taint.found img (s, e) (S.Taint.step0 img τ (s, e)).mem x = 0
  rw [S.Taint.found]
  cases S.STrace.op [(s, e)] img 0 with
  | none => exact h.mem x
  | some m =>
    cases m with
    | alloc =>
      dsimp only
      rw [if_neg fun h => by rw [hD] at h; exact absurd h.2.2 Bool.false_ne_true]
      exact h.mem x
    | _ => exact h.mem x

theorem run_exec (hr : S.SRun img os hw (S.SState.start os) tr f) {rip : Nat} (hq : tr[i]? = some (s, .exec k rip)) :
    ∃ t, s.threads k = some t ∧ rip = t.rip := by
  obtain ⟨v, h1, _⟩ := hr.at_ hq
  cases h1 with
  | exec h => exact ⟨_, h, rfl⟩

section places

variable (C : Crowded img tr) (H : Standing I img) (hl : ∀ q, img.decl.qlabel q = 0) (h0 : Wiping I S.Taint.start 0)
  (hD : ∀ x, S.Taint.inDurable img x = false) (hr : S.SRun img os hw (S.SState.start os) tr f)

include C H hl h0 hD hr

/-- **The labels before every step.** -/
theorem Crowded.labelled : ∀ {i s e}, tr[i]? = some (s, e) → Labelled I (tr.taint img i) s := by
  intro i
  induction i with
  | zero =>
    intro s e hq
    cases hr.head hq
    refine ⟨⟨fun _ => h0.buf, h0.mem, h0.dur, h0.shape⟩, fun k t _ => h0.pcs, fun k t ht => ?_⟩
    replace ht : (if k = 0 then some _ else none) = some t := ht
    split at ht
    · next hk =>
      subst hk
      cases ht
      exact h0.wipes
    · cases ht
  | succ i ih =>
    intro s e hq
    obtain ⟨u, e', h1, h2⟩ := hr.before hq
    rw [taint_succ h1]
    exact ((ih h1).step H C.code hl h0 h2 (C.quiet_at h1)).found hD

/-- A thread at an instruction that is no first one has no label. -/
theorem Crowded.spotless {s : S.SState} {e : S.SEv} (hq : tr[i]? = some (s, e)) (ht : s.threads k = some t)
    {j : S.SInstr} (hc : img.code t.rip = some j) (h1 : ∀ d v, j = .movRI d v → img.ann t.rip ≠ none)
    (h2 : ∀ a b, j ≠ .cmp a b) : Spotless (tr.taint img i) k :=
  (C.labelled H hl h0 hD hr hq).spotless H ht hc h1 h2

/-- What a thread writes has no label. -/
theorem Crowded.writeLabel (i : Nat) : tr.writeLabel img i = 0 := by
  rw [S.STrace.writeLabel]
  split
  · next s k rip hq =>
    obtain ⟨t, h1, rfl⟩ := run_exec hr hq
    split
    · next hc =>
      have h := C.spotless H hl h0 hD hr hq h1 hc nofun nofun
      exact or_zero (or_zero (h.reg _) (h.reg _)) (pc_spotless h.pcs)
    · next t' _ _ _ _ hc =>
      have h := C.spotless H hl h0 hD hr hq h1 hc nofun nofun
      refine or_zero (or_zero (fold_or _ ?_ fun _ _ => h.reg _) (h.reg _)) (pc_spotless h.pcs)
      exact ite_blank rfl ((C.labelled H hl h0 hD hr hq).word _)
    · rfl
  · rfl

end places

end Gabbro.Core.Lang.M0a.OnS
