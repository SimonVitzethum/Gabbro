module

public import Core.Lang.M0a.Proofs.Image.Taint.Labels
public import Core.Lang.M0a.Proofs.Image.Regions.Traced

/-
  The labels at every place of a run of an image: wherever the thread writes to memory or calls the host, nothing it
  has carries a label.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d' d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState} {f : Nat → Place} {i : Nat}
  {τ : S.Taint}

/-- The labels after a step. -/
theorem taint_succ {q : S.SState × S.SEv} (h : tr[i]? = some q) :
    tr.taint img (i + 1) = S.Taint.step img (tr.taint img i) q := by
  rw [S.STrace.taint, S.STrace.taint, List.take_add_one, h, List.foldl_append]
  rfl

/-- What a start found of a durable region has its label; there is none. -/
theorem Wiping.found (hD : ∀ x, S.Taint.inDurable img x = false) {q : S.SState × S.SEv}
    (h : Wiping I (S.Taint.step0 img τ q) t.rip) : Wiping I (S.Taint.step img τ q) t.rip := by
  refine ⟨⟨h.pcs, h.buf, fun x => ?_, h.dur, h.shape⟩, h.wipes⟩
  show S.Taint.found img q (S.Taint.step0 img τ q).mem x = 0
  rw [S.Taint.found]
  cases S.STrace.op [q] img 0 with
  | none => exact h.mem x
  | some m =>
    cases m with
    | alloc =>
      dsimp only
      rw [if_neg fun h => by rw [hD] at h; exact absurd h.2.2 Bool.false_ne_true]
      exact h.mem x
    | _ => exact h.mem x

/-- The code at a step. -/
theorem Does.kind (hd : Does I os o d₀ s t e s' t' u d v d') : (Still e ∨ e = .crash) ∨
    (∃ j m, e = .exec 0 t.rip ∧ I.code t.rip = some (j, m) ∧ simple j = true) ∨
    ((∃ r, e = .call 0 (t.reg .rax) t.args r []) ∨ e = .miss 0 ∨ e = .intr 0 ∧ I.waits) ∧
      I.code t.rip = some (.syscall, none) := by
  cases hd with
  | still he => exact .inl (.inl he)
  | crash he => exact .inl (.inr he)
  | go he _ _ hc hs => exact .inr (.inl ⟨_, _, he, hc, hs⟩)
  | mark he _ _ hc => exact .inr (.inl ⟨_, _, he, hc, rfl⟩)
  | call he _ _ hc => exact .inr (.inr ⟨.inl ⟨_, he⟩, hc⟩)
  | miss he _ _ hc => exact .inr (.inr ⟨.inr (.inl he), hc⟩)
  | intr hw he _ _ hc => exact .inr (.inr ⟨.inr (.inr ⟨he, hw⟩), hc⟩)

/-- One step of the walk. -/
theorem Does.wiping (hd : Does I os o d₀ s t e s' t' u d v d') (H : Host I img os hw) (ht : s.threads 0 = some t)
    (h0 : Wiping I S.Taint.start 0) (hl : ∀ q, img.decl.qlabel q = 0) (h : Wiping I τ t.rip) :
    Wiping I (S.Taint.step0 img τ (s, e)) t'.rip := by
  cases hd with
  | still he hp =>
    rw [show t'.rip = t.rip from congrArg Pt.rip hp]
    exact h.still he
  | crash he hb =>
    subst he
    obtain ⟨r, g, rfl⟩ := hb.thread
    exact h.begin h0
  | go he _ _ hc hs _ _ hp =>
    subst he
    obtain ⟨fr, hp⟩ := hp
    rw [show t'.rip = _ from congrArg Pt.rip hp]
    exact h.exec H ht hc hs fr rfl
  | mark he _ _ hc =>
    subst he
    exact ((h.blank hc (fun _ _ _ => nofun) fun _ _ => nofun).exec ht (by rw [H.code, hc]; rfl) rfl).wiping
  | call he _ _ hc =>
    subst he
    exact ((h.blank hc (fun _ _ => nofun) fun _ _ => nofun).called hl ht _ _ _).wiping
  | miss he _ _ hc =>
    subst he
    exact (h.blank hc (fun _ _ => nofun) fun _ _ => nofun).missed.wiping
  | intr _ he _ _ hc =>
    subst he
    exact ((h.blank hc (fun _ _ => nofun) fun _ _ => nofun).broken ht).wiping

/-- The labels at every place. -/
theorem Walk.wiping (W : Walk I T o d₀ os tr fin f) (H : Host I img os hw) (h0 : Wiping I S.Taint.start 0)
    (hl : ∀ q, img.decl.qlabel q = 0) (hD : ∀ x, S.Taint.inDurable img x = false) :
    ∀ i, i ≤ tr.length → Wiping I (tr.taint img i) (f i).thr.rip := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨r, g, h⟩ := W.begun.thread
    rw [h]
    exact h0
  | succ i ih =>
    intro hi
    have hq : tr[i]? = some (tr[i].1, tr[i].2) := List.getElem?_eq_getElem hi
    have ha := (W.alive i (Nat.le_of_lt hi)).zero
    rw [state_at hq] at ha
    rw [taint_succ hq]
    exact ((W.does hq).wiping H ha h0 hl (ih (Nat.le_of_lt hi))).found hD

section traced

variable (K : Traced I T o d₀ img os hw tr fin f) (h0 : Wiping I S.Taint.start 0) (hl : ∀ q, img.decl.qlabel q = 0)
  (hD : ∀ x, S.Taint.inDurable img x = false)

include K h0 hl hD

/-- What the thread writes has no label. -/
theorem Traced.writeLabel (i : Nat) : tr.writeLabel img i = 0 := by
  cases hq : tr[i]? with
  | none => rw [S.STrace.writeLabel, hq]
  | some q =>
    obtain ⟨s, e⟩ := q
    obtain ⟨ha, _, hd⟩ := K.at_ hq
    have hw := K.walk.wiping K.host h0 hl hD i (Nat.le_of_lt (place_inside hq))
    have of : ∀ {j : S.SInstr} {m : Option S.SOp}, e = .exec 0 (f i).thr.rip → I.code (f i).thr.rip = some (j, m) →
        simple j = true → tr.writeLabel img i = 0 := fun {j m} he hc hs => by
      subst he
      rw [S.STrace.writeLabel, hq]
      dsimp only
      rw [ha.zero, K.host.code, hc]
      cases j with
      | store x g =>
        have hb := hw.blank hc nofun nofun
        exact or_zero (or_zero (hb.reg _) (hb.reg _)) (pc_blank hb.pcs)
      | xchg | cmpxchg => cases hs
      | _ => rfl
    have no : (∀ k r, e ≠ .exec k r) → tr.writeLabel img i = 0 := fun h => by
      rw [S.STrace.writeLabel, hq]
      split
      · next h1 => cases h1; exact absurd rfl (h _ _)
      · rfl
    rcases hd.kind with (he | he) | ⟨j, m, he, hc, hs⟩ | ⟨⟨r, he⟩ | he | ⟨he, _⟩, _⟩
    · exact no fun _ _ h => by rw [h] at he; exact he
    · exact no fun _ _ h => by rw [he] at h; cases h
    · exact of he hc hs
    · exact no fun _ _ h => by rw [he] at h; cases h
    · exact no fun _ _ h => by rw [he] at h; cases h
    · exact no fun _ _ h => by rw [he] at h; cases h

/-- At a call the thread has no label at all. -/
theorem Traced.blank_call {k n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hq : tr[i]? = some (s, .call k n args r ps)) : k = 0 ∧ ps = [] ∧ Blank (tr.taint img i) := by
  obtain ⟨_, _, hd⟩ := K.at_ hq
  have hw := K.walk.wiping K.host h0 hl hD i (Nat.le_of_lt (place_inside hq))
  obtain ⟨rfl, _, _, h1, _⟩ := hd.called rfl
  refine ⟨rfl, h1, ?_⟩
  rcases hd.kind with (he | he) | ⟨j, m, he, _⟩ | ⟨_, hc⟩
  · exact he.elim
  · cases he
  · cases he
  · exact hw.blank hc nofun nofun

/-- At a call the registers and the flags of the caller have no label. -/
theorem Traced.call_blank {k n r : Nat} {args : List Nat} {ps : List S.Pending}
    (hq : tr[i]? = some (s, .call k n args r ps)) :
    (∀ q, (tr.taint img i).reg k q = 0) ∧ (tr.taint img i).flag k = 0 := by
  obtain ⟨rfl, _, h⟩ := K.blank_call h0 hl hD hq
  exact ⟨h.reg, h.flag⟩

end traced

/-- The first instructions write every register and the flags. -/
theorem start_wiping (k : KCode) : Wiping (treeImg k) S.Taint.start 0 := by
  refine ⟨⟨nofun, nofun, fun _ => rfl, fun _ => rfl, rfl⟩, ?_⟩
  refine .const (d := .rax) (v := 0) rfl (.const (d := .rcx) rfl (.const (d := .rdx) rfl (.const (d := .rbx) rfl
    (.const (d := .rsp) rfl (.const (d := .rbp) rfl (.const (d := .rsi) rfl (.const (d := .rdi) rfl
    (.const (d := .r8) rfl (.const (d := .r9) rfl (.const (d := .r10) rfl (.const (d := .r11) rfl
    (.const (d := .r12) rfl (.const (d := .r13) rfl (.const (d := .r14) rfl (.const (d := .r15) rfl
    (.cmp (a := .rax) (b := .rax) rfl rfl rfl (.clean (fun q => ?_) rfl)))))))))))))))))
  cases q <;> rfl

end Gabbro.Core.Lang.M0a.OnS
