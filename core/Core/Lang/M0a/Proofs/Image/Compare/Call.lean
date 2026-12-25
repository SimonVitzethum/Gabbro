module

public import Core.Lang.M0a.Proofs.Image.Compare.Twin
public import Core.Lang.M0a.Proofs.Image.Run.Call

/-
  A system call on twins. The host answers both alike, for it sees the same call and the same history, and reads no
  memory; what the processor leaves in `rcx` and `r11` the code never reads, and of a thread that starts it reads no
  more than the stack pointer.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some bufOf_upd)

variable {Fit : Nat → Know → Prop} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {K : Know}
  {t t' t₁ : S.Thread} {k r : Nat}

/-- What the processor leaves in `rcx` and `r11` is not known. -/
theorem Mate.leaves (h : Mate (K.with .rax) t t') (c e c' e' : Nat) :
    Mate K.called ((t.set .rcx c).set .r11 e) ((t'.set .rcx c').set .r11 e') := by
  refine ⟨h.rip, h.done, h.blocked, h.entry, h.flags, fun g h1 => ?_⟩
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h1
  show (if g = .r11 then _ else if g = .rcx then _ else t'.reg g) =
    if g = .r11 then _ else if g = .rcx then _ else t.reg g
  rw [if_neg (bne_iff_ne.mp h3), if_neg (bne_iff_ne.mp h3), if_neg (bne_iff_ne.mp h4), if_neg (bne_iff_ne.mp h4)]
  exact h.regs g h2

/-- The operation of twins at a call. -/
theorem Twins.op (hk : s.threads k = some t) (hk' : s'.threads k = some t') (P : Pair Fit K t t')
    (hm : ∀ g ∈ markUses (img.ann t.rip), K.reg g = true) :
    ((s'.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t) =
      (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t := by
  rw [hk, hk']
  exact P.op hm

/-- Mates that make a call are alike behind it. -/
theorem Mate.answered (H : Hosted img os hw) (h : Mate K t t') (ex : t'.reg .rax = t.reg .rax) (ea : t'.args = t.args) :
    Mate K.called (answered os hw t r) (answered os hw' t' r) := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  have kr : ∀ (t : S.Thread) g, S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags g) = S.word (t.reg g) :=
    fun t g => by rw [hc.keepsRegs _ _ _ _ _ (by rw [hio]; rfl)]
  have kf : ∀ t : S.Thread, os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags := fun t =>
    hc.keepsFlags _ _ _ _ (by rw [hio]; rfl)
  refine ⟨congrArg (· + 1) h.rip, congrArg os.exits ex, rfl, h.entry, fun h1 => ?_, fun g h1 => ?_⟩
  · exact (kf t').trans ((h.flags h1).trans (kf t).symm)
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h1
    show (if g = .r11 then _ else if g = .rcx then _ else if g = .rax then S.word r else
      S.word (os.callRegs _ _ _ _ g)) =
      if g = .r11 then _ else if g = .rcx then _ else if g = .rax then S.word r else S.word (os.callRegs _ _ _ _ g)
    rw [if_neg (bne_iff_ne.mp h3), if_neg (bne_iff_ne.mp h3), if_neg (bne_iff_ne.mp h4), if_neg (bne_iff_ne.mp h4)]
    by_cases h5 : g = .rax
    · rw [if_pos h5, if_pos h5]
    · rw [if_neg h5, if_neg h5, kr, kr, h.regs g ((Bool.or_eq_true_iff.mp h2).resolve_left fun h6 =>
        h5 (beq_iff_eq.mp h6))]

/-- The threads after a call. -/
theorem call_threads (j : Nat) : (S.callState os hw s k t r []).threads j = if j = k then some (answered os hw t r) else
    match os.spawn s.hist (t.reg .rax) t.args with
    | some (a, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
        some ⟨a, fun q => if q = .rsp then S.word sp else S.word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
          os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (a, t.args.getD 2 0), false⟩ else s.threads j
    | none => s.threads j := rfl

/-- What another thread has under way at a call it has behind it. -/
theorem call_other {j : Nat} (hj : j ≠ k) : bufOf (S.callState os hw s k t r []) j = bufOf s j := by
  rw [bufOf, call_threads, if_neg hj]
  split
  · split
    · next h => rw [bufOf, Option.isNone_iff_eq_none.mp h.1]; rfl
    · rfl
  · rfl

theorem call_self : bufOf (S.callState os hw s k t r []) k = if drained os t r = true then [] else t.buf := by
  rw [bufOf, call_threads, if_pos rfl]
  show (if drained os t r = true then [] else t.buf ++ []) = _
  rw [List.append_nil]

/-- A call that brings an answer reads no memory. -/
theorem asks_reads {n : Nat} {args : List Nat} (h : (S.genericContract.io.input n args).isSome) :
    S.genericContract.io.reads n args = none := by
  show (if n = 1 then _ else none) = none
  by_cases h1 : n = 1
  · subst h1
    cases h
  · exact if_neg h1

/-- An answered call on twins. -/
theorem Twins.call (F : Knows img Fit) (H : Hosted img os hw) (h : Twins Fit s s')
    (S₀ : Suits img os Fit s (.call k (t.reg .rax) t.args r [])) (hk : s.threads k = some t) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall)
    (hsp : (os.spawn s.hist (t.reg .rax) t.args).isSome → t.buf = [] ∧
      ∀ j, (s.threads j).isNone → (∀ j', j' < j → (s.threads j').isSome) → r = j ∧ j < 2 ^ 64 - 1)
    (hbl : os.blocks (t.reg .rax) t.args = true → t.blocked = true ∧ (k, t.reg .rax) ∈ s.offer) (hlt : r < 2 ^ 64)
    (hans : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r [])
    (haw : ∀ j, os.awaits (t.reg .rax) t.args = some j → (s.threads j).all S.Thread.done = true) :
    ∃ tr' s₁', Twins Fit (S.callState os hw s k t r []) s₁' ∧
      Follows img os hw' s' tr' s₁' [(s, .call k (t.reg .rax) t.args r [])] := by
  obtain ⟨t', K, hk', P⟩ := h.at hk
  have hu := F.has P.fit hi
  obtain ⟨ex, ea⟩ := P.mate.call_args hu.uses
  have hstop := S₀.stops rfl
  have hv : t'.view s'.mem = s'.mem := by rw [S.Thread.view, P.buf]; rfl
  have reads : ∀ {a len}, img.io.reads (t.reg .rax) t.args = some (a, len) → ∀ x, a ≤ x → x < a + len →
      s'.mem x = t.view s.mem x := fun h1 x h2 h3 => by
    refine (h.reads.own (k := k) fun j hj p hp => S₀.sends rfl h1 j hj p hp x h2 h3).trans ?_
    rw [bufOf_some hk]
    rfl
  have hans' : os.answer s'.hist (t'.reg .rax) t'.args (t'.view s'.mem) s'.mapped r [] := by
    rw [ex, ea, hv, h.level.hist, h.level.mapped]
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    cases h1 : c.io.input (t.reg .rax) t.args with
    | none =>
      exact hc.readsOnly _ _ _ _ _ _ _ _ h1 (fun a b len h2 h3 h4 =>
        (reads (by rw [H.io, ← hio]; exact h2) a h3 h4).symm) hans
    | some q =>
      refine hc.inputsFree _ _ _ _ _ _ _ _ _ _ (by rw [h1]; rfl) hans (fun a len h2 => ?_) hlt nofun (.inr rfl)
      rw [hio, asks_reads (by rw [← hio, h1]; rfl)] at h2
      cases h2
  have step := S.SStep.call (code := img.code) (os := os) (hw := hw') (r := r) (ps := []) hk'
    (P.mate.done.trans hd) (by rw [P.mate.rip]; exact hi) (by rw [ex, ea, hstop]; exact nofun)
    (fun h1 => ⟨P.buf, fun j h2 h3 => (hsp (by rw [ex, ea, h.level.hist] at h1; exact h1)).2 j
      ((h.isNone j).symm.trans h2) fun j' h4 => (h.isSome j').symm.trans (h3 j' h4)⟩)
    (fun n _ => by rw [P.buf]; exact Nat.zero_le _)
    (by rw [ex, ea, P.mate.blocked, h.level.offer]; exact hbl) hlt nofun hans' h.awake (fun j h1 => by
      rw [ex, ea] at h1
      exact (h.all_done j).trans (haw j h1))
  obtain ⟨x1, x2, x3⟩ := call_after H hw (s := s) (k := k) (r := r) hstop
  obtain ⟨y1, y2, y3⟩ := call_after H hw' (s := s') (k := k) (t := t') (r := r) (by rw [ex, ea]; exact hstop)
  have hdr : drained os t' r = drained os t r := by rw [drained, drained, ex, ea]
  rw [ex, ea] at step
  refine ⟨_, S.callState os hw' s' k t' r [], ⟨fun j => ?_, ?_, ?_⟩, .same step nofun (.inr rfl)
    (fun _ _ _ _ _ h => by cases h; rfl) (h.acts ?_)⟩
  · rw [call_threads, call_threads]
    by_cases hj : j = k
    · refine .inr ⟨_, _, K.called, if_pos hj, if_pos hj, P.mate.answered H ex ea, F.next P.fit hi (.inl rfl), ?_⟩
      show (if drained os t' r = true then [] else t'.buf ++ S.wordPendings []) = []
      rw [P.buf]
      split <;> rfl
    · rw [if_neg hj, if_neg hj, ex, ea, h.level.hist]
      simp only [h.isNone, h.isSome]
      split
      · next a sp h1 =>
        split
        · next h2 =>
          refine .inr ⟨_, _, .start, rfl, rfl, ⟨rfl, rfl, rfl, rfl, nofun, fun g hg => ?_⟩, S₀.born rfl h1 h2, rfl⟩
          exact (if_pos (beq_iff_eq.mp hg)).trans (if_pos (beq_iff_eq.mp hg)).symm
        · exact h.slot j
      · exact h.slot j
  · have other := fun j (hj : j ≠ k) => call_other (os := os) (hw := hw) (s := s) (t := t) (r := r) hj
    have self := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) (r := r)
    have view : t.view s.mem = behind (bufOf s k) s.mem := by rw [bufOf_some hk]; rfl
    rw [x3, y3, memAfter, memAfter, hv, ex, ea, view]
    cases hm : os.maps (t.reg .rax) t.args r with
    | some x =>
      have h1 : drained os t r = true := by rw [drained, hm]; rfl
      rw [if_pos h1] at self
      refine (h.reads.flush self other).zero fun j p hp => ?_
      by_cases hj : j = k
      · rw [hj, self] at hp
        cases hp
      · exact S₀.maps rfl hm j hj p (other j hj ▸ hp)
    | none =>
      dsimp only
      rw [hdr, ite_self]
      by_cases h1 : drained os t r = true
      · rw [if_pos h1] at self ⊢
        exact h.reads.flush self other
      · rw [if_neg h1] at self ⊢
        refine h.reads.same fun j => ?_
        by_cases hj : j = k
        · rw [hj, self, bufOf_some hk]
        · exact other j hj
  · refine ⟨h.level.starts, ?_, ?_, ?_, x1.trans h.level.still, y1.trans h.level.still', h.level.flushing⟩
    · rw [x2, y2, mappedAfter, mappedAfter, ex, ea, h.level.mapped]
    · show s'.offer.erase (k, t'.reg .rax) = s.offer.erase (k, t.reg .rax)
      rw [ex, h.level.offer]
    · show s'.hist ++ [(k, t'.reg .rax, t'.args, r, [])] = s.hist ++ [(k, t.reg .rax, t.args, r, [])]
      rw [ex, ea, h.level.hist]
  · have h2 : S.sentBytes img s' k (t.reg .rax) t.args = S.sentBytes img s k (t.reg .rax) t.args := by
      rw [S.sentBytes, S.sentBytes, hk, hk']
      cases h3 : img.io.reads (t.reg .rax) t.args with
      | none => rfl
      | some x =>
        show List.map (fun y => t'.view s'.mem (x.1 + y)) _ = _
        rw [hv]
        exact List.map_congr_left fun y hy => reads h3 _ (Nat.le_add_right _ _)
          (Nat.add_lt_add_left (List.mem_range.mp hy) _)
    show some (_, _, _, _, S.sentBytes img s' k _ _) = some (_, _, _, _, S.sentBytes img s k _ _)
    rw [h2]
    exact congrArg (fun o => some (o, _)) (Twins.op hk hk' P hu.mark)

/-- A look that finds nothing, on twins. -/
theorem Twins.miss (F : Knows img Fit) (h : Twins Fit s s') (hk : s.threads k = some t) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hl : os.looks (t.reg .rax) t.args = true) {c e : Nat}
    (h1 : s₁.threads = fun j => if j = k then
      some ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next else s.threads j)
    (h2 : s₁.mem = s.mem) (h3 : ∀ {s'}, Level s s' → Level s₁ s') :
    ∃ tr' s₁', Twins Fit s₁ s₁' ∧ Follows img os hw' s' tr' s₁' [(s, .miss k)] := by
  obtain ⟨t', K, hk', P⟩ := h.at hk
  have hu := F.has P.fit hi
  obtain ⟨ex, ea⟩ := P.mate.call_args hu.uses
  obtain ⟨u, c', e', step, u1, u2, u3⟩ : ∃ u c e, S.SStep img.code os hw' s' (.miss k) u ∧
      u.threads = (fun j => if j = k then some ((((t'.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next
        else s'.threads j) ∧ u.mem = s'.mem ∧ Level s u :=
    ⟨_, _, _, S.SStep.miss hk' (P.mate.done.trans hd) (by rw [P.mate.rip]; exact hi)
      (by rw [ex, ea]; exact hl) h.awake, rfl, rfl, ⟨h.level.starts, h.level.mapped, h.level.offer, h.level.hist,
        h.level.still, h.level.still', h.level.flushing⟩⟩
  refine ⟨_, u, ⟨h.slots h1 u1 ⟨(((P.mate.set .rax 0).put .rdx 0).leaves c e c' e').next,
    F.next P.fit hi (.inl rfl), P.buf⟩, ?_, h3 u3⟩, .same step nofun (.inr trivial) nofun (h.acts
      (congrArg (fun o => some (o, 0, [], 0, [1])) (Twins.op hk hk' P hu.mark)))⟩
  rw [u2, h2]
  exact h.reads.same (bufOf_kept hk h1 rfl)

/-- A signal that ends a wait, on twins. -/
theorem Twins.intr (F : Knows img Fit) (h : Twins Fit s s') (hk : s.threads k = some t) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hb : t.blocked = true)
    (hl : os.blocks (t.reg .rax) t.args = true) (hg : os.signals = true) {c e : Nat}
    (h1 : s₁.threads = fun j => if j = k then
      some { (((t.set .rax (S.wordMod - 4)).set .rcx c).set .r11 e).next with blocked := false } else s.threads j)
    (h2 : s₁.mem = s.mem) (h3 : ∀ {s'}, Level { s with offer := s.offer.erase (k, t.reg .rax) } s' → Level s₁ s') :
    ∃ tr' s₁', Twins Fit s₁ s₁' ∧ Follows img os hw' s' tr' s₁' [(s, .intr k)] := by
  obtain ⟨t', K, hk', P⟩ := h.at hk
  have hu := F.has P.fit hi
  obtain ⟨ex, ea⟩ := P.mate.call_args hu.uses
  obtain ⟨u, c', e', step, u1, u2, u3⟩ : ∃ u c e, S.SStep img.code os hw' s' (.intr k) u ∧
      u.threads = (fun j => if j = k then some { (((t'.set .rax (S.wordMod - 4)).set .rcx c).set .r11 e).next with
        blocked := false } else s'.threads j) ∧ u.mem = s'.mem ∧
      Level { s with offer := s.offer.erase (k, t.reg .rax) } u :=
    ⟨_, _, _, S.SStep.intr hk' (P.mate.done.trans hd) (P.mate.blocked.trans hb) (by rw [P.mate.rip]; exact hi)
      (by rw [ex, ea]; exact hl) hg h.awake, rfl, rfl, ⟨h.level.starts, h.level.mapped, by
        show s'.offer.erase (k, t'.reg .rax) = s.offer.erase (k, t.reg .rax)
        rw [ex, h.level.offer], h.level.hist, h.level.still, h.level.still', h.level.flushing⟩⟩
  have hm := ((P.mate.set .rax (S.wordMod - 4)).leaves c e c' e').next
  refine ⟨_, u, ⟨h.slots h1 u1 ⟨⟨hm.rip, hm.done, rfl, hm.entry, hm.flags, hm.regs⟩,
    F.next P.fit hi (.inl rfl), P.buf⟩, ?_, h3 u3⟩, .same step nofun (.inr trivial) nofun (h.acts
      (congrArg (fun o => some (o, 0, [], 0, [2])) (Twins.op hk hk' P hu.mark)))⟩
  rw [u2, h2]
  exact h.reads.same (bufOf_kept hk h1 rfl)

end Gabbro.Core.Lang.M0a.OnS
