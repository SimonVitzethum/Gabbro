module

public import Core.Lang.M0a.Proofs.Image.Compare.Twin

/-
  A system call on twins. The host answers both alike, for it sees the same call, the same memory and the same history;
  what the processor leaves in `rcx` and `r11` the code never reads.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {k : KCode} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ : S.SState} {t t' : S.Thread} {b : Bool}
  {r : Nat}

/-- The host is fit for the same image on the processor that leaves other words in `rcx` and `r11`. -/
theorem Host.leaves {I : Img} (H : Host I img os hw) (hw' : S.SHw) :
    Host I img os { hw with retAddr := hw'.retAddr, rflags := hw'.rflags } :=
  ⟨⟨H.io, H.keeps, H.persistent, H.zeroes, H.told⟩, H.code, H.ann, H.encodes, H.ctx, H.few, H.own, H.parties, H.faults,
    H.cpuFaults, H.stableHw, H.noPartialReset, H.imageIntact, H.noUndeclaredAccess, H.residentPrivate,
    H.noPhysicalObservation, H.noRestore, H.alone⟩

/-- What is known of a machine after an answered call. -/
theorem called (H : Host (treeImg k) img os hw) (hw' : S.SHw) (h3 : t.reg .rax ≠ 3) (h8 : t.reg .rax ≠ 8)
    (hs : ∀ g, t.reg g < 2 ^ 64) : ∃ c e,
    (S.callState os hw' s 0 t r []).threads = (fun j => if j = 0 then some (answered os hw' t r) else s.threads j) ∧
      (S.callState os hw' s 0 t r []).stopping = s.stopping ∧
      ptOf (answered os hw' t r) (S.callState os hw' s 0 t r []) =
        { (ptOf t s).answer r c e with
          view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped } := by
  obtain ⟨h1, h2, _⟩ := call_state (H.leaves hw').toHosted (s := s) (k := 0) (r := r) h3 h8
  obtain ⟨c, e, h4⟩ := call_pt (H.leaves hw').toHosted (s := s) (k := 0) (r := r) h3 h8 hs
  exact ⟨c, e, h1, h2, h4⟩

/-- Twins stand at the same call and show the same of it. -/
theorem Twin.call_record {c : SCode} (h : Twin c s s' t t' b) (hm : Marking (img.ann t.rip))
    (hr : readable b (markUses (img.ann t.rip)) = true) (n : Nat) (args : List Nat) (ps : List S.Pending) :
    S.stepRecord img [(s', .call 0 n args r ps)] 0 = S.stepRecord img [(s, .call 0 n args r ps)] 0 := by
  have h1 : S.STrace.op [(s', .call 0 n args r ps)] img 0 = S.STrace.op [(s, .call 0 n args r ps)] img 0 := by
    show ((s'.threads 0).bind fun t => (img.ann t.rip).map fun o => o.read t) = (s.threads 0).bind _
    rw [h.first, h.first']
    exact h.op hm hr
  have h2 : S.sentBytes img s' 0 n args = S.sentBytes img s 0 n args := by
    rw [S.sentBytes, S.sentBytes, h.first, h.first']
    cases img.io.reads n args with
    | none => rfl
    | some x =>
      show List.map (fun y => t'.view s'.mem (x.1 + y)) _ = _
      rw [h.view']
  show some (_, _, _, _, S.sentBytes img s' 0 n args) = some (_, _, _, _, S.sentBytes img s 0 n args)
  rw [h1, h2]

/-- An answered call on twins. -/
theorem Twin.call (H : Host (treeImg k) img os hw) (ha : ∀ a, Marking (img.ann a))
    (h : Twin k.fullImage s s' t t' b) (hq : Asked (t.reg .rax) t.args) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall)
    (hstop : os.stops (t.reg .rax) t.args ≠ some 0)
    (hbl : os.blocks (t.reg .rax) t.args = true → t.blocked = true ∧ (0, t.reg .rax) ∈ s.offer) (hlt : r < 2 ^ 64)
    (hans : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r [])
    (haw : ∀ j, os.awaits (t.reg .rax) t.args = some j → (s.threads j).all S.Thread.done = true) :
    ∃ tr' s₁' t₁ t₁' b₁, Twin k.fullImage (S.callState os hw s 0 t r []) s₁' t₁ t₁' b₁ ∧
      Follows img os hw' s' tr' s₁' [(s, .call 0 (t.reg .rax) t.args r [])] := by
  obtain ⟨m, hm, ham, _, hr', hn⟩ := at_code H hi h.scans
  have h3 : t.reg .rax ≠ 3 := by rcases hq with h | h | h | ⟨h, _⟩ | h | h <;> rw [h] <;> exact nofun
  have h8 : t.reg .rax ≠ 8 := by rcases hq with h | h | h | ⟨h, _⟩ | h | h <;> rw [h] <;> exact nofun
  have ex : t'.reg .rax = t.reg .rax := h.mate.rax
  have ea := h.mate.args
  have hsp : os.spawn s'.hist (t'.reg .rax) t'.args = none := by
    obtain ⟨c, hc, _, hsp, _⟩ := H.keeps
    cases h9 : os.spawn s'.hist (t'.reg .rax) t'.args with
    | none => rfl
    | some x => exact absurd ((ex.symm.trans (hc.spawns _ _ _ x.1 x.2 h9).1).trans hsp) h3
  have step := S.SStep.call (code := img.code) (os := os) (hw := hw') (r := r) (ps := []) h.first'
    (h.mate.done.trans hd) (by rw [h.mate.rip]; exact hi) (by rw [ex, ea]; exact hstop)
    (fun h9 => by rw [hsp] at h9; cases h9) (fun n _ => by rw [h.buf]; exact Nat.zero_le _)
    (by rw [ex, ea, h.mate.blocked, h.offer]; exact hbl) hlt nofun
    (by rw [ex, ea, h.view', h.hist, h.mapped]; exact hans) h.free' (fun j h9 => by
      rw [ex, ea] at h9
      have h10 := haw j h9
      rw [h.only] at h10
      rw [h.only']
      show (if j = 0 then some t' else none).all S.Thread.done = true
      replace h10 : (if j = 0 then some t else none).all S.Thread.done = true := h10
      by_cases h0 : j = 0
      · rw [if_pos h0] at h10 ⊢
        exact h.mate.done.trans h10
      · rw [if_neg h0]
        rfl)
  obtain ⟨c, e, x1, x2, x3⟩ := called H hw h3 h8 h.small (s := s) (r := r)
  obtain ⟨c', e', y1, y2, y3⟩ := called H hw' (ex.symm ▸ h3) (ex.symm ▸ h8) h.small' (s := s') (r := r)
  rw [ex, ea] at step
  have xr : (answered os hw t r).reg = ((ptOf t s).answer r c e).reg := congrArg Pt.reg x3
  have yr : (answered os hw' t' r).reg = ((ptOf t' s').answer r c' e').reg := congrArg Pt.reg y3
  have xf : (answered os hw t r).flags = t.flags := congrArg Pt.flags x3
  have yf : (answered os hw' t' r).flags = t'.flags := congrArg Pt.flags y3
  have yb : (answered os hw' t' r).buf = [] := by
    show (if drained os t' r = true then [] else t'.buf ++ S.wordPendings []) = []
    rw [h.buf]
    split <;> rfl
  refine ⟨_, S.callState os hw' s' 0 t' r [], answered os hw t r, answered os hw' t' r, false,
    ⟨x1.trans (only_set h.only _), y1.trans (only_set h.only' _),
      ⟨congrArg (· + 1) h.mate.rip, yf.trans (h.mate.flags.trans xf.symm), congrArg os.exits ex, rfl, h.mate.entry,
        fun g h1 h2 => ?_⟩,
      by rw [xr]; exact answer_small h.small r c e, by rw [yr]; exact answer_small h.small' r c' e', hn, yb, ?_,
      h.starts, (congrArg Pt.mapped y3).trans (Eq.trans ?_ (congrArg Pt.mapped x3).symm), ?_, ?_, x2.trans h.still,
      y2.trans h.still', h.flushing⟩,
    .same step nofun rfl (fun _ _ _ _ _ h => by cases h; rfl)
      (h.acts (h.call_record (ha _) (by rw [ham]; exact hr') _ _ _))⟩
  · have h2 : g ≠ .rcx := fun h => nomatch h2 h
    rw [xr, yr]
    show (if g = .r11 then _ else if g = .rcx then _ else if g = .rax then _ else t'.reg g) =
      if g = .r11 then _ else if g = .rcx then _ else if g = .rax then _ else t.reg g
    rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2, h.mate.regs g h1 fun h => absurd h h2]
  · have h9 : (answered os hw' t' r).view (S.callState os hw' s' 0 t' r []).mem =
        (S.callState os hw' s' 0 t' r []).mem := by rw [S.Thread.view, yb]; rfl
    rw [← h9]
    refine (congrArg Pt.view y3).trans (Eq.trans ?_ (congrArg Pt.view x3).symm)
    show viewAfter os t' r (t'.view s'.mem) = viewAfter os t r (t.view s.mem)
    rw [viewAfter, viewAfter, ex, ea, h.view']
  · show mappedAfter os t' r s'.mapped = mappedAfter os t r s.mapped
    rw [mappedAfter, mappedAfter, ex, ea, h.mapped]
  · show s'.offer.erase (0, t'.reg .rax) = s.offer.erase (0, t.reg .rax)
    rw [ex, h.offer]
  · show s'.hist ++ [(0, t'.reg .rax, t'.args, r, [])] = s.hist ++ [(0, t.reg .rax, t.args, r, [])]
    rw [ex, ea, h.hist]

/-- A look that finds nothing, on twins. -/
theorem Twin.miss (H : Host (treeImg k) img os hw) (ha : ∀ a, Marking (img.ann a))
    (h : Twin k.fullImage s s' t t' b) (hd : t.done = false) (hi : img.code t.rip = some .syscall)
    (hl : os.looks (t.reg .rax) t.args = true) {c e : Nat} (h1 : s₁.threads = fun j => if j = 0 then
      some ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next else s.threads j)
    (h2 : s₁.mem = s.mem) (h3 : s₁.starts = s.starts) (h4 : s₁.mapped = s.mapped) (h5 : s₁.offer = s.offer)
    (h6 : s₁.hist = s.hist) (h7 : s₁.stopping = s.stopping) :
    ∃ tr' s₁' t₁ t₁' b₁, Twin k.fullImage s₁ s₁' t₁ t₁' b₁ ∧ Follows img os hw' s' tr' s₁' [(s, .miss 0)] := by
  obtain ⟨m, hm, ham, _, hr', hn⟩ := at_code H hi h.scans
  obtain ⟨u, c', e', step, u1, u2, u3, u4, u5, u6, u7, u8⟩ : ∃ u c e, S.SStep img.code os hw' s' (.miss 0) u ∧
      u.threads = (fun j => if j = 0 then some ((((t'.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next
        else s'.threads j) ∧ u.mem = s'.mem ∧ u.starts = s'.starts ∧ u.mapped = s'.mapped ∧ u.offer = s'.offer ∧
      u.hist = s'.hist ∧ u.stopping = s'.stopping ∧ u.flushing = s'.flushing :=
    ⟨_, _, _, S.SStep.miss h.first' (h.mate.done.trans hd) (by rw [h.mate.rip]; exact hi)
      (by rw [h.mate.rax, h.mate.args]; exact hl) h.free', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have small : ∀ {u : S.Thread} (c e : Nat), (∀ g, u.reg g < 2 ^ 64) →
      ∀ g, ((((u.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next.reg g < 2 ^ 64 := fun {u} c e hu =>
    set_small (p := ⟨0, _, u.flags, s.mem, []⟩) (set_small (p := ⟨0, _, u.flags, s.mem, []⟩)
      (set_small (p := ⟨0, _, u.flags, s.mem, []⟩) (set_small (p := ⟨0, u.reg, u.flags, s.mem, []⟩) hu .rax 0) .rdx 0)
      .rcx c) .r11 e
  have h9 : S.STrace.op [(s', .miss 0)] img 0 = S.STrace.op [(s, .miss 0)] img 0 := by
    show ((s'.threads 0).bind fun t => (img.ann t.rip).map fun o => o.read t) = (s.threads 0).bind _
    rw [h.first, h.first']
    exact h.op (ha _) (by rw [ham]; exact hr')
  have hm₂ := (h.mate.put .rax 0).put .rdx 0
  refine ⟨_, u, _, _, false, ⟨h1.trans (only_set h.only _), u1.trans (only_set h.only' _),
    ⟨congrArg (· + 1) h.mate.rip, h.mate.flags, h.mate.done, h.mate.blocked, h.mate.entry, fun g h1 h2 => ?_⟩,
    small _ _ h.small, small _ _ h.small', hn, h.buf, by rw [h2]; exact u2.trans h.mem,
    u3.trans (h.starts.trans h3.symm), u4.trans (h.mapped.trans h4.symm), u5.trans (h.offer.trans h5.symm),
    u6.trans (h.hist.trans h6.symm), h7.trans h.still, u7.trans h.still', u8.trans h.flushing⟩,
    .same step nofun rfl nofun (h.acts (congrArg (fun o => some (o, 0, [], 0, [1])) h9))⟩
  have h2 : g ≠ .rcx := fun h => nomatch h2 h
  show (if g = .r11 then _ else if g = .rcx then _ else ((t'.set .rax 0).set .rdx 0).reg g) =
    if g = .r11 then _ else if g = .rcx then _ else ((t.set .rax 0).set .rdx 0).reg g
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  exact hm₂.regs g h1 fun h => absurd h h2

/-- A signal that ends a wait, on twins. -/
theorem Twin.intr (H : Host (treeImg k) img os hw) (ha : ∀ a, Marking (img.ann a))
    (h : Twin k.fullImage s s' t t' b) (hd : t.done = false) (hi : img.code t.rip = some .syscall)
    (hb : t.blocked = true)
    (hl : os.blocks (t.reg .rax) t.args = true) (hg : os.signals = true) {c e : Nat}
    (h1 : s₁.threads = fun j => if j = 0 then
      some { (((t.set .rax (S.wordMod - 4)).set .rcx c).set .r11 e).next with blocked := false } else s.threads j)
    (h2 : s₁.mem = s.mem) (h3 : s₁.starts = s.starts) (h4 : s₁.mapped = s.mapped)
    (h5 : s₁.offer = s.offer.erase (0, t.reg .rax)) (h6 : s₁.hist = s.hist) (h7 : s₁.stopping = s.stopping) :
    ∃ tr' s₁' t₁ t₁' b₁, Twin k.fullImage s₁ s₁' t₁ t₁' b₁ ∧ Follows img os hw' s' tr' s₁' [(s, .intr 0)] := by
  obtain ⟨m, hm, ham, _, hr', hn⟩ := at_code H hi h.scans
  obtain ⟨u, c', e', step, u1, u2, u3, u4, u5, u6, u7, u8⟩ : ∃ u c e, S.SStep img.code os hw' s' (.intr 0) u ∧
      u.threads = (fun j => if j = 0 then some { (((t'.set .rax (S.wordMod - 4)).set .rcx c).set .r11 e).next with
        blocked := false } else s'.threads j) ∧ u.mem = s'.mem ∧ u.starts = s'.starts ∧ u.mapped = s'.mapped ∧
      u.offer = s'.offer.erase (0, t'.reg .rax) ∧ u.hist = s'.hist ∧ u.stopping = s'.stopping ∧
      u.flushing = s'.flushing :=
    ⟨_, _, _, S.SStep.intr h.first' (h.mate.done.trans hd) (h.mate.blocked.trans hb) (by rw [h.mate.rip]; exact hi)
      (by rw [h.mate.rax, h.mate.args]; exact hl) hg h.free', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have small : ∀ {u : S.Thread} (c e : Nat), (∀ g, u.reg g < 2 ^ 64) →
      ∀ g, (((u.set .rax (S.wordMod - 4)).set .rcx c).set .r11 e).next.reg g < 2 ^ 64 := fun {u} c e hu =>
    set_small (p := ⟨0, _, u.flags, s.mem, []⟩) (set_small (p := ⟨0, _, u.flags, s.mem, []⟩)
      (set_small (p := ⟨0, u.reg, u.flags, s.mem, []⟩) hu .rax (S.wordMod - 4)) .rcx c) .r11 e
  have h9 : S.STrace.op [(s', .intr 0)] img 0 = S.STrace.op [(s, .intr 0)] img 0 := by
    show ((s'.threads 0).bind fun t => (img.ann t.rip).map fun o => o.read t) = (s.threads 0).bind _
    rw [h.first, h.first']
    exact h.op (ha _) (by rw [ham]; exact hr')
  have hm₂ := h.mate.put .rax (S.wordMod - 4)
  refine ⟨_, u, _, _, false, ⟨h1.trans (only_set h.only _), u1.trans (only_set h.only' _),
    ⟨congrArg (· + 1) h.mate.rip, h.mate.flags, h.mate.done, rfl, h.mate.entry, fun g h1 h2 => ?_⟩,
    small _ _ h.small, small _ _ h.small', hn, h.buf, by rw [h2]; exact u2.trans h.mem,
    u3.trans (h.starts.trans h3.symm), u4.trans (h.mapped.trans h4.symm),
    u5.trans (Eq.trans (by rw [h.mate.rax, h.offer]) h5.symm), u6.trans (h.hist.trans h6.symm),
    h7.trans h.still, u7.trans h.still', u8.trans h.flushing⟩,
    .same step nofun rfl nofun (h.acts (congrArg (fun o => some (o, 0, [], 0, [2])) h9))⟩
  have h2 : g ≠ .rcx := fun h => nomatch h2 h
  show (if g = .r11 then _ else if g = .rcx then _ else (t'.set .rax (S.wordMod - 4)).reg g) =
    if g = .r11 then _ else if g = .rcx then _ else (t.set .rax (S.wordMod - 4)).reg g
  rw [if_neg h1, if_neg h1, if_neg h2, if_neg h2]
  exact hm₂.regs g h1 fun h => absurd h h2

end Gabbro.Core.Lang.M0a.OnS
