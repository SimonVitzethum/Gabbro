module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.After

/-
  A system call is taken beside: the host answers it as it answered the first run, a question above the observer with
  zero.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {Z : Prop}

/-- What the contract says of a call tells the call beside it from it only where it is a send. -/
theorem Calls.same {n r r' : Nat} {args args' : List Nat} (h : Calls img ℓ Z n args r args' r')
    (hio : img.io = blindContract.io) : (args' = args ∧ r' = r) ∨ n = 0 ∨ n = 1 ∨ n = 9 := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, -, q, h2, -⟩ | ⟨h1, -⟩
  · exact .inl ⟨h1, h2⟩
  · rw [hio] at h2
    change (if n = 0 then _ else if n = 9 ∧ _ then _ else _) = _ at h2
    split at h2
    · rename_i h3; exact .inr (.inl h3)
    · split at h2
      · rename_i h3; exact .inr (.inr (.inr h3.1))
      · cases h2
  · exact .inr (.inr (.inl h1))

/-- **The host answers the call beside.** -/
theorem answer_beside (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k r : Nat} {t t' : Thread} {ps : List Pending} {first : HostHist}
    (hp : s.hist <+: first) (h1 : s.threads k = some t) (h3 : img.code t.rip = some .syscall)
    (hk : (Γ t.rip).Holds t) (ha : Alike hid (Γ t.rip) t t') (hr : r < 2 ^ 64)
    (hv : VeiledAt img ℓ hid Γ s (.call k (t.reg .rax) t.args r ps))
    (hx : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r ps) :
    ps = [] ∧ ∃ r', r' < 2 ^ 64 ∧ Calls img ℓ Z (t.reg .rax) t.args r t'.args r' ∧
      (holding img os ℓ first).answer s'.hist (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped r' [] ∧
      ((Γ (t.rip + 1)).pub .rax = true → r' = r) := by
  have hf : ∀ n a, c.io.fills n a = none := fun n a => by rw [hc, hio]; rfl
  have he : ∀ {h n a v m r ps}, os.answer h n a v m r ps → ps = [] := fun {_ n a _ _ _ ps} hx =>
    List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
      obtain ⟨_, _, _, _, h4, _⟩ := ho.stores _ _ _ _ _ _ _ hx p hp
      exact nomatch (hf n a).symm.trans h4
  have hbl : c.io.blind = true := by rw [hc, hio]; rfl
  obtain rfl := he hx
  refine ⟨rfl, ?_⟩
  have hsame : ∀ n a, (∀ x, c.io.reads n a = some x → c.io.reads (t.reg .rax) t.args = some x) →
      SameReads c n a (t.view s.mem) (t'.view s'.mem) := by
    intro n a h4 x b len h5 h6 h7
    exact ha.view h.mem x (hv.reads _ _ _ _ _ _ _ rfl (hc ▸ h4 _ h5) x h6 h7)
  have hin : ∀ n (a : List Nat), n = 1 → c.io.input n a = none := fun n a h4 => by rw [hc, hio, h4]; rfl
  obtain ⟨g0, g⟩ := Twin.args V ha hk h3
  rcases g with g | ⟨g1, g2, g3, g4⟩
  · cases hq : img.io.input (t.reg .rax) t.args with
    | none =>
      refine ⟨r, hr, .inl ⟨g, rfl, fun q h4 => nomatch hq.symm.trans h4⟩, ?_, fun _ => rfl⟩
      rw [g, ← h.mapped]
      exact ho.readsOnly _ _ _ _ _ _ _ _ (hc ▸ hq) (hsame _ _ fun _ h => h)
        (ho.held_answers hc hbl hp h.hist (hc ▸ hq) hx)
    | some q =>
      have free : ∀ r', r' < 2 ^ 64 → (holding img os ℓ first).answer s'.hist (t.reg .rax) t'.args (t'.view s'.mem)
          s'.mapped r' [] := by
        intro r' h4
        obtain ⟨r₀, ps₀, h5⟩ := ho.total (held img ℓ first s'.hist) (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped
        refine ho.inputsFree _ _ _ _ _ _ _ _ _ _ (by rw [g, hc, hq]; rfl) h5 (fun a len h6 => ?_) h4 nofun (.inr rfl)
        exfalso
        rw [g, hc, hio] at h6
        change (if t.reg .rax = 1 then _ else _) = _ at h6
        split at h6
        · rename_i h7
          have h8 := hin _ t.args h7
          rw [hc, hq] at h8
          cases h8
        · cases h6
      by_cases hl : Into (img.decl.qlabel q) ℓ
      · exact ⟨r, hr, .inl ⟨g, rfl, fun q' h4 => by cases hq.symm.trans h4; exact hl⟩, free r hr, fun _ => rfl⟩
      · exact ⟨0, Nat.two_pow_pos 64, .inr (.inl ⟨g, fun _ => rfl, q, hq, hl⟩), free 0 (Nat.two_pow_pos 64), fun h4 =>
          (hl (hv.answers _ _ _ _ _ _ _ rfl h1 hq h4)).elim⟩
  · have hq := hin (t.reg .rax) t'.args g1
    refine ⟨r, hr, .inr (.inr ⟨g1, rfl, g3, g4, fun hl => ?_⟩), ?_, fun _ => rfl⟩
    · have h5 := hv.sends k (t.reg .rax) r (t.args.getD 0 0) (t.args.getD 1 0) (t.args.getD 2 0) t.args [] t rfl h1
        (by rw [hio, g1]; rfl) hl
      exact Bool.false_ne_true (g2.symm.trans h5)
    · rw [← h.mapped]
      refine ho.readsOnly _ _ _ _ _ _ _ _ hq (hsame _ _ fun x h5 => ?_) ?_
      · rw [hc, hio, g1] at h5 ⊢
        have h6 : t'.args.getD 3 0 = t.args.getD 3 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, g4 3 nofun]
        have h7 : t'.args.getD 4 0 = t.args.getD 4 0 := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, g4 4 nofun]
        change some (t'.args.getD 3 0, t'.args.getD 4 0) = some x at h5
        rw [h6, h7] at h5
        exact h5
      · refine ho.blindAnswers _ _ _ _ _ _ _ _ _ (held_blind hp h.hist hc) hbl (by rw [hin _ _ g1]; rfl) g3.symm
          (fun j hj => (g4 j fun h5 => hj ⟨?_, ?_⟩).symm) hx
        · rw [hc, hio, g1]; rfl
        · rw [hc, hio, g1, h5]; rfl

theorem Calls.asks {n r r' : Nat} {args args' : List Nat} (h : Calls img ℓ Z n args r args' r') :
    args' = args ∨ n = 1 :=
  h.elim (fun h => .inl h.1) fun h => h.elim (fun h => .inl h.1) fun h => .inr h.1

/-- What the host maps at a call and at the one beside it is the same. -/
theorem Calls.host (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io) {n r r' : Nat}
    {args args' : List Nat} (a2 : Calls img ℓ Z n args r args' r') : os.maps n args' r' = os.maps n args r ∧
      ((os.unmaps n args' = none ∧ os.unmaps n args = none) ∨ (args' = args ∧ r' = r)) := by
  have hd := a2.same hio
  have io : c.io = blindContract.io := hc.trans hio
  constructor
  · rcases hd with ⟨b1, b2⟩ | b | b | b
    · rw [b1, b2]
    all_goals rw [ho.mapsAgree, ho.mapsAgree, io, b]; rfl
  · rcases hd with b | b | b | b
    · exact .inr b
    all_goals exact .inl (by rw [ho.unmapsAgree, ho.unmapsAgree, io, b]; exact ⟨rfl, rfl⟩)

/-- A send waits for no thread and stops none, whatever it sends. -/
theorem OsOk.asks_same (ho : OsOk c os) (io : c.io = blindContract.io) {n : Nat} {args args' : List Nat}
    (hd : args' = args ∨ n = 1) : os.awaits n args' = os.awaits n args ∧ os.stops n args' = os.stops n args := by
  rcases hd with b | b
  · rw [b]; exact ⟨rfl, rfl⟩
  · refine ⟨by rw [ho.awaitsAgree, ho.awaitsAgree, io, b]; rfl, ?_⟩
    have none' : ∀ a, os.stops n a = none := by
      intro a
      cases hs : os.stops n a with
      | none => rfl
      | some j =>
        have b1 := ((ho.stops _ _ _).mp hs).1
        rw [io, b] at b1
        cases b1
    rw [none', none']

/-- The host starts the same thread beside, where the two histories give the same start for the same call. -/
theorem OsOk.starts_same (ho : OsOk c os) (hs : c.spawnCall = 3) {n : Nat} {args args' : List Nat}
    (hd : args' = args ∨ n = 1) {h h' : HostHist} {sp : HostHist → Nat → List Nat → Option (Nat × Nat)}
    (hsp : ∀ a x, sp h' n a = some x → n = 3) (hold : sp h' n args = os.spawn h n args) :
    sp h' n args' = os.spawn h n args := by
  rcases hd with b1 | b
  · rw [b1, hold]
  · have b' : n ≠ 3 := by rw [b]; exact nofun
    have h1 : os.spawn h n args = none := by
      cases h2 : os.spawn h n args with
      | none => rfl
      | some x => exact (b' ((ho.spawns _ _ _ _ _ h2).1.trans hs)).elim
    rw [h1]
    cases h2 : sp h' n args' with
    | none => rfl
    | some x => exact (b' (hsp _ _ h2)).elim

/-- **The states behind a call and behind the one beside it** are beside each other. -/
theorem Mirror.called (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) {s s' : SState} (h : Mirror img ℓ hid Γ s s') {k r r' : Nat} {t t' : Thread}
    {ps : List Pending} (g2 : Twin hid Γ t t') (g4 : Alike hid (Γ t.rip) t t') (hk : (Γ t.rip).Holds t)
    (h3 : img.code t.rip = some .syscall) (hv : VeiledAt img ℓ hid Γ s (.call k (t.reg .rax) t.args r ps))
    (a2 : Calls img ℓ Z (t.reg .rax) t.args r t'.args r') (a4 : (Γ (t.rip + 1)).pub .rax = true → r' = r)
    {ans : HostHist → Nat → List Nat → Bytes → List (Nat × Nat) → Nat → List Pending → Prop}
    {sp : HostHist → Nat → List Nat → Option (Nat × Nat)}
    (hS : sp s'.hist (t.reg .rax) t'.args = os.spawn s.hist (t.reg .rax) t.args) :
    Mirror img ℓ hid Γ (callState os hw s k t r []) (callState { os with answer := ans, spawn := sp } hw s' k t' r' [])
      := by
  have e0 : t'.reg .rax = t.reg .rax := (Twin.args V g4 hk h3).1.symm
  have hd := a2.same hio
  have io : c.io = blindContract.io := hc.trans hio
  obtain ⟨hM, hU⟩ := a2.host ho hio hc
  obtain ⟨-, hT⟩ := ho.asks_same io a2.asks
  have hB : ∀ b, Twin hid Γ (calledThread os hw t r b) (calledThread os hw t' r' b) := by
    intro b
    have hb : List.Forall₂ (SamePending hid) (calledThread os hw t r b).buf (calledThread os hw t' r' b).buf := by
      show List.Forall₂ _ (if b = true then [] else t.buf ++ []) (if b = true then [] else t'.buf ++ [])
      split
      · exact .nil
      · rw [List.append_nil, List.append_nil]; exact g2.buf
    have keep : ∀ n a f g q, os.callRegs n a f g q = f q := fun n a f g q => ho.keepsRegs _ _ _ _ _ (by rw [io]; rfl)
    refine ⟨congrArg (· + 1) g2.rip, ?_, rfl, g2.entry, hb, fun _ => ?_⟩
    · show os.exits _ = os.exits _
      rw [e0]
    · refine Twin.behind V g4 hk h3 (fun q b1 b2 b3 b4 => .inl ?_) (fun b1 => ?_) (fun b1 => ?_) ?_ ?_ rfl rfl
        (ho.keepsFlags _ _ _ _ (by rw [io]; rfl)) (ho.keepsFlags _ _ _ _ (by rw [io]; rfl)) hb
      · simp only [calledThread, Thread.next, Thread.set, if_neg b1, if_neg b3, if_neg b4, keep, and_self]
      · show word r = word r'
        rw [a4 b1]
      · show word (os.callRegs _ _ _ _ _) = word (os.callRegs _ _ _ _ _)
        rw [keep, keep, g4.reg _ b1]
      · show word (hw.retAddr (t.rip + 1)) = word (hw.retAddr (t'.rip + 1))
        rw [g2.rip]
      · intro b
        show word (hw.rflags t.flags) = word (hw.rflags t'.flags)
        rw [g4.flags b]
  refine h.behind (hw := hw) (k := k) (r := r) (r' := r') g2 e0 (fun m => ?_) hM ?_ hS hT ?_ hB ?_
  · unfold mappedAt
    rw [hM]
    rcases hU with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [b1, b2]; rfl
    · rw [b1, b2]
  · unfold drainsAt
    rw [hM]
    rcases hU with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [b1, b2]; rfl
    · rw [b1, b2]
  · intro e q b
    obtain ⟨b1, b2, -⟩ := ho.spawns _ _ _ _ _ b
    have b1 := b1.trans hs
    obtain ⟨b3, b4⟩ := hv.starts _ _ _ _ _ rfl (by rw [hio, b1]; rfl)
    rcases hd with ⟨b5, -⟩ | b9 | b9 | b9
    · subst b2
      exact ⟨b5, b3, b4⟩
    all_goals rw [b1] at b9; cases b9
  · rcases a2 with ⟨b1, b2, -⟩ | ⟨b1, b2, q, b3, b4⟩ | ⟨b1, b2, b3, b4, -⟩
    · rw [b1, b2]; exact .inl rfl
    · exact .inr (.inr ⟨by rw [b1], q, by rw [b1]; exact b3, b4⟩)
    · refine .inl ?_
      rw [hio, b1]
      show (k, 1, _, 0, _) = (k, 1, _, 0, _)
      congr 3
      refine List.ext_getElem? fun j => ?_
      rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
      by_cases b5 : j = 2
      · subst b5; rfl
      · rw [b4 j b5]

/-- **The thread beside may take the call**, whatever answer the host has for it. -/
theorem Mirror.callable (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    {s s' u : SState} (h : Mirror img ℓ hid Γ s s') {k r r' : Nat} {t t' : Thread}
    {ps : List Pending} (h1 : s.threads k = some t) (g1 : s'.threads k = some t') (g2 : Twin hid Γ t t')
    (g4 : Alike hid (Γ t.rip) t t') (hk : (Γ t.rip).Holds t)
    (hx : SStep img.code os hw s (.call k (t.reg .rax) t.args r ps) u)
    (hd : t'.args = t.args ∨ t.reg .rax = 1) (hr : (os.spawn s.hist (t.reg .rax) t.args).isSome = true → r' = r)
    {ans : HostHist → Nat → List Nat → Bytes → List (Nat × Nat) → Nat → List Pending → Prop}
    {sp : HostHist → Nat → List Nat → Option (Nat × Nat)}
    (hS : sp s'.hist (t.reg .rax) t'.args = os.spawn s.hist (t.reg .rax) t.args) (a1 : r' < 2 ^ 64)
    (a3 : ans s'.hist (t.reg .rax) t'.args (t'.view s'.mem) s'.mapped r' []) :
    SStep img.code { os with answer := ans, spawn := sp } hw s' (.call k (t.reg .rax) t'.args r' [])
      (callState { os with answer := ans, spawn := sp } hw s' k t' r' []) := by
  generalize hn : t.reg .rax = n at hx
  generalize ha : t.args = a at hx
  cases hx with
  | @call _ _ t₀ _ h1' h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    cases Option.some.inj (h1.symm.trans h1')
    have e0 : t'.reg .rax = t.reg .rax := (Twin.args V g4 hk h3).1.symm
    obtain ⟨hW, hT⟩ := ho.asks_same (hc.trans hio) hd
    rw [← e0]
    refine .call g1 (g2.done ▸ h2) (g2.rip ▸ h3) ?_ ?_ (fun n a => ?_) ?_ a1 nofun (e0.symm ▸ a3) (h.stopping ▸ h11) ?_
    · rw [e0]
      exact fun b => h4 (hT ▸ b)
    · intro b
      change (sp s'.hist (t'.reg .rax) t'.args).isSome = true at b
      rw [e0, hS] at b
      obtain ⟨b1, b2⟩ := h5 b
      have b3 := g2.buf
      rw [b1] at b3
      refine ⟨List.forall₂_nil_left_iff.mp b3, fun j b4 b5 => ?_⟩
      have b6 := b2 j (h.threads.isNone j ▸ b4) fun j' b => h.threads.isSome j' ▸ b5 j' b
      rw [hr b]
      exact b6
    · rw [← g2.buf.length_eq]; exact h6 n a
    · intro b
      rw [e0] at b ⊢
      obtain ⟨b1, b2⟩ := h7 ((Os.blocks_same ho hio hc _ _ _).trans b)
      exact ⟨g2.blocked ▸ b1, h.offer ▸ b2⟩
    · intro j b
      rw [e0] at b
      have b1 := h12 j (hW ▸ b)
      have b2 := h.threads j
      revert b1 b2
      cases s.threads j <;> cases s'.threads j <;> intro b1 b2
      · rfl
      · cases b2
      · cases b2
      · cases b2 with
        | some b2 => exact b2.done.symm.trans b1

/-- **A system call is taken beside.** -/
theorem Mirror.call (V : Veil img hid Γ) (ho : OsOk c os) (hio : img.io = blindContract.io) (hc : c.io = img.io)
    (hs : c.spawnCall = 3) {s s' u : SState} (h : Mirror img ℓ hid Γ s s') (hkn : Known Γ s) {k n r : Nat}
    {args : List Nat} {ps : List Pending} {first : HostHist} (hp : s.hist <+: first)
    (hv : VeiledAt img ℓ hid Γ s (.call k n args r ps)) (hx : SStep img.code os hw s (.call k n args r ps) u) :
    ∃ e' v, SStep img.code (holding img os ℓ first) hw s' e' v ∧ Beside img ℓ Z hid (.call k n args r ps) e' ∧
      Mirror img ℓ hid Γ u v := by
  have hx₀ := hx
  cases hx with
  | @call _ _ t _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    obtain ⟨t', g1, g2, g3, g4⟩ := h.runs h1 h2
    have hk := hkn _ _ h1 h2
    obtain ⟨rfl, r', a1, a2, a3, a4⟩ := answer_beside (Z := Z) V ho hio hc h hp h1 h3 hk g4 h8 hv h10
    have io : c.io = blindContract.io := hc.trans hio
    have hS := ho.starts_same hs a2.asks (sp := (holding img os ℓ first).spawn) (h := s.hist) (h' := s'.hist)
      (fun a x b => (ho.spawns _ _ _ x.1 x.2 b).1.trans hs)
      (ho.blindSpawns _ _ _ _ (held_blind hp h.hist hc) (by rw [io]; rfl)).symm
    have hr : (os.spawn s.hist (t.reg .rax) t.args).isSome = true → r' = r := fun b => by
      obtain ⟨x, b⟩ := Option.isSome_iff_exists.mp b
      have b1 := (ho.spawns _ _ _ x.1 x.2 b).1.trans hs
      rcases a2.same hio with ⟨-, b2⟩ | b2 | b2 | b2
      · exact b2
      all_goals rw [b1] at b2; cases b2
    exact ⟨_, _, h.callable V ho hio hc h1 g1 g2 g4 hk hx₀ a2.asks hr (ans := (holding img os ℓ first).answer) hS a1 a3,
      .call k a2, h.called V ho hio hc hs g2 g4 hk h3 hv a2 a4 hS⟩

end Gabbro.Core.S
