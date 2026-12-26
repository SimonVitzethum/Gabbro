module

public import Core.Lang.M0a.Proofs.Image.Run.Exec

/-
  A system call of the thread, whatever the host answers: it is the deed of a line, and what it exchanges is what the
  line does.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {X : List Shown} {N : List (Nat × Nat)} {l₀ : List (Option Deed)} {r : Nat}

/-- The generic contract maps the room asked for exactly where the image takes the answer. -/
theorem Hosted.maps_two (H : Hosted img os hw) (args : List Nat) (r : Nat) :
    (Fits r (args.getD 0 0) → os.maps 2 args r = some (r, args.getD 0 0)) ∧
      (¬ Fits r (args.getD 0 0) → os.maps 2 args r = none) := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.mapsAgree, hio]
  exact ⟨fun h => if_pos ⟨.inl rfl, h.2.1, h.1, h.2.2⟩, fun h => if_neg fun h' => h ⟨h'.2.2.1, h'.2.1, h'.2.2.2⟩⟩

theorem Hosted.maps_other (H : Hosted img os hw) {n : Nat} (h2 : n ≠ 2) (h5 : n ≠ 5) (args : List Nat) (r : Nat) :
    os.maps n args r = none := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.mapsAgree, hio]
  exact if_neg fun h => h.1.elim h2 fun h => h5 h.1

theorem Hosted.unmaps_ten (H : Hosted img os hw) (args : List Nat) :
    os.unmaps 10 args = some (args.getD 0 0, args.getD 1 0) := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.unmapsAgree, hio]
  rfl

theorem Hosted.unmaps_other (H : Hosted img os hw) {n : Nat} (h : n ≠ 10) (args : List Nat) :
    os.unmaps n args = none := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.unmapsAgree, hio]
  exact if_neg h

theorem Hosted.exits (H : Hosted img os hw) (n : Nat) : os.exits n = true ↔ n = 4 := by
  obtain ⟨c, hc, _, _, he⟩ := H.keeps
  rw [hc.exits, he]

theorem Hosted.not_exits (H : Hosted img os hw) {n : Nat} (h : n ≠ 4) : os.exits n = false :=
  Bool.eq_false_iff.mpr fun he => h ((H.exits n).mp he)

/-- The host stores nothing into the memory of the program. -/
theorem Hosted.stores (H : Hosted img os hw) {hist n args view mapped r ps} (h : os.answer hist n args view mapped r
    ps) :
    ps = [] := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
  obtain ⟨a, len, h1, _⟩ := (hc.stores _ _ _ _ _ _ _ h p hp).2.2
  rw [hio] at h1
  cases h1

/-- Call `0` waits. -/
theorem Hosted.blocks_zero (H : Hosted img os hw) (h0 : t.reg .rax = 0) : os.blocks (t.reg .rax) t.args = true := by
  obtain ⟨c, hk, hio, _⟩ := H.keeps
  rw [hk.blocksAgree, hio]
  exact beq_iff_eq.mpr h0

/-- What a call of a thread of context `0` exchanges. -/
theorem shown_call (H : Host I img os hw) (h : Alive I T u d t s) {n : Nat} (h8 : n ≠ 8) (args : List Nat) (r : Nat) :
    shownBy img (s, .call 0 n args r []) =
      match S.genericContract.io.output n args, S.genericContract.io.input n args with
      | some (ch, q, v), _ => some (0, true, ch, q, v, S.sentBytes img s 0 n args)
      | none, some q => some (0, false, 0, q, S.word r, [])
      | none, none => none := by
  have h1 : (s.threads 0).bind (fun t => img.decl.ctxOf t.entry) = some 0 := by
    rw [h.zero]
    show img.decl.ctxOf t.entry = some 0
    rw [h.entry, H.ctx]
  have h2 : ¬ (img.io.stops n = true ∧ args.getD 0 0 ≠ 0 ∧ args.getD 0 0 ∉ s.stopping.map Prod.fst ∧
      (s.threads (args.getD 0 0)).map S.Thread.done = some false) := fun h => by
    have h := h.1
    rw [H.io] at h
    exact h8 ((decide_eq_true_iff (p := n = 8)).mp h)
  simp only [shownBy, h1]
  rw [if_neg h2, H.io]
  rfl

theorem call_mark (H : Host I img os hw) (h : Alive I T u d t s) {n : Nat} {args : List Nat} {ps : List S.Pending}
    (hc : I.code t.rip = some (.syscall, none)) : markBy img 0 (s, .call 0 n args r ps) = none := by
  refine (op_mark H h (r := t.rip) rfl rfl ?_ hc).trans rfl
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  cases img.ann t.rip <;> rfl

theorem miss_mark (H : Host I img os hw) (h : Alive I T u d t s) (hc : I.code t.rip = some (.syscall, none)) :
    markBy img 0 (s, .miss 0) = none := by
  refine (op_mark H h (r := t.rip) rfl rfl ?_ hc).trans rfl
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  cases img.ann t.rip <;> rfl

theorem intr_mark (H : Host I img os hw) (h : Alive I T u d t s) (hc : I.code t.rip = some (.syscall, none)) :
    markBy img 0 (s, .intr 0) = none := by
  refine (op_mark H h (r := t.rip) rfl rfl ?_ hc).trans rfl
  show (s.threads 0).bind (fun t => (img.ann t.rip).map fun o => o.read t) = _
  rw [h.zero]
  show (img.ann t.rip).map _ = _
  cases img.ann t.rip <;> rfl

theorem wait_mark : markBy img 0 (s, .wait 0) = none := by
  rw [markBy]
  exact ite_self _

/-- The machine after an answered call. -/
theorem Alive.called (H : Host I img os hw) (h : Alive I T u d t s) (h3 : t.reg .rax ≠ 3) (h8 : t.reg .rax ≠ 8)
    {d' : Due} (hk : Mapped I v d' (mappedAfter os t r s.mapped))
    (hl : os.exits (t.reg .rax) = false → ∀ c e, Leads I T v d' { (ptOf t s).answer r c e with
      view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped })
    (ho : os.exits (t.reg .rax) = true → v.over = true ∧ ∀ b n, d' ≠ .room b n) :
    Alive I T v d' (answered os hw t r) (S.callState os hw s 0 t r []) := by
  obtain ⟨e1, e2, e3, _⟩ := call_state H.toHosted (s := s) (k := 0) (r := r) h3 h8
  obtain ⟨c, e, e5⟩ := call_pt H.toHosted (s := s) (k := 0) (r := r) h3 h8 h.small
  refine ⟨e1.trans (funext fun j => ?_), h.entry, nofun, e2.trans h.still, ?_, by rw [e3]; exact hk,
    fun hd => by rw [e5]; exact hl hd c e, fun h => (ho h).1, fun h => (ho h).2⟩
  · rw [h.only]
    show (if j = 0 then some (answered os hw t r) else if j = 0 then some t else none) = _
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · have : (answered os hw t r).reg = ((ptOf t s).answer r c e).reg := congrArg Pt.reg e5
    rw [this]
    exact answer_small h.small r c e

/-- A call that maps nothing and takes nothing away. -/
theorem plain_call (H : Host I img os hw) (h2 : t.reg .rax ≠ 2) (h5 : t.reg .rax ≠ 5) (h10 : t.reg .rax ≠ 10)
    (m : S.Bytes) (mp : List (Nat × Nat)) : viewAfter os t r m = m ∧ mappedAfter os t r mp = mp := by
  rw [viewAfter, mappedAfter, H.maps_other h2 h5, H.unmaps_other h10]
  exact ⟨rfl, rfl⟩

/-- An answered call is the deed of a line, and no other is made. -/
theorem Alive.calls (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hp : PastFrom l₀ o d u X N)
    (hd : t.done = false) (hi : img.code t.rip = some .syscall) (hr : r < 2 ^ 64) {ps : List S.Pending}
    (ha : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r ps) :
    markBy img 0 (s, .call 0 (t.reg .rax) t.args r ps) = none ∧ OnwardFrom l₀ I T o (S.callState os hw s 0 t r ps)
      (X ++ (shownBy img (s, .call 0 (t.reg .rax) t.args r ps)).toList) N := by
  have hps := H.stores ha
  subst hps
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hp := hp.quiets hq
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | @map _ n hc hx hn hn0 hnm hy hz =>
    have hx : t.reg .rax = 2 := hx
    have hn : t.reg .rdi = 8 * n := hn
    refine ⟨call_mark H h hc, ?_⟩
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = none := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      rfl
    have hsz : t.args.getD 0 0 = 8 * n := hn
    have hum : os.unmaps (t.reg .rax) t.args = none := H.unmaps_other (by rw [hx]; exact nofun) _
    have hex : os.exits (t.reg .rax) = false := H.not_exits (by rw [hx]; exact nofun)
    rw [hsh, append_none]
    by_cases hf : Fits r (8 * n)
    · obtain ⟨b, rfl⟩ := fits_word hf
      have hm : os.maps (t.reg .rax) t.args (8 * b) = some (8 * b, 8 * n) := by
        rw [hx, (H.maps_two t.args (8 * b)).1 (by rw [hsz]; exact hf), hsz]
      have hM := fits_maps.mp hf
      have hv : viewAfter os t (8 * b) (t.view s.mem) = S.zeroed (t.view s.mem) (8 * b) (8 * n) := by
        rw [viewAfter, hm]
      have hmp : mappedAfter os t (8 * b) s.mapped = (8 * b, 8 * n) :: s.mapped := by rw [mappedAfter, hm]
      have hoff : ∀ q ∈ s.mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b := fun q hq => by
        obtain ⟨c, hc, hio, _⟩ := H.keeps
        refine (hc.disjointMaps _ _ _ _ _ _ _ _ _ q.1 q.2 ha hm hq).resolve_left fun hfx => ?_
        rw [hc.fixedAgree, hio, hx] at hfx
        cases hfx
      obtain ⟨w, hs, _⟩ := hy b 0 0 hM hoff
      refine ⟨w, .room b n, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he), ?_⟩
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h0 => ?_, nofun⟩
        · rw [hs.rooms_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · refine ⟨hn0, hM.2.2, List.mem_cons_self, fun h0 hb => ?_⟩
            obtain ⟨l, h6, h7⟩ := hk.own h0
            have hb : b = ownWord := hb
            rcases hoff _ h7 with h8 | h8
            · rw [hb] at h8
              exact absurd h8 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.succ_pos 7) hn0)))
            · rw [hb] at h8
              exact absurd h8 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le
                (Nat.mul_pos (Nat.succ_pos 7) (Nat.pos_of_ne_zero h0)) h6)))
          · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
            exact ⟨h6, h7, List.mem_cons_of_mem _ h8, h9⟩
        · obtain ⟨l, h6, h7⟩ := hk.own h0
          exact ⟨l, h6, List.mem_cons_of_mem _ h7⟩
      · obtain ⟨w', hs', hl⟩ := hy b c e hM hoff
        have : w' = w := by cases hs; cases hs'; rfl
        rw [hv, hmp, ← this]
        exact hl
      · obtain ⟨x, h6, rfl⟩ := hp
        exact ⟨_, h6, w, hs, .refl⟩
    · obtain ⟨w, hs, hl⟩ := hz
      have hm : os.maps (t.reg .rax) t.args r = none := by
        rw [hx]
        exact (H.maps_two t.args r).2 (by rw [hsz]; exact hf)
      have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
      have hmp : mappedAfter os t r s.mapped = s.mapped := by rw [mappedAfter, hm, hum]; rfl
      have hq' : mapWords < n ∨ ¬ mapWords < n := Classical.em _
      refine ⟨w, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he), ?_⟩
      · rw [hmp]
        exact hk.same hs.rooms_eq
      · rw [hv, hmp]
        exact hl r c e hr fun b hb hM => hf (hb ▸ fits_maps.mpr hM)
      · obtain ⟨x, h6, rfl⟩ := hp
        have h7 := h6.deed hs
        rw [show (Deed.shown (some (.noRoom n))).toList = [] from rfl, List.append_nil,
          show (Deed.mark (some (.noRoom n))).toList = [] from rfl, List.append_nil] at h7
        exact ⟨w, h7, rfl⟩
  | @unmap _ b n hc hx hb hn hy hz =>
    have hx : t.reg .rax = 10 := hx
    have hb : t.reg .rdi = 8 * b := hb
    have hn : t.reg .rsi = 8 * n := hn
    refine ⟨call_mark H h hc, ?_⟩
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = none := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      rfl
    have hex : os.exits (t.reg .rax) = false := H.not_exits (by rw [hx]; exact nofun)
    have hm : os.maps (t.reg .rax) t.args r = none := H.maps_other (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) _ _
    have hum : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by
      rw [hx, H.unmaps_ten, ← hb, ← hn]
      rfl
    have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
    have hpv : PastFrom l₀ o .no v X N := hp
    rw [hsh, append_none]
    by_cases h0 : r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false
    · have hmp : mappedAfter os t r s.mapped = s.mapped.erase (8 * b, 8 * n) := by
        rw [mappedAfter, hm, hum]
        show Option.elim (Option.filter _ (some _)) _ _ = _
        rw [Option.filter_some, if_pos ((decide_eq_true_iff (p := r = 0 ∧ _)).mpr h0)]
        rfl
      have hg := hk.gone b n rfl
      refine ⟨v, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he), hpv⟩
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h1 => ?_, nofun⟩
        · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
          refine ⟨h6, h7, (List.mem_erase_of_ne fun he => hg.2 q hq ?_).mpr h8, h9⟩
          exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he))
            (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd he))
        · obtain ⟨l, h6, h7⟩ := hk.own h1
          refine ⟨l, h6, (List.mem_erase_of_ne fun he => hg.1 h1 ?_).mpr h7⟩
          exact (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he)).symm
      · rw [hv, hmp, h0.1]
        exact hz c e
    · have hmp : mappedAfter os t r s.mapped = s.mapped := by
        rw [mappedAfter, hm, hum]
        show Option.elim (Option.filter _ (some _)) _ _ = _
        rw [Option.filter_some, if_neg fun h => h0 ((decide_eq_true_iff (p := r = 0 ∧ _)).mp h)]
        rfl
      refine ⟨v, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
        (fun he => by rw [hex] at he; cases he), hpv⟩
      · rw [hmp]
        exact hk.due nofun
      · rw [hv, hmp]
        exact hy r c e hr
  | @send w _ c x hc hx h1 h2 h3 h10 h8 hs hl =>
    have hx : t.reg .rax = 1 := hx
    refine ⟨call_mark H h hc, ?_⟩
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = Deed.shown (some (.send c x)) := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      show some (0, true, t.reg .rdi, t.reg .rsi, t.reg .rdx, S.sentBytes img s 0 1 t.args) = _
      have : S.sentBytes img s 0 1 t.args = [] := by
        rw [S.sentBytes, h.zero, H.io]
        show (List.range (t.reg .r8)).map _ = _
        rw [show t.reg .r8 = 0 from h8]
        rfl
      rw [this, show t.reg .rdi = c from h1, show t.reg .rsi = c from h2, show t.reg .rdx = x from h3]
      rfl
    rw [hsh]
    refine ⟨w, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he), ?_⟩
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl r c e hr
    · obtain ⟨y, h6, rfl⟩ := hp
      have h7 := h6.deed hs
      rw [show (Deed.mark (some (.send c x))).toList = [] from rfl, List.append_nil] at h7
      exact ⟨w, h7, rfl⟩
  | @look _ q hc hx h1 h3 hy _ =>
    have hx : t.reg .rax = 9 := hx
    refine ⟨call_mark H h hc, ?_⟩
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = Deed.shown (some (.look q (some r))) := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      have h4 : S.genericContract.io.input 9 t.args = some (t.reg .rdi) :=
        if_pos ⟨rfl, by show t.reg .rdx ≠ 0; rw [show t.reg .rdx = 1 from h3]; exact nofun⟩
      rw [h4]
      show some (0, false, 0, t.reg .rdi, S.word r, []) = _
      rw [word_small hr, show t.reg .rdi = q from h1]
      rfl
    rw [hsh]
    refine ⟨w, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he), ?_⟩
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
    · obtain ⟨y, h6, rfl⟩ := hp
      have h7 := h6.deed hs
      rw [show (Deed.mark (some (.look q (some r)))).toList = [] from rfl, List.append_nil] at h7
      exact ⟨w, h7, rfl⟩
  | @wait _ q hc _ hx h1 hy _ =>
    have hx : t.reg .rax = 0 := hx
    refine ⟨call_mark H h hc, ?_⟩
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    obtain ⟨w, hs, hl⟩ := hy r hr
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = Deed.shown (some (.look q (some r))) := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      show some (0, false, 0, t.reg .rdi, S.word r, []) = _
      rw [word_small hr, show t.reg .rdi = q from h1]
      rfl
    rw [hsh]
    refine ⟨w, .no, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun _ c e => ?_)
      (fun he => by rw [H.not_exits (by rw [hx]; exact nofun)] at he; cases he), ?_⟩
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [hv, hmp]
      exact hl c e
    · obtain ⟨y, h6, rfl⟩ := hp
      have h7 := h6.deed hs
      rw [show (Deed.mark (some (.look q (some r)))).toList = [] from rfl, List.append_nil] at h7
      exact ⟨w, h7, rfl⟩
  | @exit w _ _ hc hx hdue _ hs hov =>
    have hx : t.reg .rax = 4 := hx
    refine ⟨call_mark H h hc, ?_⟩
    obtain ⟨hv, hmp⟩ := plain_call (r := r) H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) (t.view s.mem) s.mapped
    have hsh : shownBy img (s, .call 0 (t.reg .rax) t.args r []) = none := by
      rw [shown_call H h (by rw [hx]; exact nofun), hx]
      rfl
    rw [hsh, append_none]
    refine ⟨w, d, _, h.called H (by rw [hx]; exact nofun) (by rw [hx]; exact nofun) ?_ (fun he => ?_)
      (fun _ => ⟨hov, fun b n he => by rw [he] at hdue; exact hdue.elim nofun fun h => nomatch h.1⟩), ?_⟩
    · rw [hmp]
      exact hk.same hs.rooms_eq
    · rw [(H.exits _).mpr hx] at he
      cases he
    · exact hp.quiets (.single ⟨none, hs, trivial⟩)

/-- A look that finds nothing. -/
theorem Alive.misses (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hp : PastFrom l₀ o d u X N)
    (hd : t.done = false) (hi : img.code t.rip = some .syscall) (hlk : os.looks (t.reg .rax) t.args = true)
    {s' : S.SState} {c e : Nat} (h1 : s'.threads = fun j => if j = 0 then
      some ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next else s.threads j)
    (h2 : s'.mem = s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    markBy img 0 (s, .miss 0) = none ∧ OnwardFrom l₀ I T o s' X N := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hp := hp.quiets hq
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  have h9 : t.reg .rax = 9 := by
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    rw [(hc.looksAgree _ _).1, hio] at hlk
    exact ((decide_eq_true_iff (p := t.reg .rax = 9 ∧ _)).mp hlk).1
  have other : ∀ {n : Nat}, (ptOf t s).reg .rax = n → n = 9 := fun hx => (show t.reg .rax = _ from hx) ▸ h9
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | map _ hx | unmap _ hx | send _ hx | wait _ _ hx | exit _ hx => exact absurd (other hx) nofun
  | @look _ q hc _ _ _ _ hz =>
    refine ⟨miss_mark H h hc, ?_⟩
    obtain ⟨w, hs, hl⟩ := hz
    refine ⟨w, .no, ((((t.set .rax 0).set .rdx 0).set .rcx c).set .r11 e).next,
      ⟨h1.trans (funext fun j => ?_), h.entry, h.awake, h4.trans h.still, ?_, ?_, fun _ => ?_, ?_, fun h => ?_⟩, ?_⟩
    · rw [h.only]
      show (if j = 0 then some _ else if j = 0 then some t else none) = if j = 0 then some _ else none
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0]
      · rw [if_neg h0, if_neg h0, if_neg h0]
    · have h0 : ∀ g, (ptOf t s).reg g < 2 ^ 64 := h.small
      exact set_small (set_small (set_small (set_small h0 .rax 0) .rdx 0) .rcx c) .r11 e
    · rw [h3]
      exact hk.same hs.rooms_eq
    · rw [ptOf, h2, h3]
      exact hl c e
    · intro h
      rw [show t.done = true from h] at hd
      cases hd
    · exact fun _ _ => nofun
    · obtain ⟨y, h6, rfl⟩ := hp
      have h7 := h6.deed hs
      rw [show (Deed.shown (some (.look q none))).toList = [] from rfl, List.append_nil,
        show (Deed.mark (some (.look q none))).toList = [] from rfl, List.append_nil] at h7
      exact ⟨w, h7, rfl⟩

/-- The host waits only where the lines do. -/
theorem Alive.waiting (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false)
    (hi : img.code t.rip = some .syscall) (hb : os.blocks (t.reg .rax) t.args = true) :
    ∃ v v' q, d = .no ∧ Quiets u v ∧ I.waits ∧ I.code t.rip = some (.syscall, none) ∧ t.reg .rdi = q ∧
      v.Step (some (.look q none)) v' ∧
      ∀ c e, Leads I T v' .no ((ptOf t s).answer (2 ^ 64 - 4) c e) := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  have h0 : t.reg .rax = 0 := by
    obtain ⟨c, hc, hio, _⟩ := H.keeps
    rw [hc.blocksAgree, hio] at hb
    exact beq_iff_eq.mp hb
  have other : ∀ {n : Nat}, (ptOf t s).reg .rax = n → n = 0 := fun hx => (show t.reg .rax = _ from hx) ▸ h0
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | map _ hx | unmap _ hx | send _ hx | look _ hx | exit _ hx => exact absurd (other hx) nofun
  | wait hc hw _ hr _ hz =>
    obtain ⟨w, hs, hl⟩ := hz
    exact ⟨v, w, _, rfl, hq, hw, hc, hr, hs, hl⟩

/-- A signal ends the wait: the lines find no answer. -/
theorem Alive.signalled (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s)
    (hp : PastFrom l₀ o d u X N) (hd : t.done = false) (hi : img.code t.rip = some .syscall)
    (hb : os.blocks (t.reg .rax) t.args = true) {s' : S.SState} {c e : Nat}
    (h1 : s'.threads = fun j => if j = 0 then
      some { (((t.set .rax (2 ^ 64 - 4)).set .rcx c).set .r11 e).next with blocked := false } else s.threads j)
    (h2 : s'.mem = s.mem) (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    markBy img 0 (s, .intr 0) = none ∧ OnwardFrom l₀ I T o s' X N := by
  obtain ⟨v, w, q, rfl, hq, _, hc, _, hs, hl⟩ := h.waiting R H hd hi hb
  refine ⟨intr_mark H h hc, ?_⟩
  have hk := h.kept.same (quiets_rooms hq)
  refine ⟨w, .no, { (((t.set .rax (2 ^ 64 - 4)).set .rcx c).set .r11 e).next with blocked := false },
    ⟨h1.trans (funext fun j => ?_), h.entry, nofun, h4.trans h.still, ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => nofun⟩, ?_⟩
  · rw [h.only]
    show (if j = 0 then some _ else if j = 0 then some t else none) = if j = 0 then some _ else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · exact answer_small (p := ptOf t s) h.small (2 ^ 64 - 4) c e
  · rw [h3]
    exact hk.same hs.rooms_eq
  · rw [ptOf, h2, h3]
    exact hl c e
  · intro h
    rw [show t.done = true from h] at hd
    cases hd
  · obtain ⟨y, h6, rfl⟩ := hp.quiets hq
    have h7 := h6.deed hs
    rw [show (Deed.shown (some (.look q none))).toList = [] from rfl, List.append_nil,
      show (Deed.mark (some (.look q none))).toList = [] from rfl, List.append_nil] at h7
    exact ⟨w, h7, rfl⟩

end Gabbro.Core.Lang.M0a.OnS
