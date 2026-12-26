module

public import Core.Lang.M0a.Proofs.Image.Live.Ways
public import Core.Lang.M0a.Proofs.Image.Legs.Seen

/-
  One step of the thread along a finite way: it advances, it looks for an answer, or it stands where the way goes on.
  And there is always such a step.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T' : Mid → Due → Pt → Prop} {u v : Mid} {d d' : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {r : Nat}

/-- A thread on a way whose every end is the end of the program. -/
abbrev Bound (I : Img) := Alive I (Nowhere)

/-- The machine is where the way `T'` goes on. -/
def At (I : Img) (T' : Mid → Due → Pt → Prop) (s : S.SState) : Prop :=
  ∃ u d t, Bound I u d t s ∧ t.done = false ∧ T' u d (ptOf t s)

/-- An instruction, and what holds after it. -/
theorem Alive.goes (h : Bound I u d t s) (hf : hw.freeTold = fun _ _ => false) (hd : t.done = false) {n : Nat}
    {i : S.SInstr} {m' : S.Bytes} (he : S.Exec hw n s.mem t i t' m') (hi : simple i = true)
    (h1 : s'.threads = fun j => if j = 0 then some t' else s.threads j) (h2 : s'.mem = m') (h3 : s'.mapped = s.mapped)
    (h4 : s'.stopping = s.stopping) (hk : Mapped I v d' s.mapped) (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p)
    (hl : ∀ fr, T' v d' ((ptOf t s).after fr i)) : At I T' s' := by
  obtain ⟨e1, e2, _, _, fr, e5⟩ := exec_pt (mp := s.mapped) hf he hi
  have hp : ptOf t' s' = (ptOf t s).after fr i := by rw [ptOf, h2, h3, e1]; exact e5
  exact ⟨v, d', t', h.exec hf hd he hi h1 h2 h3 h4 hk fun fr => hT _ _ _ (hl fr), e2.trans hd, by rw [hp]; exact hl fr⟩

/-- An answered call that does not end the thread, and what holds after it. -/
theorem Alive.answered (H : Host I img os hw) (h : Bound I u d t s) (h3 : t.reg .rax ≠ 3) (h4 : t.reg .rax ≠ 4)
    (h8 : t.reg .rax ≠ 8) (hk : Mapped I v d' (mappedAfter os t r s.mapped))
    (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p)
    (hl : ∀ c e, T' v d' { (ptOf t s).answer r c e with
      view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped }) :
    At I T' (S.callState os hw s 0 t r []) := by
  have hex := H.not_exits h4
  obtain ⟨c, e, e5⟩ := call_pt H.toHosted (s := s) (k := 0) (r := r) h3 h8 h.small
  exact ⟨v, d', _, h.called H h3 h8 hk (fun _ c e => hT _ _ _ (hl c e)) (fun he => by rw [hex] at he; cases he), hex,
    by rw [e5]; exact hl c e⟩

/-- The thread sends, takes an answer or ends. -/
def Speaks (img : S.SImage) (os : S.Os) (e : S.SEv) : Prop :=
  ∃ n args r ps, e = .call 0 n args r ps ∧
    ((img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨ os.exits n = true)

/-- An instruction of the thread goes along its way. -/
theorem Alive.goes_on (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    (ht : Takes I T' u d (ptOf t s)) (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p) {i : S.SInstr}
    (hi : img.code t.rip = some i) {n : Nat} {m' : S.Bytes} (he : S.Exec hw n s.mem t i t' m')
    (h1 : s'.threads = fun j => if j = 0 then some t' else s.threads j) (h2 : s'.mem = m') (h3 : s'.mapped = s.mapped)
    (h4 : s'.stopping = s.stopping) : At I T' s' := by
  have hk := h.kept
  have hcode : ∀ {i' m}, I.code (ptOf t s).rip = some (i', m) → i' = i := fun {i' m} hc => by
    rw [H.code, show I.code t.rip = some (i', m) from hc] at hi
    exact Option.some.inj hi
  have call : ∀ {m}, I.code (ptOf t s).rip = some (.syscall, m) → False := fun hc => by
    obtain rfl := hcode hc
    cases he
  have go : ∀ {i' m v d'}, I.code (ptOf t s).rip = some (i', m) → simple i' = true → Mapped I v d' s.mapped →
      (∀ fr, T' v d' ((ptOf t s).after fr i')) → At I T' s' := fun hc hs hk hl => by
    obtain rfl := hcode hc
    exact h.goes H.told hd he hs h1 h2 h3 h4 hk hT hl
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs _ hl => exact go hc hs hk hl
  | held hc _ hs hl => exact go hc rfl (hk.same hs.rooms_eq) fun _ => hl
  | @drop w _ _ _ _ b n hc _ hs _ hin hoff hl =>
    have hbn := hk.rooms _ hin
    refine go hc rfl ⟨fun c hc => hk.rooms c ?_, hk.own, fun b' n' he => ?_⟩ fun _ => hl
    · have hrooms : w.rooms = u.rooms.erase (b, n) := hs.rooms_eq
      exact List.mem_of_mem_erase (hrooms ▸ hc)
    · cases he
      refine ⟨hbn.2.2.2, fun c hc he => ?_⟩
      have h0 := hoff c hc
      rw [he] at h0
      rcases h0 with h0 | h0 <;> exact absurd h0 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hbn.1))
  | given hc _ _ hl | enter hc _ _ _ hl => exact go hc rfl (hk.due (d' := .no) nofun) fun _ => hl
  | leave hc _ _ hl => exact go hc rfl (hk.due (d' := .left) nofun) fun _ => hl
  | map hc | unmap hc | send hc | look hc | wait hc | exit hc => exact (call hc).elim

/-- An answered call of the thread speaks, or goes along its way. -/
theorem Alive.calls_on (H : Host I img os hw) (h : Bound I u d t s) (ht : Takes I T' u d (ptOf t s))
    (hT : ∀ u d p, T' u d p → Leads I Nowhere u d p) (hi : img.code t.rip = some .syscall) (hr : r < 2 ^ 64)
    (ha : os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r []) :
    Speaks img os (.call 0 (t.reg .rax) t.args r []) ∨ At I T' (S.callState os hw s 0 t r []) := by
  have hk := h.kept
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → i = .syscall := fun {i m} hc => by
    rw [H.code, show I.code t.rip = some (i, m) from hc] at hi
    exact Option.some.inj hi
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → False := fun hc => by cases hcode hc
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs => rw [hcode hc] at hs; cases hs
  | held hc | drop hc | given hc | enter hc | leave hc => exact (move hc).elim
  | send _ hx =>
    refine .inl ⟨_, _, _, _, rfl, .inl ?_⟩
    rw [H.io, show t.reg .rax = 1 from hx]
    rfl
  | look _ hx _ h1 =>
    refine .inl ⟨_, _, _, _, rfl, .inr (.inl ?_)⟩
    have h9 : t.args.getD 2 0 ≠ 0 := by show t.reg .rdx ≠ 0; rw [show t.reg .rdx = 1 from h1]; exact nofun
    rw [H.io, show t.reg .rax = 9 from hx]
    have h : S.genericContract.io.input 9 t.args = some (t.args.getD 0 0) := if_pos ⟨rfl, h9⟩
    rw [h]
    rfl
  | wait _ _ hx =>
    refine .inl ⟨_, _, _, _, rfl, .inr (.inl ?_)⟩
    rw [H.io, show t.reg .rax = 0 from hx]
    rfl
  | exit _ hx => exact .inl ⟨_, _, _, _, rfl, .inr (.inr ((H.exits _).mpr hx))⟩
  | @map _ n hc hx hn hn0 hnm hy hz =>
    refine .inr ?_
    have hx : t.reg .rax = 2 := hx
    have hsz : t.args.getD 0 0 = 8 * n := hn
    have n3 : t.reg .rax ≠ 3 := by rw [hx]; exact nofun
    have n4 : t.reg .rax ≠ 4 := by rw [hx]; exact nofun
    have n8 : t.reg .rax ≠ 8 := by rw [hx]; exact nofun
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
      refine h.answered H n3 n4 n8 (v := w) (d' := .room b n) ?_ hT fun c e => ?_
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h0 => ?_, nofun⟩
        · rw [hs.rooms_eq] at hq
          rcases List.mem_cons.mp hq with rfl | hq
          · refine ⟨hn0, hM.2.2, List.mem_cons_self, fun h0 hb => ?_⟩
            obtain ⟨l, h6, h7⟩ := hk.own h0
            have hb : b = ownWord := hb
            have h9 : 0 < l := Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos 7) (Nat.pos_of_ne_zero h0)) h6
            have h10 : 0 < 8 * n := Nat.mul_pos (Nat.succ_pos 7) hn0
            rcases hoff _ h7 with h8 | h8 <;> rw [hb] at h8 <;>
              exact absurd h8 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by assumption)))
          · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
            exact ⟨h6, h7, List.mem_cons_of_mem _ h8, h9⟩
        · obtain ⟨l, h6, h7⟩ := hk.own h0
          exact ⟨l, h6, List.mem_cons_of_mem _ h7⟩
      · obtain ⟨w', hs', hl⟩ := hy b c e hM hoff
        have : w' = w := by cases hs; cases hs'; rfl
        rw [hv, hmp, ← this]
        exact hl
    · obtain ⟨w, hs, hl⟩ := hz
      have hum : os.unmaps (t.reg .rax) t.args = none := H.unmaps_other (by rw [hx]; exact nofun) _
      have hm : os.maps (t.reg .rax) t.args r = none := by
        rw [hx]
        exact (H.maps_two t.args r).2 (by rw [hsz]; exact hf)
      have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
      have hmp : mappedAfter os t r s.mapped = s.mapped := by rw [mappedAfter, hm, hum]; rfl
      refine h.answered H n3 n4 n8 (v := w) (d' := .no) ?_ hT fun c e => ?_
      · rw [hmp]
        exact hk.same hs.rooms_eq
      · rw [hv, hmp]
        exact hl r c e hr fun b hb hM => hf (hb ▸ fits_maps.mpr hM)
  | @unmap _ b n hc hx hb hn hy hz =>
    refine .inr ?_
    have hx : t.reg .rax = 10 := hx
    have hb : t.reg .rdi = 8 * b := hb
    have hn : t.reg .rsi = 8 * n := hn
    have n3 : t.reg .rax ≠ 3 := by rw [hx]; exact nofun
    have n4 : t.reg .rax ≠ 4 := by rw [hx]; exact nofun
    have n8 : t.reg .rax ≠ 8 := by rw [hx]; exact nofun
    have hm : os.maps (t.reg .rax) t.args r = none := H.maps_other (by rw [hx]; exact nofun)
      (by rw [hx]; exact nofun) _ _
    have hum : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by
      rw [hx, H.unmaps_ten, ← hb, ← hn]
      rfl
    have hv : viewAfter os t r (t.view s.mem) = t.view s.mem := by rw [viewAfter, hm]
    by_cases h0 : r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false
    · have hmp : mappedAfter os t r s.mapped = s.mapped.erase (8 * b, 8 * n) := by
        rw [mappedAfter, hm, hum]
        show Option.elim (Option.filter _ (some _)) _ _ = _
        rw [Option.filter_some, if_pos ((decide_eq_true_iff (p := r = 0 ∧ _)).mpr h0)]
        rfl
      have hg := hk.gone b n rfl
      have eight : ∀ {x y : Nat × Nat}, (8 * x.1, 8 * x.2) = (8 * y.1, 8 * y.2) → x = y := fun he =>
        Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he))
          (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd he))
      refine h.answered H n3 n4 n8 (v := u) (d' := .no) ?_ hT fun c e => ?_
      · rw [hmp]
        refine ⟨fun q hq => ?_, fun h1 => ?_, nofun⟩
        · obtain ⟨h6, h7, h8, h9⟩ := hk.rooms q hq
          exact ⟨h6, h7, (List.mem_erase_of_ne fun he => hg.2 q hq (eight he)).mpr h8, h9⟩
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
      refine h.answered H n3 n4 n8 (v := u) (d' := .no) ?_ hT fun c e => ?_
      · rw [hmp]
        exact hk.due nofun
      · rw [hv, hmp]
        exact hy r c e hr

end Gabbro.Core.Lang.M0a.OnS
