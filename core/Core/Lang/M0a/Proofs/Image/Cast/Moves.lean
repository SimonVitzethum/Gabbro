module

public import Core.Lang.M0a.Proofs.Image.Cast.Trail

/-
  The moves a context makes alone, each as a step of the books: an instruction (`Cast.Tends.step`), a call that asks or
  sends (`Cast.Tends.calls`), one that maps a room (`Cast.Tends.maps`), and one that gives a room back
  (`Cast.Tends.unmaps`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case How Sites Sight InWord mask norm mask_in woken)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c d k n b : Nat} {J : List Nat}
  {L L' r : List (Nat × Nat)} {p q : Pt} {σ σ' : Sight} {u v : Mid} {i : S.SInstr} {m : Option S.SOp}
  {T : How → Nat → Sight → Prop} {H : Nat → Option Nat}

/-- A word the lines of the context, which hold the locks `H`, may touch. -/
def Cast.Mine (Z : Cast) (c : Nat) (H : Nat → Option Nat) (L : List (Nat × Nat)) (a : Nat) : Prop :=
  ∃ l, a = 8 * l ∧ ((∃ q ∈ ((Z.img c).base, (Z.img c).own) :: L, q.1 ≤ l ∧ l < q.1 + q.2) ∨
    ∃ x, (Z.img c).cell x = some l ∧ H x ≠ none)

/-- The thread owns the bytes its lines may touch, and keeps none of them for something else. -/
theorem Cast.Tends.mine (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ) (hK : Z.Keeps W c J H σ)
    {a : Nat} (ha : Z.Mine c H L a) (h1 : a ≤ b) (h2 : b < a + 8) : σ.own b ∧ ¬ Z.Rests W c b := by
  obtain ⟨l, rfl, ⟨q, hq, h3, h4⟩ | ⟨x, hx, hm⟩⟩ := ha
  swap
  · obtain ⟨h3, rfl⟩ := O.latched.cells c hc x l hx
    have h4 : W.keeps x b := (O.latched.keeps x b).mpr ⟨h3, h1, h2⟩
    exact ⟨(hK.keys x).place hm b h4, fun h5 => h5.2 x h4⟩
  have h5 : b < 8 * (q.1 + q.2) := Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8 h4 : 8 * (l + 1) ≤ _)
  have h6 : 8 * q.1 ≤ b := Nat.le_trans (Nat.mul_le_mul_left 8 h3) h1
  rcases List.mem_cons.mp hq with rfl | hq
  · exact ⟨h.own b ⟨h6, h5⟩, fun h7 => h7.1.2.2 ⟨h6, h5⟩⟩
  · obtain ⟨r, _, hr⟩ := h.rooms
    obtain ⟨h7, _, h8⟩ := hr.some_room hq
    exact ⟨h8 b h6 h5, fun h9 =>
      Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h7) h6) h9.1.2.1⟩

/-- **One instruction** that touches only what the lines have. -/
theorem Cast.Tends.step (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ) (hK : Z.Keeps W c J H σ)
    (hi : (Z.img c).code p.rip = some (i, m)) (hs : simple i = true) (hm : S.Ledger.Quiet m)
    (ha : ∀ a, p.touches i = some a → Z.Mine c H L a)
    (hd : ∀ g, i = .div g → p.reg g ≠ 0 ∧ (p.reg .rdx * S.wordMod + p.reg .rax) / p.reg g < S.wordMod)
    (hT : ∀ fr σ', Z.Tends os c L (p.after fr i) σ' → Z.Keeps W c J H σ' → T .on k σ') : Case img os hw W T k σ := by
  obtain ⟨e1, e2⟩ := O.code c hc _ _ hi
  refine .step (by rw [h.rip]; exact e1) (simple_local hs) ⟨fun g hg => ?_, fun a h1 => ?_⟩ (fun a h1 b h2 h3 => ?_)
      (by rw [h.rip, e2]; exact hm)
    fun start t' m' hx => ?_
  · rw [h.reg]
    exact hd g hg
  · rw [reach_pt h.reg] at h1
    obtain ⟨l, h2, _⟩ := ha a h1
    exact ⟨l, h2⟩
  · rw [reach_pt h.reg] at h1
    exact (h.mine O hc hK (ha a h1) h2 h3).1
  · obtain ⟨rfl, _, _, _, fr, h1⟩ := exec_pt (mp := p.mapped) O.host.told hx hs
    have h2 : (⟨σ.t.rip, σ.t.reg, σ.t.flags, σ.t.view σ.val, p.mapped⟩ : Pt) = { p with view := σ.val } := by
      rw [h.rip, h.reg, h.flags, S.Ledger.view_empty h.buf]
    rw [h2] at h1
    have h3 := after_like hs h.val (fun a h4 b h5 h6 => (h.mine O hc hK (ha a h4) h5 h6).1) fr
    have hv : ∀ b, t'.view σ.val b = (Pt.after { p with view := σ.val } fr i).view b := fun b =>
      congrFun (congrArg Pt.view h1) b
    refine hT fr _ ⟨rfl, (congrArg Pt.rip h1).trans h3.rip, (congrArg Pt.reg h1).trans h3.reg,
      (congrArg Pt.flags h1).trans h3.flags, after_small h.small fr i, fun b hb => ?_, h.own, ?_, h.due⟩
      (hK.same O (fun b h6 h7 => ⟨h7, ?_⟩) (fun _ _ _ => id) rfl rfl)
    · exact (mask_in hb).trans ((hv b).trans (h3.view b hb))
    · rw [h3.mapped]
      exact h.rooms
    · refine (mask_in h7).trans ((hv b).trans (after_apart hs fr fun a h8 h9 => ?_))
      exact (h.mine O hc hK (ha a h8) h9.1 h9.2).2 h6

/-- The thread after a call that maps nothing and takes nothing away. -/
theorem Cast.Tends.turn (h : Z.Tends os c L p σ) {t : S.Thread} (h0 : t.buf = []) (h1 : t.rip = q.rip)
    (h2 : t.reg = q.reg) (h3 : t.flags = q.flags) (h4 : ∀ g, q.reg g < 2 ^ 64) (h5 : q.view = p.view)
    (h6 : q.mapped = p.mapped) : Z.Tends os c L q { σ with t := t } :=
  ⟨h0, h1, h2, h3, h4, fun b hb => by rw [h5]; exact h.val b hb, h.own, by rw [h6]; exact h.rooms, h.due⟩

/-- **A call that asks or sends**, or asks for the memory of a place. -/
theorem Cast.Tends.calls (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ) (hK : Z.Keeps W c J H σ)
    (hi : (Z.img c).code p.rip = some (.syscall, none))
    (hn : p.reg .rax = 0 ∨ p.reg .rax = 1 ∨ p.reg .rax = 9 ∨ p.reg .rax = commitCall)
    (h8 : p.reg .rax = 1 → p.reg .r8 = 0)
    (hT : ∀ r c' e σ', r < 2 ^ 64 → Z.Tends os c L (p.answer r c' e) σ' → Z.Keeps W c J H σ' → T .on k σ')
    (hl : p.reg .rax = 9 → ∀ c' e σ', Z.Tends os c L ((((p.set .rax 0).set .rdx 0).set .rcx c').set .r11 e).next σ' →
      Z.Keeps W c J H σ' → T .miss k σ')
    (hw' : p.reg .rax = 0 → ∀ c' e σ', Z.Tends os c L (p.answer (2 ^ 64 - 4) c' e) σ' → Z.Keeps W c J H σ' →
      T .intr k σ') : Case img os hw W T k σ := by
  obtain ⟨e1, e2⟩ := O.code c hc _ _ hi
  have hr : σ.t.reg .rax = p.reg .rax := congrFun h.reg _
  have ne : ∀ n, n ≠ 0 → n ≠ 1 → n ≠ 9 → n ≠ commitCall → σ.t.reg .rax ≠ n := fun n h1 h2 h3 h6 h4 => by
    rw [hr] at h4
    rcases hn with h5 | h5 | h5 | h5
    · exact h1 (h4.symm.trans h5)
    · exact h2 (h4.symm.trans h5)
    · exact h3 (h4.symm.trans h5)
    · exact h6 (h4.symm.trans h5)
  refine .call (by rw [h.rip]; exact e1) (O.host.not_exits (ne 4 nofun nofun nofun nofun))
    (fun s => O.host.no_spawn (ne 3 nofun nofun nofun nofun) s _) (O.host.maps_other (ne 2 nofun nofun nofun nofun)
      (ne 5 nofun nofun nofun nofun) _) (O.host.unmaps_other (ne 10 nofun nofun nofun nofun) _)
    (O.host.within (fun h1 => ?_) (ne 6 nofun nofun nofun nofun) (ne 8 nofun nofun nofun nofun))
      (by rw [h.rip]; exact S.Ledger.quiet_at e2) (fun r h1 => ?_) (fun h1 => ?_)
    fun h1 _ => ?_
  · show σ.t.reg .r8 = 0
    rw [h.reg]
    exact h8 (hr.symm.trans h1)
  · obtain ⟨c', e, h2, h3, h4⟩ := called_pt O.host r h.rip h.reg h.flags h.small
    exact hT r c' e _ h1 (h.turn (q := p.answer r c' e) h.buf h2 h3 h4 (answer_small h.small _ _ _) rfl rfl)
      (hK.turned _)
  · have h9 : p.reg .rax = 9 := by
      obtain ⟨c', hc', hio, _⟩ := O.host.keeps
      rw [(hc'.looksAgree _ _).1, hio] at h1
      rw [← hr]
      exact ((decide_eq_true_iff (p := σ.t.reg .rax = 9 ∧ _)).mp h1).1
    refine hl h9 (hw.retAddr (σ.t.rip + 1)) (hw.rflags σ.t.flags) _ (h.turn (t := S.Ledger.missed hw σ.t) h.buf
      (congrArg (· + 1) h.rip) ?_ h.flags (set_small (set_small (set_small (set_small h.small _ _) _ _) _ _) _ _) rfl
          rfl)
      (hK.turned _)
    show (fun q => if q = S.GReg.r11 then _ else if q = .rcx then _ else if q = .rdx then _ else if q = .rax then _ else
      σ.t.reg q) = _
    rw [h.reg]
    rfl
  · have h0 : p.reg .rax = 0 := by
      obtain ⟨c', hc', hio, _⟩ := O.host.keeps
      rw [hc'.blocksAgree, hio] at h1
      rw [← hr]
      exact beq_iff_eq.mp h1
    refine hw' h0 (hw.retAddr (σ.t.rip + 1)) (hw.rflags σ.t.flags) _ (h.turn (t := woken hw σ.t) h.buf
      (congrArg (· + 1) h.rip) ?_ h.flags (answer_small h.small _ _ _) rfl rfl) (hK.turned _)
    show (fun q => if q = S.GReg.r11 then _ else if q = .rcx then _ else if q = .rax then _ else σ.t.reg q) = _
    rw [h.reg]
    rfl

/-- Two ranges without a common byte. -/
theorem apart_bytes {a m a' m' : Nat} (h0 : 0 < m) (h0' : 0 < m')
    (h : ∀ b, a ≤ b ∧ b < a + m → a' ≤ b → ¬ b < a' + m') : a + m ≤ a' ∨ a' + m' ≤ a := by
  rcases Nat.le_total a a' with h1 | h1
  · refine .inl (Nat.le_of_not_lt fun h2 => h a' ⟨h1, h2⟩ (Nat.le_refl _) (Nat.lt_add_of_pos_right h0'))
  · exact .inr (Nat.le_of_not_lt (h a ⟨Nat.le_refl _, Nat.lt_add_of_pos_right h0⟩ h1))

/-- Rooms without a common byte have no common word. -/
theorem off_words {x y : Nat × Nat} (h : 8 * x.1 + 8 * x.2 ≤ 8 * y.1 ∨ 8 * y.1 + 8 * y.2 ≤ 8 * x.1) : Off x y := by
  rw [← Nat.mul_add, ← Nat.mul_add] at h
  exact h.imp (Nat.le_of_mul_le_mul_left · (Nat.succ_pos 7)) (Nat.le_of_mul_le_mul_left · (Nat.succ_pos 7))

/-- A range the host may answer is one of whole words. -/
theorem fits_whole {r : Nat} (h : Fits r (8 * n)) : S.Ledger.Whole (r, 8 * n) := by
  obtain ⟨b, rfl⟩ := fits_word h
  exact ⟨⟨b, rfl⟩, ⟨n, rfl⟩, h.2.2⟩

/-- **The call that maps a room.** -/
theorem Cast.Tends.maps (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ) (hK : Z.Keeps W c J H σ)
    (hi : (Z.img c).code p.rip = some (.syscall, none)) (hx : p.reg .rax = 2) (hn : p.reg .rdi = 8 * n) (h0 : 0 < n)
    (hT : ∀ b c' e σ', Maps b n → (∀ q ∈ p.mapped, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) →
      Z.Tends os c ((b, n) :: L) { p.answer (8 * b) c' e with
        view := S.zeroed p.view (8 * b) (8 * n), mapped := (8 * b, 8 * n) :: p.mapped } σ' →
      Z.Keeps W c J H σ' → T .on k σ')
    (hT' : ∀ r c' e σ', r < 2 ^ 64 → (∀ b, r = 8 * b → ¬ Maps b n) → Z.Tends os c L (p.answer r c' e) σ' →
      Z.Keeps W c J H σ' → T .on k σ') : Case img os hw W T k σ := by
  obtain ⟨e1, e2⟩ := O.code c hc _ _ hi
  have hr : σ.t.reg .rax = 2 := (congrFun h.reg _).trans hx
  have hsz : σ.t.args.getD 0 0 = 8 * n := (congrFun h.reg _).trans hn
  have ne : ∀ n, n ≠ 2 → σ.t.reg .rax ≠ n := fun n h1 h2 => h1 (h2.symm.trans hr)
  have hmap := fun r => O.host.maps_two σ.t.args r
  rw [hsz] at hmap
  refine .map (by rw [h.rip]; exact e1) (O.host.not_exits (ne 4 nofun)) (fun s => O.host.no_spawn (ne 3 nofun) s _)
    (O.host.not_fixed (ne 5 nofun)) (O.host.mute (ne 0 nofun) (ne 9 nofun) (ne 10 nofun) _)
    (O.host.within (fun h1 => absurd h1 (ne 1 nofun)) (ne 6 nofun) (ne 8 nofun))
      (by rw [h.rip]; exact S.Ledger.quiet_at e2)
    (fun r q h1 => ?_) (fun r a len val h1 h2 h3 h4 h5 h6 => ?_) fun r h1 h2 => ?_
  · rw [hr] at h1
    by_cases hf : Fits r (8 * n)
    · cases h1.symm.trans ((hmap r).1 hf)
      exact fits_whole hf
    · cases h1.symm.trans ((hmap r).2 hf)
  · rw [hr] at h2
    by_cases hf : Fits r (8 * n)
    swap
    · cases h2.symm.trans ((hmap r).2 hf)
    obtain ⟨b, rfl⟩ := fits_word hf
    cases h2.symm.trans ((hmap _).1 hf)
    obtain ⟨r, hr', hR⟩ := h.rooms
    obtain ⟨c', e, g2, g3, g4⟩ := called_pt O.host (8 * b) h.rip h.reg h.flags h.small
    have hpos : 0 < 8 * n := Nat.mul_pos (Nat.succ_pos 7) h0
    have hM := fits_maps.mp hf
    have htop : Z.top ≤ b := by
      obtain ⟨N, g5, g6⟩ := O.loaded
      rcases h4 _ g6 with g7 | g7
      · refine absurd g7 (Nat.not_le_of_lt (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 hM.1) ?_))
        exact Nat.lt_add_of_pos_right hpos
      · exact Nat.le_of_mul_le_mul_left (Nat.le_trans g5 g7) (Nat.succ_pos 7)
    have hoff : ∀ q ∈ r, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b := fun q hq =>
      apart_bytes hpos (hR.some_ q hq) fun x g5 g6 g7 => h3 x g5 (hR.own q hq x g6 g7)
    refine hT b c' e _ hM (fun q hq => ?_) ⟨h.buf, g2, g3, g4, answer_small h.small _ _ _, fun x hx => ?_,
      fun x hx => .inr (h.own x hx), ⟨(8 * b, 8 * n) :: r, by rw [hr']; rfl, ?_⟩, h.due⟩
      (hK.same O (fun x _ g7 => ⟨.inr g7, (mask_in (P := fun b' => (8 * b ≤ b' ∧ b' < 8 * b + 8 * n) ∨
        σ.own b') (.inr g7)).trans (h5 x g7)⟩) (fun _ _ _ => .inr) rfl rfl)
    · rw [hr'] at hq
      exact (List.mem_append.mp hq).elim (hoff q) (h4 q)
    · refine (mask_in (P := fun b' => (8 * b ≤ b' ∧ b' < 8 * b + 8 * n) ∨ σ.own b') hx).trans ?_
      show _ = if 8 * b ≤ x ∧ x < 8 * b + 8 * n then 0 else p.view x
      by_cases g5 : 8 * b ≤ x ∧ x < 8 * b + 8 * n
      · rw [if_pos g5]
        exact h6 x g5 (O.host.persistent x) O.host.zeroes
      · rw [if_neg g5]
        exact (h5 x (hx.resolve_left g5)).trans (h.val x (hx.resolve_left g5))
    · refine ⟨?_, ?_, ?_, List.pairwise_cons.mpr ⟨hoff, hR.apart⟩, ?_, ?_, List.pairwise_cons.mpr
          ⟨fun q hq => ?_, hR.off⟩⟩
      · exact List.forall_mem_cons.mpr ⟨Nat.mul_le_mul_left 8 htop, hR.high⟩
      · exact List.forall_mem_cons.mpr ⟨hpos, hR.some_⟩
      · exact List.forall_mem_cons.mpr ⟨fun x g5 g6 => .inl ⟨g5, g6⟩, fun q hq x g5 g6 => .inr (hR.own q hq x g5 g6)⟩
      · refine List.forall_mem_cons.mpr ⟨fun g5 => ?_, hR.fresh⟩
        rcases h4 _ g5 with g6 | g6 <;> exact absurd g6 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hpos))
      · exact List.forall_mem_cons.mpr ⟨List.mem_cons_self, fun q hq => List.mem_cons_of_mem _ (hR.mem q hq)⟩
      · exact off_words (hoff _ (hR.mem q hq))
  · obtain ⟨c', e, g2, g3, g4⟩ := called_pt O.host r h.rip h.reg h.flags h.small
    refine hT' r c' e _ h1 (fun b hb hM => ?_) (h.turn (q := p.answer r c' e) h.buf g2 g3 g4
      (answer_small h.small _ _ _) rfl rfl) (hK.turned _)
    rw [hr] at h2
    cases h2.symm.trans ((hmap r).1 (hb ▸ fits_maps.mpr hM))

/-- **The call that gives a room back.** -/
theorem Cast.Tends.unmaps (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c ((b, n) :: L) p σ)
    (hK : Z.Keeps W c J H σ) (hi : (Z.img c).code p.rip = some (.syscall, none)) (hx : p.reg .rax = 10)
    (h1 : p.reg .rdi = 8 * b) (h2 : p.reg .rsi = 8 * n)
    (hT : ∀ r c' e σ', r < 2 ^ 64 → Z.Tends os c L (p.answer r c' e) σ' → Z.Keeps W c J H σ' → T .on k σ')
    (hT' : ∀ c' e σ', Z.Tends os c L { p.answer 0 c' e with mapped := p.mapped.erase (8 * b, 8 * n) } σ' →
      Z.Keeps W c J H σ' → T .on k σ') : Case img os hw W T k σ := by
  obtain ⟨e1, e2⟩ := O.code c hc _ _ hi
  have hr : σ.t.reg .rax = 10 := (congrFun h.reg _).trans hx
  have ne : ∀ n, n ≠ 10 → σ.t.reg .rax ≠ n := fun n h1 h2 => h1 (h2.symm.trans hr)
  have hu : os.unmaps (σ.t.reg .rax) σ.t.args = some (8 * b, 8 * n) := by
    rw [hr, O.host.unmaps_ten]
    show some (σ.t.reg .rdi, σ.t.reg .rsi) = _
    rw [h.reg, h1, h2]
  obtain ⟨r, hr', hR⟩ := h.rooms
  have hin := hR.mem _ List.mem_cons_self
  dsimp only at hin
  have hoff := List.pairwise_cons.mp hR.off
  have hfew := hR.fewer (L' := L) (fun _ => List.mem_cons_of_mem _) hoff.2
  obtain ⟨g1, g2, _⟩ := hR.some_room (c := (b, n)) List.mem_cons_self
  dsimp only at g1 g2
  have hlow : ∀ x, x < 8 * Z.top → ¬ (8 * b ≤ x ∧ x < 8 * b + 8 * n) := fun x h3 h4 =>
    Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 g1) h4.1) h3
  refine .unmap (by rw [h.rip]; exact e1) (O.host.not_exits (ne 4 nofun)) (fun s => O.host.no_spawn (ne 3 nofun) s _)
    (O.host.maps_other (ne 2 nofun) (ne 5 nofun) _) hu (hR.fresh _ hin) ?_ (.inl ?_)
    (O.host.within (fun h1 => absurd h1 (ne 1 nofun)) (ne 6 nofun) (ne 8 nofun))
      (by rw [h.rip]; exact S.Ledger.quiet_at e2)
    (fun x h3 => ⟨hR.own _ hin x h3.1 h3.2, fun l hk =>
      hlow x (O.latched.keeps_still hc hk).2.1 h3⟩) (fun r h3 => ?_) ?_
  · obtain ⟨c', hc', hio, _⟩ := O.host.keeps
    rw [(hc'.looksAgree _ _).1, hio]
    exact decide_eq_false fun h => ne 9 nofun h.1
  · obtain ⟨c', hc', hio, _⟩ := O.host.keeps
    rw [hc'.blocksAgree, hio]
    exact beq_eq_false_iff_ne.mpr (ne 0 nofun)
  · obtain ⟨c', e, h4, h5, h6⟩ := called_pt O.host r h.rip h.reg h.flags h.small
    exact hT r c' e _ h3 ((h.fewer (fun _ => List.mem_cons_of_mem _) hoff.2).turn (q := p.answer r c' e) h.buf h4 h5 h6
      (answer_small h.small _ _ _) rfl rfl) (hK.turned _)
  · obtain ⟨c', e, h4, h5, h6⟩ := called_pt O.host 0 h.rip h.reg h.flags h.small
    have hnd : r.Nodup := by
      refine hR.apart.imp_of_mem fun {x y} hx _ h7 h8 => ?_
      subst h8
      rcases h7 with h7 | h7 <;> exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right (hR.some_ _ hx)) h7
    have hsub : ∀ q ∈ r.erase (8 * b, 8 * n), q ∈ r ∧ q ≠ (8 * b, 8 * n) := fun q hq =>
      ⟨List.mem_of_mem_erase hq, (hnd.mem_erase_iff.mp hq).1⟩
    refine hT' c' e _ ⟨h.buf, h4, h5, h6, answer_small h.small _ _ _, fun x hx => (mask_in (P := fun b' =>
      ¬ (8 * b ≤ b' ∧ b' < 8 * b + 8 * n) ∧ σ.own b') hx).trans (h.val x hx.2), fun x hx =>
        ⟨hlow x (O.lands hc hx), h.own x hx⟩, ⟨r.erase (8 * b, 8 * n), ?_, ?_⟩, h.due⟩
      (hK.same O (fun x h9 h10 => ?_) (fun l x h9 h10 =>
        ⟨hlow x (O.latched.keeps_still hc h9).2.1, h10⟩) rfl rfl)
    · show p.mapped.erase _ = _
      rw [hr', List.erase_append_left _ hin]
    · refine ⟨fun q hq => hR.high q (hsub q hq).1, fun q hq => hR.some_ q (hsub q hq).1, fun q hq x h7 h8 => ?_,
        hR.apart.sublist List.erase_sublist, fun q hq => hR.fresh q (hsub q hq).1, fun q hq => ?_, hoff.2⟩
      · obtain ⟨h9, h10⟩ := hsub q hq
        refine ⟨fun h11 => ?_, hR.own q h9 x h7 h8⟩
        rcases off_of hR.apart hin h9 h10.symm with h12 | h12
        · exact absurd h7 (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h11.2 h12))
        · exact absurd h11.1 (Nat.not_le_of_lt (Nat.lt_of_lt_of_le h8 h12))
      · refine (List.mem_erase_of_ne fun h7 => ?_).mpr (hR.mem q (List.mem_cons_of_mem _ hq))
        have h8 : q = (b, n) := Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst h7))
          (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.snd h7))
        subst h8
        rcases hoff.1 _ hq with h9 | h9 <;> exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right g2) h9
    · have h11 := hlow x h9.1.2.1
      exact ⟨⟨h11, h10⟩, mask_in (P := fun b' => ¬ (8 * b ≤ b' ∧ b' < 8 * b + 8 * n) ∧ σ.own b') ⟨h11, h10⟩⟩

end Gabbro.Core.Lang.M0a.OnS
