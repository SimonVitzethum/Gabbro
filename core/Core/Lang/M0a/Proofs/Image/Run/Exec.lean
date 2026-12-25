module

public import Core.Lang.M0a.Proofs.Image.Run.Mapped

/-
  An instruction of the thread: it is one the lines make, and what it marks is theirs. None traps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {X : List Shown} {N : List (Nat × Nat)} {l₀ : List (Option Deed)}

/-- The machine goes on after `e`, and the story with it, from the deeds `l₀` on. -/
def OnwardFrom (l₀ : List (Option Deed)) (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (s' : S.SState)
    (X : List Shown) (N : List (Nat × Nat)) : Prop :=
  ∃ u d t, Alive I T u d t s' ∧ PastFrom l₀ o d u X N

/-- The machine goes on after `e`, and the story with it. -/
abbrev Onward (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (s' : S.SState) (X : List Shown)
    (N : List (Nat × Nat)) : Prop := OnwardFrom [] I T o s' X N

/-- What an instruction with the mark `m` marks. -/
def readMark (t : S.Thread) (m : Option S.SOp) : Option (Nat × Nat) := (m.map fun o => o.read t).bind sMarkOf

theorem op_mark (H : Host I img os hw) (h : Alive I T u d t s) {r : Nat} (hr : r = t.rip) {e : S.SEv}
    (h1 : S.STrace.thread [(s, e)] 0 = some 0)
    (h2 : S.STrace.op [(s, e)] img 0 = (img.ann r).bind fun o => (s.threads 0).map fun t => o.read t) {i : S.SInstr}
    {m : Option S.SOp} (hc : I.code t.rip = some (i, m)) : markBy img 0 (s, e) = readMark t m := by
  have h3 : S.STrace.ctx [(s, e)] img 0 0 = some 0 := by
    show (s.threads 0).bind (fun t => img.decl.ctxOf t.entry) = some 0
    rw [h.zero]
    show img.decl.ctxOf t.entry = some 0
    rw [h.entry, H.ctx]
  rw [markBy, h1]
  show (if S.STrace.ctx [(s, e)] img 0 0 = some 0 then _ else _) = _
  rw [if_pos h3, h2, H.ann, hr, hc, h.zero]
  cases m <;> rfl

theorem exec_mark (H : Host I img os hw) (h : Alive I T u d t s) {i : S.SInstr} {m : Option S.SOp}
    (hc : I.code t.rip = some (i, m)) : markBy img 0 (s, .exec 0 t.rip) = readMark t m :=
  op_mark H h rfl rfl rfl hc

/-- The mark of a new room is that of the program. -/
theorem room_mark {b n : S.GReg} {k : Nat} (h : t.reg n = 8 * k) :
    readMark t (some (.alloc b n 0 0 0)) = some (roomMark k) := by
  have h1 : 8 * k / 8 = k := Nat.mul_div_cancel_left k (Nat.succ_pos 7)
  have h2 : (List.range k).map (fun w => decide ((8 * w, 8) ∈ S.layoutBytes (8 * k))) = List.replicate k true := by
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_map, List.length_range], fun b hb => ?_⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hb
    refine (decide_eq_true_iff (p := (8 * w, 8) ∈ S.layoutBytes (8 * k))).mpr ?_
    rw [S.layoutBytes, h1]
    exact List.mem_map.mpr ⟨w, hw, rfl⟩
  show (if (0 : Nat) = S.privateKind then none else some (0, _)) = _
  rw [if_neg nofun, h, h1, h2]
  rfl

theorem append_none {α : Type} (l : List α) : l ++ (none : Option α).toList = l := List.append_nil l

/-- The instruction the thread is at runs as the lines say. -/
theorem Alive.runs (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hp : PastFrom l₀ o d u X N)
    (hd : t.done = false) {i : S.SInstr} (hi : img.code t.rip = some i) {n : Nat} {m' : S.Bytes}
    (he : S.Exec hw n s.mem t i t' m') (h1 : s'.threads = fun j => if j = 0 then some t' else s.threads j)
    (h2 : s'.mem = m') (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    OnwardFrom l₀ I T o s' X (N ++ (markBy img 0 (s, .exec 0 t.rip)).toList) := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hp := hp.quiets hq
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i' m}, I.code (ptOf t s).rip = some (i', m) → i' = i ∧
      markBy img 0 (s, .exec 0 t.rip) = readMark t m := fun {i' m} hc => by
    have hc : I.code t.rip = some (i', m) := hc
    rw [H.code, hc] at hi
    exact ⟨Option.some.inj hi, exec_mark H h hc⟩
  have call : ∀ {m}, I.code (ptOf t s).rip = some (.syscall, m) → False := fun hc => by
    obtain ⟨rfl, _⟩ := hcode hc
    cases he
  cases ht with
  | lent hy | noted hy => exact absurd H.alone.yard hy
  | go hc hs _ hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    refine ⟨v, d, t', h.exec H.told hd he hs h1 h2 h3 h4 hk hl, ?_⟩
    rw [hm, show readMark t none = none from rfl, append_none]
    exact hp
  | @held w _ r _ _ hc hr hs hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    refine ⟨w, .no, t', h.exec H.told hd he rfl h1 h2 h3 h4 (hk.same hs.rooms_eq) fun _ => hl, ?_⟩
    obtain ⟨x, h5, rfl⟩ := hp
    have h6 : readMark t (some (.clause r)) = some (7, 1) := by
      show some (7, if (t.reg r != 0) = true then 1 else 0) = _
      rw [if_pos (bne_iff_ne.mpr (show t.reg r ≠ 0 from hr))]
    rw [hm, h6]
    have h7 := h5.deed hs
    rw [show (Deed.shown (some .held)).toList = [] from rfl, List.append_nil] at h7
    exact ⟨w, h7, rfl⟩
  | @drop w _ r _ _ b n hc hr hs _ hin hoff hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    have hrooms : w.rooms = v.rooms.erase (b, n) := hs.rooms_eq
    have hbn := hk.rooms _ hin
    have hw : Mapped I w (.gone b n) s.mapped := by
      refine ⟨fun c hc => hk.rooms c (List.mem_of_mem_erase (hrooms ▸ hc)), hk.own, fun b' n' he => ?_⟩
      cases he
      refine ⟨hbn.2.2.2, fun c hc he => ?_⟩
      have h0 := hoff c hc
      rw [he] at h0
      rcases h0 with h0 | h0 <;> exact absurd h0 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hbn.1))
    refine ⟨w, .gone b n, t', h.exec H.told hd he rfl h1 h2 h3 h4 hw fun _ => hl, ?_⟩
    obtain ⟨x, h5, rfl⟩ := hp
    rw [hm, show readMark t (some (.finishRegion r true)) = some (1, 1) from rfl]
    have h7 := h5.deed hs
    rw [show (Deed.shown (some (.drop b n))).toList = [] from rfl, List.append_nil] at h7
    exact ⟨w, h7, rfl⟩
  | @given _ r l _ _ b n hc _ hn hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    refine ⟨v, .no, t', h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl, ?_⟩
    obtain ⟨x, h5, y, h6, h7⟩ := hp
    rw [hm, room_mark hn]
    have h8 := (h5.deed h6).quiets h7
    rw [show (Deed.shown (some (.room b n))).toList = [] from rfl, List.append_nil] at h8
    exact ⟨v, h8, rfl⟩
  | enter hc _ _ _ hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    refine ⟨v, .no, t', h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl, ?_⟩
    rw [hm, show readMark t (some (.alloc _ _ 0 S.privateKind 0)) = none from rfl, append_none]
    exact hp
  | leave hc _ _ hl =>
    obtain ⟨rfl, hm⟩ := hcode hc
    refine ⟨v, .left, t', h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl, ?_⟩
    rw [hm, show readMark t (some (.finishPrivate _)) = none from rfl, append_none]
    exact hp
  | map hc | unmap hc | send hc | look hc | wait hc | exit hc => exact (call hc).elim

/-- The next instruction is there, can be encoded, divides by no zero and reaches only memory that is there. -/
theorem Alive.safe (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) (hd : t.done = false) :
    ∃ i, img.code t.rip = some i ∧ i.encodable = true ∧
      (∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) ∧
      (∀ m g, i = .load g m ∨ i = .store m g → ¬ S.badAddr s (t.addr m)) ∧
      ((∃ g n, i = .movRI g n) ∨ simple i = true ∨ i = .syscall) := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i m}, I.code (ptOf t s).rip = some (i, m) → img.code t.rip = some i := fun hc => by
    rw [H.code, show I.code t.rip = _ from hc]
    rfl
  have move : ∀ {g n m}, I.code (ptOf t s).rip = some (.movRI g n, m) → ∃ i, img.code t.rip = some i ∧
      i.encodable = true ∧
      (∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) ∧
      (∀ m g, i = .load g m ∨ i = .store m g → ¬ S.badAddr s (t.addr m)) ∧
      ((∃ g n, i = .movRI g n) ∨ simple i = true ∨ i = .syscall) := fun hc =>
    ⟨_, hcode hc, H.encodes _ _ (hcode hc), nofun, fun _ _ h => (h.elim nofun nofun), .inl ⟨_, _, rfl⟩⟩
  have call : ∀ {m}, I.code (ptOf t s).rip = some (.syscall, m) → ∃ i, img.code t.rip = some i ∧
      i.encodable = true ∧
      (∀ g, i = .div g → t.reg g ≠ 0 ∧ (t.reg .rdx * S.wordMod + t.reg .rax) / t.reg g < S.wordMod) ∧
      (∀ m g, i = .load g m ∨ i = .store m g → ¬ S.badAddr s (t.addr m)) ∧
      ((∃ g n, i = .movRI g n) ∨ simple i = true ∨ i = .syscall) := fun hc =>
    ⟨_, hcode hc, rfl, nofun, fun _ _ h => (h.elim nofun nofun), .inr (.inr rfl)⟩
  cases ht with
  | lent hy | noted hy => exact absurd H.alone.yard hy
  | go hc hs ha _ =>
    refine ⟨_, hcode hc, H.encodes _ _ (hcode hc), ?_, ?_, .inr (.inl hs)⟩
    · rintro g rfl
      exact ha
    · rintro m g (rfl | rfl) <;> exact hk.reaches H.alone H.few ha
  | held hc | drop hc | given hc | enter hc | leave hc => exact move hc
  | map hc | unmap hc | send hc | look hc | wait hc | exit hc => exact call hc

end Gabbro.Core.Lang.M0a.OnS
