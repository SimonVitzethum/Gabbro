module

public import Core.Lang.M0a.Proofs.Image.Regions.Order

/-
  What each step of a run of an image does: which line it is a part of, what it marks, where it leads. A run gives one
  walk through the lines, a state of them for every place of the trace.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d d₀ : Due} {t : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv} {tr : S.STrace} {fin : S.SState}

/-- What the operation `m` of a thread with these registers marks, and the lines before and after it. -/
inductive Marks (I : Img) (t : S.Thread) (mp : List (Nat × Nat)) : S.SOp → Mid → Due → Mid → Due → Prop
  | held {v w : Mid} {r : S.GReg} : v.Step (some .held) w → Marks I t mp (.clause r) v .no w .no
  | drop {v w : Mid} {r : S.GReg} {b n : Nat} : t.reg r = 8 * b → v.Step (some (.drop b n)) w → (8 * b, 8 * n) ∈ mp →
      (b, n) ∈ v.rooms → (∀ c ∈ w.rooms, Off (b, n) c) → Marks I t mp (.finishRegion r true) v .no w (.gone b n)
  | given {v : Mid} {r l : S.GReg} {b n : Nat} : t.reg r = 8 * b → t.reg l = 8 * n →
      Marks I t mp (.alloc r l 0 0 0) v (.room b n) v .no
  | enter {v : Mid} {r l : S.GReg} : t.reg r = 8 * ownWord → t.reg l = 8 * I.own → I.own ≠ 0 →
      Marks I t mp (.alloc r l 0 S.privateKind 0) v .before v .no
  | leave {v : Mid} {r : S.GReg} : t.reg r = 8 * ownWord → I.own ≠ 0 → Marks I t mp (.finishPrivate r) v .no v .left

/-- What the call of a thread answered with `r` is. -/
inductive Calls (I : Img) (t : S.Thread) (mp : List (Nat × Nat)) (r : Nat) : Mid → Due → Mid → Due → Prop
  | map {v w : Mid} {b n : Nat} : t.reg .rax = 2 → t.reg .rdi = 8 * n → r = 8 * b → 0 < n → Maps b n →
      (∀ q ∈ mp, 8 * b + 8 * n ≤ q.1 ∨ q.1 + q.2 ≤ 8 * b) → v.Step (some (.room b n)) w →
      Calls I t mp r v .no w (.room b n)
  | noMap {v w : Mid} {n : Nat} : t.reg .rax = 2 → t.reg .rdi = 8 * n → ¬ Fits r (8 * n) →
      v.Step (some (.noRoom n)) w → Calls I t mp r v .no w .no
  | unmap {v : Mid} {b n : Nat} : t.reg .rax = 10 → t.reg .rdi = 8 * b → t.reg .rsi = 8 * n →
      Calls I t mp r v (.gone b n) v .no
  | send {v w : Mid} {c x : Nat} : t.reg .rax = 1 → t.reg .rdi = c → t.reg .r8 = 0 → v.Step (some (.send c x)) w →
      Calls I t mp r v .no w .no
  | look {v w : Mid} {q : Nat} : t.reg .rax = 9 → t.reg .rdi = q → t.reg .rdx = 1 →
      v.Step (some (.look q (some r))) w → Calls I t mp r v .no w .no
  | exit {v w : Mid} {d : Due} : t.reg .rax = 4 → d = .left ∨ d = .no ∧ I.own = 0 → v.rooms = [] → v.Step none w →
      Calls I t mp r v d w d
  | wait {v w : Mid} {q : Nat} : t.reg .rax = 0 → t.reg .rdi = q → v.Step (some (.look q (some r))) w →
      Calls I t mp r v .no w .no

/-- The steps that change nothing the thread sees. -/
def Still : S.SEv → Prop
  | .exec .. | .call .. | .miss _ | .intr _ | .crash => False
  | e => Own e

/-- What a start finds. -/
structure Begun (os : S.Os) (s : S.SState) (t : S.Thread) : Prop where
  thread : ∃ r f, t = S.Thread.start r f
  mem : ∀ x, s.mem x = 0
  mapped : s.mapped = os.loaded

/-- The step `e` of the thread `t` in state `s` from the line `u`. -/
inductive Does (I : Img) (os : S.Os) (o : Mid) (d₀ : Due) (s : S.SState) (t : S.Thread) (e : S.SEv) (s' : S.SState)
    (t' : S.Thread) : Mid → Due → Mid → Due → Prop
  | still {u : Mid} {d : Due} : Still e → ptOf t' s' = ptOf t s → t'.done = t.done → Does I os o d₀ s t e s' t' u d u d
  | crash {u : Mid} {d : Due} : e = .crash → Begun os s' t' → Does I os o d₀ s t e s' t' u d o d₀
  | go {u v : Mid} {d : Due} {i : S.SInstr} : e = .exec 0 t.rip → t.done = false → t'.done = false →
      I.code t.rip = some (i, none) → simple i = true → Quiets u v → Allowed I v d (ptOf t s) i →
      (∃ fr, ptOf t' s' = (ptOf t s).after fr i) → Does I os o d₀ s t e s' t' u d v d
  | mark {u v w : Mid} {d d' : Due} {g : S.GReg} {n : Nat} {m : S.SOp} : e = .exec 0 t.rip → t.done = false →
      t'.done = false → I.code t.rip = some (.movRI g n, some m) → Quiets u v → Marks I t s.mapped m v d w d' →
      ptOf t' s' = ((ptOf t s).set g n).next → Does I os o d₀ s t e s' t' u d w d'
  | call {u v w : Mid} {d d' : Due} {r : Nat} : e = .call 0 (t.reg .rax) t.args r [] → t.done = false →
      t'.done = os.exits (t.reg .rax) → I.code t.rip = some (.syscall, none) → r < 2 ^ 64 → Quiets u v →
      Calls I t s.mapped r v d w d' → (∃ c e, ptOf t' s' = { (ptOf t s).answer r c e with
        view := viewAfter os t r (t.view s.mem), mapped := mappedAfter os t r s.mapped }) →
      Does I os o d₀ s t e s' t' u d w d'
  | miss {u v w : Mid} {q : Nat} : e = .miss 0 → t.done = false → t'.done = false →
      I.code t.rip = some (.syscall, none) → t.reg .rax = 9 → t.reg .rdi = q → t.reg .rdx = 1 → Quiets u v →
      v.Step (some (.look q none)) w → s'.mapped = s.mapped → (ptOf t' s').view = (ptOf t s).view →
      Does I os o d₀ s t e s' t' u .no w .no
  | intr {u v w : Mid} {q : Nat} : I.waits → e = .intr 0 → t.done = false → t'.done = false →
      I.code t.rip = some (.syscall, none) → t.reg .rax = 0 → t.reg .rdi = q → Quiets u v →
      v.Step (some (.look q none)) w → s'.mapped = s.mapped → (ptOf t' s').view = (ptOf t s).view →
      Does I os o d₀ s t e s' t' u .no w .no

/-- The instruction the thread is at. -/
theorem Alive.exec_does (R : Runs I T o d₀) (H : Host I img os hw) (h : Alive I T u d t s) {t' : S.Thread}
    (hd : t.done = false) {i : S.SInstr} (hi : img.code t.rip = some i) {n : Nat} {m' : S.Bytes}
    (he : S.Exec hw n s.mem t i t' m') (h1 : s'.threads = fun j => if j = 0 then some t' else s.threads j)
    (h2 : s'.mem = m') (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) :
    ∃ u' d', Alive I T u' d' t' s' ∧ Does I os o d₀ s t (.exec 0 t.rip) s' t' u d u' d' := by
  obtain ⟨v, hq, ht⟩ := R.on _ _ _ (h.on hd)
  have hk := h.kept.same (quiets_rooms hq)
  have hcode : ∀ {i' m}, I.code (ptOf t s).rip = some (i', m) → i' = i := fun {i' m} hc => by
    rw [H.code, show I.code t.rip = some (i', m) from hc] at hi
    exact Option.some.inj hi
  have call : ∀ {m}, I.code (ptOf t s).rip = some (.syscall, m) → False := fun hc => by
    cases hcode hc
    cases he
  have at_ : simple i = true → t'.done = false ∧ ∃ fr, ptOf t' s' = (ptOf t s).after fr i := fun hs => by
    obtain ⟨e1, e2, _, _, fr, e5⟩ := exec_pt (mp := s.mapped) H.told he hs
    exact ⟨e2.trans hd, fr, by rw [ptOf, h2, h3, e1]; exact e5⟩
  cases ht with
  | lent hy | noted hy | asked hy => exact absurd H.alone.yard hy
  | go hc hs ha hl =>
    cases hcode hc
    obtain ⟨g1, g2⟩ := at_ hs
    exact ⟨v, d, h.exec H.told hd he hs h1 h2 h3 h4 hk hl, .go rfl hd g1 hc hs hq ha g2⟩
  | held hc _ hs hl =>
    cases hcode hc
    obtain ⟨g1, _, g2⟩ := at_ rfl
    exact ⟨_, .no, h.exec H.told hd he rfl h1 h2 h3 h4 (hk.same hs.rooms_eq) fun _ => hl,
      .mark rfl hd g1 hc hq (.held hs) g2⟩
  | @drop w _ r _ _ b n hc hr hs hm hin hoff hl =>
    cases hcode hc
    obtain ⟨g1, _, g2⟩ := at_ rfl
    have hbn := hk.rooms _ hin
    have hw : Mapped I w (.gone b n) s.mapped := by
      refine ⟨fun c hc => hk.rooms c (List.mem_of_mem_erase (hs.rooms_eq ▸ hc)), hk.own, fun b' n' he => ?_⟩
      cases he
      refine ⟨hbn.2.2.2, fun c hc he => ?_⟩
      have h0 := hoff c hc
      rw [he] at h0
      rcases h0 with h0 | h0 <;> exact absurd h0 (Nat.not_le_of_lt (Nat.lt_add_of_pos_right hbn.1))
    exact ⟨w, .gone b n, h.exec H.told hd he rfl h1 h2 h3 h4 hw fun _ => hl,
      .mark rfl hd g1 hc hq (.drop hr hs hm hin hoff) g2⟩
  | given hc hr hn hl =>
    cases hcode hc
    obtain ⟨g1, _, g2⟩ := at_ rfl
    exact ⟨v, .no, h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl,
      .mark rfl hd g1 hc hq (.given hr hn) g2⟩
  | enter hc hr hn h0 hl =>
    cases hcode hc
    obtain ⟨g1, _, g2⟩ := at_ rfl
    exact ⟨v, .no, h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl,
      .mark rfl hd g1 hc hq (.enter (H.alone.base ▸ hr) (H.alone.marked ▸ hn) (H.alone.marked ▸ h0)) g2⟩
  | leave hc hr h0 hl =>
    cases hcode hc
    obtain ⟨g1, _, g2⟩ := at_ rfl
    exact ⟨v, .left, h.exec H.told hd he rfl h1 h2 h3 h4 (hk.due nofun) fun _ => hl,
      .mark rfl hd g1 hc hq (.leave (H.alone.base ▸ hr) (H.alone.marked ▸ h0)) g2⟩
  | map hc | unmap hc | send hc | look hc | wait hc | exit hc => exact (call hc).elim

end Gabbro.Core.Lang.M0a.OnS
