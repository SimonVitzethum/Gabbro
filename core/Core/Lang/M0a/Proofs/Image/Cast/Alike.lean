module

public import Core.Lang.M0a.Proofs.Image.Sim.Obeys
public import Core.Lang.M0a.Proofs.Image.Run.Call
public import Core.Lang.M0a.Proofs.Image.Several.Text.Open

/-
  What joins the two views of a thread: that of the lines (`Pt`), which reads all of memory, and that of the books
  (`Sight`), which reads the bytes the thread owns. An instruction does the same to both (`after_like`), and so does an
  answered call (`called_pt`); and a thread that differs only in what the lines do not hold still holds their registers
  (`Holds.like`, `Holds.wrote`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref

variable {I : Img} {P : Plan I} {img : S.SImage} {os : S.Os} {hw : S.SHw} {p q : Pt} {t : S.Thread} {i : S.SInstr}
  {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {r v : Nat}

/-- An answered call as the lines see it. -/
theorem called_pt (H : Hosted img os hw) (r : Nat) (h1 : t.rip = p.rip) (h2 : t.reg = p.reg) (h3 : t.flags = p.flags)
    (hs : ∀ g, p.reg g < 2 ^ 64) : ∃ c e, (S.Ledger.called os hw t r).rip = (p.answer r c e).rip ∧
      (S.Ledger.called os hw t r).reg = (p.answer r c e).reg ∧
      (S.Ledger.called os hw t r).flags = (p.answer r c e).flags := by
  obtain ⟨c, hc, hio, _, _⟩ := H.keeps
  have h4 : (fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q)) = p.reg := funext fun q => by
    rw [hc.keepsRegs _ _ _ _ _ (by rw [hio]; rfl), h2]
    exact word_small (hs q)
  have h5 : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags := hc.keepsFlags _ _ _ _ (by rw [hio]; rfl)
  refine ⟨hw.retAddr (t.rip + 1), hw.rflags t.flags, congrArg (· + 1) h1, ?_, h5.trans h3⟩
  show (fun q => if q = S.GReg.r11 then _ else if q = .rcx then _ else if q = .rax then _ else
    (fun q => S.word (os.callRegs (t.reg .rax) t.args t.reg t.flags q)) q) = _
  rw [h4]
  rfl

/-- The word an instruction reads or writes. -/
def Pt.touches (p : Pt) : S.SInstr → Option Nat
  | .load _ o | .store o _ => some (p.addr o)
  | _ => none

theorem reach_pt (h : t.reg = p.reg) (i : S.SInstr) : S.Ledger.reach t i = p.touches i := by
  cases i <;> first
    | rfl
    | (show some (t.addr _) = some (p.addr _)
       rw [S.Thread.addr, h]
       rfl)

/-- `q` and `r`, which came from `p`, differ only in the bytes outside `own`. -/
structure Akin (own : Nat → Prop) (p q r : Pt) : Prop where
  rip : q.rip = r.rip
  reg : q.reg = r.reg
  flags : q.flags = r.flags
  mapped : r.mapped = p.mapped
  view : ∀ b, own b → q.view b = r.view b

section after

variable {m : S.Bytes} {own : Nat → Prop} {fr : S.Flags} (hv : ∀ b, own b → m b = p.view b)
include hv

theorem same_load {d : S.GReg} {o : S.Mem} (ho : ∀ b, p.addr o ≤ b → b < p.addr o + 8 → own b) :
    Akin own p (Pt.after { p with view := m } fr (.load d o)) (p.after fr (.load d o)) := by
  have h : ∀ x y, x = y → Akin own p (Pt.set { p with view := m } d x).next (p.set d y).next :=
    fun x y h => h ▸ ⟨rfl, rfl, rfl, rfl, hv⟩
  have h1 : Pt.addr { p with view := m } o = p.addr o := by rw [Pt.addr, Pt.addr]
  refine h (S.read64 m (Pt.addr { p with view := m } o)) (S.read64 p.view (p.addr o)) ?_
  rw [h1]
  exact S.read64_congr fun b h1 h2 => hv b (ho b h1 h2)

theorem same_store {g : S.GReg} {o : S.Mem} :
    Akin own p (Pt.after { p with view := m } fr (.store o g)) (p.after fr (.store o g)) := by
  refine ⟨rfl, rfl, rfl, rfl, fun b hb => ?_⟩
  show S.Pending.apply ⟨p.addr o, S.bytesOf (p.reg g)⟩ m b = S.Pending.apply ⟨p.addr o, S.bytesOf (p.reg g)⟩ p.view b
  generalize (⟨p.addr o, S.bytesOf (p.reg g)⟩ : S.Pending) = x
  show (if x.addr ≤ b ∧ b < x.addr + x.bytes.length then (x.bytes.getD (b - x.addr) 0) % 256 else m b) =
    if x.addr ≤ b ∧ b < x.addr + x.bytes.length then (x.bytes.getD (b - x.addr) 0) % 256 else p.view b
  rw [hv b hb]

theorem same_jcc {cc : S.Cond} {k : Nat} :
    Akin own p (Pt.after { p with view := m } fr (.jcc cc k)) (p.after fr (.jcc cc k)) := by
  have e : ∀ q : Pt, q.flags = p.flags →
      q.after fr (.jcc cc k) = if cc.holds p.flags then { q with rip := k } else q.next := fun q h => by rw [← h]; rfl
  rw [e p rfl, e { p with view := m } rfl]
  by_cases h : cc.holds p.flags = true
  · rw [if_pos h, if_pos h]
    exact ⟨rfl, rfl, rfl, rfl, hv⟩
  · rw [if_neg h, if_neg h]
    exact ⟨rfl, rfl, rfl, rfl, hv⟩

theorem same_div {g : S.GReg} : Akin own p (Pt.after { p with view := m } fr (.div g)) (p.after fr (.div g)) := by
  have h : ∀ x y, Akin own p
      { ((Pt.set { p with view := m } .rax x).set .rdx y).next with flags := fr }
      { ((p.set .rax x).set .rdx y).next with flags := fr } := fun _ _ => ⟨rfl, rfl, rfl, rfl, hv⟩
  exact h _ _

theorem same_setcc {d : S.GReg} {cc : S.Cond} :
    Akin own p (Pt.after { p with view := m } fr (.setcc d cc)) (p.after fr (.setcc d cc)) := by
  have h : ∀ x, Akin own p (Pt.set { p with view := m } d x).next (p.set d x).next := fun _ => ⟨rfl, rfl, rfl, rfl, hv⟩
  exact h _

end after

/-- An instruction that touches only bytes `own` does the same to memories that agree there. -/
theorem after_like {m : S.Bytes} {own : Nat → Prop} (hi : simple i = true) (hv : ∀ b, own b → m b = p.view b)
    (ho : ∀ a, p.touches i = some a → ∀ b, a ≤ b → b < a + 8 → own b) (fr : S.Flags) :
    Akin own p (Pt.after { p with view := m } fr i) (p.after fr i) := by
  cases i with
  | load d o => exact same_load hv fun b h1 h2 => ho _ rfl b h1 h2
  | store o g => exact same_store hv
  | jcc cc k => exact same_jcc hv
  | div g => exact same_div hv
  | setcc d cc => exact same_setcc hv
  | movRI | movRR | alu | cmp | jmp => exact ⟨rfl, rfl, rfl, rfl, hv⟩
  | _ => cases hi

/-- The lines stand in the image of all contexts. -/
theorem stand_ledger (hc : ∀ l x, I.code l = some x → img.code l = some x.1 ∧ img.ann l = x.2) {l : Nat} {c : SCode}
    (h : Stand I l c) : S.Ledger.Holds img l c := fun i e hi => hc _ e (h.get i e hi)

/-- An instruction leaves the bytes it does not touch. -/
theorem after_apart (hi : simple i = true) (fr : S.Flags) {b : Nat}
    (hb : ∀ a, p.touches i = some a → ¬ (a ≤ b ∧ b < a + 8)) : (p.after fr i).view b = p.view b := by
  cases i with
  | store o g =>
    have h : (S.bytesOf (p.reg g)).length = 8 := by rw [S.bytesOf, List.length_map, List.length_range]
    show S.Pending.apply ⟨p.addr o, S.bytesOf (p.reg g)⟩ p.view b = _
    generalize S.bytesOf (p.reg g) = x at h ⊢
    show (if p.addr o ≤ b ∧ b < p.addr o + x.length then (x.getD (b - p.addr o) 0) % 256 else p.view b) = _
    rw [h, if_neg (hb _ rfl)]
  | jcc cc k =>
    show Pt.view (if cc.holds p.flags then _ else _) b = _
    split <;> rfl
  | load | movRI | movRR | alu | cmp | jmp | div | setcc => rfl
  | _ => cases hi

/-- An instruction the lines run alone is local for the books. -/
theorem simple_local (hi : simple i = true) : S.Ledger.Local i :=
  ⟨fun _ _ _ h => (by subst h; cases hi), fun h => (by subst h; cases hi), fun _ h => (by subst h; cases hi)⟩

theorem Hosted.mute (H : Hosted img os hw) {n : Nat} (h0 : n ≠ 0) (h9 : n ≠ 9) (h10 : n ≠ 10) (args : List Nat) :
    S.Ledger.Mute os n args := by
  have hu := H.unmaps_other h10 args
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  refine ⟨hu, ?_, .inl ?_⟩
  · rw [(hc.looksAgree n args).1, hio]
    exact decide_eq_false fun h => h9 h.1
  · rw [hc.blocksAgree, hio]
    exact beq_eq_false_iff_ne.mpr h0

theorem Hosted.no_spawn (H : Hosted img os hw) {n : Nat} (h3 : n ≠ 3) (h : S.HostHist) (args : List Nat) :
    os.spawn h n args = none := by
  obtain ⟨c, hc, _, hsp, _⟩ := H.keeps
  cases h1 : os.spawn h n args with
  | none => rfl
  | some x => exact absurd ((hc.spawns _ _ _ x.1 x.2 h1).1.trans hsp) h3

theorem Hosted.not_fixed (H : Hosted img os hw) {n : Nat} (h : n ≠ 5) : os.fixed n = false := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.fixedAgree, hio]
  exact decide_eq_false h

/-- Only a send reads memory, and no call fills any. -/
theorem Hosted.within (H : Hosted img os hw) {n : Nat} {args : List Nat} (h : n = 1 → args.getD 4 0 = 0)
    (h6 : n ≠ 6) (h8 : n ≠ 8) {own : Nat → Prop} : S.Ledger.CallsIn img n args own := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · rw [H.io]
    exact if_neg h6
  · rw [H.io]
    exact decide_eq_false h8
  rintro a len (h1 | h1)
  · rw [H.io] at h1
    change (if n = 1 then _ else none) = _ at h1
    split at h1
    · rename_i h2
      cases h1
      rw [h h2]
      exact fun b h3 h4 => absurd h3 (Nat.not_le_of_lt h4)
    · cases h1
  · rw [H.io] at h1
    cases h1

/-- The calls of the templates do what the generic contract says. -/
theorem Hosted.serves (H : Hosted img os hw) : S.Ledger.Serves img os := by
  have h4 := (H.exits 4).mpr rfl
  have hx : ∀ n, n ≠ 4 → os.exits n = false := fun _ => H.not_exits
  have hm : ∀ n, n ≠ 2 → n ≠ 5 → ∀ args r, os.maps n args r = none := fun _ => H.maps_other
  have hu : ∀ n, n ≠ 10 → ∀ args, os.unmaps n args = none := fun _ => H.unmaps_other
  have hio' := H.io
  have hno : ∀ {n}, n ≠ 3 → ∀ h args, os.spawn h n args = none := H.no_spawn
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  refine ⟨h4, ⟨hx 3 nofun, hx 11 nofun⟩, fun h args a b h1 h2 => ?_, fun h args v m r h1 h2 => ?_, fun n hn args => ?_,
    fun h args => ⟨hno (n := 4) nofun h args, hno (n := 11) nofun h args⟩, fun args a h1 => ?_, fun n hn args => ?_, fun n hn args r => ?_,
    fun n hn args => ?_, fun n hn args => ?_, fun n hn args reg fl g => ?_, fun n hn args => ?_⟩
  · cases h3 : os.spawn h 3 args with
    | none => exact .inl rfl
    | some x =>
      obtain ⟨_, e1, e2⟩ := hc.spawns _ _ _ x.1 x.2 h3
      refine .inr (congrArg some (Prod.ext (e1.trans ?_) (e2.trans ?_)))
      · rw [List.getD_eq_getElem?_getD, h1]
        rfl
      · rw [List.getD_eq_getElem?_getD, h2]
        rfl
  · exact hc.spawnFails h 3 args v m r [] (by rw [hio]; rfl) h1 h2
  · refine ⟨hu n (by rcases hn with rfl | rfl | rfl <;> exact nofun) args, ?_, .inl ?_⟩
    · rw [(hc.looksAgree n args).1, hio]
      exact decide_eq_false fun h => by rcases hn with rfl | rfl | rfl <;> cases h.1
    · rw [hc.blocksAgree, hio]
      rcases hn with rfl | rfl | rfl <;> rfl
  · rw [hc.awaitsAgree, hio]
    show some (args.getD 0 0) = _
    rw [List.getD_eq_getElem?_getD, h1]
    rfl
  · rw [hc.awaitsAgree, hio]
    rcases hn with rfl | rfl <;> rfl
  · exact hm n (by rcases hn with rfl | rfl | rfl <;> exact nofun) (by rcases hn with rfl | rfl | rfl <;> exact nofun)
      args r
  · rw [hio']
    rcases hn with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · rw [hio']
    rcases hn with rfl | rfl | rfl <;> rfl
  · exact hc.keepsRegs _ _ _ _ _ (by rw [hio]; rfl)
  · rw [hio']
    rcases hn with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Only call 11 waits for the end of a thread. -/
theorem Hosted.waits (H : Hosted img os hw) {n j : Nat} {args : List Nat} (h : os.awaits n args = some j) : n = 11 := by
  obtain ⟨c, hc, hio, _⟩ := H.keeps
  rw [hc.awaitsAgree, hio] at h
  exact Classical.byContradiction fun h0 => nomatch (if_neg h0).symm.trans h

/-- A thread with the same kept registers, the same words the lines use, and the same rooms holds the registers `V` that
    differ from `R` in locks and their places alone, if the places are right. -/
theorem Holds.turned {V : Regs} (h : Holds P R B L p) (hr : ∀ g, scratch g = false → q.reg g = p.reg g)
    (hw : ∀ l, I.base ≤ l → l < I.base + I.own → S.wordOf q.view l = S.wordOf p.view l)
    (hL : ∀ c ∈ L, ∀ l, c.1 ≤ l → l < c.1 + c.2 → S.wordOf q.view l = S.wordOf p.view l) (hm : q.mapped = p.mapped)
    (hV : V.Words) (hn : V.num = R.num) (hg : V.msg = R.msg) (ha : ∀ a, I.cell a = none → V.arr a = R.arr a)
    (hP : Places I V q) : Holds P V B L q := by
  have hs : ∀ {r ρ}, P.Is r ρ → seat q r = seat p r := fun {r ρ} hi => by
    rw [seat, seat]
    cases h1 : cellOf r with
    | reg g => exact hr g (cellOf_reg h1).1
    | slot i =>
      show S.wordOf q.view (q.reg .rbp / 8 + i) = S.wordOf p.view (p.reg .rbp / 8 + i)
      rw [hr _ rfl, h.fixed.first]
      exact hw _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (hi.placed i h1) _)
  refine ⟨⟨(hr _ rfl).trans h.fixed.base, (hr _ rfl).trans h.fixed.zero8, (hr _ rfl).trans h.fixed.zero9,
    (hr _ rfl).trans h.fixed.zero10, h.fixed.small⟩, hV, fun x hx => by rw [hn]; exact (hs hx).trans (h.num x hx),
    fun x hx => by rw [hg]; exact (hs hx).trans (h.msg x hx), fun a ws hb hw' => ?_,
    fun a b ws vs h1 h2 h3 h4 => h.apart a b ws vs h1 h2 (ha a h1 ▸ h3) (ha b h2 ▸ h4), fun c hc => ?_, h.off,
    fun c hc => ?_, fun hn => ?_, hP⟩
  · have hc := h.cell a ws hb (ha a hb ▸ hw')
    refine ⟨hc.is, hc.size, (hs hc.is).trans hc.at_, (hs hc.size).trans hc.len, hc.room, fun i w hi => ?_⟩
    rw [hL _ hc.room _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp hi).1 _)]
    exact hc.words i w hi
  · obtain ⟨a, ws, h1, h2, h3⟩ := h.live c hc
    exact ⟨a, ws, h1, (ha a h1).trans h2, h3⟩
  · rw [hm]
    exact h.rooms c hc
  · rw [hm]
    exact h.own hn

/-- The same registers. -/
theorem Holds.like (h : Holds P R B L p) (hr : ∀ g, scratch g = false → q.reg g = p.reg g)
    (hw : ∀ l, I.base ≤ l → l < I.base + I.own → S.wordOf q.view l = S.wordOf p.view l)
    (hL : ∀ c ∈ L, ∀ l, c.1 ≤ l → l < c.1 + c.2 → S.wordOf q.view l = S.wordOf p.view l)
    (hp : ∀ a c, I.cell a = some c → R.mine a ≠ none → S.wordOf q.view c = S.wordOf p.view c)
    (hm : q.mapped = p.mapped) : Holds P R B L q :=
  h.turned hr hw hL hm h.words rfl rfl (fun _ _ => rfl)
    (h.places.same rfl (fun _ _ _ _ => id) fun a ws c h1 h2 => hp a c h1 (h.places.word a ws c h2 h1).1)

/-- The same where one register of the text got the number `v`. -/
theorem Holds.wrote (h : Holds P R B L p) (hr : P.Is r .num) (hv : v < 2 ^ 64)
    (hq : ∀ g, scratch g = false → cellOf r ≠ .reg g → q.reg g = p.reg g) (hg : ∀ g, cellOf r = .reg g → q.reg g = v)
    (hi : ∀ i, cellOf r = .slot i → S.wordOf q.view (I.base + i) = v)
    (hw : ∀ l, I.base ≤ l → l < I.base + I.own → (∀ i, cellOf r = .slot i → l ≠ I.base + i) →
      S.wordOf q.view l = S.wordOf p.view l)
    (hL : ∀ c ∈ L, ∀ l, c.1 ≤ l → l < c.1 + c.2 → S.wordOf q.view l = S.wordOf p.view l)
    (hp : ∀ a c, I.cell a = some c → R.mine a ≠ none → S.wordOf q.view c = S.wordOf p.view c)
    (hm : q.mapped = p.mapped) : Holds P (R.set r v) B L q := by
  refine (h.setNum hr hv).like (fun g h1 => ?_) (fun l h1 h2 => ?_) (fun c hc l h1 h2 => ?_) (fun a c h1 h2 => ?_)
    (hm.trans put_mapped.symm)
  · rw [Pt.put]
    cases h2 : cellOf r with
    | reg g' =>
      show q.reg g = if g = g' then S.word v else p.reg g
      by_cases e : g = g'
      · rw [if_pos e, word_small hv, e]
        exact hg g' h2
      · rw [if_neg e]
        exact hq g h1 (by rw [h2]; exact fun h3 => e (by cases h3; rfl))
    | slot i => exact hq g h1 (by rw [h2]; exact nofun)
  · rw [Pt.put]
    cases h3 : cellOf r with
    | reg g => exact hw l h1 h2 (by rw [h3]; exact nofun)
    | slot i =>
      show _ = S.wordOf (S.storeWord p.view (p.reg .rbp / 8 + i) v) l
      rw [h.fixed.first]
      by_cases e : l = I.base + i
      · rw [e, S.wordOf_store hv]
        exact hi i h3
      · rw [S.wordOf_other e]
        exact hw l h1 h2 fun j h4 => by rw [h3] at h4; cases h4; exact e
  · rw [word_put h.fixed hr.placed (.inr (h.behind hc h1))]
    exact hL c hc l h1 h2
  · rw [word_put h.fixed hr.placed (P.cells a c h1).2.2.2]
    exact hp a c h1 h2

end Gabbro.Core.Lang.M0a.OnS
