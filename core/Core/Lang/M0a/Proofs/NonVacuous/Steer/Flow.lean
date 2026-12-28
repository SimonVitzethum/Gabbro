module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Steps

/-
  Legs of the list of a run on S that fail at an access faults steer to: outside every region, next to an access of a
  party outside, with a value a loader left; and at a fault of durable memory before a crash.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section labels

variable {img : S.SImage} {τ : S.Taint} {s : S.SState}

theorem taint_fault {k k' : Nat} {r q : S.GReg} {v b : Nat} {f : S.Flags} :
    (S.Taint.step img τ (s, .glitchPc k r v b f)).reg k' q = τ.reg k' q := rfl

theorem taint_move {t : S.Thread} {k k' a w : Nat} {d q : S.GReg} (ht : s.threads k = some t)
    (hc : img.code a = some (.movRI d w)) (hq : q ≠ d) :
    (S.Taint.step img τ (s, .exec k a)).reg k' q = τ.reg k' q := by
  show (S.Taint.step0 img τ (s, .exec k a)).reg k' q = _
  unfold S.Taint.step0
  dsimp only
  rw [ht, hc]
  exact if_neg fun h => hq h.2

/-- The label of what a loader left in a register. -/
theorem left_label {q : S.GReg} (hq : q ≠ .rsp) : S.Taint.start.reg 0 q = 1 <<< 64 := if_neg hq

theorem left_pos : 0 < 1 <<< 64 := by
  rw [Nat.one_shiftLeft]
  exact Nat.two_pow_pos 64

end labels

/-- An instruction reads or writes the word at register `r`, without a mark of its own but that another may see it. -/
structure AtLoad (img : S.SImage) (a : Nat) (r : S.GReg) : Prop where
  code : ∃ d, img.code a = some (.load d ⟨r, 0⟩)
  mark : img.ann a = none
  near : a < 2 ^ 64

structure AtStore (img : S.SImage) (a : Nat) (r c : S.GReg) : Prop where
  code : img.code a = some (.store ⟨r, 0⟩ c)
  near : a < 2 ^ 64

section

variable {p : String} {a b : Nat} {r : S.GReg}

theorem addr_jumped (t : S.Thread) (r : S.GReg) {v : Nat} (a : Nat) (hv : v < 2 ^ 64) :
    (jumped t r v a).addr ⟨r, 0⟩ = v := by
  show S.word ((if r = r then S.word v else _) + 0) = v
  rw [if_pos rfl, Nat.add_zero]
  exact (Nat.mod_mod _ _).trans (Nat.mod_eq_of_lt hv)

theorem access_load {tr : S.STrace} {img : S.SImage} {i k : Nat} {s : S.SState} {t : S.Thread} {d : S.GReg} {o : S.Mem}
    (h : tr[i]? = some (s, .exec k a)) (ht : s.threads k = some t) (hc : img.code a = some (.load d o))
    (hm : img.ann a = none) : tr.access img i = some ⟨k, t.addr o, false, 0, false, false⟩ := by
  unfold S.STrace.access
  rw [h]
  dsimp only
  rw [ht, Option.bind_some, hc]
  dsimp only
  rw [hm]
  rfl

/-- A word read outside every region. -/
theorem steer_typed (L : Driven p) (M : AtLoad (stage.simage p) a r) : SRefuted 27 := by
  obtain ⟨d, hc⟩ := M.code
  have U := (on_start (textHost p)).jumped r 0 a
  refine .of_inner L (tr := visited p r 0 a []) (.cons ((on_start _).jump r nought_word M.near)
    (.cons (U.load hc rfl) (.nil _))) rfl fun h => ?_
  rcases (show S.Typed _ _ from h) 1 _ (access_load rfl rfl hc M.mark) with ⟨c, _, _, _, _, _, _, h1, _⟩ | h1 | h1
  · match c with
    | 0 => cases h1
    | 1 =>
      rw [op_exec (t := jumped (first p) r 0 a) rfl rfl, M.mark] at h1
      cases h1
    | _ + 2 => cases h1
  · cases h1.1
  · cases h1.1

/-- An event that orders nothing. -/
def looseEv : S.SEv → Bool
  | .exec .. | .glitch .. | .glitchPc .. | .outside .. | .hwFlip .. => true
  | _ => false

/-- Plain accesses, faults and acts of a party outside order no two steps. -/
theorem no_sync {tr : S.STrace} {img : S.SImage} (hq : tr.all (looseEv ·.2) = true)
    (ha : ∀ {i x}, tr.access img i = some x → x.atomic = false) (i j : Nat) : ¬ tr.Sync img i j := by
  have no : ∀ {P : Prop} {i : Nat} {s : S.SState} {e : S.SEv}, tr[i]? = some (s, e) → looseEv e = false → P :=
    fun h h' => Bool.noConfusion (h'.symm.trans (List.all_eq_true.mp hq _ (List.mem_of_getElem? h)))
  have nd : ∀ s d, ¬ tr.DrainOf img s d := by
    rintro s d ⟨k, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩⟩ <;> exact no h rfl
  have ns : ∀ i t, ¬ tr.starts i t := fun i t ⟨_, _, _, _, _, _, h, _⟩ => no h rfl
  have ne : ∀ i t, ¬ tr.ends i t := by
    rintro i t (⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩) <;> exact no h rfl
  rintro ⟨-, h | ⟨_, _, _, h, _⟩ | ⟨x, _, h, hl, h', hb, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, ⟨_, h, _⟩, _⟩ | ⟨_, h | h⟩ | ⟨_, h | h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩⟩
  · exact nd _ _ h
  · exact nd _ _ h
  · rw [ha h'] at hb
    cases hb
  · exact no h rfl
  · exact ns _ _ h
  · exact ne _ _ h
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl
  · exact no h rfl

theorem hb_thread {tr : S.STrace} {img : S.SImage} (hn : ∀ i j, ¬ tr.Sync img i j) {i j : Nat} (h : S.SHb tr img i j) :
    ∃ k, tr.thread i = some k ∧ tr.thread j = some k := by
  induction h with
  | po _ h1 h2 _ => exact ⟨_, h1, h2⟩
  | sync h => exact absurd h (hn _ _)
  | trans _ _ i1 i2 =>
    obtain ⟨k, h1, h2⟩ := i1
    obtain ⟨k', h3, h4⟩ := i2
    exact ⟨k, h1, Option.some.inj (h2.symm.trans h3) ▸ h4⟩

/-- The start after a party outside wrote a zero at address `0`. -/
def touched (p : String) : S.SState :=
  let s := S.SState.start (textHost p)
  ⟨s.threads, S.setByte s.mem 0 0, s.durable, (none, 0 / 8 * 8, S.read64 s.mem (0 / 8 * 8), []) :: s.stale, s.starts,
    s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩

/-- A party outside writes a word the first thread then reads. -/
theorem met (M : AtLoad (stage.simage p) a r) (ho : (stage.simage p).decl.outside 1 = true) :
    let tr : S.STrace := [(S.SState.start (textHost p), .outside 1 0 0), (touched p, .glitchPc 0 r 0 a flat),
      (putT (touched p) (jumped (first p) r 0 a), .exec 0 a)]
    (∃ s, S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p)) tr s) ∧
      S.OutsideKeeps tr (stage.simage p) looseHw looseHw.confined ∧
      tr.access (stage.simage p) 2 = some ⟨0, 0, false, 0, false, false⟩ := by
  obtain ⟨d, hc⟩ := M.code
  have U0 : On (touched p) (first p) 0 := ⟨rfl, rfl, rfl, rfl, rfl, Nat.zero_le _⟩
  have U := U0.jumped r 0 a
  refine ⟨⟨_, .cons (.outside (Nat.succ_pos 255)) (.cons (U0.jump r nought_word M.near)
    (.cons (U.load hc rfl) (.nil _)))⟩, ⟨fun i s party x v h => ?_, fun i s party x h => ?_⟩, ?_⟩
  · match i with
    | 0 =>
      cases h
      exact ⟨.inl ho, fun h => Bool.noConfusion h⟩
    | 1 => cases h
    | 2 => cases h
    | _ + 3 => cases h
  · match i with
    | 0 => cases h
    | 1 => cases h
    | 2 => cases h
    | _ + 3 => cases h
  · rw [access_load (t := jumped (first p) r 0 a) rfl rfl hc M.mark, addr_jumped _ _ _ nought_word]

/-- The accesses of the run: the read alone. -/
theorem met_only {s₀ s₁ s₂ : S.SState} {f : S.Flags} {i : Nat} {x : S.SAccess}
    (hx : S.STrace.access [(s₀, .outside 1 0 0), (s₁, .glitchPc 0 r 0 a f), (s₂, .exec 0 a)] (stage.simage p) 2 =
      some ⟨0, 0, false, 0, false, false⟩)
    (h : S.STrace.access [(s₀, .outside 1 0 0), (s₁, .glitchPc 0 r 0 a f), (s₂, .exec 0 a)] (stage.simage p) i =
      some x) : x = ⟨0, 0, false, 0, false, false⟩ := by
  match i with
  | 0 => cases h
  | 1 => cases h
  | 2 => exact Option.some.inj (h.symm.trans hx)
  | _ + 3 => cases h

theorem met_touch {tr : S.STrace} {img : S.SImage} {i : Nat} {s : S.SState}
    (h : tr[i]? = some (s, .exec 0 a)) (hx : tr.access img i = some ⟨0, 0, false, 0, false, false⟩) :
    ⟨0, false, 0, 8, false, false⟩ ∈ tr.touches img i := by
  unfold S.STrace.touches
  rw [h]
  dsimp only
  rw [hx]
  exact .head _

/-- A word read while a party outside may write it. -/
theorem steer_raceFree (L : Driven p) (M : AtLoad (stage.simage p) a r)
    (ho : (stage.simage p).decl.outside 1 = true) : SRefuted 2 := by
  obtain ⟨⟨s, hs⟩, hk, hx⟩ := met M ho
  refine .of_run L hs hk fun h => ?_
  have hn := no_sync (img := stage.simage p) rfl fun h => congrArg S.SAccess.atomic (met_only hx h)
  rcases (show S.RaceFree _ _ from h) 0 2 ⟨1, true, 0, 1, true, true⟩ _ 0 (.head _) (met_touch rfl hx) nofun
    ⟨Nat.le_refl 0, Nat.one_pos⟩ ⟨Nat.le_refl 0, Nat.succ_pos 7⟩ (.inl rfl) (fun h => nomatch h.2.1) with h1 | h1
  · obtain ⟨_, h2, _⟩ := hb_thread hn h1
    cases h2
  · obtain ⟨_, _, h2⟩ := hb_thread hn h1
    cases h2

/-- The read says nothing of what a party outside may see. -/
theorem steer_sharedMarked (L : Driven p) (M : AtLoad (stage.simage p) a r)
    (ho : (stage.simage p).decl.outside 1 = true) : SRefuted 28 := by
  obtain ⟨⟨s, hs⟩, hk, hx⟩ := met M ho
  refine .of_run L hs hk fun h => ?_
  have h1 := (show S.SharedMarked _ _ _ from h) 2 _ _ 0 a hx rfl rfl (.inl ⟨0, ⟨1, true, 0, 1, true, true⟩, .head _,
    .inl rfl, Nat.one_pos, Nat.succ_pos 7, ?_⟩)
  · rw [M.mark] at h1
    exact h1.elim nofun nofun
  · rintro ⟨-, c, _, _, _, -, ⟨_, _, _, h1⟩, -⟩
    match c with
    | 0 => cases h1
    | 1 => cases h1
    | 2 =>
      rw [op_exec (t := jumped (first p) r 0 a) rfl rfl, M.mark] at h1
      cases h1
    | _ + 3 => cases h1

/-- A register a loader left is read before the text writes it. -/
theorem steer_noDownFlow (L : Driven p) (na : a < 2 ^ 64) (h1 : ∀ d v, (stage.simage p).code a ≠ some (.movRI d v))
    (h2 : ∀ x y, (stage.simage p).code a ≠ some (.cmp x y)) : SRefuted 9 := by
  refine .of_inner L (tr := [(S.SState.start (textHost p), .glitchPc 0 .rax 0 a flat),
    (putT (S.SState.start (textHost p)) (jumped (first p) .rax 0 a), .hwFlip 18 0)])
    (.cons ((on_start _).jump .rax nought_word na) (.cons (.hwFlip (.inr ⟨rfl, rfl⟩)) (.nil _))) rfl fun h => ?_
  have h3 := (show S.NoDownFlow _ _ from h).2.1 1 0 _ rfl
  have key : ∀ {reg : S.GReg → Nat} {flag rip : Nat}, rip = a → (stage.simage p).ClearsFirst reg flag rip →
      reg .rax &&& (1 <<< 64) = 0 := fun hr h => by
    cases h with
    | clean h _ => exact h _
    | const h _ => exact absurd (hr ▸ h) (h1 _ _)
    | cmp h _ _ _ => exact absurd (hr ▸ h) (h2 _ _)
  have h4 : (1 <<< 64) &&& (1 <<< 64) = 0 := key (rip := (jumped (first p) .rax 0 a).rip) rfl h3
  rw [Nat.and_self] at h4
  exact Nat.lt_irrefl 0 (h4 ▸ left_pos)

/-- A fault breaks what durable memory keeps, and the machine stops. -/
theorem steer_crashConsistent (L : Driven p) {x : Nat} (hx : (textHost p).persistent x = true)
    (hr : (stage.simage p).decl.recover (S.setByte (fun _ => 0) x 1) = false) : SRefuted 18 := by
  have h0 : (S.SState.start (textHost p)).durable = fun _ => 0 := by
    funext y
    show (if _ then 0 % 256 else 0) = 0
    split <;> rfl
  refine .of_inner L (tr := [(S.SState.start (textHost p), .fault x 1), (_, .crash)])
    (.cons (.fault (.inl rfl) (Nat.succ_lt_succ (Nat.succ_pos 254))) (.cons (.crash rfl) (.nil _))) rfl fun h => ?_
  have h1 := (show S.CrashConsistent _ _ from h) 1 _ _ _ (.inl rfl) rfl (.inl h0)
  have h2 : (stage.simage p).decl.recover (if (textHost p).persistent x = true then
      S.setByte (S.SState.start (textHost p)).durable x 1 else (S.SState.start (textHost p)).durable) = true := h1
  rw [if_pos hx, h0, hr] at h2
  cases h2

end

end Gabbro.Core.Lang.M0a
