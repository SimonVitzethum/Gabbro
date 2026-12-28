module

public import Core.Trusted.Proofs.Code
public import Core.Trusted.Proofs.AB.Several.Beside.Hands
public import Core.Trusted.Proofs.AB.Several.Beside.Place
public import Core.Trusted.Proofs.AB.Several.Memory.Open

/-
  The outside parties beside an execution of B with several contexts (`Beyond`): A holds for them every handle B ever
  gave them, and a word one of them wrote is open to it still. What B lets an outside party do (`Foreign`), A lets it do
  (`Beyond.answer`), and a step of A that does what the next event does keeps the account (`Beyond.does`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {decl : Decl} {hw : Hw} {k₀ n : Nat} {s : State} {st : Step} {e : Ev}

/-- What B lets an outside party do in the scope: read and write through a handle it holds or a translation it kept,
    make a cell, pass a handle on, flush its translations. -/
def Foreign (x : Execution) (decl : Decl) (hw : Hw) (i : Nat) (e : Ev) : Prop :=
  (∃ h ev, e = .access h ev none 0 ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧
    ev.part = {} ∧ (ev.base = none ∧ ev.exch = none) ∧ (ev.kind = .write → hw.dmaCoherent = true) ∧
        (hw.confined ev.ctx = true →
      (x.Holds ev.ctx h i ∨ x.StaleBefore hw ev.ctx h i) ∧ (ev.kind = .write → h.write = true) ∧
      ∃ n c' size o lb k pu du ly shp, x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∧
        (k = .key → x.StaleBefore hw ev.ctx h i) ∧ OnPages hw h.base size ev.loc)) ∨
  (∃ c base size gen owner label kd purpose,
    e = .alloc c base size gen owner label kd purpose 0 (rawLayout size) label ∧ (kd = .data ∨ kd = .device) ∧ 0 < size
        ∧
    base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
    gen = ((x.cellsAt i base).elim 0 fun c => c.2.1 + 1) ∧ label = decl.clearance c ∧ c < 2 ^ 64) ∨
  (∃ c d h shp, (e = .grant c d h none shp ∨ e = .share c d h shp) ∧ decl.device d = false ∧ shp = decl.clearance c ∧
    x.Holds c h i ∧ c < 2 ^ 64) ∨
  ∃ c l g, e = .flushDev c l g

theorem Foreign.shared {i : Nat} (h : Foreign x decl hw i e) : e.Shared := by
  rcases h with ⟨h, ev, rfl, h1, h2, h3, h4, -⟩ | ⟨_, _, _, _, _, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl | rfl, -⟩ | ⟨_,
      _, _, rfl⟩
  · exact ⟨.inr h2, by rcases h1 with h1 | h1 <;> (rw [h1]; exact nofun), rfl, h3, h4.1⟩
  · trivial
  · rfl
  · trivial
  · trivial

/-- The account of the outside parties before event `n`, the last start being at event `k`. -/
structure Beyond (decl : Decl) (hw : Hw) (x : Execution) (k n : Nat) (s : State) : Prop where
  lent : Lent decl.outside s
  given : ∀ d cap i, decl.outside d = true → k ≤ i → i < n → x.Gives d (toHandle cap) i → cap ∈ s.held d
  bare : ∀ l, ¬ x.SettledFrom k n l → Open decl hw s l
  look : ∀ b cell, s.cells b = some cell → ∃ a c o lb k pu du ly shp,
    x.event a = some (.alloc c b cell.size cell.gen o lb k pu du ly shp) ∧ (cell.kind = .key → k = .key)

theorem Beyond.start (decl : Decl) (hw : Hw) (x : Execution) (dom : Ctx → Domain) :
    Beyond decl hw x 0 0 (State.empty dom none) :=
  ⟨.start _ dom, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => (h fun _ _ _ h => absurd h (Nat.not_lt_zero _)).elim, fun _ _ h => by cases h⟩

/-- A crash takes from the outside parties what they held. -/
theorem Beyond.crash (Y : Beyond decl hw x k₀ n s) : Beyond decl hw x (n + 1) (n + 1) (Step.apply s .crash) := by
  refine ⟨Y.lent.crash, fun _ _ _ _ h h' => absurd h' (Nat.not_lt.mpr h),
    fun _ h => (h fun _ _ h h' => absurd h' (Nat.not_lt.mpr h)).elim, fun b cell h => ?_⟩
  obtain ⟨cell₀, h1, rfl⟩ := Option.map_eq_some_iff.mp (show (s.cells b).map _ = some cell from h)
  exact Y.look b cell₀ h1

/-- What the account reads of the state. -/
theorem Beyond.of (Y : Beyond decl hw x k₀ n s) {s' : State} (h1 : s'.cells = s.cells) (h2 : s'.held = s.held)
    (h3 : s'.capCtxs = s.capCtxs) (h4 : s'.revoked = s.revoked) : Beyond decl hw x k₀ n s' := by
  refine ⟨⟨fun c cap h5 h6 => ?_, by rw [h1]; exact Y.lent.cell⟩, by rw [h2]; exact Y.given, fun l h => ?_,
    by rw [h1]; exact Y.look⟩
  · rw [h2] at h6
    unfold Usable
    rw [h1, h2, h3, h4]
    exact Y.lent.use c cap h5 h6
  · unfold Open
    rw [h1, h2, h4]
    exact Y.bare l h

theorem Beyond.pace (Y : Beyond decl hw x k₀ n s) (h : st.Paces) : Beyond decl hw x k₀ n (st.apply s) := by
  cases st <;> first | exact h.elim | exact Y.of rfl rfl rfl rfl

/-- An event that is only time leaves the account. -/
theorem Beyond.idle (Y : Beyond decl hw x k₀ n s) (he : x.event n = some e) (hi : e.idle = true) :
    Beyond decl hw x k₀ (n + 1) s := by
  refine ⟨Y.lent, fun d cap i h1 h0 h2 h3 => ?_, fun l h => Y.bare l fun h1 => h (h1.on he fun h2 => ?_), Y.look⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h4 | rfl
    · exact Y.given d cap i h1 h0 h4 h3
    · rcases h3 with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ <;> (cases he.symm.trans h; cases hi)
  · cases e <;> first | exact h2.elim | cases hi

section Shared

variable (hP : ∀ i e, x.event i = some e → e.Shared) (hwf : x.WellFormed) (hr : Runtime x)
  (hB : x.Base k₀) (hk : k₀ ≤ n)
include hP hwf hB hk

/-- A handle an outside party holds in B is one it can use in A. -/
theorem Beyond.usable (Y : Beyond decl hw x k₀ n s) (he : x.event n = some e) (hv : s.revoked = [])
    {c : Ctx} (hc : decl.outside c = true) {cap : Cap} (h : x.Holds c (toHandle cap) n) : Usable s c cap := by
  obtain ⟨i, h1, h2, h3⟩ := h
  have h4 : k₀ ≤ i := Nat.le_of_not_lt fun h => by
    rcases hB.cut hwf he hk h with ⟨k, h5 | h5, h6, h7⟩ | ⟨e, h5, h6⟩
    · exact h3 k h6 h7 (.inr (.inr (.inr (.inr (.inr (.inr (.inl h5)))))))
    · exact h3 k h6 h7 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h5))))))))
    · rcases h2 with ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
        ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ <;> (cases h5.symm.trans h; cases h6)
  exact ((Y.lent.use c cap hc (Y.given c cap i hc h4 (hwf.hbForward _ _ h1) h2)).2).resolve_left fun h => by
    rw [hv] at h; cases h

/-- No outside party reaches a cell of the scope through a translation it kept, where a revoke flushes them (row 21). -/
theorem Beyond.fresh (Y : Beyond decl hw x k₀ n s) (E : Even x k₀ n s) (N : Neat x n)
    (he : x.event n = some e)
    (hv : s.revoked = []) (h21 : hw.iommuFlushOnRevoke = true) {c : Ctx} (hc : decl.outside c = true) {h : Handle} :
    ¬ x.StaleBefore hw c h n := by
  rintro ⟨r, h1, -, -, -, h2 | ⟨h2, -, h', h3, h4, h5⟩⟩
  · rw [h21] at h2; cases h2
  obtain ⟨-, cell, h6, h7, h8⟩ := Y.usable hP hwf hB hk he hv hc (cap := ⟨h'.base, h'.gen, h'.write⟩) h5
  rcases h2 with ⟨_, h₁, _, _, h9, h10, h11, -⟩ | ⟨_, _, _, h9, -⟩ | ⟨_, _, _, h9, -⟩
  · refine dead hP hwf.domain N (Nat.le_of_lt (hwf.lt_size he)) h1 h9 (m := cell.size) ?_
    have h12 := E.recorded h6
    rw [h7] at h12
    rw [h10, h11, ← h3, ← h4, show h'.gen = cell.gen from h8]
    exact h12
  · exact hP _ _ h9
  · exact hP _ _ h9

include hr

/-- What B lets an outside party do, A lets it do. -/
theorem Beyond.answer (Y : Beyond decl hw x k₀ n s) (E : Even x k₀ n s) (N : Neat x n) (he : x.event n = some e)
    (hv : s.revoked = []) (h21 : hw.iommuFlushOnRevoke = true) (hpool : hw.pool = none)
    (hw' : ∀ l, s.word l < 2 ^ 64)
    (hc : decl.outside e.ctx = true) (hi : e.idle = false) (hf : Foreign x decl hw n e) :
    ∃ st, OutsideStep decl hw hw.confined hw.faults hw.crashes s st ∧ Does st e ∧ StepFits s st e ∧ st.Lends := by
  rcases hf with ⟨h, ev, rfl, h1, h2, hp1, -, h3, h4⟩ | ⟨c, b, m, g, o, lb, kd, p, rfl, hkd, h1, h2, h3, h4, h5, h6,
      h7⟩ |
    ⟨c, d, h, shp, h1, h2, h3, h4, h5⟩ | ⟨_, _, _, rfl⟩
  · have old : ¬ x.StaleBefore hw ev.ctx h n := Y.fresh hP hwf hB hk E N he hv h21 hc
    -- the step with the value `v`
    have go : ∀ v, v < 2 ^ 64 → (ev.kind = .read → v = s.word ev.loc) → ∃ st, OutsideStep decl hw hw.confined hw.faults
        hw.crashes s st ∧ Does st (.access h ev none 0) ∧ StepFits s st (.access h ev none 0) ∧ st.Lends := by
      intro v h5 h6
      let q := ((s.cells h.base).elim none fun c => c.layout (ev.loc - h.base)).getD (0, 0)
      refine ⟨.access ev.ctx ⟨h.base, h.gen, h.write⟩ ⟨ev.ctx, ev.kind, ev.loc, .rlx, v, none, q.2, q.1, 0, {}, none,
          none⟩
          none 0,
        ⟨hc, h3, fun h7 => ?_, rfl, h1, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, h5, fun h7 =>
            ⟨fun _ => h6 h7, fun _ => .inl
            (h6 h7)⟩⟩,
        .access rfl rfl rfl rfl h2 hp1 (fun h => by rw [h2] at h; cases h), (fun _ h => by cases h), trivial⟩
      obtain ⟨h8, h9, i, c', m, o, lb, k, pu, du, ly, shp, h10, h11, h12⟩ := h4 h7
      obtain ⟨h13, cell, h14, h15, h16⟩ := Y.usable hP hwf hB hk he hv hc (cap := ⟨h.base, h.gen, h.write⟩)
        (h8.resolve_right old)
      obtain ⟨a, _, _, _, k', _, _, _, _, h17, h18⟩ := Y.look _ _ h14
      have h19 : a = i := Classical.byContradiction fun h19 => by
        rw [← show h.gen = cell.gen from h16] at h17
        exact (hr.freshGen a i _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h19 h17 h10).elim
      subst h19
      obtain ⟨-, -, hm, -, -, -, hk, -⟩ := Ev.alloc.inj (Option.some.inj (h17.symm.trans h10))
      subst hm hk
      refine .inl ⟨h13, h9, .inl ⟨by rw [hv]; exact List.not_mem_nil, cell, h14, h16, fun h => old (h11 (h18 h)), h12,
        fun _ _ => ?_⟩⟩
      show cell.layout (ev.loc - h.base) = none ∨ cell.layout (ev.loc - h.base) = some (q.1, q.2)
      have hq : q = (cell.layout (ev.loc - h.base)).getD (0, 0) := by
        show ((s.cells h.base).elim none fun c => c.layout (ev.loc - h.base)).getD (0, 0) = _
        rw [show s.cells h.base = some cell from h14]
        rfl
      rw [hq]
      cases cell.layout (ev.loc - h.base) with
      | none => exact .inl rfl
      | some p => exact .inr rfl
    rcases h1 with h1 | h1
    · exact go (ev.value % 2 ^ 64) (Nat.mod_lt _ (Nat.two_pow_pos 64)) fun h => by rw [h1] at h; cases h
    · exact go _ (hw' _) fun _ => rfl
  · obtain ⟨h8, h9⟩ := E.place hP hwf hr N he h5
    have go : ∀ k : Kind, (k = .data ∨ k = .device) → kd = toCellKind k false →
      ∃ st, OutsideStep decl hw hw.confined hw.faults hw.crashes s st ∧
        Does st (.alloc c b m g o lb kd p 0 (rawLayout m) lb) ∧
        StepFits s st (.alloc c b m g o lb kd p 0 (rawLayout m) lb) ∧ st.Lends := fun k hk hq =>
      ⟨.alloc c b m lb k p 0 (rawLayout m) false lb, ⟨hc, rfl, rfl, hk, h1, rfl, h6, fun _ _ h => (by
      rw [E.dur] at h; cases h), h8, h9, rfl, h2, h3, h4, h7,
      Hw.offPool_none hpool⟩, .alloc, ⟨h5.trans (E.count b), hq⟩, trivial⟩
    rcases hkd with rfl | rfl
    · exact go .data (.inl rfl) rfl
    · exact go .device (.inr rfl) rfl
  · have h6 : e.ctx = c := by rcases h1 with rfl | rfl <;> rfl
    rw [h6] at hc
    have h7 := Y.usable hP hwf hB hk he hv hc (cap := ⟨h.base, h.gen, h.write⟩) h4
    refine ⟨.share c d ⟨h.base, h.gen, h.write⟩ shp, ⟨hc, h2, h7, h3, h5⟩, ?_, trivial, trivial⟩
    rcases h1 with rfl | rfl
    · exact .lend
    · exact .share
  · cases hi

end Shared

/-- A relaxed write of an outside party goes through a handle that leaves its word open to it. -/
theorem open_after (h21 : hw.iommuFlushOnRevoke = true) (hv : s.revoked = []) {c : Ctx} {via : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} (h : OutsideStep decl hw hw.confined hw.faults hw.crashes s (.access c via ev a d))
    (h1 : memorySafeAt s (.access c via ev a d)) (hk : ev.kind.writes = true) : Open decl hw s ev.loc := by
  obtain ⟨⟨h2, cell, h3, h4, h5⟩, -, cell', h6, h7, h8, h9, -⟩ := h1
  cases h3.symm.trans h6
  refine ⟨c, via, cell, h.1, h2, h9 (.inl hk), h3, h4, h5, h7, h8, fun h10 => ?_, by rw [hv]; exact List.not_mem_nil⟩
  have old : ¬ StaleAllowed hw s c via := by
    rintro (h11 | ⟨-, -, h11⟩)
    · rw [h21] at h11; cases h11
    · exact h11 cell h3 h5.symm h4
  rcases h.2.2.1 h10 with ⟨-, -, ⟨-, c₁, h11, -, h12, -⟩ | ⟨h11, -⟩⟩ | ⟨-, h11, -⟩
  · cases h3.symm.trans h11
    exact h12
  · exact absurd h11 old
  · exact absurd h11 old

/-- The step of an event that passes a handle on passes the same handle on. -/
theorem Does.passes (h : Does st e) {c d shp : Nat} {cap : Cap} {a : Option Nat}
    (he : e = .grant c d (toHandle cap) a shp ∨ e = .share c d (toHandle cap) shp) :
    (∃ a, st = .grant c d cap a shp) ∨ st = .share c d cap shp := by
  have same : ∀ {cap cap' : Cap}, toHandle cap = toHandle cap' → cap = cap' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    cases h
    rfl
  rcases he with he | he <;> cases h <;> first | cases he | skip
  · obtain ⟨rfl, rfl, h, -, rfl⟩ := Ev.grant.inj he
    exact .inl ⟨_, by rw [same h]⟩
  · obtain ⟨rfl, rfl, h, -, rfl⟩ := Ev.grant.inj he
    exact .inr (by rw [same h])
  · obtain ⟨rfl, rfl, h, rfl⟩ := Ev.share.inj he
    exact .inr (by rw [same h])

/-- A step that does what the next event does keeps the account. -/
theorem Beyond.does (Y : Beyond decl hw x k₀ n s) (he : x.event n = some e) (h : Does st e) (hf : StepFits s st e)
    (hd : decl.outside st.ctx = false ∨ st.Lends) (h1 : memorySafeAt s st) (h2 : confinementAt s st)
    (h4 : ∀ c v d shp, st = .free c v d shp → ∀ c' cap, decl.outside c' = true → cap ∈ s.held c' →
      cap.loc = v.loc → cap.gen ≠ v.gen) (hv : s.revoked = [])
    (h5 : ∀ c via ev a d, st = .access c via ev a d → ev.kind.writes = true → ev.order ≠ .na → Open decl hw s ev.loc) :
    Beyond decl hw x k₀ (n + 1) (st.apply s) := by
  have ht := h.tracked
  refine ⟨Y.lent.step ht h1 h2 h4 hv, fun d cap i h6 h0 h7 h8 => ?_, fun l h6 => ?_, fun b cell h6 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact outside_keeps ht hd h6 (Y.given d cap i h6 h0 h9 h8)
    · rcases h8 with ⟨_, _, _, _, _, _, _, _, h9, h10⟩ | ⟨_, _, _, _, _, _, _, _, _, h9, -⟩ | ⟨_, _, _, h9⟩ |
        ⟨_, _, h9⟩ | ⟨_, _, h9, -⟩ | ⟨_, _, _, h9, -⟩ <;> cases he.symm.trans h9
      rotate_left
      · cases h
      · rcases (h.passes (.inl rfl)) with ⟨a, rfl⟩ | rfl
        all_goals
          show cap ∈ (if d = d then _ else _)
          rw [if_pos rfl]
          exact mem_given.mpr (.inl rfl)
      · rcases (h.passes (a := none) (.inr rfl)) with ⟨a, rfl⟩ | rfl
        all_goals
          show cap ∈ (if d = d then _ else _)
          rw [if_pos rfl]
          exact mem_given.mpr (.inl rfl)
      · cases h
      · cases h
      · cases h
        show cap ∈ (if d = d then _ else _)
        rw [if_pos rfl]
        refine List.mem_cons.mpr (.inl ?_)
        obtain ⟨b, g, w⟩ := cap
        cases (show w = true from h10)
        have h11 : g = (s.cells b).elim 0 fun c => c.gen + 1 := hf.1
        rw [h11]
        rfl
  · have h7 : Open decl hw s l := by
      by_cases h8 : e.Loose l
      · cases h <;> first | exact h8.elim | skip
        rename_i g1 g2 g3 g4 g5 g6 g7
        rw [← h8.2.1, g4]
        exact h5 _ _ _ _ _ rfl (g3 ▸ h8.1) (g5 ▸ h8.2.2)
      · exact Y.bare l fun h9 => h6 (h9.on he h8)
    exact h7.step ht hd h1 h4 hv
  · cases h with
    | @alloc c b' m lb pu d d' g o k k' ly ex shp =>
      replace h6 : (if b = b' then some _ else s.cells b) = some cell := h6
      split at h6
      · rename_i hb
        subst hb
        cases h6
        refine ⟨n, c, o, lb, k', pu, d', ly, shp, by rw [he, show g = _ from hf.1], fun h7 => ?_⟩
        refine hf.2.trans ?_
        rw [show k = .key from h7]
        cases ex with
        | false => rfl
        | true => cases (show k = .key from h7).symm.trans (h1.2.2.1 rfl)
      · exact Y.look b cell h6
    | @free c d d' shp via =>
      replace h6 : (if b = via.loc then (s.cells via.loc).map _ else s.cells b) = some cell := h6
      split at h6
      · rename_i hb
        obtain ⟨c₁, h7, rfl⟩ := Option.map_eq_some_iff.mp h6
        exact Y.look b c₁ (hb ▸ h7)
      · exact Y.look b cell h6
    | _ => exact Y.look b cell h6

end Gabbro.Core.Axiomatic
