module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Mask
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Secret
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Spared

/-
  A small text sends a register it never wrote, one that lies in memory. A fault that sets a bit of it makes it send
  something else than zero, and no run without a fault does: such a run is one on hardware without faults, a story of
  the lines, in which the register is zero. So the leg that masks the faults the text declares fails, with every row
  selected but the one that rules faults of memory out.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What the loader maps for a text whose tree has registers in memory. -/
theorem named_loaded {M : CodeModel} (ho : M.ownMemory = ownMemory) {ds : List DeclLine} {k : KCode}
    (h : namedOk ds k = true) (h0 : k.whole.room ≠ 0) (hp : (pageBytes k.whole.room).beq 4096 = true) :
    M.loaded (namedText ds k h) = [(ownBase, 4096)] := by
  have hk : k.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨k, rfl⟩)
  rw [CodeModel.loaded_page, ho, ownMemory, formsOf_one (named_entries h), List.headD_cons, named_text h,
    splitText_core hk, readCode_lines hk, Option.bind_some, if_neg h0, Nat.eq_of_beq_eq_true hp, List.length_singleton,
    Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  exact OnS.in_range (ownBase, 4096) (Nat.le_refl _) OnS.own_page rfl
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _) OnS.own_high)

/-- What the text declares: one fault, and no mark where it is found. -/
def bareDecls : List DeclLine := faultyHead [.faults 1 none]

/-- It sends a register it never wrote. -/
def bareTree : KCode := .atom (.send 0 5 0) .done

theorem bare_named : namedOk bareDecls bareTree = true := rfl
theorem bare_rows : rowsOk bareDecls = true := rfl
theorem bare_modest : modestOk bareDecls bareTree 1 = true := rfl
theorem bare_keyless : (bareTree.whole.fullImage.all fun x => keylessI x.1) = true := rfl

theorem bare_loaded : (8 * OnS.ownWord, 4096) ∈ stage.loaded (namedText bareDecls bareTree bare_named) := by
  rw [named_loaded stage_ownMemory bare_named nofun rfl]
  exact List.mem_singleton.mpr rfl

theorem bare_ruled : Ruled bareTree.whole 0 fun _ => .num := by
  refine ⟨⟨_, ⟨rfl, rfl, rfl, rfl⟩, _, ⟨rfl, rfl⟩, rfl⟩, nofun, .inr (.inl rfl), ?_⟩
  refine fine_atom ⟨fun h => h rfl, trivial, fun _ => trivial⟩ fun ev S h => ?_
  cases h
  exact fine_atom ⟨id, fun _ => rfl, fun _ => trivial⟩ fun ev S h => nomatch h

/-- Where the story stands. -/
inductive BareAt : OnS.Mid → Prop where
  | send : BareAt (.first bareTree.whole)
  | stop {R B} : BareAt ⟨R, B, [], KCode.done.whole, [], false⟩
  | over {R B} : BareAt ⟨R, B, [], .done, [], true⟩

/-- The story sends only zeros. -/
theorem bare_story {l : List (Option OnS.Deed)} {u : OnS.Mid} (h : OnS.Story (.first bareTree.whole) l u) :
    BareAt u ∧ ∀ c v, some (OnS.Deed.send c v) ∈ l → v = 0 := by
  induction h with
  | nil => exact ⟨.send, fun _ _ h => nomatch h⟩
  | step _ h ih =>
    refine ⟨?_, ih.2⟩
    cases ih.1 with
    | send => cases h
    | stop => cases h; exact .over
    | over => cases h
  | deed _ h ih =>
    cases ih.1 with
    | send =>
      cases h with
      | send h =>
        refine ⟨.stop, fun c v h => (List.mem_append.mp h).elim (ih.2 c v) fun h => ?_⟩
        cases List.mem_singleton.mp h
        rfl
    | stop => cases h
    | over => cases h
  | crash _ ih =>
    refine ⟨.send, fun c v h => (List.mem_append.mp h).elim (ih.2 c v) fun h => ?_⟩
    cases List.mem_singleton.mp h

/-- What the story shows on a channel is zero. -/
theorem bare_shown {X : List OnS.Shown} {N : List (Nat × Nat)} {u : OnS.Mid}
    (h : OnS.Told (.first bareTree.whole) X N u) {ch q v : Nat} {b : List Nat} (hx : (0, true, ch, q, v, b) ∈ X) :
    v = 0 := by
  obtain ⟨l, h1, rfl, -⟩ := h
  obtain ⟨d, h2, h3⟩ := List.mem_filterMap.mp hx
  match d, h3 with
  | none, h3 => cases h3
  | some (.look _ (some _)), h3 => cases h3
  | some (.send c w), h3 =>
    cases h3
    exact (bare_story h1).2 _ _ h2

/-- What a context sent came from a call. -/
theorem exchange_call {img : S.SImage} {tr : S.STrace} {c ch q v : Nat} {l : List Nat}
    (h : (true, ch, q, v, l) ∈ S.exchanges img tr c) :
    ∃ s k n args r ps, (s, S.SEv.call k n args r ps) ∈ tr ∧ img.io.output n args = some (ch, q, v) := by
  obtain ⟨i, -, h⟩ := List.mem_filterMap.mp h
  split at h
  · rename_i h1
    split at h
    · split at h
      · rename_i h2
        cases h
        exact ⟨_, _, _, _, _, _, List.mem_of_getElem? h1, h2⟩
      · cases h
      · cases h
    · cases h
  · cases h

/-- The first byte of the first word of private memory. -/
def bareByte : Nat := 8 * 2 ^ 29

/-- A fault sets the lowest bit of a word of the memory at the start. -/
theorem struck_word (l : Nat) : S.setByte (fun _ => 0) (8 * l) 1 = Cells.bytes [(l, 1)] := by
  refine Eq.trans ?_ (Cells.writes [] l 1)
  funext x
  show (if x = 8 * l then 1 % 256 else 0) = S.write64 (fun _ => 0) (8 * l) 1 x
  unfold S.write64
  split
  · rename_i h
    rw [h, if_pos ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos 7)⟩, Nat.sub_self, Nat.pow_zero, Nat.div_one]
  · split
    · rename_i h1 h2
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne h2.1 fun h => h1 h.symm))
      rw [hn, Nat.div_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero n) (Nat.lt_of_sub_eq_succ rfl))]
    · rfl

/-- The state after a fault that sets the byte `a`. -/
def bitten (p : String) (a : Nat) : S.SState :=
  { S.SState.start (textHost p) with
    mem := S.setByte (S.SState.start (textHost p)).mem a 1,
    durable := if (textHost p).persistent a then S.setByte (S.SState.start (textHost p)).durable a 1
      else (S.SState.start (textHost p)).durable,
    stale := (none, a / 8 * 8, S.read64 (S.SState.start (textHost p)).mem (a / 8 * 8), []) ::
      (S.SState.start (textHost p)).stale }

/-- One fault before a run without any. -/
theorem struck_once {tr : S.STrace} {s : S.SState} {a v : Nat} (h : ∀ q ∈ tr, ∀ a v, q.2 ≠ .fault a v) :
    S.faultsIn ((s, .fault a v) :: tr) = 1 := by
  refine (congrArg (fun l => (a / 8 :: l).eraseDups.length) (List.filterMap_eq_nil_iff.mpr fun q hq => ?_)).trans rfl
  split
  · exact (h q hq _ _ (by assumption)).elim
  · rfl

theorem stance_hit (p : String) (l : Nat) : StanceFrom (bitten p (8 * l)) p [] (bitten p (8 * l)) [(l, 1)] begun := by
  refine ⟨.nil _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, fun _ => rfl⟩
  show S.setByte (S.SState.start (textHost p)).mem _ 1 = _
  rw [start_mem, ← struck_word]
  rfl

theorem bare_walk : ((walkC 0 (KCode.whole.image bareTree) 23 [(2 ^ 29, 1)] begun).map fun w =>
    (w.2.2.2, w.2.2.1[22]?)) = some (true, some (.call 0 1 [0, 0, 1, 0, 0, 0] 0 [], none)) := rfl

section bare

variable {p : String} (T : Speaks bareDecls bareTree p) (hl : (8 * OnS.ownWord, 4096) ∈ stage.loaded p)

include T hl

/-- A run without a fault sends only zeros. -/
theorem bare_run {tr : S.STrace} (hr : S.Runs (stage.simage p) (textHost p) (calmHw p true) tr)
    (h0 : S.faultsIn tr = 0) {ch q v : Nat} {b : List Nat}
    (h : (true, ch, q, v, b) ∈ S.exchanges (stage.simage p) tr 0) : v = 0 := by
  have A := T.follows (T.modest bare_modest (Nat.le_of_ble_eq_true rfl) fun _ => hl)
  have hr' : S.Runs (stage.simage p) (textHost p) (calmHw p false) tr :=
    ⟨hr.1.imp fun _ h => run_spared false h (no_fault h0), A.keeps hr.2⟩
  have R := A.recounted bare_ruled (calm_quiet p) hr'
  obtain ⟨s, k, m, args, r, ps, h1, h2⟩ := exchange_call h
  rw [image_says] at h2
  obtain ⟨N, u, h3⟩ := R.told
  exact bare_shown h3 (List.mem_filterMap.mpr ⟨_, h1, call_shown (R.own _ h1 k m args r ps rfl) h2⟩)

omit hl in
theorem bare_faults : (stage.simage p).decl.faults = some (1, none) := by
  show (Decl.ofText p).faults = _
  unfold Decl.ofText
  dsimp only
  rw [T.lines]
  rfl

/-- After one fault it sends a `1`. -/
theorem bare_sends : ∃ tr, S.Runs (stage.simage p) (textHost p) (calmHw p true) tr ∧ S.faultsIn tr ≤ 1 ∧
    ∃ ch q b, (true, ch, q, 1, b) ∈ S.exchanges (stage.simage p) tr 0 := by
  obtain ⟨⟨u, m, x, y⟩, h1, h2⟩ := Option.map_eq_some_iff.mp bare_walk
  obtain ⟨rfl, h2⟩ := Prod.mk.inj h2
  obtain ⟨tr, s, M, H⟩ := (stance_hit p (2 ^ 29)).walk (fun _ _ _ => T.at_line) (Nat.two_pow_pos 64) 23 h1
  have hk := T.keyless (T.modest bare_modest (Nat.le_of_ble_eq_true rfl) fun _ => hl).alone bare_keyless
  have hs := run_carry (calm_steps p true) hk H.run M.plain
  obtain ⟨s₁, t, h3, h4⟩ := M.at h2
  have h5 : ((S.SState.start (textHost p), S.SEv.fault (8 * 2 ^ 29) 1) :: tr)[23]? =
      some (s₁, .call 0 1 [0, 0, 1, 0, 0, 0] 0 []) := h3
  have h6 := sent_mem h5 h4 (c := 0) (img := stage.simage p) ?_ (o := (0, 0, 1)) ?_
  · refine ⟨_, ⟨⟨s, .cons (.fault (.inl rfl) (Nat.le_of_ble_eq_true rfl)) hs⟩, ?_⟩, ?_, _, _, _, h6⟩
    · refine ⟨fun i s c a v h => ?_, fun i s c a h => ?_⟩ <;>
        rcases List.mem_cons.mp (List.mem_of_getElem? h) with h | h
      · cases h
      · cases M.plain _ h
      · cases h
      · cases M.plain _ h
    · have h0 : S.faultsIn tr = 0 := unfaulted fun q hq a v e => by
        have h := M.plain q hq
        rw [e] at h
        cases h
      exact Nat.le_of_eq (struck_once (no_fault h0))
  · obtain ⟨t', h7, h8⟩ := M.told _ (List.mem_of_getElem? h3)
    cases h4.symm.trans h7
    rw [h8]
    exact T.starts
  · rw [image_says]
    rfl

theorem bare_breaks : ¬ S.FaultsMasked (stage.simage p) (textHost p) (calmHw p true) := by
  intro h
  obtain ⟨tr, h1, h2, ch, q, b, h3⟩ := bare_sends T hl
  obtain ⟨tr', h4, h5, h6, h7⟩ := h.2 1 none (bare_faults T) tr h1 h2
  have h7 : S.exchanges (stage.simage p) tr 0 = S.exchanges (stage.simage p) tr' 0 := (h7 0).1
  rw [h7] at h3
  cases bare_run T hl h4 h5 h3

end bare

theorem masked_calm : Broken 12 := by
  have T := named_speaks bare_named
  refine .of_not (f := true) T.well (T.head rfl) bare_rows ?_ (fun _ => ⟨rfl, rfl⟩) (bare_breaks T bare_loaded)
  rw [show stage.srules.code _ = _ from T.code]
  exact Nat.le_of_ble_eq_true rfl

end Gabbro.Core.Lang.M0a
