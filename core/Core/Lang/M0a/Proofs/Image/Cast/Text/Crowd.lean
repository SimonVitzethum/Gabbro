module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Explained
public import Core.Lang.M0a.Proofs.Image.Legs.Program

/-
  What a run of the image of a program that starts contexts consists of (`Prog.Ok.crowded`): steps of its threads and
  crashes, each thread of another context, and the marks of a run of machine A without a fault. And the guarantees on
  machine S that rest on this: no clause fails, a context starts once, and what no image does and no header declares.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Each thread runs a context of its own, and one of them context `0`. -/
def Crowd (img : S.SImage) (s : S.SState) : Prop :=
  ∃ γ : Nat → Nat, (∀ k t, s.threads k = some t → img.decl.ctxOf t.entry = some (γ k)) ∧
    (∀ j k t u, s.threads j = some t → s.threads k = some u → γ j = γ k → j = k) ∧
    ∃ k t, s.threads k = some t ∧ γ k = 0

/-- What a run of an image of several contexts consists of. -/
structure Crowded (img : S.SImage) (tr : S.STrace) : Prop where
  quiet : ∀ q ∈ tr, q.2 = .crash ∨ S.Ledger.Tame q.2
  ann : ∀ a, Wide (img.ann a) = true
  code : ∀ a i, img.code a = some i → dry i = true
  marks : ∃ run : Ref.Run, (∀ c, aMarksOf run c = sMarksOf img tr c) ∧ ∀ x ∈ run, isFault x = false
  crowd : ∀ q ∈ tr, Crowd img q.1
  first : img.decl.ctxOf (0, 0) = some 0

variable {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} {tr : S.STrace} {i j k : Nat} {e : S.SEv}

/-- The operations an image of several contexts marks. -/
def wide : S.SOpV → Bool
  | .alloc _ _ label kind _ _ => label == 0 && kind != 1
  | .finishRegion _ r => r
  | .give _ _ _ w => w
  | .clause _ | .finishPrivate _ | .shared | .join _ | .acquire _ _ | .release _ | .mark _ | .require _ => true
  | _ => false

theorem wide_read {o : S.SOp} (h : Wide (some o) = true) (t : S.Thread) : wide (o.read t) = true := by
  cases o <;> first | exact h | rfl | cases h

theorem Crowded.op (h : Crowded img tr) {o : S.SOpV} (ho : tr.op img i = some o) : wide o = true := by
  rw [S.STrace.op] at ho
  have one : ∀ {a : Nat} {x : Option S.Thread}, ((img.ann a).bind fun o => x.map fun t => o.read t) = some o →
      wide o = true := fun {a x} hx => by
    obtain ⟨o', h1, h2⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨t, _, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact wide_read (h1 ▸ h.ann a) t
  have two : ∀ {x : Option S.Thread}, (x.bind fun t => (img.ann t.rip).map fun o => o.read t) = some o →
      wide o = true := fun {x} hx => by
    obtain ⟨t, _, h2⟩ := Option.bind_eq_some_iff.mp hx
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact wide_read (h1 ▸ h.ann t.rip) t
  split at ho
  · exact one ho
  · exact two ho
  · exact two ho
  · exact two ho
  · cases ho

theorem Crowded.not_op (h : Crowded img tr) {o : S.SOpV} (hf : wide o = false) : tr.op img i ≠ some o := fun ho =>
  Bool.false_ne_true (hf.symm.trans (h.op ho))

theorem Crowded.no_key (h : Crowded img tr) {c a : Nat} : ¬ S.LiveKindAt tr img c i 1 a :=
  fun ⟨_, _, label, _, _, ho, _⟩ => h.not_op (o := .alloc _ _ label 1 _ _) (Bool.and_false (label == 0)) ho

theorem Crowded.quiet_at (h : Crowded img tr) (hq : tr[i]? = some (s, e)) : e = .crash ∨ S.Ledger.Tame e :=
  h.quiet _ (List.mem_of_getElem? hq)

theorem Crowded.no_reveal (h : Crowded img tr) (rip : Nat) (entry : Nat × Nat) : img.reveals rip entry = false := by
  rw [S.SImage.reveals]
  split
  · next ha _ =>
    have h1 := h.ann rip
    rw [ha] at h1
    cases h1
  · rfl

theorem use_other {a : Option Msg} {n : Nat} : (7, n) ∉ useMark a := fun h => by
  cases a with
  | none => cases h
  | some _ => cases List.mem_singleton.mp h

/-- The mark of a failing clause is that of a fault. -/
theorem clause_fault {x : Step} (h : (7, 0) ∈ aMarkList x) : isFault x = true := by
  cases x with
  | clause _ b =>
    cases b with
    | false => rfl
    | true => cases List.mem_singleton.mp h
  | grant | crypto =>
    rcases List.mem_append.mp h with h | h
    · exact absurd h use_other
    · cases List.mem_singleton.mp h
  | access _ _ ev =>
    rcases List.mem_append.mp h with h | h
    · exact absurd h use_other
    · cases hb : ev.order.atomic <;> rw [hb] at h <;> first
      | (cases h; done)
      | (cases h with | tail _ h => cases h)
  | send _ _ _ released =>
    rcases List.mem_append.mp h with h | h
    · exact absurd h use_other
    · cases released <;> first | (cases h; done) | (cases h with | tail _ h => cases h)
  | _ => first
    | (cases h; done)
    | (cases List.mem_singleton.mp h; done)
    | (cases h with | tail _ h => cases h with | tail _ h => cases h)

section legs

variable (h : Crowded img tr)

include h

theorem Crowded.askProvenance : S.AskProvenance tr img := fun _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Crowded.current : S.Current tr img := fun _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Crowded.constTime : S.ConstTime tr img := fun _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Crowded.switchesDeclared : S.SwitchesDeclared tr img := fun _ _ _ _ ho => absurd ho (h.not_op rfl)

theorem Crowded.cryptoHygiene : S.CryptoHygiene tr img := by
  refine ⟨fun _ _ _ _ => h.no_key, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h.no_key,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h.no_key, fun _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ rip _ _ _ _ hc => (by cases h.code rip _ hc), fun _ _ _ _ _ label _ _ _ _ _ _ ho => absurd ho
      (h.not_op (Bool.and_false (label == 0))), fun _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ _ _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl), fun _ _ hq => ?_, fun _ _ hq => ?_⟩
  all_goals exact (h.quiet_at hq).elim nofun id

theorem Crowded.ctxKnown : S.CtxKnown tr img := fun _ _ t ht => by
  obtain ⟨q, hq, ht⟩ := Option.bind_eq_some_iff.mp ht
  obtain ⟨γ, h1, _⟩ := h.crowd q (List.mem_of_getElem? hq)
  exact ⟨_, h1 _ t ht⟩

/-- **No clause fails**: the marks of the lines are those of a run of A without a fault. -/
theorem Crowded.clausesKept : S.ClausesKept tr img := fun i b ho => by
  cases b with
  | true => rfl
  | false =>
    have h1 : ∃ s k t, tr.thread i = some k ∧ tr[i]? = some s ∧ s.1.threads k = some t := by
      rw [S.STrace.op] at ho
      split at ho
      · next s k rip hq =>
        obtain ⟨_, _, h2⟩ := Option.bind_eq_some_iff.mp ho
        obtain ⟨t, h3, _⟩ := Option.map_eq_some_iff.mp h2
        exact ⟨_, k, t, by rw [S.STrace.thread, hq]; rfl, hq, h3⟩
      · next s k _ _ _ _ hq =>
        obtain ⟨t, h3, _⟩ := Option.bind_eq_some_iff.mp ho
        exact ⟨_, k, t, by rw [S.STrace.thread, hq]; rfl, hq, h3⟩
      · next s k hq =>
        obtain ⟨t, h3, _⟩ := Option.bind_eq_some_iff.mp ho
        exact ⟨_, k, t, by rw [S.STrace.thread, hq]; rfl, hq, h3⟩
      · next s k hq =>
        obtain ⟨t, h3, _⟩ := Option.bind_eq_some_iff.mp ho
        exact ⟨_, k, t, by rw [S.STrace.thread, hq]; rfl, hq, h3⟩
      · cases ho
    obtain ⟨q, k, t, h2, h3, h4⟩ := h1
    obtain ⟨γ, h5, _⟩ := h.crowd q (List.mem_of_getElem? h3)
    have h6 : tr.ctx img i k = some (γ k) := by
      rw [S.STrace.ctx, S.STrace.threadAt, h3]
      show (q.1.threads k).bind _ = _
      rw [h4]
      exact h5 k t h4
    have h7 : (7, 0) ∈ sMarksOf img tr (γ k) := by
      refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h3).1, ?_⟩
      rw [h2]
      show (if tr.ctx img i k = some (γ k) then (tr.op img i).bind sMarkOf else none) = _
      rw [if_pos h6, ho]
      rfl
    obtain ⟨run, h8, h9⟩ := h.marks
    rw [← h8] at h7
    obtain ⟨st, h10, h11⟩ := List.mem_flatMap.mp h7
    split at h11
    · exact absurd (h9 st h10) (fun h => Bool.false_ne_true (h.symm.trans (clause_fault h11)))
    · cases h11

/-- A thread stays until the machine crashes. -/
theorem Crowded.stays (hr : S.SRun img os hw (S.SState.start os) tr s) {a t : Nat} {u : S.SState} {x : S.Thread}
    (h1 : tr[a]? = some (u, e)) (h2 : u.threads t = some x) : ∀ (d : Nat) {v : S.SState} {e' : S.SEv},
      tr[a + d]? = some (v, e') → (∀ l < d, ∀ w, tr[a + l]? ≠ some (w, .crash)) →
      ∃ y, v.threads t = some y ∧ y.entry = x.entry
  | 0, _, _, h3, _ => by
    cases h1.symm.trans h3
    exact ⟨x, h2, rfl⟩
  | d + 1, v, e', h3, h4 => by
    obtain ⟨w, e'', h5, h6⟩ := hr.before (n := a + d) h3
    obtain ⟨y, h7, h8⟩ := Crowded.stays hr h1 h2 d h5 fun l hl => h4 l (Nat.lt_succ_of_lt hl)
    have h9 := (h.quiet_at h5).resolve_left fun h9 => h4 d (Nat.lt_succ_self d) w (h9 ▸ h5)
    obtain ⟨z, h10, h11, _⟩ := S.Ledger.calm_thread h6 h9.calm h7
    exact ⟨z, h10, h11.trans h8⟩

/-- A context starts once in each start of the machine, and context `0` is started by none. -/
theorem Crowded.oncePerStart (hr : S.SRun img os hw (S.SState.start os) tr s) : S.OncePerStart tr img := by
  have at_ : ∀ {i t}, tr.starts i t → ∃ u e v e' x, tr[i]? = some (u, e) ∧ e ≠ .crash ∧ tr[i + 1]? = some (v, e') ∧
      u.threads t = none ∧ v.threads t = some x := fun {i t} ⟨u, k, n, args, r, ps, h1, h2, h3⟩ => by
    obtain ⟨x, h4⟩ := Option.isSome_iff_exists.mp h3
    obtain ⟨⟨v, e'⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h4
    exact ⟨u, _, v, e', x, h1, nofun, h5, Option.isNone_iff_eq_none.mp h2, h6⟩
  have ctx : ∀ {n v e' t c} {x : S.Thread}, tr[n]? = some (v, e') → v.threads t = some x → tr.ctx img n t = c →
      img.decl.ctxOf x.entry = c := fun {n v e' t c x} h1 h2 h3 => by
    rw [S.STrace.ctx, S.STrace.threadAt, h1] at h3
    change (v.threads t).bind _ = _ at h3
    rwa [h2] at h3
  refine ⟨fun i j t t' c hij h1 h2 h3 h4 => Classical.byContradiction fun hn => ?_, fun i t h1 h2 => ?_⟩
  · obtain ⟨u, e, v, e', x, _, _, a3, _, a5⟩ := at_ h1
    obtain ⟨u', e₁, v', e₂, x', b1, b2, b3, b4, b5⟩ := at_ h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show i + 1 ≤ j from hij)
    have h5 : ∀ l < d, ∀ w, tr[i + 1 + l]? ≠ some (w, .crash) := fun l hl w h5 =>
      hn ⟨i + 1 + l, w, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right _ _), Nat.add_lt_add_left hl _, h5⟩
    obtain ⟨y, h6, _⟩ := h.stays hr a3 a5 d b1 h5
    obtain ⟨z, h7, h8⟩ := h.stays hr a3 a5 (d + 1) b3 fun l hl w h9 => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact h5 l hl w h9
      · cases b1.symm.trans h9
        exact b2 rfl
    obtain ⟨γ, c1, c2, _⟩ := h.crowd _ (List.mem_of_getElem? b3)
    have h9 : γ t = γ t' := Option.some.inj ((c1 _ _ h7).symm.trans ((congrArg _ h8).trans ((ctx a3 a5 h3).trans
      ((ctx b3 b5 h4).symm.trans (c1 _ _ b5)))))
    cases c2 _ _ _ _ h7 b5 h9
    cases h6.symm.trans b4
  · obtain ⟨u, e, v, e', x, a1, a2, a3, a4, a5⟩ := at_ h1
    obtain ⟨γ, b1, _, k, y, b2, b3⟩ := h.crowd _ (List.mem_of_getElem? a1)
    obtain ⟨z, h7, h8⟩ := h.stays hr a1 b2 1 a3 fun l hl w h9 => by
      cases Nat.lt_one_iff.mp hl
      cases a1.symm.trans h9
      exact a2 rfl
    obtain ⟨γ', c1, c2, _⟩ := h.crowd _ (List.mem_of_getElem? a3)
    have h9 : γ' t = γ' k := Option.some.inj ((c1 _ _ a5).symm.trans ((ctx a3 a5 h2).trans (h.first.trans
      ((congrArg some b3).symm.trans ((b1 _ _ b2).symm.trans ((congrArg _ h8).symm.trans (c1 _ _ h7)))))))
    cases c2 _ _ _ _ a5 h7 h9
    cases b2.symm.trans a4

theorem Crowded.holdWithin (hl : ∀ l, img.decl.holdLimit l = none) : S.HoldWithin tr img :=
  ⟨fun _ _ l _ _ _ _ hd => (by cases (hl l).symm.trans hd), fun _ _ l _ _ _ _ _ _ hd => by cases (hl l).symm.trans hd⟩

variable (b : Bare img.decl)

include b

theorem Crowded.budgetsMet : S.BudgetsMet tr img := fun d _ hd => by
  rw [b.budget] at hd
  cases hd

theorem Crowded.crashConsistent : S.CrashConsistent tr img := fun _ _ _ _ _ _ _ => b.recover _

theorem Crowded.protocolsKept : S.ProtocolsKept tr img := fun ch _ hd => by
  rw [b.protocol] at hd
  cases hd

theorem Crowded.releasesDeclared : S.ReleasesDeclared tr img := by
  refine ⟨fun c i j _ => ?_, fun _ _ _ _ _ _ ho => absurd ho (h.not_op rfl),
    fun _ _ _ _ _ _ _ _ ho => absurd ho (h.not_op rfl)⟩
  have none_shown : ∀ k, tr.reveals img k = none := fun k => by
    rw [S.STrace.reveals]
    split
    · split
      · rw [h.no_reveal]
        rfl
      · rfl
    · rfl
  rw [List.countP_eq_zero.mpr fun k _ => by rw [none_shown k]; exact fun h => by cases (Bool.and_eq_true_iff.mp h).2]
  exact Nat.zero_le _

end legs

theorem run_head {s₀ : S.SState} (h : S.SRun img os hw s₀ tr s) : ∀ {a : S.STrace} {q : S.SState × S.SEv}
    {b : S.STrace}, tr = a ++ q :: b → S.SRun img os hw s₀ a q.1 := by
  induction h with
  | nil => exact fun he => absurd he.symm (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  | cons hs _ ih =>
    intro a q b he
    cases a with
    | nil => cases he; exact .nil _
    | cons x a => cases he; exact .cons hs (ih rfl)

variable {p : Prog}

/-- **What a run of the image of a program that starts contexts consists of.** -/
theorem Prog.Ok.crowded (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) (hp : p.Ok)
    (hc : p.code.alone = false) (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : Crowded (M.simage p.text) tr := by
  obtain ⟨-, h2, h3, -⟩ := prog_hw M hp hh
  obtain ⟨h, h1, -, -, -, h5, -, -, -, h9⟩ := hardware M hp hh h2 h3
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  have hx : (M.simage p.text).decl.ctxOf (0, 0) = some 0 := by
    rw [simage_ctx, hr]
    exact hp.ctxOf_first hc
  have run := fun (tr : S.STrace) s hrun hout => ByA.Kept.run (tr := tr) (s' := s) (Prog.Ok.cast hp hc M hr ho hos hh)
    (entry_main hp) (firm_crew hp hc M hr ho hos hh) hrun hout (fun n args r => (hos.mapsAgree n args r).trans (by rw
      [hio])) (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps (hp.rig ⟨h1.1, h1.2.1⟩)
    hp.once (ByA.far_places hp.regs_short) h9 hp.cast_fits h5 hx (Prog.Ok.stage hp ⟨h1.1, h1.2.1⟩ fun _ => 0)
  obtain ⟨γ, B, K, _, ht⟩ := run tr s hrun hout
  obtain ⟨_, X, L, σ, es, a, N, _⟩ := K.met
  refine ⟨ht, wide_simage M hr _, fun a i => dry_simage M hr _, ⟨emitted CEv.emit es, fun c => ?_, N.since.sound⟩,
    fun q hq => ?_, hx⟩
  · rw [N.since.marks, List.take_length]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    have h10 := split_at hi
    have h11 : S.OutsideKeeps (tr.take i) (M.simage p.text) hw hw.confined := ⟨fun j u c b v h =>
      ((ht _ (List.mem_of_mem_take (List.mem_of_getElem? h))).elim nofun id : False).elim, fun j u c b h =>
      ((ht _ (List.mem_of_mem_take (List.mem_of_getElem? h))).elim nofun id : False).elim⟩
    obtain ⟨γ, B, K, _⟩ := run (tr.take i) q.1 (run_head hrun h10) h11
    obtain ⟨_, X, L, σ, es, a, N, _⟩ := K.met
    exact ⟨fun k => (γ k).ctx, fun k t h => (N.mem k t h).2, fun j k t u h h' => N.one j k t u h h',
      N.each 0 ((N.stage.started 0).mpr (.inl rfl))⟩

end Gabbro.Core.Lang.M0a.OnS
