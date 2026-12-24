module

public import Core.Lang.M0a.Proofs.Image.Cast.Encodes
public import Core.Lang.M0a.Proofs.Image.Cast.Program
public import Core.Lang.M0a.Proofs.Image.Forward.Hardware
public import Core.Trusted.Proofs.Platform.S.Contract2

/-
  **No run of a program in order that starts contexts and has no lock has a race** (`Prog.Ok.crew_legs`): the image
  the rules make of its text is the images of its contexts, each with its own private memory and with the numbers the
  lines of context 0 know of it (`Prog.Ok.cast`). Such programs exist, and their lowering is whole
  (`Prog.crew_erfuellbar`); the checker accepts none of them until the other theorems about accepted texts are there
  for several contexts (`Prog.staged`). Without a lock no line is of one (`Prog.Ok.unlocked`). For lines of locks the
  theorem is `Cast.legs`; the layout of a program with locks in its image is open. The runs are all of every host and
  machine the text admits, with crashes and parties that keep to their windows. That no thread traps, that no party
  and no host writes into the memory of the program, and that nobody stops a thread is proved, not asked
  (`Crew.tame`). A reset that leaves memory as it is, is excluded by the row the text names for it (`noPartialReset`):
  behind it every first access would race with those before.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) (bare : p.locks = []) (hc : p.crew ≠ [])

theorem entry_main (p : Prog) : p.cast.entry 0 = 0 := by
  show (if (0 : Nat) = 0 then 0 else p.code.mainImage.length + workerRoom * (0 - p.firstStarted)) = 0
  rw [if_pos rfl]

include hp bare hc in
/-- The number a start gives is that of a context no line before started, and the lines know where it is. -/
theorem spawns_of {c : Ctx} (h : c ∈ p.contexts) {t : List Exchange} {s x d : Nat} {on : (Extra.spawn s x d).on = true}
    {S : Regs} (hs : Spot Regs.zero (p.codeOf c) t (.more (.spawn s x d) on) S) :
    c = 0 ∧ S.num x ∉ startsOf t ∧ p.cast.Named (S.num x) x := by
  have h1 := hs.cut (.more (.started (s := s) (c := x) (d := d)))
  have h2 : startsOf (t ++ [.start (S.num x) true]) = startsOf t ++ [S.num x] := startsOf_append _ _
  obtain ⟨rfl, h3, h4⟩ := hp.spawned h (p.new_bare bare _) h1 (h2 ▸ List.mem_append_right _ List.mem_cons_self)
  have h5 := (hp.startsLines h (p.new_bare bare _) h1).nodup (List.nodup_cons.mp p.nodup_contexts).2
  rw [h2] at h5
  refine ⟨rfl, fun h6 => (List.nodup_append.mp h5).2.2 _ h6 _ List.mem_cons_self rfl, ?_⟩
  rw [p.codeOf_zero] at hs
  have h7 := hs.litOf hp.fixed.2 (p.codeOf_zero ▸ hp.codeWords h)
    (List.mem_flatMap.mpr ⟨_, hs.line, List.mem_cons_self⟩) h3
  obtain h8 | ⟨i, b, hb, h8⟩ := p.mem_contexts.mp h4
  · exact absurd h8 h3
  · rw [h8] at h7 ⊢
    exact named_of hp bare hc (List.getElem?_eq_some_iff.mp hb).1 h7.symm

include hp bare hc in
/-- The number a wait gives is that of a context a line before started, and the lines know where it is. -/
theorem joins_of {c : Ctx} (h : c ∈ p.contexts) {t : List Exchange} {x : Nat} {on : (Extra.join x).on = true}
    {S : Regs} (hs : Spot Regs.zero (p.codeOf c) t (.more (.join x) on) S) :
    c = 0 ∧ S.num x ∈ startsOf t ∧ p.cast.Named (S.num x) x := by
  have h1 := hs.cut (.more (.join (c := x)))
  have h2 : S.num x ∈ startsOf t := by
    have := hp.dueAt h (p.new_bare bare _) h1
    rwa [List.append_nil] at this
  obtain ⟨rfl, h3, h4⟩ := hp.spawned h (p.new_bare bare _) h1 (startsOf_append _ _ ▸ List.mem_append_left _ h2)
  refine ⟨rfl, h2, ?_⟩
  rw [p.codeOf_zero] at hs
  have h7 := hs.litOf hp.fixed.2 (p.codeOf_zero ▸ hp.codeWords h)
    (List.mem_flatMap.mpr ⟨_, hs.line, List.mem_cons_self⟩) h3
  obtain h8 | ⟨i, b, hb, h8⟩ := p.mem_contexts.mp h4
  · exact absurd h8 h3
  · rw [h8] at h7 ⊢
    exact named_of hp bare hc (List.getElem?_eq_some_iff.mp hb).1 h7.symm

include hp bare in
theorem part_apart {c d : Ctx} (h : c ∈ p.contexts) (h' : d ∈ p.contexts) (hn : c ≠ d) :
    (p.part c).base + (p.part c).own ≤ (p.part d).base ∨ (p.part d).base + (p.part d).own ≤ (p.part c).base := by
  have main : ∀ i, (p.part 0).base + (p.part 0).own ≤ (p.part (p.firstStarted + i)).base := fun i => by
    rw [(main_lies p).1, (main_lies p).2, part_base]
    exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans ((own_top hp bare).trans (p.spread_le (Nat.zero_le _)))
  have two : ∀ {i j b}, p.crew[i]? = some b → i < j →
      (p.part (p.firstStarted + i)).base + (p.part (p.firstStarted + i)).own ≤ (p.part (p.firstStarted + j)).base := by
    intro i j b hb hij
    rw [part_base, part_base]
    exact (Nat.add_le_add_left (worker_small hp hb) _).trans (p.spread_mono hij)
  rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩ <;> rcases p.mem_contexts.mp h' with rfl | ⟨j, b', hb', rfl⟩
  · exact absurd rfl hn
  · exact .inl (main j)
  · exact .inr (main i)
  · rcases Nat.lt_trichotomy i j with h1 | rfl | h1
    · exact .inl (two hb h1)
    · exact absurd rfl hn
    · exact .inr (two hb' h1)

theorem cast_opens (p : Prog) (c : Ctx) : p.cast.opens c = [] := by
  rw [Cast.opens]
  split <;> rfl

/-- A program in order without a lock has no line of one. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Ok.unlocked (hp : p.Ok) (bare : p.locks = []) {c : Ctx} (h : c ∈ p.contexts)
    {t : List Exchange} {x : Extra}
    {on : x.on = true} {S : Regs} (hs : Spot Regs.zero (p.codeOf c) t (.more x on) S) :
    (∀ l n, x ≠ .lock l n) ∧ ∀ l, x ≠ .unlock l := by
  have h1 := hp.spot_tame bare h hs
  constructor
  · rintro l n rfl
    exact h1
  · rintro l rfl
    exact h1

/-- So it opens none. -/
theorem cast_latched (hp : p.Ok) (bare : p.locks = []) : p.cast.Latched noSites where
  once := .nil
  opens _ _ _ h := nomatch h
  under x h := by cases x <;> first | exact nomatch h | exact nomatch h.2
  lands x h := by cases x <;> first | exact nomatch h | exact nomatch h.2
  kid x h := by cases x <;> first | exact nomatch h | exact nomatch h.2
  single x _ h := by cases x <;> first | exact nomatch h | exact nomatch h.2
  tail _ h := nomatch h
  nodes _ h := nomatch h
  base _ _ _ h := nomatch h
  node _ _ _ h := nomatch h
  before _ _ _ h := nomatch h
  locks c h {_ l r _ _} hs := absurd rfl ((hp.unlocked bare h hs).1 l r)
  unlocks c h {_ l _ _} hs := absurd rfl ((hp.unlocked bare h hs).2 l)
  stops _ _ _ _ _ _ h := nomatch h

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp bare hc hr ho in
/-- **The image of the text of a program in order that starts contexts is the images of its contexts.** -/
theorem Prog.Ok.cast {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    p.cast.Ok (M.simage p.text) os hw noSites where
  host := hosted_crew hp M hr hos hh
  main := p.zero_context
  code c _ l x h := by
    have h : (srules.code p.text)[l]? = some x := h
    rw [CodeModel.simage, hr, image_code, image_ann]
    dsimp only
    rw [h]
    exact ⟨rfl, rfl⟩
  free _ _ h := h
  top _ _ := rfl
  yard _ _ := rfl
  base := by
    show (p.yardOf 0).base = (p.part 0).base
    rw [(main_lies p).1, Prog.yardOf, if_pos rfl]
    show ownBase / 8 = _
    rw [← base_words, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
  low c h := by
    have h1 := part_under hp bare h
    have h2 : 8 * (p.part c).base ≤ 2 ^ 41 :=
      (Nat.mul_le_mul_left 8 ((Nat.le_add_right _ _).trans h1.2)).trans (top_low hp bare)
    constructor
    · refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 7)
      show 8 * ((p.part c).base + 2 ^ 28) ≤ _
      rw [Nat.mul_add]
      exact (Nat.add_le_add_right h2 _).trans (Nat.le_of_ble_eq_true rfl)
    · rcases p.mem_contexts.mp h with rfl | ⟨i, b, hb, rfl⟩
      · refine (part_own p).trans_le ((hp.words_main bare).1.trans ?_)
        rw [textLimit]
        exact Nat.le_of_ble_eq_true rfl
      · refine (worker_small hp hb).trans ?_
        rw [workerWords]
        exact Nat.le_of_ble_eq_true rfl
  under _ h := part_under hp bare h
  some_ := by
    have h1 := (own_top hp bare).trans (p.spread_le (Nat.zero_le p.crew.length))
    refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right ?_) h1
    exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr hc) (Nat.le_add_left _ _)
  loaded := ⟨_, Nat.le_of_eq (p.spread_bytes _), by
    rw [hos.loads]
    show _ ∈ M.loaded p.text
    rw [loaded_crew hp bare hc M ho]
    exact List.mem_cons_self⟩
  apart _ _ h h' hn := part_apart hp bare h h' hn
  behind d h h0 := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    show (p.part 0).base + (p.part 0).own ≤ _ ∧ _ ∧ (p.part 0).base + (p.part 0).own ≤ (p.part _).base
    rw [cast_kid, part_base, (main_lies p).1, (main_lies p).2]
    refine ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _, ?_, ?_⟩
    · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hi _) _)
        ((own_top hp bare).trans (p.spread_le (Nat.zero_le _)))
    · exact (Nat.add_le_add_left (Nat.le_add_right _ _) _).trans ((own_top hp bare).trans (p.spread_le (Nat.zero_le _)))
  kid d e h h0 h' h0' := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    obtain h1 | ⟨j, b', hb', rfl⟩ := p.mem_contexts.mp h'
    · exact absurd h1 h0'
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    show _ < (p.part _).base ∧ _
    rw [cast_kid, cast_kid, part_base]
    refine ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.add_lt_add_left hi _) _)
      ((own_top hp bare).trans (p.spread_le (Nat.zero_le _))), fun he => ?_⟩
    rw [Nat.add_left_cancel (Nat.add_left_cancel he)]
  context d h h0 := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    rw [simage_ctx, hr, cast_entry]
    exact hp.ctxOf_started (List.getElem?_eq_some_iff.mp hb).1
  short d h := by
    obtain rfl | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · rw [entry_main]
      exact Nat.two_pow_pos 64
    · rw [cast_entry]
      exact hp.entry_short (List.getElem?_eq_some_iff.mp hb).1
  spawns _ h _ _ _ _ _ _ hs := spawns_of hp bare hc h hs
  joins _ h _ _ _ _ hs := joins_of hp bare hc h hs
  latched := cast_latched hp bare
  opens _ _ h := nomatch h
  homes _ _ _ _ h := nomatch h
  begins c h q h1 h2 h3 h4 := Prog.Ok.begins hp bare hc h (by rw [h1, cast_opens]; rfl) h2 h3 (by
    rw [h4, hos.loads]
    show ∃ s, _ ∧ _ ∈ M.loaded p.text
    rw [loaded_crew hp bare hc M ho]
    exact ⟨_, Nat.le_of_eq (p.spread_bytes _), List.mem_cons_self⟩)

include hp bare hc hr ho in
/-- What the rows of the text and the contract of its host exclude. -/
theorem firm_crew {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.Ledger.Firm (M.simage p.text) os hw := by
  have O := Prog.Ok.cast hp bare hc M hr ho hos hh
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := prog_hw M hp hh
  refine ⟨O.host.stores, fun n args k h => ?_, fun l i h => ?_, fun q hq => ?_, O.host.persistent, fun c h => ?_, h2,
    h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rw [hio]
    exact ((hos.stops n args k).mp h).1
  · rw [CodeModel.simage, hr, image_code] at h
    obtain ⟨x, h12, rfl⟩ := Option.map_eq_some_iff.mp h
    refine hp.crew_encodes bare hc (fun r h13 => ?_) x (List.mem_of_getElem? h12)
    have h14 := hp.known h13
    rw [hp.fixed.1] at h14
    obtain ⟨i, h15, h16⟩ := List.mem_map.mp h14
    have N := named_of hp bare hc (List.mem_range.mp h15) h16.symm
    have h0 : p.cast.yard 0 = p.code.yard := (if_pos rfl : p.yardOf 0 = p.code.yard)
    rw [← h0, N.entry, N.stack]
    exact ⟨O.short _ N.mem, word_small8 (O.low _ N.mem).1, N.few⟩
  · rw [hos.loads] at hq
    replace hq : q ∈ M.loaded p.text := hq
    rw [loaded_crew hp bare hc M ho] at hq
    cases List.mem_singleton.mp hq
    exact ⟨⟨_, rfl⟩, Nat.dvd_add ⟨_, (pageBytes_eq _).1.symm⟩ ⟨workerWords * p.crew.length, Nat.mul_assoc _ _ _⟩,
      (hp.spread_top bare).trans (Nat.le_of_ble_eq_true rfl)⟩
  · rcases h with h | h
    · rw [simage_outside] at h
      exact h11 c (hp.confinedRows (Bool.and_eq_true_iff.mp h).1).2
    · rw [simage_device, hp.headed.devices] at h
      cases h

include hp bare hc hr ho in
/-- **No run of a program in order without locks that starts contexts has a race**: on every machine its text
    admits, however often it crashes, under every host that keeps its contract, whatever that host answers, and with all
    the parties outside may do. -/
theorem Prog.Ok.crew_legs {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) :
    S.RaceFree tr (M.simage p.text) ∧ S.LockExclusive tr (M.simage p.text) ∧ S.LockDiscipline tr (M.simage p.text) := by
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  exact Cast.legs (Prog.Ok.cast hp bare hc M hr ho hos hh) (entry_main p) (firm_crew hp bare hc M hr ho hos hh)
    hrun hout
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps

include hp hc hr in
/-- There is a host and hardware the text of every such program admits, and a run under them that crashes and begins
    again. -/
theorem crew_legs_erfuellbar : ∃ (os : S.Os) (hw : S.SHw) (tr : S.STrace) (s : S.SState),
    S.OsOk (M.scontract p.text) os ∧ M.hwOkS p.text hw ∧
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧ tr.map Prod.snd = [.crash, .exec 0 0] := by
  obtain ⟨h, h1, h2⟩ := Selected_erfuellbar hp
  obtain ⟨g1, g2, g3⟩ := contract_calls M hp
  obtain ⟨os, hos⟩ := S.osOk_erfuellbar (M.scontract p.text) (.inl g1) g2 g3
  have hin : ∀ i, ((M.simage p.text).code i).isSome → i < 2 ^ 32 := fun i hi => by
    refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun hn => ?_) (hp.code_length hc)
    replace hi : (((M.srules.code p.text)[i]?).map Prod.fst).isSome = true := hi
    rw [hr, List.getElem?_eq_none hn] at hi
    cases hi
  have h3 : (M.simage p.text).code 0 = some (.movRI .rax 0) := by
    rw [CodeModel.simage, hr, image_code]
    exact congrArg (Option.map Prod.fst) (hp.code_main hc (x := (.movRI .rax 0, none)) rfl)
  refine ⟨os, _, [(_, _), (_, _)], _, hos, keeping_ok M (c := true) (fun i hi => paged_row hp hi (h1 i hi)) h2 hin,
    .cons (.crash rfl) (.cons (.exec (k := 0) (i := .movRI .rax 0) rfl rfl rfl h3 rfl (.movRI _ _)
      (fun _ _ => by exact Nat.zero_le _) nofun nofun nofun) (.nil _)), ⟨fun i s q a v h => ?_, fun i s q a h => ?_⟩,
          rfl⟩
  all_goals
    rcases i with _ | _ | i
    · cases h
    · cases h
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

end Gabbro.Core.Lang.M0a.OnS
