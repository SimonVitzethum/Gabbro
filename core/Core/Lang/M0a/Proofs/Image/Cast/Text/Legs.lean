module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Latched
public import Core.Lang.M0a.Proofs.Image.Forward.Hardware
public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Trusted.Proofs.Platform.S.Contract2

/-
  **No run of a program in order that starts contexts has a race** (`Prog.Ok.crew_legs`), with locks or without: the
  image the rules make of its text is the images of its contexts, each with its own private memory, with the numbers
  the lines of context 0 know of it, and with the words of the locks before all private memory (`Prog.Ok.cast`). Each
  lock is exclusive, and what it guards is touched only by who holds it. Such programs exist, also with a lock that
  two contexts take, and their texts have runs (`crew_locks_erfuellbar`); the checker accepts none of them until the
  other theorems about accepted texts are there for several contexts (`Prog.staged`). The runs are all of every host
  and machine the text admits, with crashes and parties that keep to their windows. That no thread traps, that no
  party and no host writes into the memory of the program, and that nobody stops a thread is proved, not asked
  (`Crew.tame`). A reset that leaves memory as it is, is excluded by the row the text names for it
  (`noPartialReset`): behind it every first access would race with those before.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) (hc : p.crew ≠ [])

section contexts

variable {c : Ctx} (h : c ∈ p.contexts) {t : List Exchange} {S : Regs}

include hp h in
/-- The number a start gives is that of a context no line before started, and the lines know where it is. -/
theorem spawns_of {s x d : Nat} {on : (Extra.spawn s x d).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.spawn s x d) on) S) :
    c = 0 ∧ S.num x ∉ startsOf t ∧ (p.cast hp).Named (S.num x) x := by
  have h1 := hs.cut (.more (.started (s := s) (c := x) (d := d)))
  have h2 : startsOf (t ++ [.start (S.num x) true]) = startsOf t ++ [S.num x] := startsOf_append _ _
  obtain ⟨rfl, h3, h4⟩ := hp.spawned h (Regs.begin_new _) h1 (h2 ▸ List.mem_append_right _ List.mem_cons_self)
  have h5 := (hp.startsLines h (Regs.begin_new _) h1).nodup (List.nodup_cons.mp p.nodup_contexts).2
  rw [h2] at h5
  refine ⟨rfl, fun h6 => (List.nodup_append.mp h5).2.2 _ h6 _ List.mem_cons_self rfl, ?_⟩
  rw [p.codeOf_zero] at hs
  have h7 := hs.litOf (fun _ => rfl) hp.fixed.2 (p.codeOf_zero ▸ hp.codeWords h)
    (List.mem_flatMap.mpr ⟨_, hs.line, List.mem_cons_self⟩) h3
  obtain h8 | ⟨i, b, hb, h8⟩ := p.mem_contexts.mp h4
  · exact absurd h8 h3
  · rw [h8] at h7 ⊢
    exact named_of hp (List.getElem?_eq_some_iff.mp hb).1 h7.symm

include hp h in
/-- The number a wait gives is that of a context a line before started, and the lines know where it is. -/
theorem joins_of {x : Nat} {on : (Extra.join x).on = true}
    (hs : Spot (.begin (p.giftsTo c)) (p.codeOf c) t (.more (.join x) on) S) :
    c = 0 ∧ S.num x ∈ startsOf t ∧ (p.cast hp).Named (S.num x) x := by
  have h1 := hs.cut (.more (.join (c := x)))
  have h2 : S.num x ∈ startsOf t := by
    have := hp.dueAt h (Regs.begin_new _) h1
    rwa [List.append_nil] at this
  obtain ⟨rfl, h3, h4⟩ := hp.spawned h (Regs.begin_new _) h1 (startsOf_append _ _ ▸ List.mem_append_left _ h2)
  refine ⟨rfl, h2, ?_⟩
  rw [p.codeOf_zero] at hs
  have h7 := hs.litOf (fun _ => rfl) hp.fixed.2 (p.codeOf_zero ▸ hp.codeWords h)
    (List.mem_flatMap.mpr ⟨_, hs.line, List.mem_cons_self⟩) h3
  obtain h8 | ⟨i, b, hb, h8⟩ := p.mem_contexts.mp h4
  · exact absurd h8 h3
  · rw [h8] at h7 ⊢
    exact named_of hp (List.getElem?_eq_some_iff.mp hb).1 h7.symm

end contexts

include hp in
theorem part_apart {c d : Ctx} (h : c ∈ p.contexts) (h' : d ∈ p.contexts) (hn : c ≠ d) :
    p.baseOf c + (p.codeOf c).slots ≤ p.baseOf d ∨ p.baseOf d + (p.codeOf d).slots ≤ p.baseOf c :=
  (filled_apart hp h h' hn).imp (Nat.add_le_add_left (KCode.slots_filled _) _).trans
    (Nat.add_le_add_left (KCode.slots_filled _) _).trans

include hp in
/-- The words for the numbers of the threads lie behind those the lines of context 0 use, before each other context. -/
theorem kid_before {i : Nat} (hi : i < p.crew.length) (j : Nat) :
    p.baseOf 0 + (p.code.slots + i) < p.spread j ∧ p.baseOf 0 + p.code.slots ≤ p.spread j := by
  have h1 := main_before hp j
  have h2 : p.code.words ≤ p.code.filled := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  rw [hp.words_main] at h2
  omega

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hr in
/-- What stands in the image of a context stands in that of the program. -/
theorem holds_of {c : Ctx} {a : Nat} {s : SCode} (h : Stand (p.part c) a s) :
    S.Ledger.Holds (M.simage p.text) a s := fun i e hi => by
  have h1 : (srules.code p.text)[a + i]? = some e := h.get i e hi
  rw [CodeModel.simage, hr, image_code, image_ann]
  dsimp only
  rw [h1]
  exact ⟨rfl, rfl⟩

include hp hc hr ho in
/-- **The image of the text of a program in order that starts contexts is the images of its contexts.** -/
theorem Prog.Ok.cast {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    (p.cast hp).Ok (M.simage p.text) os hw (p.lockSites hp) where
  host := hosted_crew hp M hr hos hh
  main := p.zero_context
  code c _ l x h := by
    have h : (srules.code p.text)[l]? = some x := h
    rw [CodeModel.simage, hr, image_code, image_ann]
    dsimp only
    rw [h]
    exact ⟨rfl, rfl⟩
  top _ _ := rfl
  yard _ _ := rfl
  base := rfl
  low c h := by
    have h1 := part_under hp h
    have h2 : 8 * p.baseOf c ≤ 2 ^ 41 :=
      (Nat.mul_le_mul_left 8 ((Nat.le_add_right _ _).trans h1.2)).trans (top_low hp)
    constructor
    · refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos 7)
      show 8 * (p.baseOf c + 2 ^ 28) ≤ _
      rw [Nat.mul_add]
      exact (Nat.add_le_add_right h2 _).trans (Nat.le_of_ble_eq_true rfl)
    · exact (KCode.slots_filled _).trans (Nat.le_of_lt (filled_few hp h))
  under _ h := part_under hp h
  some_ := by
    have h1 := (part_under hp p.zero_context).1
    obtain ⟨h2, -⟩ := kid_before hp (List.length_pos_iff.mpr hc) p.crew.length
    exact Nat.lt_of_le_of_lt (h1.trans (Nat.le_add_right _ _)) h2
  loaded := ⟨_, Nat.le_of_eq (p.spread_bytes _), by
    rw [hos.loads]
    show _ ∈ M.loaded p.text
    rw [loaded_crew hp hc M ho]
    exact List.mem_cons_self⟩
  apart _ _ h h' hn := part_apart hp h h' hn
  behind d h h0 := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    have hi := (List.getElem?_eq_some_iff.mp hb).1
    show p.baseOf 0 + (p.codeOf 0).slots ≤ _ ∧ _ ∧ p.baseOf 0 + (p.codeOf 0).slots ≤ p.baseOf _
    rw [cast_kid, base_started, p.codeOf_zero]
    exact ⟨Nat.add_le_add_left (Nat.le_add_right _ _) _, (kid_before hp hi _).1, (kid_before hp hi _).2⟩
  kid d e h h0 h' h0' := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    obtain h1 | ⟨j, b', hb', rfl⟩ := p.mem_contexts.mp h'
    · exact absurd h1 h0'
    show _ < p.baseOf _ ∧ _
    rw [cast_kid, cast_kid, base_started]
    refine ⟨(kid_before hp (List.getElem?_eq_some_iff.mp hb).1 _).1, fun he => ?_⟩
    rw [Nat.add_left_cancel (Nat.add_left_cancel he)]
  context d h h0 := by
    obtain h1 | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · exact absurd h1 h0
    rw [simage_ctx, hr, cast_entry]
    exact hp.ctxOf_started (List.getElem?_eq_some_iff.mp hb).1 0
  short d h := by
    obtain rfl | ⟨i, b, hb, rfl⟩ := p.mem_contexts.mp h
    · rw [entry_main]
      exact Nat.two_pow_pos 64
    · rw [cast_entry]
      exact hp.entry_short (List.getElem?_eq_some_iff.mp hb).1
  spawns _ h _ _ _ _ _ _ hs := spawns_of hp h hs
  joins _ h _ _ _ _ hs := joins_of hp h hs
  latched := cast_latched hp
  opens := holds_of M hr (pieces hp hc p.zero_context).1
  homes _ h := holds_of M hr (pieces hp hc h).2.1
  begins c h q h1 h2 h3 h4 := Prog.Ok.begins hp hc h h1 h2 h3 (by
    rw [h4, hos.loads]
    show ∃ s, _ ∧ _ ∈ M.loaded p.text
    rw [loaded_crew hp hc M ho]
    exact ⟨_, Nat.le_of_eq (p.spread_bytes _), List.mem_cons_self⟩)

include hp hc hr ho in
/-- What the rows of the text and the contract of its host exclude. -/
theorem firm_crew {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.Ledger.Firm (M.simage p.text) os hw := by
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := prog_hw M hp hh
  refine ⟨O.host.stores, fun n args k h => ?_, fun l i h => ?_, fun q hq => ?_, O.host.persistent, fun c h => ?_, h2,
    h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rw [hio]
    exact ((hos.stops n args k).mp h).1
  · rw [CodeModel.simage, hr, image_code] at h
    obtain ⟨x, h12, rfl⟩ := Option.map_eq_some_iff.mp h
    refine hp.crew_encodes hc (fun r h13 => ?_) x (List.mem_of_getElem? h12)
    have h14 := hp.known h13
    rw [hp.fixed.1] at h14
    obtain ⟨i, h15, h16⟩ := List.mem_map.mp h14
    have N := named_of hp (List.mem_range.mp h15) h16.symm
    have h0 : (p.cast hp).yard 0 = p.code.yard := yard_zero p
    rw [← h0, N.entry, N.stack]
    exact ⟨O.short _ N.mem, word_small8 (O.low _ N.mem).1, N.few⟩
  · rw [hos.loads] at hq
    replace hq : q ∈ M.loaded p.text := hq
    rw [loaded_crew hp hc M ho] at hq
    cases List.mem_singleton.mp hq
    exact ⟨⟨_, rfl⟩, Nat.dvd_add ⟨_, (pageBytes_eq _).1.symm⟩ ⟨workerWords * p.crew.length, Nat.mul_assoc _ _ _⟩,
      hp.spread_top.trans (Nat.le_of_ble_eq_true rfl)⟩
  · rcases h with h | h
    · rw [simage_outside] at h
      exact h11 c (hp.confinedRows (Bool.and_eq_true_iff.mp h).1).2
    · rw [simage_device, hp.headed.devices] at h
      cases h

include hp hc hr ho in
/-- **No run of a program in order that starts contexts has a race**, and its locks keep what they guard: on every
    machine its text admits, however often it crashes, under every host that keeps its contract, whatever that host
    answers, and with all the parties outside may do. -/
theorem Prog.Ok.crew_legs {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) :
    S.RaceFree tr (M.simage p.text) ∧ S.LockExclusive tr (M.simage p.text) ∧ S.LockDiscipline tr (M.simage p.text) := by
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  exact Cast.legs (Prog.Ok.cast hp hc M hr ho hos hh) (entry_main hp) (firm_crew hp hc M hr ho hos hh)
    hrun hout
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps

/-- The first instruction of context 0. -/
theorem main_first (k : KCode) : ∃ g v, k.mainImage[0]? = some (.movRI g v, none) ∧
    (S.SInstr.movRI g v).encodable = true := by
  rw [KCode.mainImage, KCode.mainWith, KCode.lead, KCode.enter]
  cases h : k.latchEnd with
  | zero =>
    have h1 : k.takes = [] := by
      rw [KCode.takes, h]
      rfl
    rw [h1]
    exact ⟨_, _, rfl, decide_eq_true (Nat.two_pow_pos 64)⟩
  | succ n =>
    rw [List.range_succ_eq_map]
    exact ⟨_, _, rfl, decide_eq_true (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (Nat.le_add_right _ 2))
      (lock_word (Nat.zero_le _)))⟩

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
  obtain ⟨g, v, h4, h5⟩ := main_first p.code
  have h3 : (M.simage p.text).code 0 = some (.movRI g v) := by
    rw [CodeModel.simage, hr, image_code]
    exact congrArg (Option.map Prod.fst) (hp.code_main hc h4)
  refine ⟨os, _, [(_, _), (_, _)], _, hos, keeping_ok M (c := true) (fun i hi => paged_row hp hi (h1 i hi)) h2 hin,
    .cons (.crash rfl) (.cons (.exec (k := 0) (i := .movRI g v) rfl rfl rfl h3 h5 (.movRI _ _)
      (fun _ _ => by exact Nat.zero_le _) nofun nofun nofun) (.nil _)), ⟨fun i s q a v h => ?_, fun i s q a h => ?_⟩,
          rfl⟩
  all_goals
    rcases i with _ | _ | i
    · cases h
    · cases h
    · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h

include hr in
/-- Among them is a program with a lock that two contexts take. -/
theorem crew_locks_erfuellbar : ∃ (p : Prog) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (s : S.SState),
    (p.Ok ∧ p.crew ≠ [] ∧ p.locks ≠ [] ∧ p.main.takes ≠ [] ∧ ∀ b ∈ p.crew, b.takes ≠ []) ∧
      S.OsOk (M.scontract p.text) os ∧ M.hwOkS p.text hw ∧ S.SRun (M.simage p.text) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧ tr.map Prod.snd = [.crash, .exec 0 0] :=
  let ⟨p, hp, hc, hl⟩ := Prog.locks_erfuellbar
  let ⟨os, hw, tr, s, h⟩ := crew_legs_erfuellbar hp hc M hr
  ⟨p, os, hw, tr, s, ⟨hp, hc, hl⟩, h⟩

end Gabbro.Core.Lang.M0a.OnS
