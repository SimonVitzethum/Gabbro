module

public import Core.Lang.M0a.Proofs.NonVacuous.Buffered.Breaks
public import Core.Trusted.Proofs.Memory.Litmus.AwayA
public import Core.Trusted.Proofs.Ref.TakeoverRules

/-
  The same text beside an outside party that writes in a cell of its own, on hardware that is not multi-copy atomic
  (`order_refuted_party`): what the contexts of the program do on machine B, no run of machine A shows, whatever the
  party writes.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- The party `2` makes a cell of one page and writes in it. -/
def partyAlloc : Step := .alloc 2 512 512 0 .data 0 0 (rawLayout 512) false 0
def partyWord : Event :=
  { ctx := 2, kind := .write, loc := 512, order := .rlx, value := 0, rf := none, width := 1, ty := 0 }
def partyStore : Step := .access 2 ⟨512, 0, true⟩ partyWord none 0
def b14 : CSys := ⟨partyAlloc.apply b13.ref, b13.ctl, b13.uarch, b13.timeline⟩
def b15 : CSys := ⟨partyStore.apply b14.ref, b14.ctl, b14.uarch, b14.timeline⟩

def partyTail : List (Option CEv) := [some (.env partyAlloc), some (.env partyStore)]
def partyLoad : Option CEv := some (didByEv b15 0 (some (loadS b15 0)) false)

theorem party_goes_on : coldEvents (buffRun ++ partyTail ++ [partyLoad]) = coldEvents (buffRun ++ partyTail) ++
    .access sharedHandle (wordRead 0 (some 29)) none 1 :: [.tick 0 1 false, .touch 0 0 0] := rfl

theorem party_mine : threadOf 0 (coldEvents (buffRun ++ partyTail)) =
    (threadOf 0 (coldEvents (buffRun ++ partyTail))).dropLast ++
      [.access sharedHandle (wordRead 0 none) none 0] := rfl

theorem party_passed (es : List (Option CEv))
    (h : es = buffRun ++ partyTail ∨ es = buffRun ++ partyTail ++ [partyLoad]) : PassedAt 26 (coldEvents es) := by
  rcases h with rfl | rfl <;> exact
    { granted := rfl, crashed := rfl, ended := rfl, lost := rfl, before := rfl, between := rfl, after := rfl
      made := ⟨_, rfl⟩, passed := ⟨_, rfl⟩, again := fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩ }

theorem party_stale : Stale true (buffRun ++ partyTail) partyLoad where
  goesOn := ⟨_, _, party_goes_on, rfl⟩
  ordinary := rfl
  stored := ⟨_, _, rfl, rfl, rfl, rfl⟩
  endmost := ⟨rfl, fun e h => by cases h; exact ⟨rfl, rfl⟩, rfl⟩
  passed := party_passed _ (.inl rfl)
  passed' := party_passed _ (.inr rfl)
  mine := ⟨_, party_mine⟩
  yours := rfl
  two := rfl

theorem party_wrote : (coldEvents (buffRun ++ partyTail))[36]? = some (.access ⟨512, 0, true⟩ partyWord none 0) := rfl

theorem party_made : ∃ ow lb kd pu ly sh, .alloc 0 0 1 0 ow lb kd pu 0 ly sh ∈
    threadOf 0 (coldEvents (buffRun ++ partyTail)) := ⟨_, _, _, _, _, _, List.mem_of_getElem? (i := 1) rfl⟩

theorem party_home : (threadOf 0 (coldEvents (buffRun ++ partyTail))).all (Ev.homebound (· == 2)) = true := rfl
theorem party_home' : (threadOf 1 (coldEvents (buffRun ++ partyTail))).all (Ev.homebound (· == 2)) = true := rfl

/-- A row about something else than the order of stores holds whether the hardware is multi-copy atomic or not. -/
theorem holds_mca {h : Hw} {i : Nat} (x : Bool) (h9 : i % 32 ≠ 9) (hh : (catalogue i).holds h) :
    (catalogue i).holds { h with mca := x } := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt h9 hh ⊢
  match k, hlt with
  | 9, _ => exact absurd rfl h9
  | 5, _ | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ => exact hh
  | n + 32, h => omega

/-- A header with the party `2`, confined to its cells, and every row but the one of multi-copy atomicity. -/
def besideHead : List DeclLine := headBut [.deterministic, .outside 2 0, .row 64, .os 1] 9

/-- Hardware on which those rows hold. -/
noncomputable abbrev loosely (p : String) : Hw := { fullHw p with mca := false }

theorem party_pin : Pin besideHead buffText := pin_of rfl
theorem party_solo : Solo besideHead buffText := solo_of rfl rfl

theorem party_rows : ∀ i ∈ rowsIn besideHead, (catalogue i).holds (loosely (refText besideHead buffText)) := by
  intro i hi
  have h := List.all_eq_true.mp (show ((rowsIn besideHead).all fun i => (i % 32 != 4 || 0 < i / 32) &&
    (i % 32 != 6 || i / 32 == 1) && i % 32 != 16 && i % 32 != 9) = true from rfl) i hi
  obtain ⟨h, h9⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h16⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h4, h6⟩ := Bool.and_eq_true_iff.mp h
  refine holds_mca false (bne_iff_ne.mp h9) (goodHw_row keyedHw_ok _ _ _ ⟨fun e => ?_, fun e => ?_,
    fun e => absurd e (bne_iff_ne.mp h16)⟩)
  · rcases Bool.or_eq_true_iff.mp h4 with h | h
    · exact absurd e (bne_iff_ne.mp h)
    · exact decide_eq_true_iff.mp h
  · rcases Bool.or_eq_true_iff.mp h6 with h | h
    · exact absurd e (bne_iff_ne.mp h)
    · exact beq_iff_eq.mp h

theorem party_selects : SelectsBut9 stage (refText besideHead buffText) := by
  have P := party_pin
  have t := P.timing rfl
  have f := P.frequency rfl
  refine ⟨fun i hi => ?_, fun _ => P.has rfl, fun _ => P.has rfl, fun _ => P.has rfl, fun _ => P.has rfl,
    fun _ => P.has rfl, fun _ => ⟨t, P.has rfl, P.has rfl, P.has rfl, P.has rfl, f⟩,
    fun _ => ⟨t, P.has rfl, P.has rfl, P.os rfl, f⟩, P.outside rfl, fun _ => ⟨1, P.has rfl⟩,
    fun _ => ⟨P.hasNot rfl, P.has rfl⟩, fun _ => ⟨P.has rfl, P.has rfl, P.has rfl⟩⟩
  exact P.has (List.all_eq_true.mp (show (alwaysRows.all fun i => (rowsIn besideHead).contains i) = true from rfl) i hi)

/-- What a thread shows is an event of the list. -/
theorem thread_mem {c : Ctx} {L : List Axiomatic.Ev} {z : Axiomatic.Ev} (h : z ∈ threadOf c L) :
    ∃ (a : Nat) (e : Axiomatic.Ev), L[a]? = some e ∧ e.untimed = z := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
  obtain ⟨a, ha⟩ := List.getElem?_of_mem (List.mem_filter.mp he).1
  exact ⟨a, e, ha, rfl⟩

theorem party_room (b : Loc) (cell : Ref.Cell) (h : b13.ref.cells b = some cell) (_ : cell.state ≠ .freed) :
    b + cell.size ≤ 512 ∨ 512 + 512 ≤ b := by
  have h : (if b = 0 then _ else none) = some cell := h
  split at h
  · next hb =>
    cases h
    subst hb
    exact .inl (Nat.le_of_ble_eq_true rfl)
  · cases h

theorem raw_first : rawLayout 512 (512 - 512) = some (0, 1) := by
  rw [Nat.sub_self]
  exact if_pos (Nat.succ_pos _)

theorem page_hits {h : Hw} (hp : h.pageWords = 512) : OnPages h 512 512 512 := by
  unfold OnPages
  rw [hp]
  exact ⟨Nat.div_mul_le_self _ _, Nat.lt_of_sub_eq_succ rfl⟩

theorem party_cell : ∃ cell, b14.ref.cells 512 = some cell ∧ cell.gen = 0 ∧ cell.kind = .data ∧ cell.state = .live ∧
    cell.exec = false ∧ cell.size = 512 ∧ cell.layout = rawLayout 512 := ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem party_reach {h : Hw} (hp : h.pageWords = 512) : ((512, 0) ∉ b14.ref.revoked ∧ ∃ cell,
    b14.ref.cells 512 = some cell ∧ 0 = cell.gen ∧ cell.kind ≠ .key ∧ OnPages h 512 cell.size 512 ∧
      (512 ≤ 512 → 512 < 512 + cell.size →
        cell.layout (512 - 512) = none ∨ cell.layout (512 - 512) = some (0, 1))) := by
  obtain ⟨cell, c1, c2, c3, _, _, c6, c7⟩ := party_cell
  exact ⟨nofun, cell, c1, c2.symm, (by rw [c3]; exact nofun), c6 ▸ page_hits hp, fun _ _ => .inr (c7 ▸ raw_first)⟩

theorem party_kept (d : Decl) : KeptAt d b14.ref partyStore := by
  obtain ⟨cell, c1, c2, c3, c4, c5, c6, c7⟩ := party_cell
  refine kept_access (via := ⟨512, 0, true⟩) (.head _) c1 c4 c2.symm rfl (by rw [c3]; exact nofun) c5 (Nat.le_refl _)
    (c7 ▸ raw_first) ?_ ?_ (Nat.lt_of_sub_eq_succ rfl) rfl rfl rfl rfl nofun
  · rw [c6]
    exact Nat.lt_of_sub_eq_succ rfl
  · rw [c6]
    exact Nat.le_of_ble_eq_true rfl

/-- On hardware that is not multi-copy atomic, with every other row an accepted text needs, beside a party that
    writes. -/
theorem order_refuted_party : ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ SelectsBut9 stage p ∧ stage.rowsHold p h ∧
    h.faults = false ∧ Code.ScOnly (stage.code p) ∧ Code.ClockFree (stage.code p) ∧ h.mca = false ∧
    ∃ x, stage.execsB p h x ∧ WithinEnvelopeB (stage.decl p) x ∧ ¬ x.NoOutsideWrites (stage.decl p).outside ∧
      ∀ y, stage.execsA p h y → ¬ SameThreadsComm (stage.decl p).outside x y := by
  have P := party_pin
  have S := party_solo
  have ho : ∀ c, (stage.decl (refText besideHead buffText)).outside c = (c == 2) := fun c => by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]
    show (2 == c || false) = _
    rw [Bool.or_false]
    exact Bool.beq_comm
  have hf : (stage.decl (refText besideHead buffText)).faults = none := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have hc : (stage.decl (refText besideHead buffText)).clearance 2 = 0 := by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have hd : ∀ c, (stage.decl (refText besideHead buffText)).device c = false := fun c => by
    unfold CodeModel.decl Decl.ofText; dsimp only; rw [S.lines]; rfl
  have B : Buff besideHead (loosely (refText besideHead buffText)) := ⟨S, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, ho 1⟩
  have C : Axiomatic.Still (loosely (refText besideHead buffText)) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have go : ∀ {es v}, TestRun besideHead buffText (loosely (refText besideHead buffText)) b15 es v →
      TestRun besideHead buffText (loosely (refText besideHead buffText)) (beginAt besideHead)
        (buffRun ++ (some (.env partyAlloc) :: some (.env partyStore) :: es)) v := fun r =>
    B.runs <| .env (r := partyAlloc)
      ⟨ho 2, rfl, rfl, .inl rfl, Nat.succ_pos _, rfl, hc.symm, nofun, party_room, nofun, rfl, rfl, rfl,
        Nat.le_of_ble_eq_true rfl, Nat.lt_of_sub_eq_succ rfl, fun _ hp => nomatch hp⟩
      ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
      ⟨⟨party_room, nofun, nofun, Nat.succ_pos _, Nat.le_of_ble_eq_true rfl, rawLayout_ok 512, nofun⟩, trivial, trivial,
        trivial, trivial, trivial, trivial⟩ <|
      .env (r := partyStore)
        ⟨ho 2, fun _ => rfl, fun _ => .inl ⟨.head _, fun _ => rfl, .inl (party_reach rfl)⟩, rfl, .inl rfl, rfl,
          rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, Nat.two_pow_pos 64, nofun⟩
        ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => rfl⟩
        (party_kept _) r
  have r' := go <| B.goes (u := b15) (k := 34) ⟨S.inside, rfl, rfl, rfl, rfl⟩ rfl (.load ..)
    (stepKept (kept_load (.head _) rfl rfl rfl rfl nofun rfl (Nat.le_refl _) rfl Nat.one_pos (Nat.le_refl _)
      (Nat.two_pow_pos 64) rfl)) (.done _)
  obtain ⟨x, h1, h3, h2⟩ := B.apart C party_stale (fun _ => ho 2) (go (.done _))
    (by rw [List.append_assoc]; exact r') fun ev es u hr ht n r hn hr' => by
      obtain ⟨ow, lb, kd, pu, ly, sh, hm⟩ := party_made
      obtain ⟨a, e, ha, he⟩ := thread_mem (c := 0) (L := eventsOf besideHead es)
        (by rw [ht 0 (ho 0)]; exact threadOf_append 0 _ _ ▸ List.mem_append_left _ hm)
      cases e <;> try cases he
      refine out_of_reach (u₀ := beginAt besideHead) hr (fun _ h => by cases h) C
        ⟨fun _ => rfl, rfl, rfl, rfl, rfl, hd, fun c hc => (ho c).symm.trans hc⟩ (fun _ => rfl) (fun c hc z hz => ?_)
        ha (ho 0) hn hr'
      have hz : z ∈ threadOf c (eventsOf besideHead es) := hz
      rw [ht c hc, threadOf_append] at hz
      rcases List.mem_append.mp hz with hz | hz
      · by_cases h0 : c = 0
        · subst h0
          exact List.all_eq_true.mp party_home z hz
        by_cases h1 : c = 1
        · subst h1
          exact List.all_eq_true.mp party_home' z hz
        rw [party_stale.others h0 h1 fun _ h => ?_] at hz
        · cases hz
        · subst h
          exact nomatch (ho 2).symm.trans hc
      · rw [threadOf_single] at hz
        split at hz
        · cases List.mem_singleton.mp hz
          rfl
        · cases hz
  exact ⟨_, _, P.no, P.well, party_selects,
    ⟨fun i hi => party_rows i (P.rows ▸ hi), ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl⟩,
        rfl,
    fun pc i hi => refInstr_all Instr.scOnly rfl ((S.instr pc).symm.trans hi),
    fun pc r hi => Bool.false_ne_true
      (refInstr_all (fun i => match i with | .clock .. => false | _ => true) rfl ((S.instr pc).symm.trans hi)), rfl,
    x, h1, (fun _ _ h => nomatch hf.symm.trans h),
    (fun h => nomatch (h _ _ _ _ _ (h3 36 _ party_wrote) rfl).symm.trans (ho 2)), h2⟩

end Gabbro.Core.Lang.M0a
