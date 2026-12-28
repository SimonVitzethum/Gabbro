module

public import Core.Lang.M0a.Proofs.Image.Compare.Secure
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Still

/-
  A party that may know a secret writes one, and a party that may know none reads it: nothing in between is the
  program's. The run that shows the observer the same with the secret zero is no run of a text without a store, since
  its memory stays zero (`reads_zero`). So the two legs that keep a secret from the observer fail for the small text,
  with the time and without it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section seen

variable {img : S.SImage} {hw : S.SHw} {ℓ : Nat} {tr : S.STrace} {party a v time : Nat}

/-- The observation is a byte a party outside read. -/
def isParty : S.SObs → Bool
  | .partyLoad .. => true
  | _ => false

theorem no_party {l : List S.SObs} (h : ∀ o ∈ l, isParty o = false) : S.SObs.partyLoad party a v time ∉ l :=
  fun hm => nomatch h _ hm

theorem micro_party (n : Nat) : ∀ o ∈ (l : List (Nat × Nat × Nat)).map (S.SObs.ofMicro n), isParty o = false := by
  intro o ho
  obtain ⟨⟨c, x, y⟩, -, rfl⟩ := List.mem_map.mp ho
  match c with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl

/-- A byte a party reads is the byte memory holds. -/
theorem party_read (h : S.SObs.partyLoad party a v time ∈ S.observations img hw ℓ tr) :
    ∃ (i : Nat) (s : S.SState), tr[i]? = some (s, S.SEv.outsideRead party a) ∧ v = s.mem a := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  have none' : ∀ {o : S.SObs}, o ∈ ([] : List S.SObs) → isParty o = false := fun h => nomatch h
  have one : ∀ {o o' : S.SObs}, isParty o' = false → o ∈ [o'] → isParty o = false := fun h1 h => by
    rw [List.mem_singleton.mp h]
    exact h1
  have opt : ∀ {o : S.SObs} {x : Option S.SObs}, (∀ o', x = some o' → isParty o' = false) → o ∈ x.toList →
    isParty o = false := fun h1 h => h1 _ (Option.mem_toList.mp h)
  have mapped : ∀ {α : Type} {f : α → S.SObs} {l : List α} {o}, (∀ x, isParty (f x) = false) → o ∈ l.map f →
    isParty o = false := fun h1 h => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp h
      exact h1 x
  have el : ∀ {o : S.SObs} {x : Option S.Thread} {f : S.Thread → List S.SObs},
      (∀ t o, o ∈ f t → isParty o = false) → o ∈ x.elim [] f → isParty o = false := fun {_ x _} h1 h => by
    cases x with
    | none => cases h
    | some t => exact h1 t _ h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · refine absurd h (no_party fun o h => ?_)
    clear * - h none' one opt mapped el
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · split at h
              · split at h
                · split at h
                  · split at h <;> exact one rfl h
                  · exact none' h
                · exact one rfl h
                · exact none' h
              · exact opt (fun _ h => by
                  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
                  rfl) h
              · split at h
                · split at h
                  · split at h
                    · exact one rfl h
                    · exact none' h
                  · exact none' h
                · split at h
                  · split at h
                    · exact one rfl h
                    · exact none' h
                  · exact none' h
                · exact none' h
              · exact none' h
            · split at h
              · split at h
                · exact one rfl h
                · exact none' h
              · exact none' h
          · split at h
            · obtain ⟨x, -, h⟩ := List.mem_filterMap.mp h
              split at h <;> cases h
              rfl
            · exact none' h
        · split at h
          · split at h
            · split at h
              · rcases List.mem_cons.mp h with rfl | h
                · rfl
                · exact mapped (fun _ => rfl) h
              · exact none' h
            · exact none' h
          · exact none' h
      · split at h
        · split at h
          · exact one rfl h
          · exact none' h
        · exact none' h
    · split at h
      · split at h
        · exact micro_party _ o h
        · exact none' h
      · exact one rfl h
      · exact el (fun _ _ h => one rfl h) h
      · exact el (fun _ _ h => one rfl h) h
      · exact micro_party _ o h
      · exact one rfl h
      · exact one rfl h
      · exact one rfl h
      · split at h
        · exact one rfl h
        · exact none' h
      · rcases List.mem_cons.mp h with rfl | h
        · rfl
        · rcases List.mem_append.mp h with h | h
          · rcases List.mem_append.mp h with h | h
            · rcases List.mem_append.mp h with h | h <;>
              · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
                exact mapped (fun _ => rfl) h
            · obtain ⟨_, -, h⟩ := List.mem_flatMap.mp h
              exact mapped (fun _ => rfl) h
          · exact mapped (fun _ => rfl) h
      · exact none' h
  · split at h
    · rename_i s q b hi
      rcases List.mem_cons.mp h with h | h
      · cases h
      · split at h
        · cases List.mem_singleton.mp h
          exact ⟨i, s, hi, rfl⟩
        · cases h
    · cases List.mem_singleton.mp h
    · cases List.mem_singleton.mp h
    · cases h

theorem party_seen {i : Nat} {s : S.SState} (h : tr[i]? = some (s, .outsideRead party a))
    (hp : S.partyWithin img ℓ party = true) :
    ∃ n, S.SObs.partyLoad party a (s.mem a) n ∈ S.observations img hw ℓ tr := by
  refine ⟨((List.range i).filter fun m => (tr[m]?.bind (·.2.thread)).isSome || (tr.thread m).isSome).length, ?_⟩
  unfold S.observations
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, List.mem_append_right _ ?_⟩
  rw [h]
  refine .tail _ ?_
  rw [if_pos hp]
  exact .head _

/-- No hardware hides from a party what it reads. -/
theorem party_observed (h : S.SObs.partyLoad party a v time ∈ S.observations img hw ℓ tr) :
    S.SObs.partyLoad party a v time ∈ S.observe img hw ℓ tr :=
  List.mem_filter.mpr ⟨h, by rw [Bool.and_false]; rfl⟩

/-- What two runs show alike with their times they show alike, a byte a party reads included. -/
theorem party_timed {tr' : S.STrace} (ho : S.observe img hw ℓ tr' = S.observe img hw ℓ tr)
    (h : S.SObs.partyLoad party a v time ∈ S.observations img hw ℓ tr) :
    ∃ n, S.SObs.partyLoad party a v n ∈ S.observations img hw ℓ tr' :=
  ⟨_, (List.mem_filter.mp (ho ▸ party_observed h)).1⟩

theorem party_untimed {l l' : List S.SObs} (ho : (l'.filter (! ·.micro)).map S.SObs.untimed =
    (l.filter (! ·.micro)).map S.SObs.untimed) (h : S.SObs.partyLoad party a v time ∈ l) :
    ∃ n, S.SObs.partyLoad party a v n ∈ l' := by
  have h1 : S.SObs.partyLoad party a v 0 ∈ (l'.filter (! ·.micro)).map S.SObs.untimed := by
    rw [ho]
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h, rfl⟩, rfl⟩
  obtain ⟨o, h2, h3⟩ := List.mem_map.mp h1
  have h2 := (List.mem_filter.mp h2).1
  cases o <;> cases h3
  exact ⟨_, h2⟩

theorem env_untimed {l l' : List (Nat × S.SEv)} (h : (l'.filter (! ·.2.isMicro)).map Prod.snd =
    (l.filter (! ·.2.isMicro)).map Prod.snd) (h0 : l = []) (i : Nat) : (i, S.SEv.outside party a v) ∉ l' := by
  intro h1
  have h2 : S.SEv.outside party a v ∈ (l'.filter (! ·.2.isMicro)).map Prod.snd :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩
  rw [h, h0] at h2
  cases h2

/-- On hardware that lets only the program and the declared parties act, only a party writes something else than
    zero. -/
theorem own_event {code : Nat → Option S.SInstr} {os : S.Os} {s s' : S.SState} {e : S.SEv} (C : OwnHw hw)
    (hf : hw.faults = false) (h : S.SStep code os hw s e s') : zeroEv e ∨ ∃ p a v, e = .outside p a v := by
  cases h with
  | fault h1 =>
    rw [hf, C.stable] at h1
    rcases h1 with h | h <;> cases h
  | undWrite h1 =>
    rw [C.und] at h1
    cases h1
  | restore h1 =>
    rw [C.restores] at h1
    cases h1
  | outside => exact .inr ⟨_, _, _, rfl⟩
  | _ => exact .inl trivial

/-- A write of a party is an input of the environment, as its label says. -/
theorem env_write {low : Bool} {i : Nat} {s : S.SState} (h : tr[i]? = some (s, .outside party a v))
    (hl : decide (img.decl.partyLabel party &&& ℓ = img.decl.partyLabel party) = low) :
    (i, S.SEv.outside party a v) ∈ S.envIn img low ℓ tr := by
  refine List.mem_filterMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1, ?_⟩
  rw [h]
  exact if_pos hl

end seen

/-- The state after the first party wrote the byte. -/
def wrote (p : String) (v : Nat) : S.SState :=
  { S.SState.start (textHost p) with
    mem := S.setByte (S.SState.start (textHost p)).mem 0 v,
    stale := (none, 0, S.read64 (S.SState.start (textHost p)).mem 0, []) :: (S.SState.start (textHost p)).stale }

/-- The first party writes the byte, the second reads it. -/
def leak (p : String) (v : Nat) : S.STrace :=
  [(S.SState.start (textHost p), .outside 1 0 v), (wrote p v, .outsideRead 2 0)]

namespace Spins

variable {p : String} (T : Spins spinDecls p)

include T

theorem stores_nothing (a : Nat) (i : S.SInstr) (h : (stage.simage p).code a = some i) : storing i = false := by
  have h0 : ((KCode.whole.image spinTree).all fun x => !storing x.1) = true := rfl
  rw [(image_of T.code a).1] at h
  obtain ⟨x, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  exact Bool.not_eq_true' _ |>.mp (List.all_eq_true.mp h0 x (List.mem_of_getElem? h1))

theorem keeps_nothing (x : Nat) : (stage.scontract p).persistent x = false := by
  show (match durableOfText p with | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n) | none => false) = false
  unfold durableOfText
  rw [T.lines]
  rfl

theorem outside_of (c : Nat) (h : c < 2 ^ 64) (hd : (Decl.ofText p).outside c = true) :
    (stage.simage p).decl.outside c = true := by
  show ((Decl.ofText p).outside c && decide (c < 2 ^ 64)) = true
  rw [hd, decide_eq_true h]
  rfl

theorem party_label (c : Nat) : (stage.simage p).decl.partyLabel c = (Decl.ofText p).clearance c := by
  have h : devicesOfText p = [] := by
    unfold devicesOfText
    rw [T.lines]
    rfl
  show (if ((devicesOfText p).any _) = true then _ else (Decl.ofText p).clearance c) = _
  rw [h]
  rfl

theorem party_one : (stage.simage p).decl.outside 1 = true ∧ (stage.simage p).decl.partyLabel 1 = 1 := by
  refine ⟨T.outside_of 1 (small_word (Nat.le_of_ble_eq_true rfl)) ?_, (T.party_label 1).trans ?_⟩ <;>
  · unfold Decl.ofText
    dsimp only
    rw [T.lines]
    rfl

theorem party_two : (stage.simage p).decl.outside 2 = true ∧ (stage.simage p).decl.partyLabel 2 = 0 := by
  refine ⟨T.outside_of 2 (small_word (Nat.le_of_ble_eq_true rfl)) ?_, (T.party_label 2).trans ?_⟩ <;>
  · unfold Decl.ofText
    dsimp only
    rw [T.lines]
    rfl

theorem leaks {hw : S.SHw} (hc : hw.confined = fun _ => false) {v : Nat} (hv : v < 256) :
    S.Runs (stage.simage p) (textHost p) hw (leak p v) := by
  refine ⟨⟨_, .cons (.outside hv) (.cons .outsideRead (.nil _))⟩, fun i s q a w hi => ?_, fun i s q a hi => ?_⟩
  · match i, hi with
    | 0, hi =>
      cases hi
      exact ⟨.inl T.party_one.1, fun h => by rw [hc] at h; cases h⟩
    | 1, hi => cases hi
  · match i, hi with
    | 0, hi => cases hi
    | 1, hi =>
      cases hi
      exact ⟨.inl T.party_two.1, fun h => by rw [hc] at h; cases h⟩

theorem wrote_mem {v : Nat} (hv : v < 256) : (wrote p v).mem 0 = v := by
  unfold wrote S.setByte
  dsimp only
  rw [if_pos rfl]
  exact Nat.mod_eq_of_lt hv

theorem leak_seen {hw : S.SHw} {v : Nat} (hv : v < 256) : ∃ n, S.SObs.partyLoad 2 0 v n ∈
    S.observations (stage.simage p) hw 0 (leak p v) := by
  have h := party_seen (i := 1) (tr := leak p v) (img := stage.simage p) (hw := hw) (ℓ := 0) rfl ?_
  · obtain ⟨n, h⟩ := h
    refine ⟨n, ?_⟩
    exact (congrArg (fun x => S.SObs.partyLoad 2 0 x n ∈ _) (T.wrote_mem hv)).mp h
  unfold S.partyWithin
  rw [T.party_two.1, T.party_two.2]
  rfl

theorem leak_env (v : Nat) : S.envIn (stage.simage p) true 0 (leak p v) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
  match i, List.mem_range.mp hi with
  | 0, _ =>
    show (if decide ((stage.simage p).decl.partyLabel 1 &&& 0 = (stage.simage p).decl.partyLabel 1) = true then _
      else _) = _
    rw [T.party_one.2]
    rfl
  | 1, _ => rfl

/-- At the start memory is zero. -/
theorem starts_zero : Zeroed (S.SState.start (textHost p)) := by
  refine ⟨fun x => if_neg fun h => ?_, fun j t ht => ?_⟩
  · rw [show (textHost p).persistent x = false from T.keeps_nothing x] at h
    cases h
  · change (if j = 0 then _ else none) = some t at ht
    split at ht
    · cases ht
      rfl
    · cases ht

/-- A run of the text in which every party that may know a secret writes zero, and no other party writes, reads zero. -/
theorem reads_zero {hw hw' : S.SHw} (C : OwnHw hw) (hf : hw.faults = false) {tr : S.STrace}
    (hr : S.Runs (stage.simage p) (textHost p) hw tr)
    (h1 : ∀ i q a v, (i, S.SEv.outside q a v) ∉ S.envIn (stage.simage p) true 0 tr)
    (h2 : ∀ q ∈ S.envIn (stage.simage p) false 0 tr, q.2.written = 0) {q a v n : Nat}
    (h : S.SObs.partyLoad q a v n ∈ S.observations (stage.simage p) hw' 0 tr) : v = 0 := by
  obtain ⟨s', hs⟩ := hr.1
  obtain ⟨i, s, hi, rfl⟩ := party_read h
  refine (zeroed_run T.stores_nothing T.keeps_nothing hs T.starts_zero (fun q hq => ?_) _
    (List.mem_of_getElem? hi)).mem a
  · obtain ⟨j, hj⟩ := List.getElem?_of_mem hq
    obtain ⟨s, e⟩ := q
    obtain ⟨s'', hx⟩ := step_of hs j s e hj
    rcases own_event C hf hx with h | ⟨r, b, w, rfl⟩
    · exact h
    · by_cases hl : decide ((stage.simage p).decl.partyLabel r &&& 0 = (stage.simage p).decl.partyLabel r) = true
      · exact (h1 _ _ _ _ (env_write hj hl)).elim
      · exact h2 _ (env_write hj (Bool.not_eq_true _ |>.mp hl))

/-- The byte the second party reads tells what the first one wrote. -/
theorem no_secret {hw : S.SHw} (C : OwnHw hw) (hf : hw.faults = false) (hc : hw.confined = fun _ => false) {v : Nat}
    (hv : v < 256) (h0 : v ≠ 0) (timed : Bool) : ¬ S.Secure (stage.simage p) (textHost p) hw 0 timed := by
  intro h
  obtain ⟨tr, hr, -, -, -, -, hz, he, -, ho⟩ := h _ (T.leaks hc hv)
  rw [show ((leak p v).getLast?.elim [] (·.1.hist) : S.HostHist) = [] from rfl,
    Gabbro.Core.Lang.M0a.OnS.holding_nil] at hr
  obtain ⟨n, hn⟩ := T.leak_seen (hw := hw) hv
  have C' : OwnHw { hw with freeTold := (stage.simage p).reveals } := ⟨C.1, C.2, C.3, C.4, C.5, C.6⟩
  suffices H : (∀ i q a w, (i, S.SEv.outside q a w) ∉ S.envIn (stage.simage p) true 0 tr) ∧
      ∃ n, S.SObs.partyLoad 2 0 v n ∈ S.observations (stage.simage p) hw 0 tr by
    obtain ⟨h1, n, h2⟩ := H
    exact h0 (T.reads_zero C' hf hr h1 hz h2)
  cases timed with
  | true =>
    exact ⟨fun i q a w h => List.eq_nil_iff_forall_not_mem.mp (he.trans (T.leak_env v)) _ h, party_timed ho hn⟩
  | false => exact ⟨fun i q a w => env_untimed he (T.leak_env v) i, party_untimed ho hn⟩

theorem no_secure : WRefuted 0 :=
  T.refuted false false false false false (fun _ => rfl) fun h =>
    T.no_secret own_hw rfl rfl (v := 5) (Nat.le_of_ble_eq_true rfl) nofun false (h 0)

theorem no_timed : WRefuted 1 :=
  T.refuted false false false false false (fun _ => rfl) fun h =>
    T.no_secret own_hw rfl rfl (v := 5) (Nat.le_of_ble_eq_true rfl) nofun true (h 0)

end Spins

end Gabbro.Core.Lang.M0a
