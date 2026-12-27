module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Answers.Program
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Fair
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Fed

/-
  **Every thread of a program that starts contexts comes to its end on S** (`Prog.Ok.crew_goes_on`): from every state
  the run can go on until a given thread ends, and a fair scheduler brings each there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites Sight Obliging Tagged)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites}

/-- A host the program names answers every call, and a call that starts a thread with every word. -/
theorem Hosted.obliging (H : Hosted img os hw) : Obliging os := by
  obtain ⟨c, hc, _⟩ := id H.keeps
  refine ⟨fun hist n args view mapped => ?_, hc.answerWord _ _ _ _ _ _ _, fun hist n args view mapped r h1 h2 => ?_⟩
  · obtain ⟨r, ps, h⟩ := hc.total hist n args view mapped
    exact ⟨r, H.stores h ▸ h⟩
  · obtain ⟨ps, h⟩ := hc.spawnAnswers hist n args view mapped r h1 h2
    exact H.stores h ▸ h

/-- No call of the program waits for the outside, where no line does. -/
theorem Cast.awake (H : Hosted img os hw) (hn : ∀ c, ¬ (Z.img c).waits) {P : S.Ledger.Walk Tale → Sight → Prop}
    {k : S.Ledger.Walk Tale} {σ : Sight} (h : S.Ledger.Goes img os hw W (Z.trail img os W) P k σ)
    (hc : img.code σ.t.rip = some .syscall) : os.blocks (σ.t.reg .rax) σ.t.args = false := by
  refine Bool.eq_false_iff.mpr fun hb => ?_
  have h0 := H.blocks_only hb
  have no : ∀ {τ}, ¬ (Z.trail img os W).Past img P k σ .on k.thread τ := fun {τ} ⟨g, _, h1⟩ => by
    rcases h1 with ⟨_, ⟨v, _, h2, _⟩ | ⟨h2, _⟩⟩ | ⟨h2, _⟩
    · generalize ({ k.tale with line := v } : Tale) = g' at h2
      cases h2 with
      | wait _ _ h3 => exact hn _ h3
      | map h3 | noRoom h3 | asked h3 | denied h3 | unmap h3 | send h3 | look h3 => exact nomatch h3.num.symm.trans h0
      | started _ _ _ h3 | refused _ _ _ h3 | joined _ _ _ h3 => exact nomatch h3.num.symm.trans h0
      | held h3 | drop h3 | given h3 | enter h3 | leave h3 | lent h3 | noted h3 => exact h3.code hc
      | lock _ h3 | unlock _ h3 => exact h3.code hc
    · exact h2.1.2 hc
    · exact h2 rfl
  have pos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
  cases h.case with
  | step h1 h2 | take h1 h2 =>
    cases hc.symm.trans h1
    exact absurd rfl h2.2.1
  | look h1 | enter h1 | leave h1 => cases hc.symm.trans h1
  | call _ _ _ _ _ _ _ h1 => exact no (h1 0 pos)
  | exit _ h1 => exact nomatch h0.symm.trans ((H.exits _).mp h1)
  | spawn _ _ _ _ _ _ _ _ _ h1 =>
    have h2 : ∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none := fun h => H.no_spawn (by rw [h0]; exact nofun) h _
    obtain ⟨r, h3⟩ := H.obliging.total default (σ.t.reg .rax) σ.t.args σ.val []
    exact no (h1 r default _ _ h3 (h2 _))
  | join _ _ _ _ _ _ _ h1 => exact nomatch h0.symm.trans (H.waits h1)
  | map _ _ _ _ _ _ _ _ _ h1 =>
    exact no (h1 0 pos (H.maps_other (by rw [h0]; exact nofun) (by rw [h0]; exact nofun) _ _))
  | unmap _ _ _ _ _ _ _ _ _ _ _ h1 => exact no (h1 0 pos)

/-- The tale of a thread tells the context it runs. -/
theorem Cast.Ok.tagged (O : Z.Ok img os hw W) (hn : ∀ c, ¬ (Z.img c).waits) :
    Tagged img os hw W (Z.trail img os W) Tale.ctx where
  link := fun {g σ w τ g'} ⟨v, _, h, _⟩ => by
    show g'.ctx = ({ g with line := v } : Tale).ctx
    generalize ({ g with line := v } : Tale) = g₁ at h
    cases h <;> rfl
  born := fun ⟨e, h1, h2, _, h3, h4⟩ => by rw [h3, h4]; exact O.context e h1 h2
  waits h := ⟨h.1, h.2.1, .rcx, h.2.2.1, h.2.2.2.1⟩
  awake h := Cast.awake O.host hn h

variable {p : Prog}

/-- The machine takes a thread for one of a context of the program, if for any. -/
theorem Prog.Ok.ctxOf_mem {a : Nat × Nat} {c : Nat} (h : srules.ctxOf p.text (familiesOfText p.text) a = some c) :
    c ∈ p.contexts := by
  rw [S.Rules.ctxOf, p.families_crew] at h
  split at h
  · next hf =>
    obtain ⟨⟨l, d⟩, h1, h2⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    cases h2
    cases (if_pos rfl).symm.trans h
    obtain ⟨h3, h4⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp h1
    have h5 := (List.getElem?_eq_some_iff.mp h4).1
    rw [p.starts_length] at h5
    exact p.mem_contexts.mpr (.inr ⟨_, _, List.getElem?_eq_getElem h5, (Nat.add_sub_cancel' h3).symm⟩)
  · split at h
    · cases h
      exact p.zero_context
    · cases h

variable (hp : p.Ok) (hc : p.code.alone = false) (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hp in
/-- There are fewer contexts than threads the machine has room for. -/
theorem contexts_few : p.contexts.length < 2 ^ 64 - 1 := by
  have h : p.crew.length ≤ textLimit := Nat.le_trans (Nat.le_add_left _ _) hp.counted.1
  rw [Prog.contexts, List.length_cons, List.length_map, List.length_range]
  refine Nat.lt_of_le_of_lt (Nat.succ_le_succ h) ?_
  rw [textLimit]
  exact Nat.le_of_ble_eq_true rfl

include hp hc hr ho

/-- There is always room for one thread more. -/
theorem crew_room (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hq : ∀ q ∈ tr, q.2 = .crash ∨ S.Ledger.Tame q.2) : ∃ j < 2 ^ 64 - 1, s.threads j = none := by
  have h1 := S.Ledger.run_snoc hrun (.evict (w := 0))
  have h2 := S.Ledger.quiet_snoc (s := s) (e := .evict 0) hq (.inr trivial)
  have C := Prog.Ok.crowded M hr ho hp hc hos hh h1 (S.Ledger.quiet_keeps h2)
  obtain ⟨γ, h3, h4, _⟩ := C.crowd _ (List.mem_append_right _ (List.mem_singleton.mpr rfl))
  by_contra hno
  have full : ∀ j, j < 2 ^ 64 - 1 → ∃ t, s.threads j = some t := fun j hj =>
    Option.ne_none_iff_exists'.mp fun h => hno ⟨j, hj, h⟩
  have few := contexts_few hp
  generalize 2 ^ 64 - 1 = N at full few
  have h5 : (Finset.range N).card ≤ p.contexts.toFinset.card := by
    refine Finset.card_le_card_of_injOn γ (fun j hj => ?_) fun i hi j hj h => ?_
    · obtain ⟨t, h6⟩ := full j (Finset.mem_range.mp hj)
      have h7 := h3 j t h6
      rw [simage_ctx, hr] at h7
      exact List.mem_toFinset.mpr (Prog.Ok.ctxOf_mem h7)
    · obtain ⟨t, h6⟩ := full i (Finset.mem_range.mp hi)
      obtain ⟨u, h7⟩ := full j (Finset.mem_range.mp hj)
      exact h4 i j t u h6 h7 h
  rw [Finset.card_range] at h5
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (h5.trans (List.toFinset_card_le _)) few)

/-- What the runs of the program need for each of its threads to come to its end. -/
theorem Prog.Ok.crew_going (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.Ledger.Going (M.simage p.text) os hw (p.lockSites hp) ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp))
      Tale.ctx ((p.cast hp).start 0) := by
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  exact {
    home := {
      firm := firm_crew hp hc M hr ho hos hh
      maps := fun n args r => (hos.mapsAgree n args r).trans (by rw [hio])
      unmaps := fun n args => (hos.unmapsAgree n args).trans (by rw [hio])
      apart := hos.disjointMaps
      loaded := fun l b h1 h2 => (O.latched.of h1).elim
        (fun ⟨x, h3, h4⟩ => have h5 := O.latched.still h3 O.main h4; O.covered h5.1 h5.2.1)
        fun h3 => absurd h2 (Nat.not_lt_of_le h3.2) }
    tagged := O.tagged fun c ⟨m, hm⟩ => by
      obtain ⟨ro, h1, h2, _⟩ := hp.roles c
      exact h1.awake h2 (fun r h3 h4 => by cases h3.symm.trans h4) m hm
    host := O.host.obliging
    begins := fun r fl σ hσ => Cast.begins O (entry_main hp) (O.fed S.Ledger.Ends.kind (fun c h => hp.stops h)
      (fun c _ => ⟨(srules.code p.text).length, fun l hl => List.getElem?_eq_none hl⟩) 0 O.main) σ hσ
    entry := by
      rw [simage_ctx, hr]
      exact hp.ctxOf_first hc
    room := fun tr s h1 h2 => crew_room hp hc M hr ho hos hh h1 h2 }

/-- **Every thread of a program that starts contexts comes to its end**: a fair scheduler brings it there unless the
    machine crashes, and from every state of a run the run can go on to it. -/
theorem Prog.Ok.crew_goes_on (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.Progresses (M.simage p.text) os hw ∧ S.Continues (M.simage p.text) os hw :=
  have H := Prog.Ok.crew_going hp hc M hr ho hos hh
  ⟨H.progresses, H.continues⟩

/-- The same behind the envelope of the program, as a system of several programs takes it. -/
theorem Prog.Ok.crew_onward (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.GoesOn (M.simage p.text) os hw := (Prog.Ok.crew_going hp hc M hr ho hos hh).goesOn

end Gabbro.Core.Lang.M0a.OnS
