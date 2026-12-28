module

public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.OnA.Steps
public import Core.Lang.M0a.Proofs.Image.OnA.Track
import Core.Trusted.Proofs.Platform.S.Whole.Pages

/-
  Every run of the image of an accepted text on machine S is explained by a run of machine A: the same exchanges and
  marks, the same end, no fault, and no question A did not ask.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable (M : CodeModel) {p : Prog}

/-- Hardware `h` that crashes as said, has no other fault, and tells of its host and of the clock what a text says. -/
def asHost (h : Hw) (crashes blind : Bool) (level reveals : Nat → Nat) : Hw :=
  { h with
    pool := none, crashes := crashes, faults := false, cpuFaults := false, freeTold := false,
    blindHost := blind, domLevel := level, reveals := reveals }

theorem named_row {h : Hw} {c b : Bool} {l r : Nat → Nat} {i : Nat} (hi : i ∈ rowsNamed)
    (hold : (catalogue i).holds h) : (catalogue i).holds (asHost h c b l r) := by
  simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rfl
  · exact rfl
  all_goals exact hold

theorem text_row (hp : p.Ok) {h : Hw} {c b : Bool} {l r : Nat → Nat} {i : Nat} (hi : i ∈ rowsOfText p.text)
    (hold : (catalogue i).holds h) : (catalogue i).holds (asHost h c b l r) := by
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp hi
    have hs := hp.headed d hd
    cases d with
    | row j =>
      cases List.mem_singleton.mp hi
      rcases hs with hs | ⟨c, _, _, rfl⟩
      · exact named_row hs hold
      · rw [catalogue, Nat.mul_mod_right] at hold ⊢
        exact hold
    | constTime | isolated => exact hs.elim
    | _ => cases hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact hold
    · cases List.mem_singleton.mp hi
      exact hold

theorem asHost_tells (h : Hw) (c b : Bool) (l r : Nat → Nat) : (asHost h c b l r).blindHost = b ∧
    (asHost h c b l r).domLevel = l ∧ (asHost h c b l r).reveals = r ∧ (asHost h c b l r).freeTold = false ∧
    (asHost h c b l r).pool = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem asHost_fails (h : Hw) (c b : Bool) (l r : Nat → Nat) : (asHost h c b l r).crashes = c ∧
    (asHost h c b l r).faults = false ∧ (asHost h c b l r).cpuFaults = false := ⟨rfl, rfl, rfl⟩

theorem asHost_same (h : Hw) (c b : Bool) (l r : Nat → Nat) : (asHost h c b l r).hash = h.hash ∧
    (asHost h c b l r).mac = h.mac ∧ (asHost h c b l r).keyOf = h.keyOf ∧
    (asHost h c b l r).pageWords = h.pageWords ∧ (h.PlatformOk → (asHost h c b l r).PlatformOk) :=
  ⟨rfl, rfl, rfl, rfl, id⟩

theorem sdecl_device (t : String) (c : Nat) :
    (M.sdeclOf t).device c = (devicesOfText t).any fun dv => dv.2.1 == c := rfl

theorem sdecl_domain (t : String) : (M.simage t).decl.domain0 = domainsOfText t := rfl

theorem no_device (hp : p.Ok) (c : Nat) : (M.sdeclOf p.text).device c = false := by
  rw [sdecl_device, hp.headed.devices]
  rfl

/-- Hardware of A for hardware of S: the same words of a page and functions, and it crashes where S does. -/
theorem hardware (hp : p.Ok) {hw : S.SHw} (hh : M.hwOkS p.text hw) (hf : hw.faults = false)
    (hc : hw.cpuFaults = false) : ∃ h, (Selected p.text h ∧ (M.pool p.text = none → M.rowsHold p.text h)) ∧
      h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧
      h.faults = hw.faults ∧ h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
      h.pageWords = 512 := by
  obtain ⟨h, h1, h2, _, h3, h4, h5, h6, h7, _⟩ := hh
  generalize hb : ((S.osCatalogue (osOfText p.text)).map fun c => c.io.blind).getD false = b
  obtain ⟨g1, g2, g3, g4, g5⟩ := asHost_same h hw.crashes b (M.decl p.text).level (M.decl p.text).reveal
  obtain ⟨g6, g7, g8⟩ := asHost_fails h hw.crashes b (M.decl p.text).level (M.decl p.text).reveal
  have g9 := asHost_tells h hw.crashes b (M.decl p.text).level (M.decl p.text).reveal
  have hr : ∀ i ∈ rowsOfText p.text, (catalogue i).holds (asHost h hw.crashes b (M.decl p.text).level
    (M.decl p.text).reveal) := fun i hi => text_row hp hi (h1 i hi)
  generalize asHost h hw.crashes b (M.decl p.text).level (M.decl p.text).reveal = h' at *
  rw [← hb] at g9
  exact ⟨h', ⟨⟨hr, g5 h2, g9.2.2.2.2⟩, fun hn =>
      ⟨hr, g5 h2, g9.1, g9.2.1, g9.2.2.1, g9.2.2.2.1, g9.2.2.2.2.trans hn.symm⟩⟩, g1.trans h3.symm, g2.trans h4.symm,
          g3.trans h5.symm, g6,
    g7.trans hf.symm, g8.trans hc.symm, by rw [g4]; exact h6,
    g4.trans (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (h6.symm.trans (h7.trans (contractOf_page _))))⟩

/-- The code of the program lies at its entry. -/
theorem prog_lies (hp : p.Lone) : Lies (elaborateText p.text) (wordReg p.text) (tempBase p.text) p.code.regs
    ((elaborateText p.text).entry 0) p.code [] := by
  rw [hp.entry 0]
  exact ⟨⟨_, Prog.Ok.holding⟩, fun _ => id, True.intro⟩

/-- The start of A on which nothing is found. -/
def startA (code : Code) (dom : Ctx → Domain) (w : Loc → Nat) : CSys :=
  ⟨State.at dom none w, Ctl.init code, fun _ => 0, []⟩

theorem start_stands {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
    {dom : Ctx → Domain} {w : Loc → Nat} {k : KCode} (hm : decl.outside 0 = false)
    (hl : Lies code ρ t W (code.entry 0) k []) :
    Stands code decl hw ρ t W (dom 0) (.first k) ⟨[], []⟩ (startA code dom w) :=
  have h1 : Begins code decl hw (startA code dom w) :=
    ⟨.empty hm (fun _ => rfl) rfl (fun _ => rfl) (fun _ => rfl) rfl rfl fun _ => rfl, fun _ => rfl,
      fun _ _ _ h => (by cases h.1), rfl, fun _ => .inr rfl, fun _ => rfl, fun _ _ _ h => by cases h.1⟩
  On.stands ⟨(h1.whole ρ W 0).1, ⟨nofun, nofun, fun _ => Nat.zero_le _⟩, fun _ _ hx => (by cases hx),
    fun _ _ h => absurd rfl h, ⟨rfl, rfl⟩, hl⟩ rfl

theorem behind_eq {d : Due} {w u : Mid} (h : Behind d w u) (hd : ∀ b n, d ≠ .room b n) : w = u := by
  cases d with
  | room b n => exact absurd rfl (hd b n)
  | _ => exact h

section ends

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u w : Mid} {d d₀ : Due} {t : S.Thread} {s : S.SState}

/-- The thread has ended exactly if the lines have. -/
theorem Alive.ended (R : Runs I T o d₀) (h : Alive I T u d t s) (hb : Behind d w u) : t.done = w.over := by
  cases hd : t.done with
  | true =>
    rw [behind_eq hb (h.last hd)]
    exact (h.over hd).symm
  | false =>
    have h1 := leads_over R.over (h.on hd)
    cases d with
    | room b n => exact hb.choose_spec.1.source.symm
    | _ =>
      cases hb
      exact h1.symm

end ends

theorem no_faults {r : Ref.Run} (h : ∀ x ∈ r, isFault x = false) :
    (r.filter fun r => match r with | .fault .. => true | _ => false) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx hf => by
    have := h x hx
    cases x <;> first | (cases hf; done) | (cases this; done)

theorem no_glitches {es : List (Option CEv)} (h : ∀ e ∈ es, isAlien e = false) :
    (es.filterMap fun e => match e with
      | some (.glitch c ..) => some c | some (.glitchPc c ..) => some c | _ => none) = ([] : List Ctx) :=
  List.filterMap_eq_nil_iff.mpr fun e he => by
    have := h e he
    cases e with
    | none => rfl
    | some e => cases e <;> first | rfl | (cases this; done)

section run

variable {img : S.SImage} {tr : S.STrace} {s : S.SState}

/-- No context but `0` has a mark. -/
theorem Seen.marks_other (h : Seen img tr s) {c : Nat} (hc : c ≠ 0) : sMarksOf img tr c = [] :=
  List.filterMap_eq_nil_iff.mpr fun i _ => by
    split
    · next k hk =>
      refine if_neg fun hx => ?_
      obtain ⟨t, ht, hx⟩ := Option.bind_eq_some_iff.mp hx
      rw [(h.threadAt ht).2, h.ctx] at hx
      exact hc (Option.some.inj hx).symm
    · rfl

theorem Seen.no_glitch (h : Seen img tr s) : (tr.filterMap fun q => match q.2 with
    | .glitch k _ _ => (q.1.threads k).bind fun t => img.decl.ctxOf t.entry
    | .glitchPc k _ _ _ _ => (q.1.threads k).bind fun t => img.decl.ctxOf t.entry
    | _ => none) = [] :=
  List.filterMap_eq_nil_iff.mpr fun q hq => by
    obtain ⟨s, e⟩ := q
    have := h.own _ hq
    cases e <;> first | rfl | exact this.elim

end run

end Gabbro.Core.Lang.M0a.OnS
