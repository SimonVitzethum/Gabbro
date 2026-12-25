module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Speech
public import Core.Lang.M0a.Proofs.Image.OnA.Voiced
public import Core.Lang.M0a.Proofs.A.Guarantees
public import Core.Lang.M0a.Proofs.Image.Regions.Program

/-
  A program that starts contexts keeps to what its header declares: each context sends on the links and asks the
  questions of the text, and gives places of locks only to contexts of the program (`Prog.Ok.speaks`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok) {c q : Nat} {R : Regs} {t : List Exchange} {w : Option Nat} {e : End}

include hp

/-- Where the lines of a context look for an answer, the context asked the question before. -/
theorem Prog.Ok.asked (hc : c ∈ p.contexts) (hR : R.New (p.giftsTo c))
    (h : Lines R (p.codeOf c) (t ++ [.look q w]) e) : q ∈ asksOf t := by
  obtain ⟨t₁, t₂, o, he, h1, h2⟩ := hp.parts hc hR h
  rcases last_split he with ⟨_, hm⟩ | ⟨v, rfl, rfl⟩
  · exact (h1.mem _ hm).elim id id |>.elim
  · rcases h2 with h2 | ⟨_, _, h2, _⟩
    · exact absurd h2 (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
    · rw [asksOf_append]
      exact List.mem_append_right _ ((voiced_last (run_voiced h2 (A := []) nofun).1).resolve_right nofun)

/-- The contexts of the program are no party outside, and no device. -/
def Indoors (M : CodeModel) (p : Prog) (c : Nat) : Prop :=
  (M.simage p.text).decl.outside c = false ∧ (M.simage p.text).decl.device c = false

theorem Prog.Ok.indoors (M : CodeModel) (hc : c ∈ p.contexts) : Indoors M p c := by
  refine ⟨?_, no_device M hp c⟩
  rw [simage_outside, hp.inside hc, Bool.false_and]

/-- **What the lines of a program say keeps to its header.** -/
theorem Prog.Ok.speaks (M : CodeModel) : (p.cast hp).Speaks p.linkNumbers p.questionNumbers fun c =>
    (M.simage p.text).decl.outside c = false ∧ (M.simage p.text).decl.device c = false where
  send {c t z v n S} hc hs hn := by
    have h := hp.usesLines hc (Regs.begin_new _) (hs.cut (.send hn))
    exact h.1 n (List.mem_filterMap.mpr ⟨_, List.mem_append_right _ (.head _), rfl⟩)
  look {c t m q S} hc hs := by
    have h := hs.cut (.take (w := none) nofun)
    have h1 := Prog.Ok.asked hp hc (Regs.begin_new _) h
    refine (hp.usesLines hc (Regs.begin_new _) h).2.1 _ ?_
    rw [asksOf_append]
    exact List.mem_append_left _ h1
  share hc hs := Prog.Ok.indoors hp M (hp.hands hc (Regs.begin_new _) hs).1
  grant {c t a x on S} hc hs := by
    have h : S.num x = 0 ∧ c ≠ 0 := (hp.spot hc (Regs.begin_new _) hs).2
    rw [h.1]
    exact Prog.Ok.indoors hp M p.zero_context

/-- Every link is a declared channel of the image. -/
theorem Prog.Ok.link_known (M : CodeModel) (h : q ∈ p.linkNumbers) :
    ((M.simage p.text).decl.channel q).isSome = true := by
  have h1 := hp.channel h
  rw [ofText_channel] at h1
  rw [simage_channel]
  exact h1

/-- Every context of the program has one reach, and only these have one. -/
theorem Prog.Ok.reach_one (M : CodeModel) {r : List Nat × List Nat} (h : (M.simage p.text).decl.reach c = some r) :
    r = (p.linkNumbers, p.questionNumbers) := by
  rw [simage_reach] at h
  exact Option.some.inj (h.symm.trans (hp.reachOf (hp.reaches h)))

theorem Prog.Ok.reach_all (M : CodeModel) (h : c ∈ p.contexts) :
    (M.simage p.text).decl.reach c = some (p.linkNumbers, p.questionNumbers) := by
  rw [simage_reach]
  exact hp.reachOf h

end Gabbro.Core.Lang.M0a.OnS
