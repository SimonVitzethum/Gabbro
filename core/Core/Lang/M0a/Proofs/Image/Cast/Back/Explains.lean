module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Keeps
public import Core.Lang.M0a.Proofs.Image.Cast.Runs

/-
  Every run of a program of several contexts on machine S is explained by a run of machine A
  (`Kept.run`): the same exchanges and marks of each context, the same contexts started and ended, no fault, and
  no question the lines did not ask.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.ByA

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (Sites)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hs : S.SHw} {Q : Sites} {G : Rig} {code : Code} {decl : Decl}
  {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {P : Nat → Nat} {w a₀ : CSys} {tr : S.STrace} {s' : S.SState}

/-- **Machine A keeps up with every run**, whatever the host answers and the parties do, and however often the machine
    crashes. -/
theorem Kept.run (O : Z.Ok img os hs Q) (h0 : Z.entry 0 = 0) (hF : S.Ledger.Firm img os hs)
    (hr : S.SRun img os hs (S.SState.start os) tr s') (hout : S.OutsideKeeps tr img hs hs.confined)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args) (hdis : S.Ledger.Apart os)
    (hG : G.Ok code decl hw ρ t W) (hO : G.Once) (hP : Far W P) (hpw : hw.pageWords = 512) (F : Z.Fits G)
    (hc : hw.crashes = hs.crashes) (hx : img.decl.ctxOf (0, 0) = some 0)
    (hst : Stage G code decl hw ρ t W P w (fun _ => []) (fun c => Mid.first (G.tree c) (Regs.begin (G.gifts c)))
      Shelf.new a₀) :
    ∃ γ B, Kept Z img G code decl hw ρ t W P a₀ tr tr.length γ B s' ∧ s'.stopping = [] ∧
      ∀ q ∈ tr, q.2 = .crash ∨ S.Ledger.Tame q.2 := by
  have h1 : ∀ r fl, S.Ledger.From img os hs Q (Z.trail img os Q).shut ⟨Z.start 0, 0⟩
    (S.Ledger.Place.begin os Q r fl) := fun r fl σ hσ => Cast.Can.shut O (Cast.first O h0 σ hσ)
  obtain ⟨_, h2, γ, _, B, ⟨h3, h4⟩, _⟩ := S.Ledger.From.follows (γ₀ := fun _ _ => Z.start 0)
    (R := fun n γ B s => Kept Z img G code decl hw ρ t W P a₀ tr n γ B s ∧
      ∀ q ∈ tr.take n, q.2 = .crash ∨ S.Ledger.Tame q.2) hF (fun l b h2 h3 => (O.latched.of h2).elim
      (fun ⟨x, h4, h5⟩ => have h6 := O.latched.still h4 O.main h5; O.covered h6.1 h6.2.1)
      fun h4 => absurd h3 (Nat.not_lt_of_le h4.2)) h1 ⟨.start O.main hx F hst, nofun⟩
    (fun n γ D B s e B' γ' s' ⟨hK, hq⟩ hT hw' ho hn hs he ha hR => by
      refine ⟨?_, fun q h => ?_⟩
      rotate_left
      · rw [taken hn] at h
        rcases List.mem_append.mp h with h | h
        · exact hq q h
        · cases List.mem_singleton.mp h
          exact .inr he
      rcases Cast.turn hR hs he with ⟨a1, a2, rfl⟩ | ⟨k, o, μ, ν, T, T', a1, a2, a3⟩
      · exact hK.idle O.host hG hO hP hpw O.latched hn hw' ho ha (fun k u b1 b2 => by
          obtain ⟨μ, b3, b4, _⟩ := hT.each k u b1 b2
          exact ⟨μ, b3.self, b4⟩) hs he a1 a2
      · exact hK.turn O hG hO hP hpw F hdis hT.few ⟨hn, hw', ho, ha, a2, a3⟩ a1)
    (fun n γ D B s s' ⟨hK, hq⟩ _ _ hn hs => ⟨hK.crash O.main hx F hG hc hn hs, fun q h => by
      rw [taken hn] at h
      rcases List.mem_append.mp h with h | h
      · exact hq q h
      · cases List.mem_singleton.mp h
        exact .inl rfl⟩) hr hout hmap hun hdis
  exact ⟨γ, B, h3, h2, fun q h => h4 q (by rwa [List.take_length])⟩

end Gabbro.Core.Lang.M0a.OnS.ByA
