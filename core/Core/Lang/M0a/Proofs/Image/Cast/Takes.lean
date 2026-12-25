module

public import Core.Lang.M0a.Proofs.Image.Cast.Moves

/-
  Every move of the lines that is the context's alone is one step of the books, and the context is on the way of its
  lines again behind it (`Cast.On.takes`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Sites Sight)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c k : Nat} {J : List Nat} {d d' : Due}
  {p q : Pt} {σ σ' : Sight} {u v : Mid} {i : S.SInstr}

theorem quiet_some {x : S.SOp} (h1 : x ≠ .atomic) (h2 : ∀ l r, x ≠ .acquire l r) (h3 : ∀ l, x ≠ .release l)
    (h4 : ∀ c, x ≠ .join c) : S.Ledger.Quiet (some x) := fun _ h => by
  cases h
  exact ⟨h1, h2, h3, h4⟩

theorem Notes.quiet {I : Img} {o : S.SOp} (h : Notes I p u o v) : S.Ledger.Quiet (some o) := by
  cases h with
  | more _ hs => cases hs <;> exact quiet_some nofun nofun nofun nofun
  | free => exact quiet_some nofun nofun nofun nofun

/-- A context on the way of its lines is safe. -/
theorem Cast.Way.there (h : Z.Way c u d p) (hN : Z.Knows c J u) (hc : Z.mem c) (hT : Z.Tends os c (d.rooms u.rooms) p σ)
    (hK : Z.Keeps W c J u.regs.mine σ) : S.Ledger.Safe img os hw W (Z.At W os) k σ :=
  S.Ledger.Safe.there ⟨c, J, u, d, p, hc, hT, hK, hN, h⟩

/-- An instruction the lines allow touches what they have. -/
theorem allowed_mine {a : Nat} (h : Allowed (Z.img c) u d p i) (ha : p.touches i = some a) :
    Z.Mine c u.regs.mine (d.rooms u.rooms) a := by
  have h1 : Reaches (Z.img c) u d a := by
    cases i with
    | load | store => cases ha; exact h
    | _ => cases ha
  obtain ⟨rfl, ⟨l, h2, h3⟩ | ⟨x, l, h2, h3, h4⟩⟩ := h1
  · exact ⟨l, h2, .inl h3⟩
  · exact ⟨l, h4, .inr ⟨x, h2, h3⟩⟩

/-- **A move of the lines** of context `c` is a step of the books. -/
theorem Cast.On.takes (O : Z.Ok img os hw W) (h : Z.On W os c J u d p σ)
    (ht : Takes (Z.img c) (Leads (Z.img c) (Rel (Z.plan c) (Z.memory c))) u d p) :
    Case img os hw W (S.Ledger.Safe img os hw W (Z.At W os)) k σ := by
  have hc := h.mem
  have hT := h.tends
  have hK := h.keeps
  have hN := h.knows
  cases ht with
  | @go _ _ i h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 h2 S.Ledger.quiet_none (fun a ha => allowed_mine h3 ha) (fun g hg => by
      subst hg
      exact h3) fun fr σ' hT' hK' =>
      Cast.Way.there (h4 fr) (hN) hc hT' hK'
  | held h1 h2 h3 h4 =>
    have e := h3
    cases e
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Way.there (h4) (hN.step h3) hc hT' (h3.mine ▸ hK')
  | @drop v _ r g n b s h1 h2 h3 h4 h5 h6 h7 =>
    have e := h3
    cases e
    obtain ⟨x, _, hx⟩ := hT.rooms
    have hT := hT.fewer (L' := (_, _) :: _) (List.forall_mem_cons.mpr ⟨h5, fun c hc => List.mem_of_mem_erase hc⟩)
      (List.pairwise_cons.mpr ⟨h6, hx.off.sublist List.erase_sublist⟩)
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' =>
      Cast.Way.there (h7) (hN.step h3) hc hT' (h3.mine ▸ hK')
  | given h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' => Cast.Way.there
        (h4)
        (hN) hc hT' hK'
  | enter h1 h2 h3 h4 h5 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' => Cast.Way.there
        (h5)
        (hN) hc hT' hK'
  | leave h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 rfl (quiet_some nofun nofun nofun nofun) nofun nofun fun fr σ' hT' hK' => Cast.Way.there
        (h4)
        (hN) hc hT' hK'
  | map h1 h2 h3 h4 h5 h6 h7 =>
    refine hT.maps O hc hK h1 h2 h3 h4 (fun b c' e σ' h8 h9 hT' hK' => ?_) fun r c' e σ' h8 h9 hT' hK' => ?_
    · obtain ⟨v, h10, h11⟩ := h6 b c' e h8 h9
      have h12 := h10
      cases h12
      exact Cast.Way.there (h11) (hN.step h10) hc hT' (h10.mine ▸ hK')
    · obtain ⟨v, h10, h11⟩ := h7
      have h12 := h10
      cases h12
      exact Cast.Way.there (h11 r c' e h8 h9) (hN.step h10) hc hT' (h10.mine ▸ hK')
  | unmap h1 h2 h3 h4 h5 h6 =>
    exact hT.unmaps O hc hK h1 h2 h3 h4 (fun r c' e σ' h8 hT' hK' => Cast.Way.there (h5 r c' e h8) (hN) hc hT' hK')
      fun c' e σ' hT' hK' => Cast.Way.there (h6 c' e) (hN) hc hT' hK'
  | send h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    have e := h8
    cases e
    exact hT.calls O hc hK h1 (.inr (.inl h2)) (fun _ => h7)
      (fun r c' e σ' h10 hT' hK' => Cast.Way.there (h9 r c' e h10) (hN.step h8) hc hT' (h8.mine ▸ hK'))
      (fun h10 => nomatch h2.symm.trans h10) fun h10 => nomatch h2.symm.trans h10
  | look h1 h2 h3 h4 h5 h6 =>
    refine hT.calls O hc hK h1 (.inr (.inr h2)) (fun h10 => nomatch h2.symm.trans h10)
      (fun r c' e σ' h10 hT' hK' => ?_) (fun _ c' e σ' hT' hK' => ?_) fun h10 => nomatch h2.symm.trans h10
    · obtain ⟨v, h11, h12⟩ := h5 r h10
      have h13 := h11
      cases h13
      exact Cast.Way.there (h12 c' e) (hN.step h11) hc hT' (h11.mine ▸ hK')
    · obtain ⟨v, h11, h12⟩ := h6
      have h13 := h11
      cases h13
      exact Cast.Way.there (h12 c' e) (hN.step h11) hc hT' (h11.mine ▸ hK')
  | wait h1 h2 h3 h4 h5 h6 =>
    refine hT.calls O hc hK h1 (.inl h3) (fun h10 => nomatch h3.symm.trans h10)
      (fun r c' e σ' h10 hT' hK' => ?_) (fun h10 => nomatch h3.symm.trans h10) fun _ c' e σ' hT' hK' => ?_
    · obtain ⟨v, h11, h12⟩ := h5 r h10
      have h13 := h11
      cases h13
      exact Cast.Way.there (h12 c' e) (hN.step h11) hc hT' (h11.mine ▸ hK')
    · obtain ⟨v, h11, h12⟩ := h6
      have h13 := h11
      cases h13
      exact Cast.Way.there (h12 c' e) (hN.step h11) hc hT' (h11.mine ▸ hK')
  | exit h1 h2 h3 h4 h5 h6 h7 => exact nomatch h7.symm.trans (O.yard c hc)
  | @lent _ _ i _ h1 h2 h3 h4 =>
    exact hT.step O hc hK h1 h2 (quiet_some nofun nofun nofun nofun) (fun a ha => allowed_mine h3 ha) (fun g hg => by
      subst hg
      exact h3) fun fr σ' hT' hK' => Cast.Way.there (h4 fr) hN hc hT' hK'
  | noted _ h1 h2 h3 =>
    obtain ⟨_, h4, h5⟩ := h2.keeps
    have h6 : S.Ledger.Quiet (some _) := h2.quiet
    exact hT.step O hc hK h1 rfl h6 nofun nofun fun fr σ' hT' hK' =>
      Cast.Way.there h3 (hN.noted h2) hc (h5 ▸ hT') (h4 ▸ hK')

end Gabbro.Core.Lang.M0a.OnS
