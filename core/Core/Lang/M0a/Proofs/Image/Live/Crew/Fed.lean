module

public import Core.Lang.M0a.Proofs.Image.Live.Ways
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Near
public import Core.Lang.M0a.Proofs.Image.Cast.Runs

/-
  Every way of a thread through a program of several contexts is finite (`Cast.Ok.fed`): the lines of each context end,
  and so does its code, and a context that is started comes to its end like the one that starts it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Sites Sight Kind)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c N : Nat} {I : Img}
  {T : Mid → Due → Pt → Prop} {S' : S.Ledger.Walk Tale → Sight → Prop} {u : Mid} {d : Due} {p : Pt}

/-- Where the thread has no instruction, no way takes it anywhere. -/
theorem Leads.stuck (hn : I.code p.rip = none) (h : Leads I T u d p) :
    ∃ v, Relation.ReflTransGen Hush u v ∧ T v d p := by
  induction h with
  | here h => exact ⟨_, .refl, h⟩
  | quiet h1 h2 _ ih => exact let ⟨v, h3, h4⟩ := ih hn; ⟨v, .head (.quiet h1 h2) h3, h4⟩
  | move T' h => exact let ⟨_, h1⟩ := h.code; nomatch hn.symm.trans h1

/-- A way leads into `S'` where its end does. -/
theorem Leads.fed (O : Z.Ok img os hw W) (K : Kind img os hw W (Z.trail img os W) S') (h : Leads (Z.img c) T u d p)
    (hT : ∀ u d p, T u d p → Z.Fed os W S' c u d p) : Z.Fed os W S' c u d p := by
  induction h with
  | here h => exact hT _ _ _ h
  | quiet h1 h2 _ ih => exact ih.hush (.single (.quiet h1 h2))
  | move T' h1 _ ih => exact fun J u₁ σ k hu h2 => K.of (h2.takes O hu (h1.mono ih))

/-- Every line of a context leads into such a set, if its code ends and the contexts it starts do. -/
theorem Rel.fed (O : Z.Ok img os hw W) (K : Kind img os hw W (Z.trail img os W) S')
    (hN : ∀ l, N ≤ l → (Z.img c).code l = none)
    (hE : c = 0 → ∀ e, Z.mem e → e ≠ 0 → ∀ {p}, Z.Way e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p →
      Z.Fed os W S' e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p)
    (hu : Acc (Relation.TransGen Down) u) : ∀ {d p}, Rel (Z.plan c) (Z.memory c) u d p → Z.Fed os W S' c u d p := by
  induction hu with
  | intro u _ ih =>
    have key : ∀ n d p, N - p.rip = n → Rel (Z.plan c) (Z.memory c) u d p → Z.Fed os W S' c u d p := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ihn =>
      intro d p hn h
      rcases h.way with h1 | ⟨a, k, h1, h2⟩ | ⟨v, h1, h2, h3⟩
      · by_cases hp : p.rip < N
        · refine h1.fed O K fun v d' q hq => ?_
          obtain ⟨h2, h3 | ⟨rfl, h3⟩⟩ := hq
          · exact ih v h3 h2
          · exact ihn _ (hn ▸ Nat.sub_lt_sub_left hp h3) d' q rfl h2
        · obtain ⟨v, h2, h3, h4⟩ := h1.stuck (hN _ (Nat.le_of_not_lt hp))
          exact (ih v (h4.resolve_right fun h5 => Nat.lt_irrefl _ h5.2) h3).hush h2
      · intro J u₁ σ j hu h3
        refine K.of ?_
        have ho := h.over
        obtain ⟨R, B, L, now, Q, over⟩ := u
        dsimp only at h1 ho
        subst h1 ho
        have next : ∀ {V ev q}, a.Does R ev V → Rel (Z.plan c) (Z.memory c) ⟨V, B, L, k, Q, false⟩ .no q →
            Z.Fed os W S' c ⟨V, B, L, k, Q, false⟩ .no q := fun h4 h5 => ih _ (.single (.does h4)) h5
        rcases h2 with ⟨rfl, _⟩ | ⟨x, on, rfl, h4⟩
        · exact h3.stops K O hu h
        · cases x with
          | spawn =>
            refine h3.spawns K O hu h next (hE ?_)
            obtain ⟨t, _, hob⟩ := h3.knows rfl
            exact (O.spawns c h3.mem hob.here).1
          | join => exact h3.joins K O hu h next
          | lock => exact h3.locks K O hu h next
          | unlock => exact h3.unlocks K O hu h next
          | _ => cases h4
      · exact (ih v (.single h2) h3).hush (.single h1)
    exact fun {d p} h => key _ d p rfl h

/-- **Every context leads into such a set from its first line on**, if the lines and the code of each end. -/
theorem Cast.Ok.fed (O : Z.Ok img os hw W) (K : Kind img os hw W (Z.trail img os W) S')
    (hs : ∀ c, Z.mem c → (Z.tree c).Stops) (hN : ∀ c, Z.mem c → ∃ N, ∀ l, N ≤ l → (Z.img c).code l = none) (c : Nat)
    (hc : Z.mem c) (h : Z.Way c (Mid.first (Z.tree c) (Z.regs c)) (.first (Z.img c).marked) p) :
    Z.Fed os W S' c (Mid.first (Z.tree c) (Z.regs c)) (.first (Z.img c).marked) p := by
  have key : ∀ e, Z.mem e → (e = 0 → ∀ d, Z.mem d → d ≠ 0 → ∀ {p}, Z.Way d (Mid.first (Z.tree d) (Z.regs d))
      (.first (Z.img d).marked) p → Z.Fed os W S' d (Mid.first (Z.tree d) (Z.regs d)) (.first (Z.img d).marked) p) →
      ∀ {p}, Z.Way e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p →
        Z.Fed os W S' e (Mid.first (Z.tree e) (Z.regs e)) (.first (Z.img e).marked) p := fun e he hE p h => by
    obtain ⟨N, hN⟩ := hN e he
    have hu := (OnS.KCode.Stops.ends (hs e he) (R := Z.regs e) (B := fun _ => 0) (L := [])).transGen
    refine h.along.fed O K fun v d p ⟨h1, h2⟩ => h1.fed O K hN hE ?_
    rcases h2 with rfl | h2
    · exact hu
    · exact hu.inv h2
  by_cases h0 : c = 0
  · exact key c hc (fun _ e he h0 => key e he fun h1 => absurd h1 h0) h
  · exact key c hc (fun h1 => absurd h1 h0) h

end Gabbro.Core.Lang.M0a.OnS
