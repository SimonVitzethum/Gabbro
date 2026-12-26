module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Fair
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Housed
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Held

/-
  A step of a run whose threads have ranks, in the terms of the tales of a program (`Strides`): it is an event of no
  thread, or the step of a thread read off its tale (`Cast.Turn`), with the books around it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Deal Book Up Carried Booked Shifts howOf norm)

/-- What the event `e` makes of the tales `γ`, the sights `S` and the books `B` of the threads. -/
inductive Strides (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (Q : Sites) (tr : S.STrace) (s : S.SState)
    (e : S.SEv) (s' : S.SState) (γ γ' : Nat → Tale) (V V' : Nat → Sight) (B B' : Book) : Prop
  | idle {tr₁ : S.STrace} : howOf os e = none → γ' = γ → (∀ j, Up s' j → V' j = V j) → tr₁[tr.length]? = some (s, e) →
      S.Ledger.World tr₁ img Q tr.length B s → S.Ledger.Ordered tr₁ img Q tr.length B →
      S.Ledger.Act tr₁ img os Q tr.length B s e s' B' → (∀ k a, e ≠ .flush k a) →
      Strides Z img os hw Q tr s e s' γ γ' V V' B B'
  | step {tr₁ : S.STrace} {k : Nat} {o : How} {ν : Sight} {t t' : S.Thread} :
      Z.Turn img os hw Q s e s' γ γ' k o (V k) ν t t' →
      Booking tr₁ img os Q tr.length B s e B' s' k o (V k) ν t t' →
      (o ≠ .gone → ν = V' k ∧ Shifts img (V k) ν) → (∀ j, j ≠ k → Up s j → V' j = V j) →
      (∀ j, j ≠ k → s.threads j = none → Up s' j → ∀ l, (V' j).stand l = .out) →
      Strides Z img os hw Q tr s e s' γ γ' V V' B B'

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {tr : S.STrace} {s s' : S.SState}
  {e : S.SEv} {γ γ' : Nat → Tale} {V V' : Nat → Sight} {D D' : Nat → Deal} {B B' : Book}

/-- **Every step of the run is one of these.** -/
theorem on_strides (h : S.Ledger.Kept tr img os Q V D B s) (h' : S.Ledger.Kept (tr ++ [(s, e)]) img os Q V' D' B' s')
    (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e)
    (hc : S.Ledger.Carried (Z.trail img os Q) img os s e s' γ V V' γ')
    (hb : S.Ledger.Booked tr img os Q B s e B' s') : Strides Z img os hw Q tr s e s' γ γ' V V' B B' := by
  obtain ⟨tr₁, hon'⟩ := S.Ledger.Onward.some_ (s := s) (s' := s') h.cold
    fun h1 : e = .crashWarm => by subst h1; exact he
  obtain ⟨hon, hn, _⟩ := hon'.back
  have hlen : (tr ++ [(s, e)]).length = tr.length + 1 := List.length_append ..
  have hw' := h.world _ hon
  have ho := h.ordered _ hon
  have ha := hb.act _ hon'
  cases hc with
  | idle h1 h2 => exact .idle h1 rfl h2 hn hw' ho ha hb.still
  | @step _ k o h1 h2 h3 h4 h5 h6 h7 =>
    obtain ⟨t, a1, a2⟩ := h2
    obtain ⟨t', b1, b2, b3⟩ := S.Ledger.calm_thread hs he.calm a1
    have hsee := h.sees _ hon k t a1 a2
    have hev : S.Ledger.evOf e = some k := by
      cases e <;> first | (cases h1; rfl) | cases h1
    have others : ∀ j, j ≠ k → ∀ u, s.threads j = some u → s'.threads j = some u ∧ γ' j = γ j := fun j hj u hu =>
      ⟨S.Ledger.other_thread hs he.calm (S.Ledger.alone_else hev j hj) hu, h3 j hj (by rw [hu]; exact nofun)⟩
    have born : ∀ j u, s.threads j = none → s'.threads j = some u → u.done = false ∧ ∃ e, Z.mem e ∧ e ≠ 0 ∧
        Asks img (V k) none 3 (Z.entry e) ∧ u.entry = (Z.entry e, 0) ∧ γ' j = Z.start e := fun j u hj hu => by
      have hd : u.done = false := by
        obtain ⟨_, n, args, r, ps, rfl, _⟩ := S.Ledger.calm_none hs he.calm hj (by rw [hu]; exact nofun)
        cases (show ps = [] from he)
        obtain ⟨⟨u', c1, c2⟩, _⟩ := S.Ledger.step_new hs hj (by rw [hu]; exact nofun)
        cases hu.symm.trans c1
        exact c2
      have hjk : j ≠ k := fun hj' => by
        subst hj'
        cases hj.symm.trans a1
      obtain ⟨_, e', c2, c3, c4, c5, c6⟩ := h7 j hjk hj ⟨u, hu, hd⟩
      exact ⟨hd, e', c2, c3, c4, by rw [← c5, (h'.sees _ hon' j u hu hd).self]; rfl, c6⟩
    -- how the tale goes on, and that the thread stands in no queue where it does
    have go : ∀ {ν}, (Z.trail img os Q).Leads img (γ k) (V k) o ν (γ' k) →
        ((∃ v, Relation.ReflTransGen Hush (γ k).line v ∧ Z.Acts img Q (V k) ν o { γ k with line := v } (γ' k)) ∨
          (Z.trail img os Q).Rests img (γ k) (V k) ∧ o = .on ∧ γ' k = γ k) ∧
        ((Z.trail img os Q).Rests img (γ k) (V k) ∨ Unhurried img (V k)) := fun h => by
      rcases h with ⟨v, c1, c2, c3⟩ | h
      · exact ⟨.inl ⟨v, c1, c2⟩, .inr c3⟩
      · exact ⟨.inr h, .inl h.1⟩
    have kin := h.bound.kin a1 a2 (h.deal k t a1 a2)
    by_cases hg : o = .gone
    · subst hg
      obtain ⟨g1, g2⟩ := go (h5 rfl)
      exact .step (ν := V k) ⟨⟨h1, he, hs, a1, b1⟩, a2, hsee.self, fun h => absurd rfl h, kin, g1, g2, b2,
        ⟨fun _ => rfl, fun _ => S.Ledger.gone_done hs he h1 b1⟩, others, born⟩
        ⟨hn, hw', ho, ha, hsee, fun h => absurd rfl h⟩ (fun h => absurd rfl h) h4
        fun j a b c => (h7 j a b c).1
    · have hd : t'.done = false := by
        rcases b3 with b3 | ⟨n, args, r, ps, rfl, b4, _⟩
        · exact b3.trans a2
        · refine absurd ?_ hg
          exact (congrArg Prod.snd (Option.some.inj h1)).symm.trans (if_pos b4)
      obtain ⟨g0, g⟩ := h6 ⟨t', b1, hd⟩
      obtain ⟨g1, g2⟩ := go g
      have hsee' := h'.sees _ hon' k t' b1 hd
      rw [hlen] at hsee'
      exact .step ⟨⟨h1, he, hs, a1, b1⟩, a2, hsee.self, fun _ => hsee'.self, kin, g1, g2, b2,
        ⟨fun h => (by cases hd.symm.trans h), fun h => absurd h hg⟩, others, born⟩
        ⟨hn, hw', ho, ha, hsee, fun _ => hsee'⟩ (fun _ => ⟨rfl, g0⟩) h4 fun j a b c => (h7 j a b c).1

end Gabbro.Core.Lang.M0a.OnS.Forward
