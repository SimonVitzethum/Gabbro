module

public import Core.Lang.M0a.Proofs.Image.Live.Step
public import Core.Lang.M0a.Proofs.Image.Compare.Draw
public import Core.Lang.M0a.Proofs.Image.Compare.Serial

/-
  From every state a run of the image goes on until its thread sends, takes an answer or ends: the thread empties its
  buffer and takes its next step, and its way is finite.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {o u : Mid} {d d₀ : Due} {t : S.Thread} {s : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {e : S.SEv}

theorem Plain.own (h : Plain e) : Own e := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact rfl

theorem Plain.sound (h : Plain e) : e ≠ .crash ∧ e ≠ .crashWarm ∧ (∀ a v, e ≠ .fault a v) ∧
    ∀ k r v, e ≠ .glitch k r v ∧ ∀ k r v npc fl, e ≠ .glitchPc k r v npc fl := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact ⟨nofun, nofun, nofun, fun _ _ _ => ⟨nofun, nofun⟩⟩

/-- Nobody but the thread acts, so nobody outside breaks a rule. -/
theorem own_keeps {tr : S.STrace} (h : ∀ q ∈ tr, Own q.2) : S.OutsideKeeps tr img hw hw.confined :=
  ⟨fun _ _ _ _ _ hi => (h _ (List.mem_of_getElem? hi)).elim, fun _ _ _ _ hi => (h _ (List.mem_of_getElem? hi)).elim⟩

/-- The thread empties its buffer. -/
theorem Alive.drained : ∀ (l : List S.Pending) {t : S.Thread} {s : S.SState}, t.buf = l → Bound I u d t s →
    ∃ tr s' t', S.SRun img os hw s tr s' ∧ (∀ q ∈ tr, Plain q.2) ∧ Bound I u d t' s' ∧ t'.done = t.done ∧
      ptOf t' s' = ptOf t s ∧ t'.buf = []
  | [], t, s, hb, h => ⟨[], s, t, .nil _, nofun, h, rfl, rfl, hb⟩
  | p :: rest, t, s, hb, h => by
    obtain ⟨s₁, hs, h1, h2⟩ : ∃ s₁, S.SStep img.code os hw s (.drain 0 p) s₁ ∧ Bound I u d { t with buf := rest } s₁ ∧
        ptOf { t with buf := rest } s₁ = ptOf t s :=
      ⟨_, .drain h.zero hb, h.drains hb rfl rfl rfl rfl⟩
    obtain ⟨tr, s', t', h3, h4, h5, h6, h7, h8⟩ := Alive.drained rest rfl h1
    exact ⟨_, s', t', .cons hs h3, List.forall_mem_cons.mpr ⟨.inl ⟨p, rfl⟩, h4⟩, h5, h6, h7.trans h2, h8⟩

/-- The thread goes on until it speaks. -/
theorem Alive.speaks (R : Runs I Nowhere o d₀) (H : Host I img os hw) {p : Pt} (hl : Leads I Nowhere u d p) :
    ∀ {t s}, Bound I u d t s → t.done = false → ptOf t s = p →
      ∃ tr s₁ e s', S.SRun img os hw s (tr ++ [(s₁, e)]) s' ∧ (∀ q ∈ tr ++ [(s₁, e)], Plain q.2) ∧ Speaks img os e := by
  induction hl with
  | here h => exact h.elim
  | quiet hs hq hl ih =>
    intro t s h hd hp
    exact ih (h.lines hs hq (hp ▸ hl) hd) hd hp
  | move T' ht hT ih =>
    intro t s h hd hp
    obtain ⟨tr, s₀, t₀, h1, h2, h3, h4, h5, h6⟩ := h.drained (img := img) (os := os) (hw := hw) _ rfl
    have hd₀ := h4.trans hd
    obtain ⟨e, s₁, hs, hth, hpl, _⟩ := h3.steps R H hd₀ h6
    have hr := S.SRun.snoc h1 hs
    have hq : ∀ q ∈ tr ++ [(s₀, e)], Plain q.2 := fun q h => by
      rcases List.mem_append.mp h with h | h
      · exact h2 q h
      · rw [List.mem_singleton.mp h]
        exact hpl
    rcases h3.moves R H hd₀ (by rw [h5, hp]; exact ht) hT hs hpl.own hth with hx | ⟨hx, _⟩ | ⟨u', d', t', ha, hd', hx⟩
    · exact ⟨tr, s₀, e, s₁, hr, hq, hx⟩
    · subst hx
      rcases hpl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h
    · obtain ⟨tr', s₂, e', s', g1, g2, g3⟩ := ih _ _ _ hx ha hd' rfl
      refine ⟨tr ++ [(s₀, e)] ++ tr', s₂, e', s', ?_, ?_, g3⟩
      · rw [List.append_assoc]
        exact hr.append g1
      · rw [List.append_assoc]
        exact fun q h => (List.mem_append.mp h).elim (hq q) (g2 q)

/-- A run that reached a thread on a finite way goes on to an advance of it. -/
theorem Alive.continues (R : Runs I Nowhere o d₀) (H : Host I img os hw) (h : Bound I u d t s) (hd : t.done = false)
    {tr : S.STrace} (hr : S.SRun img os hw (S.SState.start os) tr s) (ho : ∀ q ∈ tr, Own q.2) :
    ∃ tr' s' m, S.SRun img os hw s tr' s' ∧ S.Runs img os hw (tr ++ tr') ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
        ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
      (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
        S.WindowOpen (tr ++ tr') img hw party a (tr.length + jj) true) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      S.Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst)
        (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd) m 0 := by
  obtain ⟨a, s₁, e, s', h1, h2, n, args, r, ps, rfl, h3⟩ := Alive.speaks R H (h.on hd) h hd rfl
  refine ⟨_, s', tr.length + a.length, h1, ⟨⟨s', hr.append h1⟩, own_keeps fun q hq =>
    (List.mem_append.mp hq).elim (ho q) fun hq => (h2 q hq).own⟩, fun q hq => (h2 q hq).sound,
    fun _ _ _ _ _ hi => ((h2 _ (List.mem_of_getElem? hi)).own).elim, Nat.le_add_right _ _, ?_,
    .inl ⟨n, args, r, ps, ?_, ?_⟩⟩
  · rw [List.length_append]
    exact Nat.lt_succ_self _
  · show Option.elim _ _ _ = _
    rw [← List.append_assoc, ← List.length_append, List.getElem?_concat_length]
    rfl
  · exact h3.imp id fun h => h.imp id .inr

end Gabbro.Core.Lang.M0a.OnS
