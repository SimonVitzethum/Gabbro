module

public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.ValuesAuthBase

/-
  The facts at a point of an A run that the simulation of an event-producing step uses (`EmitCtx`), and the
  two value facts B demands: the value A reads is the value of the update the reading names, or zero
  (`ReadValue`), and a word A reads
  besides an access shows the update the reading names, the latest surviving one, or zero, as B's coherence
  demands (`ReadsAt`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}


/-- The value A holds in a word is the value of the update the events `pre` name, or zero when they name none. -/
theorem readValue_vis {s : State} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat} (hvis : VisInv s pre)
    (hpre : ∀ k, k < τ → pre[k]? = evs[k]?) (hlen : pre.length = τ)
    (huw : ∀ (l v i : Nat), pre[i]? ≠ some (Ev.undWrite l v)) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR) addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := hvis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    show s.word addr = (Execution.ofList evs domB dR).seedVal addr
    rw [hs0]
    exact hword
  | some i =>
    have hshown := shownUpdate_vis (domB := domB) (dR := dR) hvis hpre hlen huw hv
    rcases hshown.2 with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
      ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash, hnoreset, hnodrainTo⟩ |
      ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, hpend⟩ |
      ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, l, hev, hb1, hb2, hval⟩ |
      ⟨l, hres, h0⟩ | hf
    · exact Or.inl ⟨h, e, a, d, he, hval⟩
    · exact Or.inr (Or.inl ⟨hz, h0⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      exact ⟨l', w, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
        hlt, fun w' h' e' hw' hwi hev' hw'w => by
          rcases hlast w' h' e' hw' hwi hev' hw'w with hh | ⟨k, hk1, hk2, hkEv⟩
          · exact Or.inl (fun hloc => hh (hloc.trans hl'eq))
          · refine Or.inr ⟨k, hk1, hk2, ?_⟩
            rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
            · exact Or.inl (by rw [hl'eq]; exact hd)
            · exact Or.inr (Or.inl hc)
            · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩)),
        fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (by
          rw [← hl'eq]; exact hkEv),
        ⟨fun k hk1 hk2 hkEv => hnocrash k hk1 hk2 hkEv, fun k hk1 hk2 d hkEv => hnoreset k hk1 hk2 d hkEv, fun k hk1 hk2 h' e' v' => by
            rcases hnodrainTo k hk1 hk2 h' e' v' with h | h
            · exact Or.inl h
            · exact Or.inr h⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hval, he2, hw2t, rfl, hlt,
        fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hpend k hk1 hk2
            exact ⟨fun h => h1 (by rw [hl2] at h; exact h), h2, h3,
              fun h'' e'' v'' h hl => h4 h'' e'' v'' h hl⟩⟩))))))
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
        content, l, hev, hb1, hb2, hval⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      exact ⟨l, hres, h0⟩
    · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨addr, hf⟩

/-- The update a word shows is an update among the events read so far, and A's word holds its value. -/
theorem shown_update {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) {addr : Loc} {i : Nat} (hv : visibleUpdate s.durRegion pre addr = some i) :
    i < τ ∧ ((∃ h e a d, evs[i]? = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = addr ∧
        e.value = s.word addr) ∨
      (((∃ c base size gen owner label kind purpose dur ly shp,
          evs[i]? = some (.alloc c base size gen owner label kind purpose dur ly shp)) ∨
        (∃ c h, evs[i]? = some (.erase c h))) ∧ s.word addr = 0) ∨
      (∃ l' w h e, evs[i]? = some (.drainDev l') ∧ l' = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ e.value = s.word addr ∧ w < i ∧
        (∀ w' h' e', w < w' → w' < i → evs[w']? = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ addr ∨
            ∃ k, w' < k ∧ k < i ∧ (evs[k]? = some (.drainDev addr) ∨ evs[k]? = some .crash ∨
              (∃ d, evs[k]? = some (.resetDev d)) ∨
              (∃ v, evs[k]? = some (.drainDevTo h' e' v))))) ∨
      (∃ h e v w, evs[i]? = some (.drainDevTo h e v) ∧ e.loc = addr ∧ evs[w]? = some (.devWrite h e) ∧
        e.kind.writes = true ∧ e.loc = addr ∧ v = s.word addr ∧ w < i) ∨
      (∃ c base size gen owner label kind purpose dur ly shp content l,
          evs[i]? = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) ∧
            base ≤ l ∧ l < base + size ∧ content l = s.word addr) ∨
      (∃ l, (Execution.ofList evs domB dR).ResetsAt i l ∧ s.word addr = 0) ∨
      evs[i]? = some (.fault addr (s.word addr))) := by
  obtain ⟨hlt, hdisj⟩ := shownUpdate_vis (domB := domB) (dR := dR) E.vis E.hpre E.hlen E.noUnd hv
  refine ⟨hlt, ?_⟩
  rcases hdisj with h | h | ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast, -, -, -, -⟩ |
    ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, -⟩ |
    ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, l, hev, hb1, hb2, hval⟩ |
    ⟨l, hres, h0⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt2, hlast⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
      content, l, hev, hb1, hb2, hval⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, hres, h0⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- The value A reads is the value of the update the reading names, or zero when it names none. -/
theorem readValue_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) (addr : Loc) :
    ReadValue (Execution.ofList evs domB dR) addr (visibleUpdate s.durRegion pre addr) (s.word addr) :=
  readValue_vis E.vis E.hpre E.hlen E.noUnd addr

/-- The value of a word A shows at `τ` is the value B's coherence allows there, read from the update the reading
    names: the latest update of the word that survives, or zero when none does. -/
theorem readsAt_of {s : State} {c : Ctx} {evs pre : List Ev} {domB : Ctx → Nat} {τ : Nat}
    (E : EmitCtx s c evs pre domB dR τ) (addr : Loc) :
    ReadsAt (Execution.ofList evs domB dR) τ addr (visibleUpdate s.durRegion pre addr) (s.word addr) := by
  have hpre' : ∀ i, i < pre.length → evs[i]? = pre[i]? := fun i hi => (E.hpre i (E.hlen ▸ hi)).symm
  have hjR : (evs[pre.length]?).isSome = true := by rw [E.hlen]; exact E.here
  cases hv : visibleUpdate s.durRegion pre addr with
  | none =>
    have hword := E.vis.word addr
    rw [hv] at hword
    have hs0 : (Execution.ofList evs domB dR).seedVal addr = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ addr ∧ addr < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine ⟨?_, fun u hu huτ hsure => ?_⟩
    · show s.word addr = (Execution.ofList evs domB dR).seedVal addr
      rw [hs0]
      exact hword
    rw [E.durEq, visibleUpdate_eq] at hv
    have hnone := lastWhere_none hv
    have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
    rw [← E.hlen] at hsure
    have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
    have hup := updates_to_in hpre' E.fresh E.cov hul hu
    have := hnone u hul
    rw [hup, hsv] at this
    cases this
  | some w =>
    obtain ⟨hwτ, hcase⟩ := shownUpdate_vis (domB := domB) (dR := dR) E.vis E.hpre E.hlen E.noUnd hv
    have hv' := hv
    rw [E.durEq, visibleUpdate_eq] at hv'
    obtain ⟨hwl, hP, hmax⟩ := lastWhere_some hv'
    rw [Bool.and_eq_true] at hP
    have hkw : keepsIn dR pre w = false := by
      have h1 := hP.1
      unfold effIn at h1
      rw [Bool.and_eq_true, Bool.not_eq_true'] at h1
      exact h1.2
    have hval : (Execution.ofList evs domB dR).UpdateValue w (s.word addr) := by
      rcases hcase with ⟨h, e, a, d, he, _, _, hval⟩ | ⟨hz, h0⟩ |
        ⟨l', w, hh, ee, he1, hl'eq, he2, hw2, hl2, hval, hlt, hlast, hnodrain, hnocrash, hnoreset, hnodrainTo⟩ |
      ⟨hh, ee, vv, ww, he1, hloc1, he2, hw2t, hl2, hval, hlt, hpend⟩ |
        ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp, content, l, hev, hb1, hb2, hval⟩ |
        ⟨l, hres, h0⟩ | hf
      · exact Or.inl ⟨h, e, a, d, he, hval⟩
      · exact Or.inr (Or.inl ⟨hz, h0⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', w, hh, ee, he1, hval, he2, hw2, hl2.trans hl'eq.symm,
          hlt, fun w' h' e' hw' hwi hev' hw'w => by
            rcases hlast w' h' e' hw' hwi hev' hw'w with hh | ⟨k, hk1, hk2, hkEv⟩
            · exact Or.inl (fun hloc => hh (hloc.trans hl'eq))
            · refine Or.inr ⟨k, hk1, hk2, ?_⟩
              rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
              · exact Or.inl (by rw [hl'eq]; exact hd)
              · exact Or.inr (Or.inl hc)
              · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩)),
          fun k hk1 hk2 hkEv => hnodrain k hk1 hk2 (by
            rw [← hl'eq]; exact hkEv),
          ⟨fun k hk1 hk2 hkEv => hnocrash k hk1 hk2 hkEv, fun k hk1 hk2 d hkEv => hnoreset k hk1 hk2 d hkEv, fun k hk1 hk2 h' e' v' => by
            rcases hnodrainTo k hk1 hk2 h' e' v' with h | h
            · exact Or.inl h
            · exact Or.inr h⟩⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, ww, he1, hval, he2, hw2t, rfl, hlt,
          fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hpend k hk1 hk2
          exact ⟨fun h => h1 (by rw [hl2] at h; exact h), h2, h3,
            fun h'' e'' v'' h hl => h4 h'' e'' v'' h hl⟩⟩))))))
      · refine Or.inr (Or.inr (Or.inl ?_))
        exact ⟨c, base, size, gen, owner, label, kind, purpose, dur, ly, shp,
          content, l, hev, hb1, hb2, hval⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
        exact ⟨l, hres, h0⟩
      · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨addr, hf⟩
    refine ⟨updates_of_in hpre' hwl hP.1, hval, (by rw [← E.hlen]; exact hwl), fun hb => ?_,
      survives_of_in hpre' E.hb E.hlen.symm hP.2 hkw, fun u hu hwu huτ hsure => ?_⟩
    · have := E.hb _ _ hb
      omega
    · have hwu' := E.hb w u hwu
      have hul : u < pre.length := by rw [E.hlen]; exact E.hb u τ huτ
      rw [← E.hlen] at hsure
      have hsv := survivesIn_of_surely hpre' E.hb E.fresh E.cov hul hjR hsure
      have hup := updates_to_in hpre' E.fresh E.cov hul hu
      have := hmax u hwu' hul
      rw [hup, hsv] at this
      cases this

/-- An effect keeping TOCTOU freedom cites a real newest answer when it names a question: a missing
    answer would be cited as the phantom (payload `2 ^ 64`), which is not the newest received answer. -/
theorem newestReceived_some_of {s : State} {c : Ctx} {l : Ctl} {q : Reg} {a : Msg}
    (h : authMsg s c l (some q) = some a) (ht : NewestAnswer s c a) :
    ∃ m, newestReceived s c (l.reg q) = some m := by
  cases hn : newestReceived s c (l.reg q) with
  | some m => exact ⟨m, rfl⟩
  | none =>
    exfalso
    have h2 : authMsg s c l (some q) = some ⟨l.reg q, 0, 2 ^ 64⟩ := by
      simp only [authMsg, hn, Option.getD]
    rw [h2] at h
    obtain rfl : a = ⟨l.reg q, 0, 2 ^ 64⟩ := Option.some.inj h.symm
    unfold NewestAnswer at ht
    rw [show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = (⟨l.reg q, 0, 2 ^ 64⟩ : Msg).qid)).getLast?).map Prod.snd =
        ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd from rfl,
      show ((s.received.filter fun p => decide (p.1 = c ∧ p.2.qid = l.reg q)).getLast?).map Prod.snd = none from hn] at ht
    cases ht

end Gabbro.Core.AB
