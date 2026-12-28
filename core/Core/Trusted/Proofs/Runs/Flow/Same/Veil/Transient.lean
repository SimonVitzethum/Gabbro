module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Time

/-
  A transient run of A shows an observer nothing of a secret: where the text keeps to its bounds, the run beside goes
  along the same script, takes the same time and leaves the same hardware state.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {s s' : State} {c : Ctx} {tl : List (Ctx × Nat)} {decl : Decl} {Γ : Nat → Bound}
  {ℓ : Nat} {l l' m m' : Ctl} {i : Instr} {L : Bound}

/-- What holds behind an instruction holds where it goes on. -/
theorem Code.Levelled.follow (hc : code.Levelled decl Γ) {pc : Nat} (hi : code.instr pc = some i)
    (hq : l'.pc ∈ i.succs pc ∨ l'.pc = pc + 1) (h : l'.Beside ℓ ((Γ pc).after decl i) m') :
    l'.Beside ℓ (Γ l'.pc) m' :=
  h.mono (hc.goes pc i _ hi hq)

/-- What a jump past the end of a context keeps: the numbers known are not. -/
theorem Ctl.Beside.forget (h : l.Beside ℓ (L.wrote []) m) : l.Beside ℓ { L with val := fun _ => none } m := by
  refine ⟨h.same, fun r hr => h.reg r fun h1 => hr ?_, h.msg, ⟨fun _ _ h => (nomatch h), h.known.msg⟩,
    ⟨fun _ _ h => (nomatch h), h.known'.msg⟩⟩
  change Above ℓ (if r ∈ [] then some 0 else L.num r) at h1
  rwa [if_neg List.not_mem_nil] at h1

theorem Ctl.Beside.granted (h : l.Beside ℓ L m) (k st : Reg) (x : Cap) (v a : Nat) :
    ((l.withCap k x).set st v a).Beside ℓ (L.wrote [st]) ((m.withCap k x).set st v a) := by
  have hq : ∀ (l : Ctl) (q : Reg), q ∉ [st] → ((l.withCap k x).set st v a).reg q = l.reg q :=
    fun l q hq => if_neg fun h1 : q = st => hq (h1 ▸ List.mem_cons_self)
  refine h.wrote [st] (by rw [h.same]; rfl) (hq l) (hq m) (fun q hq => ?_) rfl rfl
  cases List.mem_singleton.mp hq
  exact (if_pos rfl).trans (if_pos rfl).symm

/-- A step no choice refuses stores the same words. -/
theorem Step.stores_of_hide {chan : Nat → Nat} {r r' : Option Step}
    (hh : r'.map (Step.hide chan ℓ) = r.map (Step.hide chan ℓ)) :
    Step.stores r = Step.stores r' ∧ r'.any Step.refused = r.any Step.refused := by
  cases r with
  | none =>
    rw [Option.map_eq_none_iff.mp hh]
    exact ⟨rfl, rfl⟩
  | some r =>
    obtain ⟨r', rfl, h1⟩ := Option.map_eq_some_iff.mp hh
    rcases Step.of_hide h1 with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩ <;> exact ⟨rfl, rfl⟩

/-- **A transient run goes beside itself**, from controls and states an observer cannot tell apart. -/
theorem Code.Levelled.transient (hc : code.Levelled decl Γ) (hh : hw.Even) (hs : s.Beside ℓ s') (ht : Told decl s)
    {done : List (Ctx × Nat)} {fw : List (Loc × Nat)} {n w w' ds : Nat} {l : Ctl} {sc : List TChoice}
    (h : Transient code hw s c tl done fw n l w w' ds sc) : ∀ {m : Ctl}, l.Beside ℓ (Γ l.pc) m →
      Transient code hw s' c tl done fw n m w w' ds sc := by
  have hf := FollowsText.of_rows hh.buffers hh.reads
  have hs1 : ¬ (hw.bufferSampling = true ∨ hw.specFollowsCode = false) := by
    rw [hf.buffers, hf.code.1]
    rintro (h | h) <;> cases h
  have hsb : hw.storeBypass = false := hh.buffers.2
  have hby : s'.bypass = s.bypass := by rw [hs.same]
  have hst : s'.starts = s.starts := by rw [hs.same]
  have pcs : ∀ {l m : Ctl}, l.Beside ℓ (Γ l.pc) m → m.pc = l.pc := fun h => by rw [h.same]
  have at' : ∀ {l m : Ctl} {i : Instr}, l.Beside ℓ (Γ l.pc) m → code.instr l.pc = some i → code.instr m.pc = some i :=
    fun h hi => by rw [pcs h]; exact hi
  have ad : ∀ {l m : Ctl} {r k off : Reg} {o : Order} {ty : Nat} {wd : Width}, l.Beside ℓ (Γ l.pc) m →
      code.instr l.pc = some (.load r k off o ty wd) → m.addr k off = l.addr k off ∧ wd.bytes m.reg = wd.bytes l.reg :=
    fun h hi => ⟨h.addr (hc.opens _ _ hi _ List.mem_cons_self),
      Width.bytes_congr fun q hq => h.pub (hc.opens _ _ hi q hq)⟩
  induction h with
  | stop => exact fun _ => .stop
  | @squash done fw l w ch sc hn =>
    intro m h
    refine .squash fun hx => hn ?_
    have hp := pcs h
    cases ch with
    | stale idx =>
      obtain ⟨r, k, off, o, ty, wd, c', a', v, f, hi, hb, hg⟩ := hx
      rw [hp] at hi
      exact ⟨r, k, off, o, ty, wd, c', a', v, f, hi, hby ▸ hb,
        hg.imp_left fun h1 => ⟨h1.1, h1.2.1.trans (ad h hi).1, h1.2.2⟩⟩
    | forward idx =>
      obtain ⟨r, k, off, o, ty, wd, a', v, hi, hb, hg⟩ := hx
      rw [hp] at hi
      exact ⟨r, k, off, o, ty, wd, a', v, hi, hb, hg.imp_left fun h1 => h1.trans (ad h hi).1⟩
    | _ =>
      revert hx
      unfold TChoice.Fits
      rw [hp]
      exact id
  | @step done fw n l l' w w' ds i r sc hi htr hp hcl hsf he _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    obtain ⟨r', m', he', hr, hl'⟩ := he.beside h hs ht ho
    obtain ⟨h1, h2⟩ := Step.stores_of_hide hr
    have ih' := ih (hc.follow hi (he.moves hp) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl', h1] at ih'
    rw [ho.dur hh h hs]
    exact .step (at' h hi) htr hp hcl (h2.trans hsf) (ho.dur hh h hs w ▸ he') ih'
  | @clock done fw n l w w' ds cr v sc hi htr hp hv _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' := h.put cr v 0
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    exact .clock (at' h hi) htr hp (hst ▸ hv) ih'
  | stale idx hi hg hb _ _ =>
    refine (hg.elim (fun h1 => ?_) fun h1 => hs1 (.inl h1)).elim
    rw [hsb] at h1
    exact Bool.false_ne_true h1.2.2.1
  | @redirect done fw n l w w' ds sc pc' hr _ ih =>
    intro m h
    refine .redirect pc' (by rw [pcs h]; exact hr) (ih ?_)
    rcases hr hf.code with ⟨r, t, hi, hpc⟩ | ⟨t, hi, hpc⟩
    · refine hc.follow hi (hpc.imp_left fun h => ?_) (h.goto (by rw [h.same]) rfl rfl rfl rfl)
      show pc' ∈ _
      rw [h]
      exact List.mem_cons_self
    · exact hc.follow hi (.inr hpc) (h.goto (by rw [h.same]) rfl rfl rfl rfl)
  | @forward done fw n l w w' ds r k off o ty v lb wd a' sc j hi hb hg _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' := h.put r ((wd.bytes l.reg).get v) lb
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    refine .forward (lb := lb) j (at' h hi) hb (hg.imp_left fun h1 => h1.trans (ad h hi).1.symm) ?_
    rw [(ad h hi).2]
    exact ih'
  | @pass done fw n l w w' ds i sc hi hp _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' : l.next.Beside ℓ ((Γ l.pc).after decl i) m.next := by
      have h1 := h.next
      rcases hp with hp | ⟨d, rfl⟩
      · cases i with
        | lock => exact h1
        | join => exact h1
        | stop => exact h1.forget
        | _ => cases hp
      · exact h1.forget
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    exact .pass (at' h hi) hp ih'
  | @alloc done fw n l w w' ds k size lb kd p ly ex sc base hi _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' : (l.withCap k ⟨base, 0, true⟩).Beside ℓ ((Γ l.pc).wrote []) (m.withCap k ⟨base, 0, true⟩) :=
      h.goto (by rw [h.same]; rfl) rfl rfl rfl rfl
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    exact .alloc base (at' h hi) ih'
  | @allocS done fw n l w w' ds k st size lb kd p ly ex sc base hi _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' := h.granted k st ⟨base, 0, true⟩ 1 0
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    exact .allocS base (at' h hi) ih'
  | @allocP done fw n l w w' ds k st pages lb p sc base hi _ ih =>
    intro m h
    have ho := hc.opens _ _ hi
    have hl' := h.granted k st ⟨base, 0, true⟩ 1 0
    have ih' := ih (hc.follow hi (.inr rfl) hl')
    rw [ho.dur hh h hs, ho.touch hh h hs hl'] at ih'
    rw [ho.dur hh h hs]
    exact .allocP base (at' h hi) ih'
  | current a hi hg => exact (hs1 hg).elim
  | regSample c' rr hi hg => exact (hs1 hg).elim
  | divStale c' rr hi ho hg =>
    refine (hg.elim (fun h => hs1 (Or.inl h)) fun h => h.elim (fun h => hs1 (Or.inr h)) fun h => ?_).elim
    rw [hf.div] at h
    cases h

end Gabbro.Core.Ref
