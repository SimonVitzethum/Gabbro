module

public import Core.Trusted.Proofs.K3.Goal.Ac.BookA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees from a free start, generically over the emitted steps: if every
  emitted step of a run from an admissible start at the declared domains with no durable
  region is an allowed step, the allowed steps are none of the forms the legs read
  adversely (no access, wrap, comparison, cryptographic step, erasure, lock step,
  requirement, domain switch, grant, share, spawn, preemption, join, device write or
  allocation; no handle is used or ended; nothing writes memory by wrapping; a send
  carrying an answer is no allowed step), the per-step predicates the legs read hold at
  every allowed step, and the state-reading legs (memory safety, ask-once, ask
  provenance, leak freedom, disjointness and the typed-run family) are supplied, then
  every leg of `AGuaranteesFrom` holds. The declarations supply the absence of budgets,
  limits and protocols and a recovery invariant that every image satisfies.
-/

/-- The A guarantees conjunct from a free start, over allowed emitted steps. -/
theorem aGuaranteesFrom_of_allowed_gen {M : CodeModel} {p : String} {h : Hw}
    {P : Step → Prop}
    (hneAccess : ∀ {r : Step}, P r → ∀ {c : Ctx} {cap : Cap} {ev : Event}
      {a : Option Msg} {d : Nat}, r ≠ .access c cap ev a d)
    (hneWrap : ∀ {r : Step}, P r → ∀ {c : Ctx} {key : Cap} {dest : Loc},
      r ≠ .wrap c key dest)
    (hneCtEq : ∀ {r : Step}, P r → ∀ {c : Ctx} {a b : Cap} {d : Nat},
      r ≠ .ctEq c a b d)
    (hneCrypto : ∀ {r : Step}, P r → ∀ {c : Ctx} {key : Cap} {n : Option Loc}
      {pu : Nat} {al : Option Msg} {d : Nat}, r ≠ .crypto c key n pu al d)
    (hneErase : ∀ {r : Step}, P r → ∀ {c : Ctx} {via : Cap}, r ≠ .erase c via)
    (hneLockAcquire : ∀ {r : Step}, P r → ∀ {c : Ctx} {l rk : Nat},
      r ≠ .lockAcquire c l rk)
    (hneLockWait : ∀ {r : Step}, P r → ∀ {c : Ctx} {l : Nat}, r ≠ .lockWait c l)
    (hneLockRelease : ∀ {r : Step}, P r → ∀ {c : Ctx} {l : Nat},
      r ≠ .lockRelease c l)
    (hneRequire : ∀ {r : Step}, P r → ∀ {c : Ctx} {pt : Nat}, r ≠ .require c pt)
    (hneSwitch : ∀ {r : Step}, P r → ∀ {c : Ctx} {d : Domain},
      r ≠ .switchDomain c d)
    (hneGrant : ∀ {r : Step}, P r → ∀ {c d : Ctx} {cap : Cap} {a : Option Msg}
      {du : Nat}, r ≠ .grant c d cap a du)
    (hneShare : ∀ {r : Step}, P r → ∀ {c d : Ctx} {cap : Cap} {shp : Nat},
      r ≠ .share c d cap shp)
    (hneSpawn : ∀ {r : Step}, P r → ∀ {c c' dom : Nat}, r ≠ .spawn c c' dom)
    (hnePreempt : ∀ {r : Step}, P r → ∀ {c c' : Ctx}, r ≠ .preempt c c')
    (hneJoin : ∀ {r : Step}, P r → ∀ {c c' : Ctx}, r ≠ .join c c')
    (hneDevWrite : ∀ {r : Step}, P r → ∀ {c : Ctx} {via : Cap} {ev : Event},
      r ≠ .devWrite c via ev)
    (hneAlloc : ∀ {r : Step}, P r → ∀ {c : Ctx} {base size label purpose d shp : Nat}
      {kind : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool},
      r ≠ .alloc c base size label kind purpose d ly ex shp)
    (hneSendAuth : ∀ {r : Step}, P r → ∀ {c : Ctx} {m : Msg} {ch : Nat}
      {rel : Bool} {a : Msg}, r ≠ .send c m ch rel (some a))
    (hcapUsed : ∀ {r : Step}, P r → r.capUsed = none)
    (hcapEnded : ∀ {r : Step}, P r → r.capEnded = none)
    (hWrites : ∀ {r : Step}, P r → ∀ {l : Loc}, ¬ r.WritesMem l)
    (hAt1 : ∀ (s : State) (r : Step), P r →
      toctouFreeAt s r ∧ erasureAt (M.decl p).outside s r ∧ confinementAt s r ∧
      lockDisciplineAt s r ∧ ctEqDurAt (M.decl p).constDuration s r ∧
      clausesHoldAt s r ∧ faithfulAt s r ∧ outsideClearAt (M.decl p) h s r ∧
      cryptoHygienicAt s r ∧ switchDeclaredAt (M.decl p) s r)
    (hAt2 : ∀ (s : State) (r : Step), P r →
      noDownFlowAt s r ∧ releaseDeclaredAt (M.decl p) s r ∧
      reachAt { (M.decl p) with outside := fun c => (M.decl p).outside c || deviceCtx p c }
        s r)
    (hbudget : ∀ d, (M.decl p).budget d = none)
    (hmemLim : ∀ d, (M.decl p).memLimit d = none)
    (hholdLim : ∀ l, (M.decl p).holdLimit l = none)
    (hrecover : ∀ w, (M.decl p).recover w = true)
    (hproto : ∀ ch, (M.decl p).protocol ch = none)
    {s : State} {es : List (Option CEv)}
    (hallowed : ∀ r ∈ emitted CEv.emit es, P r)
    (hmem : MemorySafe s (emitted CEv.emit es))
    (haskOnce : AskOnceRun s (emitted CEv.emit es))
    (haskProv : AskProvenance s (emitted CEv.emit es))
    (hleak : LeakFree s (emitted CEv.emit es))
    (hdisj : DisjointRun s (emitted CEv.emit es))
    (htyped : TypedRun s (emitted CEv.emit es))
    (hstores : StoresWithinLabelRun s (emitted CEv.emit es))
    (hshares : SharesConfinedRun s (emitted CEv.emit es))
    (hreads : ReadsFromRealRun s (emitted CEv.emit es))
    (hspawnOnce : SpawnOnceRun s (emitted CEv.emit es)) :
    M.AGuaranteesFrom p h s es := by
  have hall1 : ∀ Pc : State → Step → Prop, (∀ s r, P r → Pc s r) →
      AllSteps s (emitted CEv.emit es) Pc :=
    fun Pc hPc => allSteps_allowed_gen hallowed hPc
  refine ⟨?_, ⟨hdisj, ?_, htyped, haskOnce, hspawnOnce, hstores, hshares, hreads⟩,
    hall1 _ (fun s r hr => (hAt2 s r hr).2.1), ?_, hall1 _ (fun s r hr => (hAt2 s r hr).2.2),
    ?_, hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.2.2.2.2.2)⟩
  · refine ⟨hmem, hall1 _ (fun s r hr => (hAt1 s r hr).1), hleak,
      hall1 _ (fun s r hr => (hAt2 s r hr).1),
      ⟨hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.2.2.2.2.1),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
         absurd rfl (hneWrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
         absurd rfl (hneWrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
         absurd rfl (hneWrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      hall1 _ (fun s r hr => (hAt1 s r hr).2.1),
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.1),
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.1),
      haskProv,
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.1),
      ?_, ?_, ?_,
      hall1 _ (by
        intro s r hr
        show crashConsistentAt (M.decl p) s r
        cases r <;> first
          | exact True.intro
          | exact fun img _ => hrecover img),
      fun k _ img _ => hrecover img,
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.2.1),
      hall1 _ (by
        intro s r hr
        refine ⟨?_, ?_, ?_⟩
        · intro d lim hlim
          rw [hmemLim d] at hlim
          cases hlim
        · intro l lim c rank hlim _
          rw [hholdLim l] at hlim
          cases hlim
        · intro c d hsw
          exact absurd hsw (hneSwitch hr)),
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.2.2.1),
      hall1 _ (fun s r hr => (hAt1 s r hr).2.2.2.2.2.2.2.1)⟩
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ hbind _ _ _ => ?_,
        fun i c d' z cz e hi _ _ _ => absurd rfl (hneSwitch (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c v ev a d cz e hi _ _ _ _ _ _
          => absurd rfl (hneAccess (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ => absurd rfl (hneSwitch (hallowed _ (List.mem_of_getElem? hi)))⟩
      · rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
          ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
          ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
          ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
          ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
          ⟨c, key, n, pu, al, d, e', hi, -, -, -, -⟩ |
          ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
          ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
          ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
          ⟨c, v, ev, c', e', hi, hj, -, -, -, -⟩ |
          ⟨l, cw, vw, ew, c', e', hi, hj, -, -, -, -, -, -⟩)
        · exact hneAccess (hallowed _ (List.mem_of_getElem? hi)) rfl
        · cases hri : (emitted CEv.emit es)[i]? with
          | none =>
            rw [hri] at hu
            cases hu
          | some r =>
            rw [hri] at hu
            simp only [Option.bind_some] at hu
            have hm := hallowed r (List.mem_of_getElem? hri)
            rw [hcapUsed hm] at hu
            cases hu
        · exact hneWrap (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneAccess (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneAccess (hallowed _ (List.mem_of_getElem? hj)) rfl
        · exact hWrites (hallowed _ (List.mem_of_getElem? hi)) hw
        · exact hneCtEq (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneCrypto (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneErase (hallowed _ (List.mem_of_getElem? hj)) rfl
        · exact hneAccess (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneAccess (hallowed _ (List.mem_of_getElem? hj)) rfl
        · exact hneDevWrite (hallowed _ (List.mem_of_getElem? hi)) rfl
        · exact hneErase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · have hcap : ∀ {run : Run} {i : Nat} {u : Cap},
            (∀ r ∈ run, P r) → (run[i]?).bind Step.capEnded = some u → False := by
          intro run i u hrun hbind
          cases hri : run[i]? with
          | none =>
            rw [hri] at hbind
            cases hbind
          | some r =>
            rw [hri] at hbind
            simp only [Option.bind_some] at hbind
            have hm := hrun r (List.mem_of_getElem? hri)
            rw [hcapEnded hm] at hbind
            cases hbind
        exact (hcap hallowed hbind).elim
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨hall1 _ (by
        intro s r hr
        show requiredAt s r
        cases r <;> first
          | exact True.intro
          | exact absurd rfl (hneRequire hr)), fun i c pt hi =>
        absurd rfl (hneRequire (hallowed _ (List.mem_of_getElem? hi)))⟩
  · intro i j c c' l r r' _ hi
    exact absurd rfl (hneLockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact hall1 _ (by
      intro s r hr
      refine ⟨fun _ cap hcap => ?_, fun c base size label kind purpose d ly ex shp _ _ heq _ =>
        absurd heq (hneAlloc hr)⟩
      rw [hcapUsed hr] at hcap
      cases hcap)

end Gabbro.Core.Goal.M1.Ac
