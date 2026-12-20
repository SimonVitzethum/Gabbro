module

public import Core.Trusted.Axiomatic.Secrecy
public import Core.Trusted.Axiomatic.OfEvents

/-
  Noninterference is not degenerate: a set of executions in which a secret answer is not zero and that
  offers no other execution is not noninterferent, and a set whose secret answers are zero is.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The per-context request place at the next index counts a request there. -/
theorem allocOrd_succ {x : Execution} {j c : Nat} :
    x.allocOrd (j + 1) c = x.allocOrd j c +
      (if (match x.event j with
           | some (.alloc c' _ _ _ _ _ _ _ _ _ _) => c' == c
           | some (.allocFail c' _ _ _ _ _ _ _ _ _) => c' == c
           | _ => false) = true then 1 else 0) := by
  unfold Execution.allocOrd
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hxj : x.event j with
  | none => simp [hxj]
  | some e =>
    cases e with
    | alloc c' base size gen owner label kind purpose dur ly shp =>
      by_cases hcc : c' = c <;> simp [hxj, hcc]
    | allocFail c' size label kind purpose dur ly ex owner shp =>
      by_cases hcc : c' = c <;> simp [hxj, hcc]
    | _ => simp [hxj]

/-- A context's request place strictly grows along its own requests. -/
theorem allocOrd_lt_of_alloc {x : Execution} {i j c : Nat} (hij : i < j)
    (hi : (match x.event i with
      | some (.alloc c' _ _ _ _ _ _ _ _ _ _) => c' == c
      | some (.allocFail c' _ _ _ _ _ _ _ _ _) => c' == c
      | _ => false) = true) :
    x.allocOrd i c < x.allocOrd j c := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
  have h1 : x.allocOrd (i + 1) c = x.allocOrd i c + 1 := by
    rw [allocOrd_succ, hi]; simp
  have hmono : ∀ m, x.allocOrd (i + 1) c ≤ x.allocOrd (i + 1 + m) c := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have hs := allocOrd_succ (x := x) (j := i + 1 + m) (c := c)
      have heq : i + 1 + (m + 1) = (i + 1 + m) + 1 := by omega
      rw [heq, hs]
      omega
  have hk := hmono k
  omega

/-- The same-class request place at the next index counts a request of the class there. -/
theorem allocClsOrd_succ {x : Execution} {j c size label kindCode purpose : Nat} {exec : Bool}
    {owner dur shp : Nat} {lytab : List (Option (Nat × Nat))} :
    x.allocClsOrd (j + 1) c size label kindCode purpose exec owner lytab dur shp =
      x.allocClsOrd j c size label kindCode purpose exec owner lytab dur shp +
      (if (match x.event j with
           | some (.alloc c' _ size' _ owner' label' kind' purpose' dur' ly' shp') =>
               (c' == c) && (size' == size) && (label' == label) &&
               ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
               (purpose' == purpose) && ((match kind' with | .code => true | _ => false) == exec) &&
               (owner' == owner) && ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
           | some (.allocFail c' size' label' kind' purpose' dur' ly' ex' owner' shp') =>
               (c' == c) && (size' == size) && (label' == label) &&
               ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
               (purpose' == purpose) && (ex' == exec) && (owner' == owner) &&
               ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
           | _ => false) = true then 1 else 0) := by
  unfold Execution.allocClsOrd
  rw [List.range_succ, List.filter_append, List.length_append]
  cases hP : (match x.event j with
    | some (.alloc c' _ size' _ owner' label' kind' purpose' dur' ly' shp') =>
        (c' == c) && (size' == size) && (label' == label) &&
        ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
        (purpose' == purpose) && ((match kind' with | .code => true | _ => false) == exec) &&
        (owner' == owner) && ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
    | some (.allocFail c' size' label' kind' purpose' dur' ly' ex' owner' shp') =>
        (c' == c) && (size' == size) && (label' == label) &&
        ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
        (purpose' == purpose) && (ex' == exec) && (owner' == owner) &&
        ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
    | _ => false) <;> simp [hP]

/-- A same-class request place strictly grows along requests of its class. -/
theorem allocClsOrd_lt_of_alloc {x : Execution} {i j c size label kindCode purpose : Nat}
    {exec : Bool} {owner dur shp : Nat} {lytab : List (Option (Nat × Nat))} (hij : i < j)
    (hi : (match x.event i with
      | some (.alloc c' _ size' _ owner' label' kind' purpose' dur' ly' shp') =>
          (c' == c) && (size' == size) && (label' == label) &&
          ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
          (purpose' == purpose) && ((match kind' with | .code => true | _ => false) == exec) &&
          (owner' == owner) && ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
      | some (.allocFail c' size' label' kind' purpose' dur' ly' ex' owner' shp') =>
          (c' == c) && (size' == size) && (label' == label) &&
          ((match kind' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
          (purpose' == purpose) && (ex' == exec) && (owner' == owner) &&
          ((List.range size').map ly' == lytab) && (dur' == dur) && (shp' == shp)
      | _ => false) = true) :
    x.allocClsOrd i c size label kindCode purpose exec owner lytab dur shp <
      x.allocClsOrd j c size label kindCode purpose exec owner lytab dur shp := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
  have h1 : x.allocClsOrd (i + 1) c size label kindCode purpose exec owner lytab dur shp =
      x.allocClsOrd i c size label kindCode purpose exec owner lytab dur shp + 1 := by
    rw [allocClsOrd_succ, hi]; simp
  have hmono : ∀ m, x.allocClsOrd (i + 1) c size label kindCode purpose exec owner lytab dur shp ≤
      x.allocClsOrd (i + 1 + m) c size label kindCode purpose exec owner lytab dur shp := by
    intro m
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have hs := allocClsOrd_succ (x := x) (j := i + 1 + m) (c := c) (size := size)
        (label := label) (kindCode := kindCode) (purpose := purpose) (exec := exec)
        (owner := owner) (lytab := lytab) (dur := dur) (shp := shp)
      have heq : i + 1 + (m + 1) = (i + 1 + m) + 1 := by omega
      rw [heq, hs]
      omega
  have hk := hmono k
  omega

/-- An execution stands for itself allocator-wise: equal requests at equal places get equal answers. -/
theorem sameAlloc_refl (x : Execution) : x.SameAllocatorChoices x := by
  intro a b ha hb hreq
  rw [Execution.allocRequests, List.mem_filterMap] at ha hb
  obtain ⟨i, _, hi⟩ := ha
  obtain ⟨j, _, hj⟩ := hb
  have hord_of : ∀ {c c' size size' label label' kindCode kindCode' purpose purpose' : Nat}
      {exec exec' : Bool} {owner owner' dur dur' shp shp' : Nat}
      {lytab lytab' : List (Option (Nat × Nat))},
      c = c' → size = size' → label = label' → kindCode = kindCode' → purpose = purpose' →
      exec = exec' → owner = owner' → lytab = lytab' → dur = dur' → shp = shp' →
      x.allocClsOrd i c size label kindCode purpose exec owner lytab dur shp =
        x.allocClsOrd j c' size' label' kindCode' purpose' exec' owner' lytab' dur' shp' →
      (match x.event i with
        | some (.alloc c'' _ size'' _ owner'' label'' kind'' purpose'' dur'' ly'' shp'') =>
            (c'' == c) && (size'' == size) && (label'' == label) &&
            ((match kind'' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
            (purpose'' == purpose) && ((match kind'' with | .code => true | _ => false) == exec) &&
            (owner'' == owner) && ((List.range size'').map ly'' == lytab) && (dur'' == dur) && (shp'' == shp)
        | some (.allocFail c'' size'' label'' kind'' purpose'' dur'' ly'' ex'' owner'' shp'') =>
            (c'' == c) && (size'' == size) && (label'' == label) &&
            ((match kind'' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode) &&
            (purpose'' == purpose) && (ex'' == exec) && (owner'' == owner) &&
            ((List.range size'').map ly'' == lytab) && (dur'' == dur) && (shp'' == shp)
        | _ => false) = true →
      (match x.event j with
        | some (.alloc c'' _ size'' _ owner'' label'' kind'' purpose'' dur'' ly'' shp'') =>
            (c'' == c') && (size'' == size') && (label'' == label') &&
            ((match kind'' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode') &&
            (purpose'' == purpose') && ((match kind'' with | .code => true | _ => false) == exec') &&
            (owner'' == owner') && ((List.range size'').map ly'' == lytab') && (dur'' == dur') &&
            (shp'' == shp')
        | some (.allocFail c'' size'' label'' kind'' purpose'' dur'' ly'' ex'' owner'' shp'') =>
            (c'' == c') && (size'' == size') && (label'' == label') &&
            ((match kind'' with | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) == kindCode') &&
            (purpose'' == purpose') && (ex'' == exec') && (owner'' == owner') &&
            ((List.range size'').map ly'' == lytab') && (dur'' == dur') && (shp'' == shp')
        | _ => false) = true → i = j := by
    intro c c' size size' label label' kindCode kindCode' purpose purpose' exec exec' owner owner'
      dur dur' shp shp' lytab lytab' hcc hsize hlabel hkc hpurpose hexec howner hlytab hdur hshp
      hord hpi hpj
    subst hcc
    subst hsize
    subst hlabel
    subst hkc
    subst hpurpose
    subst hexec
    subst howner
    subst hlytab
    subst hdur
    subst hshp
    rcases Nat.lt_trichotomy i j with h | h | h
    · have hlt := allocClsOrd_lt_of_alloc h hpi
      omega
    · exact h
    · have hlt := allocClsOrd_lt_of_alloc h hpj
      omega
  cases hxi : x.event i with
  | none => simp [hxi] at hi
  | some e =>
    cases hxj : x.event j with
    | none => simp [hxj] at hj
    | some e2 =>
      cases e with
      | alloc c base size gen owner label kind purpose dur ly shp =>
        cases e2 with
        | alloc c2 base2 size2 gen2 owner2 label2 kind2 purpose2 dur2 ly2 shp2 =>
          rw [hxi] at hi
          have hai := Option.some.inj hi
          rw [hxj] at hj
          have hbj := Option.some.inj hj
          rw [← hai, ← hbj] at hreq
          have hctx : c = c2 := congrArg Prod.fst hreq
          have hord : x.allocClsOrd i c size label (match kind with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose
              (match kind with | .code => true | _ => false) owner ((List.range size).map ly) dur shp =
              x.allocClsOrd j c2 size2 label2 (match kind2 with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose2
              (match kind2 with | .code => true | _ => false) owner2 ((List.range size2).map ly2) dur2 shp2 :=
            congrArg (fun r => r.2.1) hreq
          have hij : i = j := hord_of hctx (congrArg (fun r => r.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.2) hreq) hord (by rw [hxi]; simp)
            (by rw [hxj]; simp)
          subst hij
          have hee : Ev.alloc c2 base2 size2 gen2 owner2 label2 kind2 purpose2 dur2 ly2 shp2 =
              Ev.alloc c base size gen owner label kind purpose dur ly shp :=
            Option.some.inj (hxj.symm.trans hxi)
          cases hee
          exact congrArg Prod.snd (hai.symm.trans hbj)
        | allocFail c2 size2 label2 kind2 purpose2 dur2 ly2 ex2 owner2 shp2 =>
          rw [hxi] at hi
          have hai := Option.some.inj hi
          rw [hxj] at hj
          have hbj := Option.some.inj hj
          rw [← hai, ← hbj] at hreq
          have hctx : c = c2 := congrArg Prod.fst hreq
          have hord : x.allocClsOrd i c size label (match kind with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose
              (match kind with | .code => true | _ => false) owner ((List.range size).map ly) dur shp =
              x.allocClsOrd j c2 size2 label2 (match kind2 with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose2
              ex2 owner2 ((List.range size2).map ly2) dur2 shp2 :=
            congrArg (fun r => r.2.1) hreq
          have hij : i = j := hord_of hctx (congrArg (fun r => r.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.2) hreq) hord (by rw [hxi]; simp)
            (by rw [hxj]; simp)
          subst hij
          rw [hxj] at hxi
          cases hxi
        | _ => simp [hxj] at hj
      | allocFail c size label kind purpose dur ly ex owner shp =>
        cases e2 with
        | alloc c2 base2 size2 gen2 owner2 label2 kind2 purpose2 dur2 ly2 shp2 =>
          rw [hxi] at hi
          have hai := Option.some.inj hi
          rw [hxj] at hj
          have hbj := Option.some.inj hj
          rw [← hai, ← hbj] at hreq
          have hctx : c = c2 := congrArg Prod.fst hreq
          have hord : x.allocClsOrd i c size label (match kind with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose
              ex owner ((List.range size).map ly) dur shp =
              x.allocClsOrd j c2 size2 label2 (match kind2 with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose2
              (match kind2 with | .code => true | _ => false) owner2 ((List.range size2).map ly2) dur2 shp2 :=
            congrArg (fun r => r.2.1) hreq
          have hij : i = j := hord_of hctx (congrArg (fun r => r.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.2) hreq) hord (by rw [hxi]; simp)
            (by rw [hxj]; simp)
          subst hij
          rw [hxj] at hxi
          cases hxi
        | allocFail c2 size2 label2 kind2 purpose2 dur2 ly2 ex2 owner2 shp2 =>
          rw [hxi] at hi
          have hai := Option.some.inj hi
          rw [hxj] at hj
          have hbj := Option.some.inj hj
          rw [← hai, ← hbj] at hreq
          have hctx : c = c2 := congrArg Prod.fst hreq
          have hord : x.allocClsOrd i c size label (match kind with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose
              ex owner ((List.range size).map ly) dur shp =
              x.allocClsOrd j c2 size2 label2 (match kind2 with
                | .data => 0 | .key => 1 | .nonce => 2 | .code => 3) purpose2
              ex2 owner2 ((List.range size2).map ly2) dur2 shp2 :=
            congrArg (fun r => r.2.1) hreq
          have hij : i = j := hord_of hctx (congrArg (fun r => r.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.1) hreq) (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.1) hreq)
            (congrArg (fun r => r.2.2.2.2.2.2.2.2.2.2) hreq) hord (by rw [hxi]; simp)
            (by rw [hxj]; simp)
          subst hij
          have hee : Ev.allocFail c2 size2 label2 kind2 purpose2 dur2 ly2 ex2 owner2 shp2 =
              Ev.allocFail c size label kind purpose dur ly ex owner shp :=
            Option.some.inj (hxj.symm.trans hxi)
          cases hee
          exact congrArg Prod.snd (hai.symm.trans hbj)
        | _ => simp [hxj] at hj
      | _ => simp [hxi] at hi

/-- The execution with one answer of label `1` and payload `v` to context `0`. -/
def secretAnswer (v : Nat) : Execution := Execution.ofList [.recv 0 ⟨0, 1, v⟩] (fun _ => 0)

/-- Noninterference at level `0` can fail: the only execution has a secret answer `5`. -/
theorem noninterferent_refutable (hw : Hw) :
    ¬ NoninterferentAt (fun x => x = secretAnswer 5) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  intro h
  obtain ⟨x', hx', hz, _⟩ := h (secretAnswer 5) rfl
  subst hx'
  have h5 := hz.1 0 0 ⟨0, 1, 5⟩ rfl (by decide)
  exact absurd h5 (by decide)

/-- Noninterference at level `0` can hold of a set with an execution: its secret answer is zero. -/
theorem noninterferent_satisfiable (hw : Hw) :
    (∃ x, x = secretAnswer 0) ∧
      NoninterferentAt (fun x => x = secretAnswer 0) hw (fun _ => false) (fun _ => true) (fun _ => 0) (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 := by
  have hrefl : (secretAnswer 0).Extends (secretAnswer 0) := by
    refine ⟨Nat.le_refl _, rfl, ?_, ?_⟩
    · intro i _
      rfl
    · intro i j _ _
      exact ⟨Iff.rfl, Iff.rfl⟩
  have hzero : (secretAnswer 0).SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
      cases i with
      | zero =>
        change [Ev.recv 0 ⟨0, 1, 0⟩][0]? = some _ at hi
        rw [List.getElem?_cons_zero] at hi
        have hm : (Ev.recv 0 ⟨0, 1, 0⟩) = Ev.recv c m := Option.some.inj hi
        cases hm
        rfl
      | succ i =>
        change [Ev.recv 0 ⟨0, 1, 0⟩][i + 1]? = some _ at hi
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  refine ⟨⟨_, rfl⟩, fun x hx => ?_⟩
  subst hx
  exact ⟨secretAnswer 0, rfl, hzero, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hz _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, hzero, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩,
    fun z hz _ => by subst hz; exact ⟨secretAnswer 0, rfl, hrefl, (sameAlloc_refl _),
      rfl, rfl, rfl, rfl, rfl⟩⟩


/-- An execution whose only event is a transient run of length `3` with the empty script. -/
def specExec : Execution := Execution.ofList [.spec 0 0 3 0 0 [] 0] (fun _ => 0)

/-- Noninterference of the singleton set `{specExec}`: the transient length stands in its noise record,
    so a secret-dependent transient length would have to be matched by its secret-free counterpart. -/
theorem specDuration_erfuellbar :
    NoninterferentAt (fun x => x = specExec) hwZero (fun _ => false) (fun _ => true) (fun _ => 0)
        (fun _ _ => false) (fun _ => 0) (fun _ => false) (fun _ => false) (fun _ => 0) 0 ∧
      specExec.noiseList = [.spec 0 0 3 0 0 [] 0] := by
  have hz : specExec.SecretsZero (fun _ => false) (fun _ => 0) 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c m hi _
      change [Ev.spec 0 0 3 0 0 [] 0][i]? = some _ at hi
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at hi
        cases hi
      | succ i =>
        rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
        cases hi
    · intro i h e a d hi hout
      cases hout
    · intro i c b s g o l k pu du ly shp _ hout
      cases hout
    · intro i c d h a shp _ hout
      cases hout
    · intro i c d h shp _ hout
      cases hout
  have hrefl : specExec.Extends specExec :=
    ⟨Nat.le_refl _, rfl, fun i _ => rfl, fun i j _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  refine ⟨fun x hx => ?_, rfl⟩
  subst hx
  exact ⟨specExec, rfl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl,
    fun z hzE _ => by subst hzE; exact ⟨specExec, rfl, hrefl, hz, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩,
    fun z hzE _ => by subst hzE; exact ⟨specExec, rfl, hrefl, (sameAlloc_refl _), rfl, rfl, rfl, rfl, rfl⟩⟩

end Gabbro.Core.Axiomatic
