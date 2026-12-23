module

public import Core.Lang.M0a.Search

/-
  The search through all programs up to a size misses none.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The search finds every element of its size: where `f` answers about one, the search gives an answer. -/
def Search.Finds {α : Type} (s : α → Nat) (A : Search α) : Prop :=
  ∀ (a : α) (n : Nat), s a ≤ n → ∀ {β : Type} (f : α → Option β), (f a).isSome = true → (A n f).isSome = true

section
variable {α β : Type} {a b : Option β}

theorem hit (h : a.isSome = true) : (a <|> b).isSome = true := by
  cases a with
  | none => cases h
  | some _ => rfl

theorem miss (h : b.isSome = true) : (a <|> b).isSome = true := by
  cases a with
  | none => exact h
  | some _ => rfl

theorem ofList_finds {f : α → Option β} {x : α} : ∀ {l : List α}, x ∈ l → (f x).isSome = true →
    (ofList f l).isSome = true
  | _ :: _, hx, h => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hit h
    · exact miss (ofList_finds hx h)

theorem belowNat_finds {f : Nat → Option β} {x : Nat} (h : (f x).isSome = true) : ∀ {n : Nat}, x < n →
    (belowNat f n).isSome = true
  | n + 1, hx => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · exact miss (belowNat_finds h hx)
    · exact hit h

theorem ofBool_finds {f : Bool → Option β} (x : Bool) (h : (f x).isSome = true) : (ofBool f).isSome = true := by
  cases x with
  | true => exact hit h
  | false => exact miss (hit h)

end

theorem ofNat_finds : Search.Finds Nat.log2 ofNat := fun _ _ hn _ _ h =>
  belowNat_finds h (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ hn)))

theorem ofLists_finds {α : Type} {s : α → Nat} {A : Search α} (hA : Search.Finds s A) :
    Search.Finds (listSize s) (ofLists A)
  | [], 0, _, _, _, h => h
  | [], _ + 1, _, _, _, h => hit h
  | _ :: _, 0, hn, _, _, _ => absurd hn (Nat.not_succ_le_zero _)
  | a :: l, n + 1, hn, _, f, h =>
    have h1 := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
    miss (hA a n h1.1 _ (ofLists_finds hA l n h1.2 (fun l => f (a :: l)) h))

theorem char_lt (c : Char) : c.toNat < 0x110000 := by
  rcases c.valid with h | h
  · exact Nat.lt_of_lt_of_le h (Nat.le_of_ble_eq_true rfl)
  · exact h.2

theorem ofName_finds : Search.Finds nameSize ofName :=
  ofLists_finds fun c _ _ _ f h => belowNat_finds (x := c.toNat) (by rw [Char.ofNat_toNat]; exact h) (char_lt c)

theorem ofNum_finds : Search.Finds Num.size ofNum := by
  intro e
  induction e with
  | lit k => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h => hit (ofNat_finds k n (Nat.le_of_succ_le_succ hn) _ h)
  | var x => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h => miss (hit (ofName_finds x n (Nat.le_of_succ_le_succ hn) _ h))
  | len x => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h => miss (miss (hit (ofName_finds x n (Nat.le_of_succ_le_succ hn) _ h)))
  | paren e ih => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h => miss (miss (miss (hit (ih n (Nat.le_of_succ_le_succ hn) _ h))))
  | cast e t ih => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h => miss (miss (miss (miss (hit (ih n (Nat.le_of_succ_le_succ hn) _
        (ofList_finds (x := t) (by cases t <;> simp only [List.mem_cons, true_or, or_true]) h))))))
  | bin o a b iha ihb => exact fun n hn => match n, hn with
    | n + 1, hn => fun f h =>
      have h1 := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
      miss (miss (miss (miss (miss (ofList_finds (x := o)
        (by cases o <;> simp only [List.mem_cons, true_or, or_true]) (iha n h1.1 _ (ihb n h1.2 _ h)))))))

theorem ofCmp_finds : Search.Finds Cmp.size ofCmp := fun c n hn _ _ h =>
  have h1 := Nat.max_le.mp hn
  ofList_finds (x := c.op) (by cases c.op <;> simp only [List.mem_cons, true_or, or_true])
    (ofNum_finds c.a n h1.1 _ (ofNum_finds c.b n h1.2 _ h))

theorem ofCond_finds : Search.Finds Cond.size ofCond := fun c n hn _ _ h =>
  have h1 := Nat.max_le.mp hn
  ofCmp_finds c.first n h1.1 _ (ofLists_finds ofCmp_finds c.more n h1.2 _ h)

theorem ty_mem (t : Option Ty) : t ∈ [none, some Ty.u64, some Ty.usize] := by
  rcases t with _ | _ | _ <;> simp only [List.mem_cons, true_or, or_true]

theorem form_mem (m : Form) : m ∈ allForms := by
  rcases m with _ | _ | _ | _ | _ | (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _) | (_ | _ | _ | _ | _) |
    (_ | _ | _ | _ | _) | (_ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
  simp only [allForms, orders, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, true_or, or_true]

theorem kind_mem (k : ItemKind) : k ∈ allKinds := by
  cases k <;> simp only [allKinds, List.mem_cons, true_or, or_true]

theorem ofBody_finds : Search.Finds Body.size ofBody := by
  intro b n
  induction n generalizing b with
  | zero => exact fun hn => absurd hn (by cases b <;> exact Nat.not_succ_le_zero _)
  | succ n ih =>
    intro hn β f h
    cases b with
    | done => exact hit h
    | ret => exact miss (hit h)
    | letNum x mu t e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| hit <| ofName_finds x n hn.1 _ <| ofBool_finds mu <| ofList_finds (ty_mem t) <|
        ofNum_finds e n hn.2.1 _ <| ih k hn.2.2 _ h
    | setNum x e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| hit <| ofName_finds x n hn.1 _ <| ofNum_finds e n hn.2.1 _ <| ih k hn.2.2 _ h
    | letLoad x mu a e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| hit <| ofName_finds x n hn.1 _ <| ofBool_finds mu <|
        ofName_finds a n hn.2.1 _ <| ofNum_finds e n hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | setLoad x a e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| hit <| ofName_finds x n hn.1 _ <|
        ofName_finds a n hn.2.1 _ <| ofNum_finds e n hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | store a e v k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| hit <| ofName_finds a n hn.1 _ <|
        ofNum_finds e n hn.2.1 _ <| ofNum_finds v n hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | alloc a mu e t k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| hit <| ofName_finds a n hn.1 _ <|
        ofBool_finds mu <| ofNum_finds e n hn.2.1 _ <| ih t hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | free a k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| hit <|
        ofName_finds a n hn.1 _ <| ih k hn.2 _ h
    | send c e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| hit <|
        ofName_finds c n hn.1 _ <| ofNum_finds e n hn.2.1 _ <| ih k hn.2.2 _ h
    | ask p q e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| hit <|
        ofName_finds p n hn.1 _ <| ofName_finds q n hn.2.1 _ <| ofNum_finds e n hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | poll x mu p i t k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        hit <| ofName_finds x n hn.1 _ <| ofBool_finds mu <| ofName_finds p n hn.2.1 _ <|
        ofNat_finds i n hn.2.2.1 _ <| ih t hn.2.2.2.1 _ <| ih k hn.2.2.2.2 _ h
    | ite c t k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        miss <| hit <| ofCond_finds c n hn.1 _ <| ih t hn.2.1 _ <| ih k hn.2.2 _ h
    | alt c t e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        miss <| miss <| hit <| ofCond_finds c n hn.1 _ <| ih t hn.2.1 _ <| ih e hn.2.2.1 _ <| ih k hn.2.2.2 _ h
    | loop c is m b k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        miss <| miss <| miss <| hit <| ofCond_finds c n hn.1 _ <| ofLists_finds ofCond_finds is n hn.2.1 _ <|
        ofNum_finds m n hn.2.2.1 _ <| ih b hn.2.2.2.1 _ <| ih k hn.2.2.2.2 _ h
    | assert c k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      exact miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        miss <| miss <| miss <| miss <| hit <| ofCond_finds c n hn.1 _ <| ih k hn.2 _ h
    | more m on xs es b e k =>
      simp only [Body.size, Nat.add_le_add_iff_right, Nat.max_le] at hn
      refine miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <| miss <|
        miss <| miss <| miss <| miss <| miss <| ofList_finds (form_mem m) ?_
      rw [dif_pos on]
      exact ofLists_finds ofName_finds xs n hn.1 _ <| ofLists_finds ofNum_finds es n hn.2.1 _ <| ih b hn.2.2.1 _ <|
        ih e hn.2.2.2.1 _ <| ih k hn.2.2.2.2 _ h

theorem ofLink_finds : Search.Finds Link.size ofLink := fun l n hn _ _ h =>
  have h1 := Nat.max_le.mp hn
  ofName_finds l.name n h1.1 _ <| ofBool_finds l.isQuestion <| ofName_finds l.party n h1.2 _ h

theorem ofDomain_finds : Search.Finds domainSize ofDomain := fun d n hn _ _ h =>
  have h1 := Nat.max_le.mp hn
  ofName_finds d.1 n h1.1 _ <| ofNat_finds d.2 n h1.2 _ h

theorem ofItem_finds : Search.Finds Item.size ofItem := fun i n hn _ f h => by
  obtain ⟨m, on, xs, ns, b⟩ := i
  simp only [Item.size, Nat.max_le] at hn
  refine ofList_finds (kind_mem m) ?_
  rw [dif_pos on]
  exact ofLists_finds ofName_finds xs n hn.1 _ <| ofLists_finds ofNat_finds ns n hn.2.1 _ <| ofBody_finds b n hn.2.2 _ h

/-- The search finds every program of its size. -/
theorem ofProg_finds : Search.Finds Prog.size ofProg := fun p n hn _ _ h => by
  obtain ⟨u, ds, ps, ls, e, o, b, is⟩ := p
  simp only [Prog.size, Nat.max_le] at hn
  exact ofBool_finds u <| ofLists_finds ofDomain_finds ds n hn.1 _ <|
    ofLists_finds ofName_finds ps n hn.2.1 _ <| ofLists_finds ofLink_finds ls n hn.2.2.1 _ <|
    ofName_finds e n hn.2.2.2.1 _ <| ofName_finds o n hn.2.2.2.2.1 _ <|
    ofBody_finds b n hn.2.2.2.2.2.1 _ <| ofLists_finds ofItem_finds is n hn.2.2.2.2.2.2 _ h

end Gabbro.Core.Lang.M0a
