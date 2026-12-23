module

public import Core.Lang.M0a.Proofs.B.Walked
public import Core.Lang.M0a.Proofs.Run.Steady
public import Core.Lang.M0a.Proofs.Decls.Program

/-
  What a run of an accepted program says: it sends and asks on declared channels only (`Prog.Ok.declared`), and asks no
  question twice (`Prog.Ok.askOnce`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The question an exchange asks. -/
def Exchange.asks : Exchange → Option Nat
  | .ask q => some q
  | _ => none

/-- The channel or question an exchange speaks on. -/
def Exchange.speaks : Exchange → Option Nat
  | .send c _ | .ask c => some c
  | _ => none

variable {num : Name → Nat} {s : Vals} {b : Body} {tr : List Exchange} {o : Outcome} {d : Decls} {p : Prog}

theorem missed_asks (q : Nat) : ∀ n, (missed q n).filterMap Exchange.asks = []
  | 0 => rfl
  | n + 1 => missed_asks q n

theorem missed_speaks (q : Nat) (n : Nat) : ∀ e ∈ missed q n, e.speaks = none := fun e he => by
  rw [List.eq_of_mem_replicate he]
  rfl

/-- A block asks no more than stands in it, one place after the other. -/
theorem run_asks (h : Run num s b tr o) : ∀ {i : Bool}, b.placesOk i = true →
    (tr.filterMap Exchange.asks).Sublist (b.asked.map num) := by
  have left : ∀ {l : List Nat} {a c : List Name}, l.Sublist (a.map num) → l.Sublist ((a ++ c).map num) := fun h => by
    rw [List.map_append]; exact h.trans (List.sublist_append_left _ _)
  have right : ∀ {l : List Nat} {a c : List Name}, l.Sublist (c.map num) → l.Sublist ((a ++ c).map num) := fun h => by
    rw [List.map_append]; exact h.trans (List.sublist_append_right _ _)
  have both : ∀ {t t' : List Exchange} {a c : List Name}, (t.filterMap Exchange.asks).Sublist (a.map num) →
      (t'.filterMap Exchange.asks).Sublist (c.map num) →
      ((t ++ t').filterMap Exchange.asks).Sublist ((a ++ c).map num) := fun h h' => by
    rw [List.map_append, List.filterMap_append]; exact h.append h'
  induction h with
  | cut | wrong | done | ret | askSent => exact fun _ => List.nil_sublist _
  | letNum _ _ ih | setNum _ _ _ ih | letLoad _ _ _ _ ih | setLoad _ _ _ _ _ ih | store _ _ _ _ _ ih | free _ _ ih
  | send _ _ ih | assert _ _ ih => exact fun h => ih h
  | granted _ _ ih => exact fun h => right (ih (Bool.and_eq_true_iff.mp h).2)
  | refused _ _ _ ih | refusedOn _ _ ih =>
    exact fun h => left (ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2)
  | ask _ _ ih => exact fun h => (ih (Bool.and_eq_true_iff.mp h).2).cons_cons _
  | @answered _ _ _ _ n q j _ _ _ _ _ _ _ _ _ ih =>
    intro _ h
    rw [List.filterMap_append, missed_asks]
    exact right (ih (Bool.and_eq_true_iff.mp h).2)
  | late _ _ _ ih | lateOn _ _ ih =>
    intro _ h
    rw [List.filterMap_append, missed_asks]
    exact left (ih (Bool.and_eq_true_iff.mp h).1)
  | looking => intro _ _; rw [missed_asks]; exact List.nil_sublist _
  | @ite _ _ _ b _ _ _ _ _ _ _ _ ih ih' =>
    intro _ h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    refine both ?_ (ih' h2)
    cases b with
    | true => exact ih h1
    | false => exact (ih (i := true) rfl).trans (List.nil_sublist _)
  | @iteStop _ _ b _ _ _ _ _ _ _ ih =>
    intro _ h
    cases b with
    | true => exact left (ih (Bool.and_eq_true_iff.mp h).1)
    | false => exact (ih (i := true) rfl).trans (List.nil_sublist _)
  | @alt _ _ _ b _ _ _ _ _ _ _ _ _ ih ih' =>
    intro _ h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    refine both ?_ (ih' h2)
    cases b with
    | true => exact left (ih h1)
    | false => exact right (ih h3)
  | @altStop _ _ b _ _ _ _ _ _ _ _ ih =>
    intro _ h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    refine left ?_
    cases b with
    | true => exact left (ih h1)
    | false => exact right (ih h3)
  | loopEnd _ _ _ ih => exact fun h => right (ih (Bool.and_eq_true_iff.mp h).2)
  | loopPass _ _ _ _ _ _ _ _ ih ih' =>
    intro _ h
    have h1 := ih (Bool.and_eq_true_iff.mp h).1
    rw [placesOk_asked (Bool.and_eq_true_iff.mp h).1] at h1
    rw [List.filterMap_append, List.eq_nil_of_sublist_nil h1]
    exact ih' h
  | loopStop _ _ _ _ _ ih | loopWrong _ _ _ _ _ ih => exact fun h => left (ih (Bool.and_eq_true_iff.mp h).1)

/-- A block speaks on the channels and questions that stand in it. -/
theorem run_speaks (h : Run num s b tr o) : ∀ e ∈ tr, ∀ c, e.speaks = some c → c ∈ b.exchanges.map num := by
  have left : ∀ {n : Nat} {a c : List Name}, n ∈ a.map num → n ∈ (a ++ c).map num := fun h => by
    rw [List.map_append]; exact List.mem_append_left _ h
  have right : ∀ {n : Nat} {a c : List Name}, n ∈ c.map num → n ∈ (a ++ c).map num := fun h => by
    rw [List.map_append]; exact List.mem_append_right _ h
  have none_ : ∀ {q n : Nat} {e : Exchange} {c : Nat} {P : Prop}, e ∈ missed q n → e.speaks = some c → P :=
    fun h h' => by rw [missed_speaks _ _ _ h] at h'; cases h'
  induction h with
  | cut | wrong | done | ret => exact fun _ h => by cases h
  | letNum _ _ ih | setNum _ _ _ ih | letLoad _ _ _ _ ih | setLoad _ _ _ _ _ ih | store _ _ _ _ _ ih | free _ _ ih
  | assert _ _ ih => exact ih
  | send _ _ ih =>
    intro e he c hc
    rcases List.mem_cons.mp he with rfl | he
    · cases hc; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih e he c hc)
  | ask _ _ ih =>
    intro e he c hc
    rcases List.mem_cons.mp he with rfl | he
    · cases hc; exact List.mem_cons_self
    · rcases List.mem_cons.mp he with rfl | he
      · cases hc; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih e he c hc)
  | askSent =>
    intro e he c hc
    rw [List.mem_singleton.mp he] at hc
    cases hc
    exact List.mem_cons_self
  | granted _ _ ih =>
    intro e he c hc
    rcases List.mem_cons.mp he with rfl | he
    · cases hc
    · exact right (ih e he c hc)
  | refused _ _ _ ih | refusedOn _ _ ih =>
    intro e he c hc
    rcases List.mem_cons.mp he with rfl | he
    · cases hc
    · exact left (ih e he c hc)
  | answered _ _ _ _ ih =>
    intro e he c hc
    rcases List.mem_append.mp he with he | he
    · exact none_ he hc
    · rcases List.mem_cons.mp he with rfl | he
      · cases hc
      · exact right (ih e he c hc)
  | late _ _ _ ih | lateOn _ _ ih =>
    intro e he c hc
    rcases List.mem_append.mp he with he | he
    · exact none_ he hc
    · exact left (ih e he c hc)
  | looking => exact fun e he c hc => none_ he hc
  | @ite _ _ _ b _ _ _ _ _ _ _ _ ih ih' =>
    intro e he c hc
    rcases List.mem_append.mp he with he | he
    · cases b with
      | true => exact left (ih e he c hc)
      | false => cases ih e he c hc
    · exact right (ih' e he c hc)
  | @iteStop _ _ b _ _ _ _ _ _ _ ih =>
    intro e he c hc
    cases b with
    | true => exact left (ih e he c hc)
    | false => cases ih e he c hc
  | @alt _ _ _ b _ _ _ _ _ _ _ _ _ ih ih' =>
    intro e he c hc
    rcases List.mem_append.mp he with he | he
    · cases b with
      | true => exact left (left (ih e he c hc))
      | false => exact left (right (ih e he c hc))
    · exact right (ih' e he c hc)
  | @altStop _ _ b _ _ _ _ _ _ _ _ ih =>
    intro e he c hc
    cases b with
    | true => exact left (left (ih e he c hc))
    | false => exact left (right (ih e he c hc))
  | loopEnd _ _ _ ih => exact fun e he c hc => right (ih e he c hc)
  | loopPass _ _ _ _ _ _ _ _ ih ih' =>
    intro e he c hc
    rcases List.mem_append.mp he with he | he
    · exact left (ih e he c hc)
    · exact ih' e he c hc
  | loopStop _ _ _ _ _ ih | loopWrong _ _ _ _ _ ih => exact fun e he c hc => left (ih e he c hc)

theorem contains_known {l l' : List Name} {x : Name} {r : Refusal} {u : Unit} (h : need (l.contains x) r = .ok u)
    (hl : l ⊆ l') {k : List Name} (hk : k ⊆ l') : x :: k ⊆ l' :=
  List.cons_subset.mpr ⟨hl (List.contains_iff_mem.mp (need_ok h)), hk⟩

/-- A checked block speaks on declared channels and questions only. -/
theorem exchanges_known : ∀ {b : Body} {p : Place} {ps : List Place}, b.check d p = .ok ps →
    b.exchanges ⊆ d.channels ++ d.questions
  | .done, _, _, _ | .ret, _, _, _ => List.nil_subset _
  | .letNum _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => exchanges_known (b := k) h
  | .setNum _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => exchanges_known (b := k) h
  | .letLoad _ _ _ _ k, _, _, h =>
    bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h => exchanges_known (b := k) h
  | .setLoad _ _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h =>
    bind_then h fun _ h => exchanges_known (b := k) h
  | .store _ _ _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => bind_then h fun _ h =>
    bind_then h fun _ h => bind_then h fun _ h => exchanges_known (b := k) h
  | .alloc _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨exchanges_known (b := r) h1, exchanges_known (b := k) h⟩
  | .free _ k, _, _, h => bind_then h fun _ h => exchanges_known (b := k) h
  | .send _ _ k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact contains_known h1 (List.subset_append_left _ _) (exchanges_known (b := k) h)
  | .ask _ _ _ k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact contains_known h1 (List.subset_append_right _ _) (exchanges_known (b := k) h)
  | .poll _ _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, h1, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      obtain ⟨_, _, h⟩ := bind_ok h
      exact List.append_subset.mpr ⟨exchanges_known (b := r) h1, exchanges_known (b := k) h⟩
    · cases h
    · cases h
  | .ite _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨exchanges_known (b := r) h1, ?_⟩
    split at h
    · rename_i hk
      rw [isDone_eq hk]
      exact List.nil_subset _
    · exact exchanges_known (b := k) h
  | .alt _ r e k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h2, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    refine List.append_subset.mpr ⟨List.append_subset.mpr ⟨exchanges_known (b := r) h1, exchanges_known (b := e) h2⟩,
      ?_⟩
    have done : k.isDone = true → k.exchanges ⊆ d.channels ++ d.questions := fun hk => by
      rw [isDone_eq hk]
      exact List.nil_subset _
    split at h
    · split at h
      · rename_i hk
        exact done hk
      · cases h
    · obtain ⟨_, _, h⟩ := bind_ok h
      split at h
      · rename_i hk
        exact done hk
      · exact exchanges_known (b := k) h
  | .loop _ _ _ r k, _, _, h => by
    rw [Body.check] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, h1, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨_, _, h⟩ := bind_ok h
    exact List.append_subset.mpr ⟨exchanges_known (b := r) h1, exchanges_known (b := k) h⟩
  | .more f on _ _ _ _ _, _, _, _ => (f.off on).elim
  | .assert _ k, _, _, h => bind_then h fun _ h => bind_then h fun _ h => exchanges_known (b := k) h

/-- An accepted program asks each question once, outside of loops. -/
theorem Prog.Ok.places (hp : p.Ok) : p.body.asked.Nodup ∧ p.body.placesOk false = true := by
  obtain ⟨h1, -⟩ := hp.checked
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨_, _, h1⟩ := bind_ok h1
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp (need_ok h1)
  exact ⟨decide_eq_true_eq.mp h3, h4⟩

/-- What an accepted program speaks on is a link of its header. -/
theorem Prog.Ok.links (hp : p.Ok) : ∀ q ∈ p.body.exchanges, q ∈ p.links.map Link.name := fun q hq => by
  obtain ⟨-, ways, h2, _⟩ := hp.checked
  rcases List.mem_append.mp (exchanges_known h2 hq) with h | h <;>
  · obtain ⟨l, hl, he⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨l, (List.mem_filter.mp hl).1, he⟩

theorem asked_exchanges : ∀ {b : Body}, b.asked ⊆ b.exchanges
  | .done | .ret => List.nil_subset _
  | .ask _ _ _ k => List.cons_subset_cons _ (asked_exchanges (b := k))
  | .send _ _ k => fun _ h => List.mem_cons_of_mem _ (asked_exchanges (b := k) h)
  | .more f on _ _ _ _ _ => (f.off on).elim
  | .letNum _ _ _ _ k | .letLoad _ _ _ _ k | .store _ _ _ k | .free _ k | .setNum _ _ k | .setLoad _ _ _ k
  | .assert _ k => asked_exchanges (b := k)
  | .alloc _ _ _ h k | .poll _ _ _ _ h k | .ite _ h k | .loop _ _ _ h k =>
    List.append_subset.mpr ⟨fun _ hq => List.mem_append_left _ (asked_exchanges (b := h) hq),
      fun _ hq => List.mem_append_right _ (asked_exchanges (b := k) hq)⟩
  | .alt _ t e k => List.append_subset.mpr ⟨List.append_subset.mpr
      ⟨fun _ hq => List.mem_append_left _ (List.mem_append_left _ (asked_exchanges (b := t) hq)),
        fun _ hq => List.mem_append_left _ (List.mem_append_right _ (asked_exchanges (b := e) hq))⟩,
      fun _ hq => List.mem_append_right _ (asked_exchanges (b := k) hq)⟩

/-- No run of an accepted program asks a question twice. -/
theorem Prog.Ok.askOnce (hp : p.Ok) (h : p.Runs p.number tr o) : (tr.filterMap Exchange.asks).Nodup := by
  obtain ⟨h1, h2⟩ := hp.places
  have hq := fun x (hx : x ∈ p.body.asked) => hp.links x (asked_exchanges hx)
  exact (nodup_map (fun x hx y hy => number_inj (hq x hx) (hq y hy)) h1).sublist (run_asks h h2)

theorem channel_some {n : Nat} : ∀ (l : List DeclLine) (b : Option (Ctx × Nat)),
    (b.isSome = true ∨ ∃ p l', DeclLine.channel n p l' ∈ l) → (l.foldl
      (fun o d => match d with | .channel n' p l => if n' = n then some (p, l) else o | _ => o) b).isSome = true
  | [], b, h => h.resolve_right fun ⟨_, _, h⟩ => by cases h
  | d :: l, b, h => by
    refine channel_some l _ ?_
    rcases h with h | ⟨p, l', h⟩
    · refine .inl ?_
      cases d with
      | channel n' p' l' => dsimp only; split; exact rfl; exact h
      | _ => exact h
    · rcases List.mem_cons.mp h with h | h
      · refine .inl ?_
        subst h
        dsimp only
        rw [if_pos rfl]
        rfl
      · exact .inr ⟨p, l', h⟩

/-- Every link of a program is a declared channel. -/
theorem Prog.link_declared {x : Name} (hx : x ∈ p.links.map Link.name) :
    ∃ q, DeclLine.channel (p.number x) q 0 ∈ declLines p.text := by
  have hl := List.findIdx_lt_length_of_exists (p := (· == x)) ⟨x, hx, beq_self_eq_true x⟩
  rw [List.length_map] at hl
  have hi := List.getElem?_eq_getElem hl
  generalize p.links[(p.links.map Link.name).findIdx (· == x)] = l at hi
  refine ⟨p.partyNumber l.party, ?_⟩
  rw [Prog.text, Prog.headLines, declLines_core]
  refine List.mem_map.mpr ⟨.channel (p.number x) (p.partyNumber l.party) 0, ?_, rfl⟩
  rw [headerLines_eq]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(p.number x, p.partyNumber l.party),
      List.mem_of_getElem? (i := (p.links.map Link.name).findIdx (· == x)) ?_, rfl⟩))
  rw [List.getElem?_zip_eq_some, List.getElem?_map, List.getElem?_map, hi, List.length_map, List.getElem?_range hl]
  exact ⟨rfl, rfl⟩

/-- Every channel and question a run of an accepted program speaks on is declared. -/
theorem Prog.Ok.declared (hp : p.Ok) (h : p.Runs p.number tr o) {e : Exchange} (he : e ∈ tr) {c : Nat}
    (hc : e.speaks = some c) : (channelOfText p.text c).isSome = true := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (run_speaks h e he c hc)
  exact channel_some _ _ (.inr ((Prog.link_declared (hp.links x hx)).imp fun _ h => ⟨0, h⟩))

end Gabbro.Core.Lang.M0a
