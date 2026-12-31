import Tokened
import SameFunction
import Apart
import GrammarOfItems
/-! # What was read uses its names as the meaning needs it -/
open Spec Prog Source Grammar

namespace Same
section
variable {K : Type} {key : Int → K} {D : Prog.desk.Desk} (hk : Texts D key)

/-- The texts of the variables in scope. -/
def textsOf (key : Int → K) (L : Env) : List K := L.map fun x => key x.1
def InTokens (L : Env) : Prop := ∀ x ∈ L, x.1 < desk.TOKENS

theorem texts_append (L M : Env) : textsOf key (L ++ M) = textsOf key L ++ textsOf key M := List.map_append
theorem texts_news (x : Option Name) : textsOf key (news x) = added key x := by
  unfold textsOf news added; rw [List.map_map]; rfl

include hk in
theorem known_in {L : Env} {i : Int} (h : known D L i = true) : Here key (textsOf key L) i := by
  refine ⟨known_token h, ?_⟩
  unfold known at h
  obtain ⟨x, h1, h2⟩ := List.any_eq_true.mp h
  have h3 := same_tokens h2
  exact List.mem_map.mpr ⟨x, h1, (hk _ _ h3.1 h3.2).mp h2⟩
include hk in
theorem fresh_new {L : Env} (hL : InTokens L) {i : Int} (hi : i < desk.TOKENS) (h : known D L i = false) : key i ∉ textsOf key L := by
  intro h1
  obtain ⟨x, h2, h3⟩ := List.mem_map.mp h1
  have : known D L i = true := List.any_eq_true.mpr ⟨x, h2, (hk _ _ (hL x h2) hi).mpr h3⟩
  rw [this] at h; exact nomatch h

theorem binder_token {i : Int} {x : Option Name} (h : BinderAt D i x) : ∀ y, x = some y → y < desk.TOKENS := by
  rintro y rfl
  rcases h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact nomatch h
  · obtain rfl := Option.some.inj h2; exact name_small h1
theorem catch_token {i j : Int} {x : Option Name} (h : CatchAt D i x j) : ∀ y, x = some y → y < desk.TOKENS := by
  rintro y rfl
  rcases h with ⟨h1, h2, -⟩ | ⟨-, h, -⟩
  · obtain rfl := Option.some.inj h2; exact name_small h1
  · exact nomatch h
include hk in
theorem binder_new {L : Env} (hL : InTokens L) {x : Option Name} (h : ∀ y, x = some y → y < desk.TOKENS) (hf : Fresh D L x) :
    New key (textsOf key L) x := fun y hy => ⟨h y hy, fresh_new hk hL (h y hy) (hf y hy)⟩
theorem tokens_more {L : Env} (hL : InTokens L) {x : Option Name} (h : ∀ y, x = some y → y < desk.TOKENS) : InTokens (L ++ news x) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hL y hy
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy; exact h z (Option.mem_toList.mp hz)

theorem spot_tree (p : Spot) : p.tree = .node source.PLACE 0 (leaf source.VARIABLE p.name :: p.ways.map fun w => w.step.tree) := by
  unfold Spot.tree Spot.place Place.tree; rw [stepTrees_ways]; rfl
include hk in
/-- A place that is written: its variable is in scope, and the way into it names tokens. -/
theorem changed_here {L : Env} {i j : Int} {s : Spot} (h : ChangedAt D L i s j) :
    Here key (textsOf key L) s.name ∧ Small (s.ways.map fun w => w.step.tree) := by
  have h0 := h.small
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨?_, fun x hx => h0 x (by rw [spot_tree]; exact variables_kids (variables_tail hx))⟩
  unfold Spot.place at h2
  cases h2; exact known_in hk h1

include hk in
theorem lent_here {L : Env} : ∀ {p b i as j}, ArgsAt D L p b i as j → ∀ s ∈ lentOf as,
    Here key (textsOf key L) s.name ∧ Small (s.ways.map fun w => w.step.tree)
  | _, _, _, _, _, .done _, _, h => nomatch h
  | _, _, _, _, _, .value _ _ _ _ _ b, s, h => lent_here b s h
  | _, _, _, _, _, .lent _ _ _ _ _ a _ b, s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact changed_here hk a
    · exact lent_here b s h

include hk in
theorem separate_loose {L : List K} {t : Target} {as : List Arg} (h : Separate D.t t as)
    (g : ∀ s ∈ t.spots ++ lentOf as, Here key L s.name ∧ Small (s.ways.map fun w => w.step.tree)) : Loose key t as := by
  have h1 : ∀ {a b : Int}, a < desk.TOKENS → b < desk.TOKENS → desk.same D.t a b = false → key a ≠ key b := fun ha hb e f => by
    rw [(hk _ _ ha hb).mpr f] at e; exact nomatch e
  refine ⟨fun p hp x hx q hq => h1 (g q hq).1.1 ((g p hp).2 x hx) (h.ways p hp x hx q hq), fun A B C p q e hw => ?_⟩
  have hp : p ∈ t.spots ++ lentOf as := List.mem_append_right _ (List.mem_filterMap.mpr ⟨.lent p, by rw [e, List.append_assoc]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩)
  have hq : q ∈ t.spots ++ lentOf as := List.mem_append_right _ (List.mem_filterMap.mpr ⟨.lent q, by rw [e]; exact List.mem_append_right _ List.mem_cons_self, rfl⟩)
  obtain ⟨o1, o2⟩ := h.once A B C p q e
  rcases hw with hw | hw
  · exact fun f => h1 (g q hq).1.1 (g p hp).1.1 (o1 hw) f.symm
  · exact h1 (g p hp).1.1 (g q hq).1.1 (o2 hw)

/-! ## Statements in turn -/

variable {key' : Int → K}
theorem fitsL_scope : ∀ {ss : List Stmt} {O O' L E E' : List K}, FitsL key O L ss E → O' ⊆ O → O' ⊆ E' → E' ⊆ E → FitsL key O' L ss E'
  | [], _, _, _, _, _, h, _, g2, g3 => by unfold FitsL at h ⊢; exact ⟨g2, fun _ hx => h.2 (g3 hx)⟩
  | s :: ss, _, _, _, _, _, h, g1, g2, g3 => by
    unfold FitsL at h ⊢
    obtain ⟨L', h1, h2, h3, h4⟩ := h
    exact ⟨L', fun _ hx => h1 (g1 hx), h2, h3, fitsL_scope h4 g1 g2 g3⟩
theorem fitsL_ends : ∀ {ss : List Stmt} {O L E : List K}, FitsL key O L ss E → O ⊆ E
  | [], _, _, _, h => by unfold FitsL at h; exact h.1
  | s :: ss, _, _, _, h => by unfold FitsL at h; obtain ⟨_, _, _, _, h⟩ := h; exact fitsL_ends h
theorem fitsL_append : ∀ {a b : List Stmt} {O L E F : List K}, FitsL key O L a E → FitsL key O E b F → FitsL key O L (a ++ b) F
  | [], [], _, _, _, _, h, g => by unfold FitsL at h g ⊢; exact ⟨g.1, fun _ hx => h.2 (g.2 hx)⟩
  | [], s :: b, _, _, _, _, h, g => by
    unfold FitsL at h g ⊢
    obtain ⟨L', g1, g2, g3, g4⟩ := g
    exact ⟨L', g1, fun _ hx => h.2 (g2 hx), g3, g4⟩
  | s :: a, b, _, _, _, _, h, g => by
    unfold FitsL at h; rw [List.cons_append]; unfold FitsL
    obtain ⟨L', h1, h2, h3, h4⟩ := h
    exact ⟨L', h1, h2, h3, fitsL_append h4 g⟩

/-- One statement. -/
theorem fitsL_one {L M : Env} {s : Stmt} (h : FitsS key (textsOf key L) s) (g : added key s.binds = textsOf key M) :
    FitsL key (textsOf key L) (textsOf key L) [s] (textsOf key (L ++ M)) := by
  unfold FitsL FitsL
  refine ⟨_, fun _ h => h, fun _ h => h, h, ?_⟩
  rw [g, ← texts_append]
  exact ⟨by rw [texts_append]; exact List.subset_append_left _ _, fun _ h => h⟩

theorem fitsB_of {L E : List K} {ss : List Stmt} (h : FitsL key L L ss E) : FitsB key L (.of ss) := by unfold FitsB; exact ⟨E, h⟩

/-- What a line owes. -/
def LineFits (key : Int → K) (L : Env) (ss : List Stmt) (M : Env) : Prop :=
  InTokens L → FitsL key (textsOf key L) (textsOf key L) ss (textsOf key (L ++ M)) ∧ InTokens (L ++ M)

theorem none_added {L : Env} (hL : InTokens L) {s : Stmt} (h : FitsS key (textsOf key L) s) (g : s.binds = none) : 
    FitsL key (textsOf key L) (textsOf key L) [s] (textsOf key (L ++ [])) ∧ InTokens (L ++ []) :=
  ⟨fitsL_one h (by rw [g]; rfl), by rw [List.append_nil]; exact hL⟩

include hk in
theorem call_fits {L : Env} (hL : InTokens L) {i f as n t h} (hc : CallAt D L i f as n) (hs : Separate D.t t as)
    (ht : ∀ s ∈ t.spots, Here key (textsOf key L) s.name ∧ Small (s.ways.map fun w => w.step.tree)) (hb : New key (textsOf key L) (Stmt.effect t 0 as h).binds)
    (hh : FitsH key (textsOf key L) h) : FitsS key (textsOf key L) (.effect t f as h) := by
  have h1 : ∀ s ∈ t.spots ++ lentOf as, Here key (textsOf key L) s.name ∧ Small (s.ways.map fun w => w.step.tree) := by
    intro s h
    rcases List.mem_append.mp h with h | h
    · exact ht s h
    · obtain ⟨-, ha⟩ := hc; exact lent_here hk ha s h
  unfold FitsS
  exact ⟨fun p hp => (h1 p hp).1, separate_loose hk hs h1, hb, hh⟩

include hk
mutual
theorem _root_.Grammar.LineAt.fits : ∀ {L i ss M j}, LineAt D L i ss M j → LineFits key L ss M
  | L, _, _, _, _, .bind (x := x) _ _ a _ _ _ _ _ f => fun hL =>
    ⟨fitsL_one (by unfold FitsS; exact binder_new hk hL (binder_token a) f) (texts_news x).symm, tokens_more hL (binder_token a)⟩
  | L, _, _, _, _, .bindCall (x := x) _ _ a _ _ _ c h s f => fun hL =>
    ⟨fitsL_one (call_fits hk hL c s (fun _ h => nomatch h) (binder_new hk hL (binder_token a) f) (h.fits hL)) (texts_news x).symm,
      tokens_more hL (binder_token a)⟩
  | _, _, _, _, _, .when _ a => fun hL => none_added hL (a.fits hL).1 (a.fits hL).2
  | _, _, _, _, _, .while _ _ _ b => fun hL => none_added hL (by unfold FitsS; exact b.fits hL) rfl
  | _, _, _, _, _, .for _ a _ _ _ _ _ b f => fun hL => none_added hL (by
      unfold FitsS; rw [← texts_news, ← texts_append]
      exact ⟨binder_new hk hL (binder_token a) f, b.fits (tokens_more hL (binder_token a))⟩) rfl
  | _, _, _, _, _, .each _ a _ _ _ _ b f => fun hL => none_added hL (by
      unfold FitsS; rw [← texts_news, ← texts_append]
      exact ⟨binder_new hk hL (binder_token a) f, b.fits (tokens_more hL (binder_token a))⟩) rfl
  | _, _, _, _, _, .retCall _ _ c h s => fun hL =>
    none_added hL (call_fits hk hL c s (fun _ h => nomatch h) (fun _ h => nomatch h) (h.fits hL)) rfl
  | _, _, _, _, _, .ret _ _ _ _ _ => fun hL => none_added hL (by unfold FitsS; trivial) rfl
  | _, _, _, _, _, .leave _ _ _ => fun hL => none_added hL (by unfold FitsS; trivial) rfl
  | _, _, _, _, _, .fail _ _ _ => fun hL => none_added hL (by unfold FitsS; trivial) rfl
  | _, _, _, _, _, .stop _ _ => fun hL => none_added hL (by unfold FitsS; trivial) rfl
  | _, _, _, _, _, .again _ _ => fun hL => none_added hL (by unfold FitsS; trivial) rfl
  | _, _, _, _, _, .inside _ a => fun hL => by
    obtain ⟨E, h⟩ := a.fits hL
    rw [List.append_nil]
    exact ⟨fitsL_scope h (fun _ h => h) (fun _ h => h) (fitsL_ends h), hL⟩
  | _, _, _, _, _, .call _ _ c h s => fun hL =>
    none_added hL (call_fits hk hL c s (fun _ h => nomatch h) (fun _ h => nomatch h) (h.fits hL)) rfl
  | _, _, _, _, _, .set _ _ a _ _ _ _ => fun hL => none_added hL (by unfold FitsS; exact (changed_here hk a).1) rfl
  | _, _, _, _, _, .compound _ _ a _ _ _ => fun hL => none_added hL (by unfold FitsS; exact (changed_here hk a).1) rfl
  | _, _, _, _, _, .setCall _ _ a _ _ c h s => fun hL =>
    none_added hL (call_fits hk hL c s (fun s h => List.mem_singleton.mp h ▸ changed_here hk a) (fun _ h => nomatch h) (h.fits hL)) rfl
termination_by structural _ _ _ _ _ h => h
theorem _root_.Grammar.IfAt.fits : ∀ {L i s j}, IfAt D L i s j → InTokens L → FitsS key (textsOf key L) s ∧ s.binds = none
  | _, _, _, _, .when _ a _, hL => ⟨by unfold FitsS; exact a.fits hL, rfl⟩
  | _, _, _, _, .choose _ a _ _ b, hL => ⟨by unfold FitsS; exact ⟨a.fits hL, b.fits hL⟩, rfl⟩
  | _, _, _, _, .chain _ a _ _ b, hL => ⟨by
      unfold FitsS; exact ⟨a.fits hL, fitsB_of (fitsL_one (M := []) (b.fits hL).1 (by rw [(b.fits hL).2]; rfl))⟩, rfl⟩
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.HandlerAt.fits : ∀ {L f i h j}, HandlerAt D L f i h j → InTokens L → FitsH key (textsOf key L) h
  | _, _, _, _, _, .none _ _, _ => by unfold FitsH; trivial
  | _, _, _, _, _, .pass _ _ _, _ => by unfold FitsH; trivial
  | _, _, _, _, _, .other _ _ _ a b e f, hL => by
    unfold FitsH; rw [← texts_news, ← texts_append]
    exact ⟨binder_new hk hL (catch_token a) f, e, b.fits (tokens_more hL (catch_token a))⟩
termination_by structural _ _ _ _ _ h => h
theorem _root_.Grammar.BodyAt.fits : ∀ {L i b j}, BodyAt D L i b j → InTokens L → FitsB key (textsOf key L) b
  | _, _, _, _, .block _ a, hL => a.fits hL
  | _, _, _, _, .one _ a, hL => by unfold FitsB; exact ⟨_, (a.fits hL).1⟩
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.BlockAt.fits : ∀ {L i b j}, BlockAt D L i b j → InTokens L → FitsB key (textsOf key L) b
  | _, _, _, _, .of a, hL => by unfold FitsB; exact a.fits hL
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.InsideAt.fits : ∀ {L i ss j}, InsideAt D L i ss j → InTokens L → ∃ E, FitsL key (textsOf key L) (textsOf key L) ss E
  | _, _, _, _, .of _ a, hL => a.fits hL
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.LinesAt.fits : ∀ {L i ss j}, LinesAt D L i ss j → InTokens L → ∃ E, FitsL key (textsOf key L) (textsOf key L) ss E
  | _, _, _, _, .done _, _ => ⟨_, by unfold FitsL; exact ⟨fun _ h => h, fun _ h => h⟩⟩
  | _, _, _, _, .more _ a b, hL => by
    obtain ⟨h1, h2⟩ := a.fits hL
    obtain ⟨E, h3⟩ := b.fits h2
    exact ⟨E, fitsL_append h1 (fitsL_scope h3 (fitsL_ends h1) (fun _ h => fitsL_ends h3 (fitsL_ends h1 h)) fun _ h => h)⟩
termination_by structural _ _ _ _ h => h
end

omit hk in
theorem params_texts : ∀ {L i ps M j}, ParamsAt D L i ps M j → textsOf key M = (ps.map fun p => key p.name) ∧ InTokens M
  | _, _, _, _, _, .done _ => ⟨rfl, fun _ h => nomatch h⟩
  | _, _, _, _, _, .more a _ _ _ _ _ b => by
    obtain ⟨h1, h2⟩ := params_texts b
    refine ⟨?_, fun x hx => ?_⟩
    · unfold textsOf at h1 ⊢; rw [List.map_cons, List.map_cons, h1]
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact name_small a
      · exact h2 x hx

/-- A function that was read. -/
theorem function_fits {i c : Int} {f : Function} (h : FunctionAt D i c f) : FitsF key f := by
  obtain ⟨-, -, -, h1, -, -, -, -, h2⟩ := h
  obtain ⟨h3, h4⟩ := params_texts (key := key) h1
  have := h2.fits hk h4
  rw [h3] at this; exact this
end
end Same
