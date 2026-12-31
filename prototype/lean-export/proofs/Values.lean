import Claim
import Prog.lower.values
/-! # Expressions and places become what `Lower` says -/
open Gab' Spec Source

abbrev Self := Prog.«lower.names».Self_

def Prog.«lower.names».Self_.me (M : Self) : Lower.Me := { item := M.item, circle := M.circle, fails := M.fails }

theorem global_adds (D : Desk) (item row : Int) (o : Wds) (h : Good o) :
    Adds o (Lower.global D item row).words (Prog.«lower.names».global D item row o) := by
  unfold Prog.«lower.names».global
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · intro _ h; cases h
  node on Since.start h with n q hn s0
  build leaf_adds q _ _ on s0 with x q1 s1
  build close_adds _ _ hn s1 on Since.start h with x q2 s2
  intro _ h; cases h; exact s2

theorem member_eq (D : Desk) (M : Self) (f : Int) : Prog.«lower.values».is_member D M f = Lower.isMember D M.me f := by
  unfold Prog.«lower.values».is_member Lower.isMember Prog.«lower.names».Self_.me
  refine body_of (Q := fun y => y = _) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun h => (decide_eq_false fun g => ?_).symm, fun h => ?_⟩
  · rcases h with h | h | h
    · exact h g.1
    · exact Int.not_le.mpr g.2.1.1 h
    · exact Int.not_le.mpr g.2.1.2 h
  rw [not_or, not_or, Decidable.not_not] at h
  rw [wp_ite]; refine ⟨fun h1 => (decide_eq_false fun g => ?_).symm, fun h1 => ?_⟩
  · exact Int.not_le.mpr g.2.2.1 h1
  exact decide_eq_decide.mpr ⟨fun g => ⟨h.1, ⟨Int.not_le.mp h.2.1, Int.not_le.mp h.2.2⟩, Int.not_le.mp h1, g.1, g.2.1, g.2.2⟩, fun g => g.2.2.2⟩

abbrev AtK := Desk → Self → Wds → Int → Wds → Int → Except Trouble Unit × Wds
abbrev FromTo := Desk → Self → Wds → Int → Int → Wds → Int → Except Trouble Unit × Wds

/-- What the eight functions owe that call each other, for the trees that they find. -/
structure ValuesOwe (D : Desk) (M : Self) (F : FromTo × FromTo × AtK × AtK × AtK × FromTo × AtK × FromTo) :
    Prop where
  values : ∀ s o i e deep (es : List Expr), Good s → Good o → At s.all i (forest (es.map Expr.tree)) →
    i + (forest (es.map Expr.tree)).len = e → Adds o (forest (Lower.values D M.me es)) (F.1 D M s i e o deep)
  fields : ∀ s o i e deep (fs : List Field), Good s → Good o → At s.all i (forest (fs.map Field.tree)) →
    i + (forest (fs.map Field.tree)).len = e → Adds o (forest (Lower.fields D M.me fs)) (F.2.1 D M s i e o deep)
  value : ∀ s o k deep (e : Expr), Good s → Good o → At s.all k e.tree.words →
    Adds o (Lower.value D M.me e).words (F.2.2.1 D M s k o deep)
  call : ∀ s o k deep f args, Good s → Good o → At s.all k (callTree f args).words →
    Adds o (Lower.called D M.me f args).words (F.2.2.2.1 D M s k o deep)
  plain : ∀ s o k deep (e : Expr), Good s → Good o → At s.all k e.tree.words →
    Adds o (Lower.plain D M.me e).words (F.2.2.2.2.1 D M s k o deep)
  place : ∀ s o k e deep g x (a b : List Step), Good s → Good o → At s.all k (Place.of g x (a ++ b)).tree.words →
    k + 6 + (forest (a.map Step.tree)).len = e →
      Adds o (Lower.place D M.me (.of g x a)).words (F.2.2.2.2.2.1 D M s k e o deep)
  part : ∀ s o k deep (p : Part), Good s → Good o → At s.all k p.tree.words →
    Adds o (Lower.part D M.me p).words (F.2.2.2.2.2.2.1 D M s k o deep)
  parts : ∀ s o k row deep (ps : List Part), Good s → Good o → At s.all k (Expr.of ps).tree.words →
    Adds o (Tree.node row 0 (Lower.parts D M.me ps)).words (F.2.2.2.2.2.2.2 D M s k row o deep)

theorem codes_adds (s o : Wds) (i e : Int) (cs : List Int) (hs : Good s) (ho : Good o)
    (h : At s.all i (forest (cs.map (Source.leaf Prog.source.CODE)))) (he : i + (forest (cs.map (Source.leaf Prog.source.CODE))).len = e) :
    Adds o (forest (cs.map (Source.leaf Prog.pattern.DECIMAL))) (Prog.«lower.values».codes s i e o) := by
  unfold Prog.«lower.values».codes
  refine body_of ?_
  tidy
  refine kids_loop (low := fun c => (Source.leaf Prog.pattern.DECIMAL c).words) o ho cs i h he ?_ ?_
  · intro c o i ho h he
    obtain ⟨-, h2, -, -, -⟩ := node_at hs h
    have h4 : (Source.leaf Prog.source.CODE c).words.len = 3 := rfl
    tidy
    rw [h2]
    build leaf_adds o _ c on Since.start ho with x q1 s1
    rw [ite_eq_right (by omega)]
    tidy
    exact ⟨s1, by omega⟩
  · intro q hq _ h; cases h
    rw [forest_flat] at hq; exact hq

theorem values_owe (D : Desk) (M : Self) (m : Nat) : ValuesOwe D M (Prog.«lower.values».values.tie' m) := by
  induction m with
  | zero => constructor <;> intros <;> (intro _ h; cases h)
  | succ m ih =>
    unfold Prog.«lower.values».values.tie'
    generalize Prog.«lower.values».values.tie' m = F at ih ⊢
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := F
    obtain ⟨hvalues, hfields, hvalue, hcall, hplain, hplace, hpart, hparts⟩ := ih
    dsimp only at hvalues hfields hvalue hcall hplain hplace hpart hparts
    constructor <;> dsimp only
    case values =>
      intro s o i e deep es hs ho h he
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      refine kids_loop (low := fun c => (Lower.value D M.me c).words) o ho es i h he ?_ ?_
      · intro c o i ho h he
        obtain ⟨h2, h3, -⟩ := past_at hs h
        tidy
        build hvalue s o i (deep - 1) c hs ho h on Since.start ho with x q1 s1
        rw [h2, ite_eq_right (by omega)]
        exact ⟨s1, rfl⟩
      · intro q hq _ h; cases h
        rw [forest_flat, ← values_map] at hq; exact hq
    case fields =>
      intro s o i e deep fs hs ho h he
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      refine kids_loop (low := fun c => (Lower.field D M.me c).words) o ho fs i h he ?_ ?_
      · rintro ⟨f, x⟩ o i ho h he
        obtain ⟨h2, h3, h4⟩ := past_at hs h
        obtain ⟨-, h5, -, -, h6⟩ := node_at (ks := [x.tree]) hs h
        tidy
        rw [ite_eq_right (by omega)]
        node on Since.start ho with n q hn s0
        build hvalue s q (i + 3) (deep - 1) x hs s0.1 (by rwa [forest_one] at h6) on s0 with x' q1 s1
        rw [h5]
        build close_adds _ f hn s1 on Since.start ho with x' q2 s2
        rw [h2, ite_eq_right (by omega)]
        refine ⟨?_, rfl⟩
        simpa only [Lower.field, Tree.words, forest, List.append_nil, List.nil_append] using s2
      · intro q hq _ h; cases h
        rw [forest_flat, ← fields_map] at hq; exact hq
    case plain =>
      rintro s o k deep ⟨ps⟩ hs ho h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      build hparts s o k _ (deep - 1) ps hs ho h on Since.start ho with x q1 s1
      intro _ h; cases h; exact s1
    case parts =>
      intro s o k row deep ps hs ho h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      obtain ⟨-, -, h2, -, h3⟩ := node_at (ks := partTrees ps) hs h
      rw [words_len, partTrees_map] at h2
      rw [partTrees_map] at h3
      node on Since.start ho with n q hn s0
      rw [h2]
      refine kids_loop (low := fun c => (Lower.part D M.me c).words) q s0.1 ps (k + 3) h3 (by omega) ?_ ?_
      · intro c o i ho h he
        obtain ⟨h2, h3, -⟩ := past_at hs h
        tidy
        build hpart s o i (deep - 1) c hs ho h on Since.start ho with x q1 s1
        rw [h2, ite_eq_right (by omega)]
        exact ⟨s1, rfl⟩
      · intro q' s1
        rw [forest_flat, ← parts_map] at s1
        build close_adds row 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; exact s2
    case value =>
      rintro s o k deep ⟨ps⟩ hs ho h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      have hc := claim_ok s hs (.of ps) k Prog.tree.DEEPEST h
      rcases hr : Prog.source.is_claim s k Prog.tree.DEEPEST with e' | v
      · intro _ h; cases h
      have hv := hc v hr
      subst hv
      tidy
      unfold Lower.value
      rw [wp_ite]
      refine ⟨fun hc => ?_, fun hc => ?_⟩
      · build hparts s o k _ (deep - 1) ps hs ho h on Since.start ho with x q1 s1
        rw [ite_eq_left hc]; intro _ h; cases h; exact s1
      · build hparts s o k _ (deep - 1) ps hs ho h on Since.start ho with x q1 s1
        rw [ite_eq_right hc]; intro _ h; cases h; exact s1
    case call =>
      rintro s o k deep f args hs ho h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      obtain ⟨-, h1, h2, -, h3⟩ := node_at (ks := args.map Arg.tree) hs h
      rw [words_len] at h2
      tidy
      rw [h1, wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      node on Since.start ho with n q hn s0
      refine wp_join (P := fun q1 => Since q (Lower.callee D M.me f).words q1) ?_ fun q1 s1 => ?_
      · unfold Lower.callee
        rw [member_eq, wp_ite]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · build leaf_adds q _ _ on s0 with x q1 s1
          rw [ite_eq_left h]; exact s1
        · build global_adds D f _ q on s0 with x q1 s1
          rw [ite_eq_right h]; exact s1
      rw [h2]
      tidy
      refine kids_loop (low := fun c => (Lower.argument D M.me c).words) q1 s1.1 args (k + 3) h3 (by omega) ?_ ?_
      · intro c o i ho h he
        obtain ⟨h2, h3, h4⟩ := past_at hs h
        tidy
        rw [ite_eq_right (by omega)]
        tidy
        refine wp_join (P := fun q1 => Since o (Lower.argument D M.me c).words q1) ?_ fun q1 s1 => ?_
        · rw [wp_ite]
          cases c with
          | lent p =>
            obtain ⟨h5, -, h6, -, h7⟩ := node_at (ks := [p.tree]) hs h
            rw [h5]
            refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
            node on Since.start ho with n q hn s0
            obtain ⟨x, ws⟩ := p
            unfold Spot.tree Spot.place at h6 h7
            dsimp only at h6 h7
            generalize hss : ws.map Way.step = ss at h6 h7
            rw [forest_one] at h7
            have h8 : (Place.of false x ss).tree.words.len = 3 + (3 + (forest (ss.map Step.tree)).len) := by
              unfold Place.tree; rw [words_len, forest_cons, len_append, stepTrees_map]; rfl
            build hplace s q (i + 3) (Prog.tree.past s i) (deep - 1) false x ss [] hs s0.1
              (by rw [List.append_nil]; exact h7)
              (by rw [h6, words_len, forest_one, h8]; omega) on s0 with x' q1 s1
            build close_adds _ 0 hn s1 on Since.start ho with x' q2 s2
            simpa only [Lower.argument, Spot.place, hss, Tree.words, forest, List.append_nil, List.nil_append] using s2
          | value e =>
            obtain ⟨ps⟩ := e
            obtain ⟨h5, -, h6, -, h7⟩ := node_at (ks := partTrees ps) hs h
            rw [h5]
            refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            build hvalue s o i (deep - 1) (.of ps) hs ho h on Since.start ho with x q1 s1
            exact s1
        · tidy
          rw [h2, ite_eq_right (by omega)]
          exact ⟨s1, rfl⟩
      · intro q' s2
        rw [forest_flat] at s2
        tidy
        build close_adds _ 0 hn (s1.trans s2) on Since.start ho with x q3 s3
        intro _ h; cases h; exact s3
    case place =>
      intro s o k e deep g x a b hs ho h he
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      unfold Place.tree at h
      obtain ⟨-, -, -, -, h3⟩ := node_at hs h
      rw [forest_cons] at h3
      obtain ⟨h4, h5, -, -, -⟩ := node_at hs h3.left
      have h6 := h3.right
      rw [stepTrees_map, List.map_append, forest_append] at h6
      node on Since.start ho with n q hn s0
      refine wp_join (P := fun q1 => Since q (Lower.root D g x).words q1) ?_ fun q1 s1 => ?_
      · rw [h4, h5, wp_ite]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases g with
          | false => exact absurd h (by decide)
          | true => build global_adds D x _ q on s0 with x q1 s1; exact s1
        · cases g with
          | true => exact absurd rfl h
          | false => build leaf_adds q _ x on s0 with x q1 s1; exact s1
      tidy
      refine kids_loop (low := fun c => (Lower.step D M.me c).words) q1 s1.1 a (k + 6)
        (by have := h6.left; rwa [show k + 3 + (Source.leaf _ x).words.len = k + 6 by
          show k + 3 + 3 = _; omega] at this) he ?_ ?_
      · intro c o i ho h he
        obtain ⟨h2, h3, h4⟩ := past_at hs h
        tidy
        rw [ite_eq_right (by omega)]
        tidy
        refine wp_join (P := fun q1 => Since o (Lower.step D M.me c).words q1) ?_ fun q1 s1 => ?_
        · cases c with
          | field f =>
            obtain ⟨h5, h6, -⟩ := node_at hs h
            rw [h5, ite_eq_left rfl, h6]
            build leaf_adds o _ f on Since.start ho with x q1 s1
            exact s1
          | index e =>
            obtain ⟨h5, -, -, -, h6⟩ := node_at (ks := [e.tree]) hs h
            rw [forest_one] at h6
            rw [h5, ite_eq_right (by decide)]
            node on Since.start ho with n q hn s0
            build hplain s q (i + 3) (deep - 1) e hs s0.1 h6 on s0 with x q1 s1
            rw [ite_eq_right (by decide)]
            build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
            unfold Lower.step; unfold Tree.words; rw [forest_one]; exact s2
          | range e1 e2 =>
            obtain ⟨h5, -, -, -, h6⟩ := node_at (ks := [e1.tree, e2.tree]) hs h
            rw [forest_cons, forest_one] at h6
            rw [h5, ite_eq_right (by decide)]
            node on Since.start ho with n q hn s0
            build hplain s q (i + 3) (deep - 1) e1 hs s0.1 h6.left on s0 with x q1 s1
            rw [ite_eq_left trivial, (past_at hs h6.left).1]
            build hplain s q1 _ (deep - 1) e2 hs s1.1 h6.right on s1 with x q2 s2
            build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
            unfold Lower.step; unfold Tree.words; rw [forest_cons, forest_one]; exact s3
        · tidy
          rw [h2, ite_eq_right (by omega)]
          exact ⟨s1, rfl⟩
      · intro q' s2
        rw [forest_flat, ← steps_map] at s2
        tidy
        build close_adds _ 0 hn (s1.trans s2) on Since.start ho with x q3 s3
        intro _ h; cases h; exact s3
    case part =>
      intro s o k deep p hs ho h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      cases p with
      | sign c =>
        obtain ⟨h1, -⟩ := node_at hs h
        have h2 := c.isLt
        rw [h1, ite_eq_left ⟨by omega, by show Prog.source.PLUS + _ ≤ Prog.source.PLUS + 17; omega⟩]
        build leaf_adds o _ 0 on Since.start ho with x q1 s1
        intro _ h; cases h
        rw [show Prog.source.PLUS + ((c.val : Nat) : Int) - Prog.source.PLUS + Prog.pattern.PLUS = Prog.pattern.PLUS + (c.val : Nat) by
          omega] at s1
        exact s1
      | number t =>
        obtain ⟨h1, h2, -⟩ := node_at hs h
        rw [h1, h2]; this
        build leaf_adds o _ t on Since.start ho with x q1 s1
        intro _ h; cases h; exact s1
      | code c =>
        obtain ⟨h1, h2, -⟩ := node_at hs h
        rw [h1, h2]; this
        build leaf_adds o _ c on Since.start ho with x q1 s1
        intro _ h; cases h; exact s1
      | yes =>
        obtain ⟨h1, h2, -⟩ := node_at hs h
        rw [h1]; this
        build leaf_adds o _ 0 on Since.start ho with x q1 s1
        intro _ h; cases h; exact s1
      | no =>
        obtain ⟨h1, h2, -⟩ := node_at hs h
        rw [h1]; this
        build leaf_adds o _ 0 on Since.start ho with x q1 s1
        intro _ h; cases h; exact s1
      | place p =>
        obtain ⟨g, x, ss⟩ := p
        have h' := h
        unfold Part.tree Place.tree at h'
        obtain ⟨h1, -, h3, -⟩ := node_at hs h'
        rw [h1, h3]; this
        build hplace s o k _ (deep - 1) g x ss [] hs ho (by rw [List.append_nil]; exact h)
          (by rw [words_len, forest_cons, len_append, stepTrees_map, show (Source.leaf _ x).words.len = 3 from rfl]; omega)
          on Since.start ho with x' q1 s1
        intro _ h; cases h; exact s1
      | call f args =>
        have e : (Part.call f args).tree = callTree f (args.map .value) := by
          unfold Part.tree callTree; rw [exprTrees_map, List.map_map]; rfl
        have e' : Lower.part D M.me (.call f args) = Lower.called D M.me f (args.map .value) := by
          unfold Lower.part Lower.called; rw [values_map, List.map_map]; rfl
        rw [e] at h; rw [e']
        obtain ⟨h1, -⟩ := node_at (ks := (args.map .value).map Arg.tree) hs h
        rw [h1]; this
        build hcall s o k (deep - 1) f _ hs ho h on Since.start ho with x q1 s1
        intro _ h; cases h; exact s1
      | not p =>
        obtain ⟨h1, -, -, -, h2⟩ := node_at (ks := [p.tree]) hs h
        rw [forest_one] at h2
        rw [h1]; other
        node on Since.start ho with n q hn s0
        this
        build hpart s q (k + 3) (deep - 1) p hs s0.1 h2 on s0 with x q1 s1
        build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; unfold Lower.part; unfold Tree.words; rw [forest_one]; exact s2
      | group e =>
        obtain ⟨h1, -, -, -, h2⟩ := node_at (ks := [e.tree]) hs h
        rw [forest_one] at h2
        rw [h1]; other
        node on Since.start ho with n q hn s0
        this
        build hplain s q (k + 3) (deep - 1) e hs s0.1 h2 on s0 with x q1 s1
        build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; unfold Lower.part; unfold Tree.words; rw [forest_one]; exact s2
      | bytes cs =>
        obtain ⟨h1, -, h3, -, h2⟩ := node_at (ks := cs.map (Source.leaf Prog.source.CODE)) hs h
        rw [words_len] at h3
        rw [h1]; other
        node on Since.start ho with n q hn s0
        this
        build codes_adds s q (k + 3) _ cs hs s0.1 h2 (by omega) on s0 with x q1 s1
        build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; exact s2
      | made r fs =>
        obtain ⟨h1, h4, h3, -, h2⟩ := node_at (ks := fieldTrees fs) hs h
        rw [words_len, fieldTrees_map] at h3
        rw [fieldTrees_map] at h2
        rw [h1]; other
        node on Since.start ho with n q hn s0
        this
        node on s0 with n' q' hn' s0'
        build hfields s q' (k + 3) _ (deep - 1) fs hs s0'.1 h2 (by omega) on s0' with x q1 s1
        build close_adds _ 0 hn' s1 on s0 with x q2 s2
        rw [h4]
        build global_adds D r _ q2 on s2 with x q3 s3
        build close_adds _ 0 hn s3 on Since.start ho with x q4 s4
        intro _ h; cases h; unfold Lower.part; unfold Tree.words; rw [forest_cons, forest_one]; exact s4
      | array xs =>
        obtain ⟨h1, -, h3, -, h2⟩ := node_at (ks := exprTrees xs) hs h
        rw [words_len, exprTrees_map] at h3
        rw [exprTrees_map] at h2
        rw [h1]; other
        node on Since.start ho with n q hn s0
        other
        build hvalues s q (k + 3) _ (deep - 1) xs hs s0.1 h2 (by omega) on s0 with x q1 s1
        this
        build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; exact s2
      | repeated x' n' =>
        obtain ⟨h1, -, h3, -, h2⟩ := node_at (ks := [x', n'].map Expr.tree) hs h
        rw [words_len] at h3
        rw [h1]; other
        node on Since.start ho with n q hn s0
        other
        build hvalues s q (k + 3) _ (deep - 1) [x', n'] hs s0.1 h2 (by omega) on s0 with x q1 s1
        this
        build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; exact s2
      | case c xs =>
        obtain ⟨h1, h4, h3, -, h2⟩ := node_at (ks := exprTrees xs) hs h
        rw [words_len, exprTrees_map] at h3
        rw [exprTrees_map] at h2
        rw [h1]; other
        node on Since.start ho with n q hn s0
        other
        build hvalues s q (k + 3) _ (deep - 1) xs hs s0.1 h2 (by omega) on s0 with x q1 s1
        other
        rw [h4]
        build close_adds _ c hn s1 on Since.start ho with x q2 s2
        intro _ h; cases h; exact s2
