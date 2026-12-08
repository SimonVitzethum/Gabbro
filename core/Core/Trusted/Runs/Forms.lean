module

public import Core.Trusted.Runs.Shared
public import Core.Trusted.Decl.Text

/-
  The form skeleton of a program text, read by the trusted base. Every concept with a lifetime, an
  authority or a synchronisation is an instruction with its own reference step; the text names it by a word
  (`alloc`, `new`, `insert`, `free`, `remove`, `drop`, `grant`, `lock`, `send`, …). The trusted base reads every such word after the header as
  a site of its effects, and the model maps each site to the code addresses that perform them. The goal then
  asks that every step with such an effect comes from an address mapped to a site of that effect, and that
  every mapped address performs an effect of its site: no effect can appear that the text does not name.
  An allocator, a lock or a channel a program builds from plain words performs no effect step at all, so it
  is no site: what it does is the program's own logic, and its memory, races and locks are judged as plain
  accesses.
  A site word inside a literal or a comment is no site (`stripText` removes literals and comments first).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The classes of effects that the text names. -/
inductive Effect where
  | alloc | free | grant | share | quarantine | revoke | protect | erase | persist | wrap | crypto
  | spawn | join | lock | unlock | send | ask | switchDomain | clock
  /-- A declared clause is checked. -/
  | clause
  /-- A point of an order obligation is marked, or required. -/
  | mark | require
  /-- A context is forced out. -/
  | preempt
  deriving DecidableEq

/-- The effect class of a reference step, if it has one. -/
def Step.effect : Step → Option Effect
  | .alloc .. => some .alloc
  | .free .. => some .free
  | .grant .. => some .grant
  | .share .. => some .share
  | .quarantine .. => some .quarantine
  | .revoke .. => some .revoke
  | .protect .. => some .protect
  | .erase .. => some .erase
  | .persist .. => some .persist
  | .wrap .. => some .wrap
  | .crypto .. => some .crypto
  | .spawn .. => some .spawn
  | .join .. => some .join
  | .lockAcquire .. => some .lock
  | .lockWait .. => some .lock
  | .lockRelease .. => some .unlock
  | .send .. => some .send
  | .ask .. => some .ask
  | .switchDomain .. => some .switchDomain
  | .clockRead .. => some .clock
  | .clause .. => some .clause
  | .mark .. => some .mark
  | .require .. => some .require
  | .preempt .. => some .preempt
  | _ => none

/-- The effects a word of the text names: a form of one effect, or a scoped form that allocates and frees
    (a region, a table, an arena) or takes and releases (a lock); a contract word names the check of its clause,
    and an order word the marks and requirements of its obligation, so a clause or obligation the text declares
    is checked where the text names it and nowhere else. -/
def effectsOfWord (w : List Char) : List Effect :=
  ([("alloc", [Effect.alloc]), ("new", [.alloc]), ("insert", [.alloc]), ("free", [.free]),
    ("remove", [.free]), ("drop", [.free]), ("delete", [.free]), ("reset", [.free]), ("region", [.alloc, .free]), ("table", [.alloc, .free]),
    ("arena", [.alloc, .free]), ("grant", [.grant]), ("share", [.share]), ("quarantine", [.quarantine]),
    ("revoke", [.revoke]), ("protect", [.protect]), ("erase", [.erase]), ("persist", [.persist]),
    ("wrap", [.wrap]), ("encrypt", [.crypto]), ("decrypt", [.crypto]), ("sign", [.crypto]),
    ("verify", [.crypto]), ("spawn", [.spawn]), ("join", [.join]), ("lock", [.lock, .unlock]),
    ("unlock", [.unlock]), ("send", [.send]), ("ask", [.ask]), ("enter", [.switchDomain]),
    ("clock", [.clock]), ("requires", [.clause]), ("ensures", [.clause]), ("maintains", [.clause]),
    ("invariant", [.clause]), ("check", [.clause]), ("order", [.mark, .require]), ("advances", [.mark]),
    ("retires", [.require]), ("preempt", [.preempt])] : List (String × List Effect)).foldl
    (fun acc p => if p.1.toList == w then p.2 else acc) []

/-- The text without its comments, its character literals and the contents of its string literals, read in
    mode `m` (`0` code, `1` a line comment `//` up to its newline, `2` a string literal with its `\"` escapes, `k + 3` a block comment
    `/* … */` nested `k + 1` deep): each becomes a space, so no word in a comment or a string is a site. -/
def stripText : Nat → List Char → List Char
  | _, [] => []
  | 0, '/' :: '/' :: r => ' ' :: stripText 1 r
  | 0, '/' :: '*' :: r => ' ' :: stripText 3 r
  | 0, '\'' :: '\\' :: _ :: '\'' :: r => ' ' :: stripText 0 r
  | 0, '\'' :: _ :: '\'' :: r => ' ' :: stripText 0 r
  | 0, '"' :: r => ' ' :: stripText 2 r
  | 0, c :: r => c :: stripText 0 r
  | 1, '\n' :: r => '\n' :: stripText 0 r
  | 1, _ :: r => stripText 1 r
  | 2, '\\' :: _ :: r => stripText 2 r
  | 2, '"' :: r => ' ' :: stripText 0 r
  | 2, _ :: r => stripText 2 r
  | n + 3, '*' :: '/' :: r => ' ' :: stripText (if n = 0 then 0 else n + 2) r
  | n + 3, '/' :: '*' :: r => stripText (n + 4) r
  | n + 3, '\n' :: r => '\n' :: stripText (n + 3) r
  | n + 3, _ :: r => stripText (n + 3) r

/-- The sites of a program text: one per effect each word after the header names, outside comments and string
    literals, in order (a scoped form such as `lock` names two effects, each one site at its own address). -/
def sitesOf (text : String) : List (List Effect) :=
  ((splitChars (· == '\n') (stripText 0 text.toList)).dropWhile headerLine).flatMap fun line =>
    (splitChars (fun ch => !(ch.isAlphanum || ch == '_' || 127 < ch.toNat)) line).flatMap fun w => (effectsOfWord w).map fun e => [e]

/-- The state before step `k` of a trace from `u₀`. -/
def preState (u₀ : CSys) (tr : List (Option CEv × CSys)) (k : Nat) : CSys :=
  match k with
  | 0 => u₀
  | k + 1 => ((tr[k]?).map Prod.snd).getD u₀

/-- Site `s` is acted on in some run from `u₀`, by a context that runs no device: it is no dead code. -/
def SiteReached (step : CSys → Option CEv → CSys → Prop) (u₀ : CSys) (siteOf : Nat → Option Nat)
    (isDevice : Ctx → Bool) (s : Nat) : Prop :=
  ∃ tr k c r v d cell w, Trace step u₀ tr ∧ (tr[k]?).map Prod.fst = some (some (.act c r v d cell w)) ∧
    isDevice c = false ∧ siteOf ((preState u₀ tr k).ctl c).pc = some s

/-- The effects of a run follow the sites of the text: every site is mapped to an address, and to one only (an
    effect the text names once is one instruction of the code, never copied elsewhere), and on every run
    from `u₀`, every step of a context that runs no device (`isDevice`), wherever its code lies, that has an
    effect comes from an address mapped to a site naming that effect, and every step at a mapped address has
    an effect its site names. -/
def EffectsFaithful (step : CSys → Option CEv → CSys → Prop) (u₀ : CSys) (sites : List (List Effect))
    (siteOf : Nat → Option Nat) (isDevice : Ctx → Bool) : Prop :=
  (∀ s, s < sites.length → ∃ pc, siteOf pc = some s) ∧
  (∀ pc pc' s, siteOf pc = some s → siteOf pc' = some s → pc = pc') ∧
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w)) →
    isDevice c = false →
    (∀ ef, r.bind Step.effect = some ef → ∃ s es, siteOf ((preState u₀ tr k).ctl c).pc = some s ∧
      sites[s]? = some es ∧ ef ∈ es) ∧
    (∀ s es, siteOf ((preState u₀ tr k).ctl c).pc = some s → sites[s]? = some es →
      ∃ ef, r.bind Step.effect = some ef ∧ ef ∈ es)

end Gabbro.Core.Ref
