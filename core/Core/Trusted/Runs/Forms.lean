module

public import Core.Trusted.Runs.Shared
public import Core.Trusted.Decl.StepEffect
public import Core.Trusted.Decl.Text
public import Core.Trusted.Decl.TextWords
public import Core.Trusted.Decl.Form

/-
  The form skeleton of a program text, read by the trusted base. Every concept with a lifetime, an
  authority or a synchronisation is an instruction with its own reference step; the text names it by a word
  (`alloc`, `new`, `insert`, `free`, `remove`, `drop`, `grant`, `lock`, `send`, …). The trusted base reads every such
  word after the header as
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

/-- The effects a word of the text names: every word names its first effect only (a region, a table or an
    arena allocates, a lock is taken); the closing effect stands at its own closing word (`free`, `unlock`).
    A contract word names the check of its clause, and an order word the marks and requirements of its
    obligation, so a clause or obligation the text declares is checked where the text names it and nowhere
    else. -/
def effectsOfWord (w : List Char) : List Effect :=
  ([("alloc", [Effect.alloc]), ("new", [.alloc]), ("insert", [.alloc]), ("free", [.free]),
    ("remove", [.free]), ("drop", [.free]), ("delete", [.free]), ("reset", [.free]), ("region", [.alloc]), ("table",
      [.alloc]),
    ("arena", [.alloc]), ("grant", [.grant]), ("share", [.share]), ("quarantine", [.quarantine]),
    ("revoke", [.revoke]), ("protect", [.protect]), ("erase", [.erase]), ("persist", [.persist]),
    ("wrap", [.wrap]), ("encrypt", [.crypto]), ("decrypt", [.crypto]), ("sign", [.crypto]),
    ("verify", [.crypto]), ("spawn", [.spawn]), ("join", [.join]), ("lock", [.lock]),
    ("unlock", [.unlock]), ("send", [.send]), ("ask", [.ask]), ("enter", [.switchDomain]),
    ("clock", [.clock]), ("requires", [.clause]), ("ensures", [.clause]), ("maintains", [.clause]),
    ("invariant", [.clause]), ("check", [.clause]), ("order", [.mark]), ("advances", [.mark]),
    ("retires", [.require]), ("preempt", [.preempt]), ("allocS", [.alloc]), ("allocP", [.alloc]), ("mac", [.crypto]),
    ("crypto", [.crypto]), ("switchDomain", [.switchDomain]), ("mark", [.mark]), ("require", [.require]),
    ("assert", [.clause])] : List (String × List Effect)).foldl
    (fun acc p => if p.1.toList == w then p.2 else acc) []

/-- The sites of a program text: one per effect the head word of each program line names, outside comments
    and string literals, in order. Scoped words name their first effect only; the closing effect is sited
    at its own closing word (`unlock`, `free`, `require`). -/
def progLinesOf (text : String) : List (List Char) :=
  (splitCharsAll (· == '\n') (stripText 0 text.toList)).dropWhile headerLine

/-- The sites one program line contributes: the effects of its head word where the line elaborates to an
    instruction form, one site per effect; any other line names no effect. -/
def lineSites (line : List Char) : List (List Effect) :=
  match classifyLine line with
  | .atom _ =>
    match splitChars (fun ch => !isWordChar ch) line with
    | w :: _ => (effectsOfWord w).map fun e => [e]
    | [] => []
  | _ => []

def sitesOf (text : String) : List (List Effect) :=
  (progLinesOf text).flatMap lineSites

/-- The site of a program line: the index of its first site in `sitesOf`, where the line has one —
    the site map the trusted elaboration reads (raw line `pc`, header lines counted, header lines and
    effect-free lines map to no site). -/
def siteOfText (text : String) (pc : Nat) : Option Nat :=
  let lines := progLinesOf text
  let headerLen := (splitCharsAll (· == '\n') (stripText 0 text.toList)).length - lines.length
  if pc < headerLen then none
  else match lines[pc - headerLen]? with
    | some line => if (lineSites line).isEmpty then none
      else some (((lines.take (pc - headerLen)).flatMap lineSites).length)
    | none => none

/-- The site of the effect the instruction at address `pc` performs: the site of the line whose instruction
    form it is. -/
def siteOfAddr (text : String) (pc : Nat) : Option Nat := (lineOfAddr text pc).bind (siteOfText text)

/-- The state before step `k` of a trace from `u₀`; past its end, its last state. -/
def preState (u₀ : CSys) (tr : List (Option CEv × CSys)) (k : Nat) : CSys :=
  match k with
  | 0 => u₀
  | k + 1 => ((tr[k]?).map Prod.snd).getD (((tr.getLast?).map Prod.snd).getD u₀)

/-- Site `s` is acted on in some run from `u₀`, by a context that runs no device: it is no dead code. -/
def SiteReached (step : CSys → Option CEv → CSys → Prop) (u₀ : CSys) (siteOf : Nat → Option Nat)
    (isDevice : Ctx → Bool) (s : Nat) : Prop :=
  ∃ tr k c r v d cell w rd, Trace step u₀ tr ∧ (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) ∧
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
  ∀ tr, Trace step u₀ tr → ∀ k c r v d cell w rd, (tr[k]?).map Prod.fst = some (some (.act c r v d cell w rd)) →
    isDevice c = false →
    (∀ ef, r.bind Step.effect = some ef → ∃ s es, siteOf ((preState u₀ tr k).ctl c).pc = some s ∧
      sites[s]? = some es ∧ ef ∈ es) ∧
    (∀ s es, siteOf ((preState u₀ tr k).ctl c).pc = some s → sites[s]? = some es →
      ∃ ef, r.bind Step.effect = some ef ∧ ef ∈ es)

end Gabbro.Core.Ref
