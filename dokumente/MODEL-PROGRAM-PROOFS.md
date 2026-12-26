# MODEL-PROGRAM-PROOFS: proofs about programs

This is section 8.8 of [PERFECT-MODEL.md](PERFECT-MODEL.md), binding like it, and stands apart because it is read by
those who prove something about one program in Lean. Sections named with § are sections of that file.

The checker decides clauses. What is more than a clause (a kernel gives no right without a login, a compiler computes
`translate`, a checker accepts only what is true) is stated and proved in Lean about the program itself. A user program
never needs such a proof to be accepted, and `GabbroGoal` never has one as a premise; the bootstrap needs those of steps
T3, K and E3. Every proof depends on the same three axioms. This section adds no rule about machines, memory, crashes,
faults or devices: they are those of tier 1 and of §2 and §3, and where a proof needs one it uses the definition
itself.

1. **The statement.** A *program theorem* says `Phi p` of a core text `p`, the constant `lower P` of the exported forms
   `P`. `Phi` is about all runs of machine A over `p`, about all executions of machine B, or, for a bootstrap image,
   about all runs of S, for the `M₀` of `GabbroGoal`. A claim about S follows from the claim about A by the theorem of
   `translate` for the target (§8.7 item 6) and speaks of what that theorem relates: exchanges with the outside,
   marks, starts and ends of contexts, not registers or places. For an image of the end compiler the claim about A is
   enough where the text is `ScOnly` and reads no clock or has one thread; else the claim about B is transferred (§8.4
   line 12). It is written in the words of tier 1 and of definitions given beside it; none of these names the program,
   and forms, `Denote`, views and exported definitions do not occur. A claim for A and for B is proved for each by
   itself, and its definitions are proved to agree on what the coupling of the goal relates.
2. **The premises.** They are the gates of a leg of the goal, by their names there, with the hardware, the start, the
   outside and every fault they leave open quantified as that leg quantifies them. A gate that the leg does not have is
   not allowed, with one exception: `Genuine` for modules loaded at run time. Any other condition stands inside `Phi`.
   That the checker accepts `p` is such a gate; the kernel never evaluates it for a program.
3. **Not empty.** Beside every program theorem stand `NAME_erfuellbar`, runs of `p` under exactly its premises in which
   what `Phi` allows and what it guards against being done wrongly are both tried (a login that succeeds and one that
   fails); and `NAME_refutable`, another text `p'`, the program with one named change, accepted and with the same
   premises, for which `¬ Phi p'` is proved. All of them have acceptance as a premise; the acceptance of the proof (item
   5) runs the checker on `p` and on `p'` and is red unless both are accepted. What a clause can say is a clause and
   needs no program theorem.
4. **Trust.** Trusted for a program theorem are its statement with the definitions beside it, tier 1 and the Lean
   kernel. `Denote`, the views, their laws, the translation of clauses and the exporter do not occur in the statement,
   and `lower` only inside the constant `p`, which item 5 ties to what was compiled; so an error in them can only stop
   the proof. A *library theorem* speaks of a function through its view (item 7); there `Denote` and the view are read
   and trusted too, and its statement shows it by naming them.
5. **The link to the shipped file.** Lean proves something about `p`. That the shipped sources give this `p` is
   computed: the acceptance runs the deterministic exporter on them, for the configuration, the target and the generic
   instances of the image, and is red unless it gets the imported file byte for byte, the axioms are the three, and the
   compiler compiled the same `p`. It runs the guards of `core/` on every file of the proof, and prints beside the
   theorem its statement with all definitions, its gates, the rows of the text and its axioms. Until the parser is
   proved to agree with the parse relation of §2, and the checker and the compiler are proved, the acceptance
   says "about the exported program" and names what is still trusted. **The exporter is a Gabbro program.** It is part
   of C1 and of the end compiler and uses their parser and their `lower`; steps T3 and E3 prove that for sources which
   the parse relation of §2 relates to forms `P` it writes the text of `lower P`. Only the first export of C1
   comes from another program, which is not trusted: the bytes of C1 are `translate` of the text Lean has checked, and
   C1, run on its own sources, must write that same file byte for byte, or the bootstrap stops. After that no exporter
   but the one in Gabbro is used.
6. **`Denote`.** The meaning of a form stays its core text. `Denote` in `core/Core/Lang/` is a relation between a start,
   a list of exchanges, a number of core instructions and an outcome, generic, by recursion on the form, and proved to
   follow from the core text. What the program does not choose is an exchange or a free result, the callee of a function
   value included; where the gates leave faults of memory or processor open, so is a value or a place that a fault
   changed. Every way a run can go on or end is an outcome, being watched only up to some point included. Generic
   theorems connect it with the machines, in both directions and for A and B each by itself:
   - *Every run is described.* What a context does between two crashes is a run of `Denote` of its body or the beginning
     of one, from the durable words at that start (`denote_soundA`, `denote_soundB`). This carries what holds of every
     run and each of its beginnings.
   - *Described runs exist.* A run of `Denote` of one context whose exchanges and free results the outside, the host and
     the hardware may give is the run of that context in a run of A and in an execution of B. For several contexts the
     runs must fit together (what one reads another wrote, locks and starts in one order), which is a hypothesis of the
     theorem. This gives the runs of item 3. Progress, comparisons of two runs, probabilities and times come from the
     legs of the goal.
7. **The function view.** Where the checker shows that a function ends and `Denote` has neither an exchange nor a free
   result, there is exactly one outcome that is not cut short for every start that satisfies `requires`, and the
   function is a Lean function there. The exporter writes a plain definition of it with the equation to `Denote`: its
   parameters and locals are variables of Lean, so a proof about it knows no names and no table of values. Loops and
   recursion go by the measure of the clauses; what a loop keeps beyond its clauses is stated in the proof. With free
   results only it is a relation.
8. **Borrows in the view.** `&` is a value in, `&mut` a value in and a value out on every way back to the caller, `&out`
   the part that was written. A function that returns a `&mut` gives the part and `put`, which belongs to the call and
   places a changed part into the whole. Per form is proved, wherever the part is there (an index within the length, a
   place that is taken): putting back what was taken changes nothing; what was put is found; of two `put`s the last
   counts; `put`s into places that do not overlap can be exchanged and leave each other's part as it is; `put`s compose,
   for a borrow taken from a borrow, held in a record or in a variable that moves on; and reading and writing through
   the borrow is reading and writing the part. A type that is written through `&` (SYNTAX.md 7.3) has no function view.
9. **Clauses.** Each kind of clause has one proved translation: about values into a proposition about the view, about
   effects into one about the exchanges, about costs into one about the number of core instructions; a `decreases` gives
   the measure, a `from` the whole that `put` changes. What the checker decided, the inferred clauses included, is so
   available as a theorem with the premise that the checker accepts `p`.
10. **Cost.** Theorems about the machine are proved for every program that contains functions with given lemmas. The
    program is a balanced tree of functions, each a constant of its own that a proof uses without its value; that the
    program contains a function is shown along one path. The clauses and lemmas of a function stand in a file that says
    nothing of its body, and other proofs import only this one; none of them names a place in the code. After a change
    of a body that leaves its clauses as they are, only the proof of that body, the tree and the theorems about the
    whole program are checked again. The limits of `core/` for time, memory and file length hold for every file. The
    probe of each step measures at 10,000 and at 100,000 lines the whole check and the check after one changed body, and
    passes when the first grows in proportion and the second, without loading, only as fast as the tree and the
    statements about the whole program.
11. **Views beyond functions.** Contexts with locks and atomics, starts and crashes, hostile and loaded code, devices,
    lanes: each gets its view with its forms, and `Denote` the exchanges and outcomes these forms need. A view is proved
    to contain what every run of A under the gates of item 2 does, and what every execution of B does; a view that
    leaves one out has no such proof. For several contexts it is a relation on all of them together: what is read under
    a lock is what its last holder left, proved over A and over B from their legs about races and locks. A view is
    accepted with the probe that the table of steps names, and a probe about safety against an opponent takes the
    strongest one that the machine has.
