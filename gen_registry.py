import re
base='/home/simon/gabbro-fixes/core/Core/'
ast=open(base+'Trusted/Decl/Ast.lean').read()
# parse Stmt inductive fields
m=re.search(r'inductive Stmt where\n(.*?)\n\n', ast, re.S)
fields={}
order=[]
for line in m.group(1).splitlines():
    line=line.strip()
    if not line.startswith('|'): continue
    mm=re.match(r'\|\s*(\w+)\s*(.*)$', line)
    ctor=mm.group(1); rest=mm.group(2).strip()
    fl=[]
    for grp in re.findall(r'\(([^)]+)\)', rest):
        if ':' not in grp: continue
        names,typ=grp.rsplit(':',1)
        for a in names.split():
            fl.append((a,typ.strip()))
    # also bare type args like (auth : Option Operand) covered; simple cases like | stop handled
    fields[ctor]=fl; order.append(ctor)
print('ctors', len(order), order[:5])
# elaborateStmt RHS per ctor
elab={}
lines=ast.splitlines()
i=next(i for i,l in enumerate(lines) if l.startswith('def elaborateStmt'))
arm_re=re.compile(r'^  \| \.(\w+) ([^=]*)=>(.*)$')
cur=None
for l in lines[i:]:
    if l.startswith('end '): break
    mm=arm_re.match(l)
    if mm:
        cur=mm.group(1); elab[cur]=mm.group(3).strip()
    elif cur and l.startswith('    ') and not l.startswith('  |'):
        elab[cur]+=' '+l.strip()
    elif cur and l.startswith('  |'):
        cur=None
print('elab arms', len(elab))
# instance exprs
def extract(path, prefix):
    t=open(path).read()
    out={}
    for mm in re.finditer(r'theorem (stmtTextPrintable|stmtPrintable)_(\w+) : (?:StmtTextOk|StmtPrintable) (\()', t):
        start=mm.start(3)
        depth=0; j=start
        while True:
            ch=t[j]
            if ch=='(': depth+=1
            elif ch==')':
                depth-=1
                if depth==0: break
            j+=1
        out[mm.group(2)]=t[start:j+1]
    return out
txt_ok=extract(base+'Trusted/Proofs/Decl/TextInstances.lean','stmtTextPrintable')
printable=extract(base+'Trusted/Proofs/Decl/PrintTheorems.lean','stmtPrintable')
print('text instances', len(txt_ok), 'printable instances', len(printable))

def binders(fl):
    return ' '.join('{'+a+' : '+b+'}' for a,b in fl)
def expr(ctor, fl):
    names=[a for a,_ in fl]
    return '.'+ctor+(' '+' '.join(names) if names else '')
def prop_block(ctor):
    fl=fields[ctor]
    E=expr(ctor,fl)
    B=binders(fl)
    parseP = f"∀ {B}, StmtPrintable ({E}) → ParseStmt (printStmt ({E})) ({E})" if B else f"StmtPrintable ({E}) → ParseStmt (printStmt ({E})) ({E})"
    # ∀ with no binders degenerates; handle uniformly below in schema generation instead
    return None

out=[]
out.append('module\n')
out.append('public import Core.Trusted.Decl.PrintText\n')
out.append('public import Core.Trusted.Proofs.Decl.PrintTextTheorems\n')
out.append('public import Core.Trusted.Decl.Ast\n')
out.append('public import Core.Trusted.Proofs.Decl.TextInstances\n')
out.append('public import Core.Waechter.Registry\n')
out.append('@[expose] public section\n')
out.append('namespace Gabbro.Core.Ref\n')
out.append('''/-
  The registry schema and entries of the skeleton `Stmt` family (PERFECT-MODEL §3.1/§6.5,
  Waechter guard 5): one schema function and one entry per constructor. The statement fields
  are the skeleton readings available before the base calculus exists: `parse` (the round
  trip at word level), `elaboration` (the `elaborateStmt` arm), `occurrence` (a printed
  instance of the form), `acceptanceRule` (decoding a printed line), `idealRule` (the
  elaborated instruction is exactly the decoded one), `unitsAndCommutation` (the text-level
  parse commutes with the word-level parse), `implementationRule` (the elaborated instruction
  is the decode result), `preservation` (decode results are preserved into elaboration) and
  `jointlySatisfiable` (a printable instance). The base-calculus readings of the middle fields
  replace these at M6, together with the pinned packets; `closing` is M12 configuration.
-/

open Gabbro.Core.Waechter
''')
# schema
out.append('def stmtSchema : (constructor : Lean.Name) → RegistrySchema constructor')
for ctor in order:
    fl=fields[ctor]; E=expr(ctor,fl); B=binders(fl)
    names=[a for a,_ in fl]
    occ=txt_ok[ctor]; sat=printable[ctor]
    pre=(B+' ') if B else ''
    parseP=f"∀ {pre}, StmtPrintable ({E}) → ParseStmt (printStmt ({E})) ({E})" if B else f"StmtPrintable ({E}) → ParseStmt (printStmt ({E})) ({E})"
    elabP=f"∀ {{names : List (List Char)}} {pre}, elaborateStmt names ({E}) = {elab[ctor]}"
    accP=f"∀ {{names : List (List Char)}} {pre}, StmtTextOk ({E}) → decodeLine names (joinWords (printStmt ({E}))) = some (elaborateStmt names ({E}))"
    idealP=f"∀ {{names : List (List Char)}} {pre}, StmtTextOk ({E}) → ∀ j, (elaborateStmt names ({E}) = j ↔ decodeLine names (joinWords (printStmt ({E}))) = some j)"
    unitsP=f"∀ {pre}, StmtTextOk ({E}) → parseLine (joinWords (printStmt ({E}))) = some ({E})" if B else f"StmtTextOk ({E}) → parseLine (joinWords (printStmt ({E}))) = some ({E})"
    implP=f"∀ {{names : List (List Char)}} {pre}, StmtTextOk ({E}) → ∃ j, elaborateStmt names ({E}) = j ∧ decodeLine names (joinWords (printStmt ({E}))) = some j"
    presP=f"∀ {{names : List (List Char)}} {pre}, StmtTextOk ({E}) → ∀ j, decodeLine names (joinWords (printStmt ({E}))) = some j → elaborateStmt names ({E}) = j"
    out.append(f"  | `Gabbro.Core.Ref.Stmt.{ctor} => ⟨.surface, .surface ({parseP}) ({elabP}) (StmtTextOk {occ}), ({accP}), ({idealP}), ({unitsP}), ({implP}), ({presP}), StmtPrintable {sat}⟩")
out.append("  | _ => ⟨.surface, .surface True True True, True, True, True, True, True, True⟩")
out.append('')
# entries
for ctor in order:
    fl=fields[ctor]; E=expr(ctor,fl); B=binders(fl)
    pre=(B+' ') if B else ''
    parsePf="fun hs => parseStmt_printStmt hs"
    elabPf="fun => rfl" if not B else "fun => rfl"
    # implicit binders in lambdas: use fun with explicit placeholder names matching fields
    fnames=[a for a,_ in fl]
    lam = (' '.join('{'+a+'}' for a in fnames)+' ') if fnames else ''
    parsePf=f"fun {lam}hs => parseStmt_printStmt hs"
    elabPf=f"fun {{names : List (List Char)}} {lam}=> rfl"
    accPf=f"fun {{names : List (List Char)}} {lam}htxt => decodeLine_printStmt htxt names"
    idealPf=f"fun {{names : List (List Char)}} {lam}htxt j => ⟨fun h => by rw [decodeLine_printStmt htxt names, h], fun h => Option.some.inj ((decodeLine_printStmt htxt names).symm.trans h)⟩"
    unitsPf=f"fun {lam}htxt => parseLine_printStmt htxt"
    implPf=f"fun {{names : List (List Char)}} {lam}htxt => ⟨_, rfl, decodeLine_printStmt htxt names⟩"
    presPf=f"fun {{names : List (List Char)}} {lam}htxt j h => Option.some.inj ((decodeLine_printStmt htxt names).symm.trans h)"
    out.append(f"def registryEntry_{ctor} : RegistryEntry `Gabbro.Core.Ref.Stmt.{ctor} (stmtSchema `Gabbro.Core.Ref.Stmt.{ctor}) :=")
    out.append(f"  ⟨.surface ({parsePf}) ({elabPf}) stmtTextPrintable_{ctor}, ({accPf}), ({idealPf}), ({unitsPf}), ({implPf}), ({presPf}), stmtPrintable_{ctor}⟩")
    out.append('')
out.append('end Gabbro.Core.Ref')
open(base+'Trusted/Proofs/Decl/RegistryStmt.lean','w').write('\n'.join(out)+'\n')
print('RegistryStmt lines', len(out))
