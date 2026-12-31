# run.py FILE...: the translator, run in Lean over its own text, gives what the built one gives; `a+b` are files of one program
import re,subprocess,sys,os,glob,shutil
X='.scratch-syntax/lean-export/'; W='t/run'; shutil.copytree('t/self',W,dirs_exist_ok=True)
SIZE=dict(BYTES=15,TOKENS=13,ITEMS=9,SLOTS=9,FILES=5,USES=6,LOCALS=7,WORDS=15)
changed=False
for m in ('desk','tree'):
    src=open(f't/self/Prog/{m}.lean').read()
    src=re.sub(r'(def Prog\.«\w+»\.«(\w+)» : _root_.Int := \()1 <<< \d+',lambda g:g[1]+f'1 <<< {SIZE[g[2]]}',src)
    p=f'{W}/Prog/{m}.lean'; open(p,'w').write(src)
subprocess.run(['make','-j8'],cwd=W,check=True,stdout=subprocess.DEVNULL)
def value(module,name):
    text=open(X+f'crates/{module}/src/{module}.gab').read(); b=text[text.index('pub record '+name+' {'):]; b=b[:b.index('\n}')]
    fs=[]
    for n,t in re.findall(r'^    pub (\w+): (.*);$',b,re.M):
        if n=='t': fs.append('«t» := d'); continue
        if n=='missing': fs.append('«missing» := missing'); continue
        g=re.match(r'\[(\w+)\](\w+)',t)
        fs.append(f'«{n}» := '+(f'List.replicate {1<<SIZE[g[1]]} '+('false' if g[2]=='bool' else '0') if g else '0'))
    return '({ '+', '.join(fs)+f' }} : Prog.«{module}».«{name}»)'
env=dict(os.environ,LEAN_PATH='.'); bad=0
for group in sys.argv[1:]:
    files=group.split('+'); out=W+'/out'; shutil.rmtree(out,ignore_errors=True); os.makedirs(out)
    subprocess.run(['t/le/le',out,*files],check=True)
    want=''.join(sorted(open(p).read() for p in glob.glob(out+'/**/*.lean',recursive=True)))
    load=''
    for n,f in enumerate(files):
        p=f.split('/'); m=p[-1].split('.')[0]; c=p[-3] if len(p)>2 and p[-2]=='src' else None
        title=m.replace("-","_") if c in (None,m) else c+'.'+m
        shutil.copy(f,W+f'/in{n}.txt')
        load+=f'''  d := («desk».«write_all» d (txt "{title}")).2
  let start{n} := d.«bytes_used»
  d := («desk».«write_all» d (txt (← IO.FS.readFile "in{n}.txt"))).2
  d := («desk».«add_file» d title{n} start{n}).2
'''.replace(f'  let start{n} :=',f'  let start{n} :=',1).replace('  d := («desk».«write_all»',f'  let title{n} := d.«bytes_used»\n  d := («desk».«write_all»',1)
    open(W+'/R.lean','w').write(f'''import Prog.translate
open Prog
def txt (s : String) : List Int := s.toUTF8.toList.map (·.toNat)
def run : IO Unit := do
  let mut d : «desk».«Tables» := {value("desk","Tables")}
  let mut r : «desk».«Reading» := {value("desk","Reading")}
  let s := {value("tree","Words")}
{load}  let (f, e, r1) := «translate».«begin» d r
  d := e
  r := r1
  if let .error _ := f then IO.print "FAIL begin"
  let n := {len(files)}
  let blank := {value("desk","Reading")}
  let words := s
  let mut missing := List.replicate {1<<SIZE["ITEMS"]} false
  let mut pages : List String := []
  for _ in [0:9] do
    -- two workers take the files in turn, the last one first; both keep what the files before left behind
    let desk0 := {value("desk","Desk")}
    let mut held := [(desk0, blank, words, words, List.replicate 60000 0), (desk0, r, words, words, List.replicate 60000 7)]
    let mut gone := missing
    pages := []
    for j in [0:n] do
      let k := n - 1 - j
      let some (d1, r1, s1, o1, p1) := held.head? | break
      let (f, d2, r2, s2, o2, page) := «translate».«write» d1 r1 s1 o1 k p1
      held := held.tail ++ [(d2, r2, s2, o2, page)]
      match f with
      | .ok u => pages := String.fromUTF8! ⟨((page.take u.toNat).map (·.toNat.toUInt8)).toArray⟩ :: pages
      | _ => IO.print "FAIL"
      let last := if k + 1 < n then d.«first»[((k + 1 : Nat) : Int)]! else d.«items»
      for i in [(d.«first»[(k : Int)]!).toNat : last.toNat] do
        if !d2.«ready»[(i : Int)]! then gone := gone.set i true
    if gone == missing then break
    missing := gone
  for p in pages do IO.print (p ++ "\\x01")
#eval run
''')
    r=subprocess.run(['timeout','300','lean','R.lean'],cwd=W,env=env,capture_output=True,text=True); got=''.join(sorted(x for x in r.stdout.rstrip('\n').split('\x01') if x))
    ok=got==want; bad|=not ok
    print('ok   ' if ok else 'WRONG',group[-60:],len(want))
    if not ok: print(r.stdout[:700])
sys.exit(bad)
