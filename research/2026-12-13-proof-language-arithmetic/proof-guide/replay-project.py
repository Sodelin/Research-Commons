#!/usr/bin/env python3
"""Conservative replay of a pinned source tree, with explicit import ambiguity."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, re, subprocess
p=argparse.ArgumentParser()
p.add_argument("source",type=pathlib.Path)
p.add_argument("out",type=pathlib.Path)
p.add_argument("--lean",required=True,type=pathlib.Path)
p.add_argument("--jobs",type=int,default=4)
a=p.parse_args()
src=a.source.resolve(); out=a.out.resolve(); out.mkdir(parents=True,exist_ok=True)
lean=a.lean.resolve()
def run(cmd,**kw):
    return subprocess.run(list(map(str,cmd)),text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,**kw)
prefix=pathlib.Path(run([lean,"--print-prefix"],check=True).stdout.strip())/"lib/lean"
version=run([lean,"--version"],check=True).stdout.strip()
F=sorted(src.rglob("*.lean")); by_stem={}
for f in F: by_stem.setdefault(f.stem,[]).append(f)
def clean(s):
    # Remove nested comments while preserving line numbers. Quoted strings are skipped.
    t=re.compile(r'/-|-/|--[^\n]*|"(?:\\.|[^"\\])*"',re.S)
    i=0; depth=0; bits=[]
    for m in t.finditer(s):
        if not depth: bits.append(s[i:m.start()])
        else: bits.append("\n"*s[i:m.start()].count("\n"))
        z=m.group()
        if z=="/-": depth+=1
        elif z=="-/" and depth: depth-=1
        elif not depth and z.startswith('"'): bits.append(z)
        bits.append("\n"*z.count("\n") if depth else " ")
        i=m.end()
    if not depth: bits.append(s[i:])
    return "".join(bits)
B={}; D={}; results={}
for f in F:
    s=f.read_text()
    z=clean(s)
    # Declaration candidates are a navigation aid, not parser or axiom evidence.
    B[f]={"path":str(f.relative_to(src)), "sha256":hashlib.sha256(f.read_bytes()).hexdigest(),
          "decl":re.findall(r"(?m)^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|axiom|structure|inductive|abbrev|opaque|class)\s+([^\s(:{]+)",z),
          "imports":[m for line in re.findall(r"(?m)^\s*import[ \t]+([^\n]+)",z) for m in line.split()],
          "axiom_commands":len(re.findall(r"(?m)^\s*#print axioms\b",z))}
for f in F:
    D[f]={}; issues=[]
    if ".append." in f.name:
        results[f]={"status":"fragment","detail":"Not a standalone module"}; continue
    for module in B[f]["imports"]:
        rel=pathlib.Path(*module.split(".")).with_suffix(".lean")
        if (prefix/rel.with_suffix(".olean")).exists(): continue
        found=[(parent/rel,parent) for parent in [f.parent,*f.parents] if parent==src or src in parent.parents]
        found=[(q,z) for q,z in found if q in B]
        if not found:
            found=[(q,q.parents[len(rel.parts)-1]) for q in by_stem.get(rel.stem,[])
                   if list(q.parts[-len(rel.parts):])==list(rel.parts)]
            found=list(dict.fromkeys(found))
            if len(found)!=1:
                issues.append(module+(": ambiguous: "+", ".join(str(q.relative_to(src)) for q,_ in found) if found else ":unavailable"))
                continue
        D[f][module]=found[0]
    if issues: results[f]={"status":"unresolved_import","detail":"; ".join(issues)}
def build(f):
    roots=[]; seen=set()
    def walk(q):
        if q in seen:return
        seen.add(q)
        for child,base in D[q].values():
            z=str(out/base.relative_to(src))
            if z not in roots:roots.append(z)
            walk(child)
    walk(f)
    target=out/f.relative_to(src).with_suffix(".olean");target.parent.mkdir(parents=True,exist_ok=True)
    env=os.environ|{"LEAN_PATH":os.pathsep.join(roots)}
    try:
        r=run([lean,"-o",target,f],cwd=src,env=env,timeout=35)
        log=out/f.relative_to(src).with_suffix(".log");log.write_text(r.stdout)
        ax=[line for line in r.stdout.splitlines() if "depends on axioms" in line or "does not depend on any axioms" in line]
        return {"status":"checked" if r.returncode==0 else "kernel_or_source_error","exit":r.returncode,"axiom_output":ax,
                "detail":"" if r.returncode==0 else r.stdout[:1100]}
    except subprocess.TimeoutExpired:return {"status":"timeout","detail":"35s per-file limit"}
pending=set(F)-set(results)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
    while pending:
        ready=[]; bad=[]
        for f in sorted(pending):
            deps=[x[0] for x in D[f].values()]
            failed=[x for x in deps if x in results and results[x]["status"]!="checked"]
            if failed:bad.append((f,failed))
            elif all(x in results for x in deps): ready.append(f)
        for f,failed in bad:
            results[f]={"status":"blocked_dependency","detail":", ".join(str(x.relative_to(src)) for x in failed)}
            pending.remove(f)
        if not (ready or bad):
            for f in pending:results[f]={"status":"blocked_cycle","detail":"No topological order in resolved graph"}
            break
        for f,r in zip(ready,pool.map(build,ready)):
            results[f]=r;pending.remove(f)
items=[B[f]|results[f]|{"resolved_imports":{m:str(q.relative_to(src)) for m,(q,_) in D[f].items()}} for f in F]
(out/"replay.json").write_text(json.dumps({"lean":version,"items":items},indent=2)+"\n")
from collections import Counter
print(version,dict(Counter(x["status"] for x in items)))
