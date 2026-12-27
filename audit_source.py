"""Build or verify a static audit for each explicit theorem in these seven modules."""
import sys,re
from pathlib import Path
MODULES=('CombOrder','CombSigns','CombFamilies','CombGraph','CombModel','CombSolution','CombSupport')
def decls():
    for module in MODULES:
        ns=[]
        for lineno,s in enumerate(Path('src',module+'.lean').read_text().splitlines(),1):
            if s.startswith("namespace "): ns.append(s.split()[1])
            if s.startswith("end "): assert ns.pop()==s.split()[1]
            m=re.match(r"^(?:@\[simp\] )?(theorem|def|structure|inductive|abbrev) ([^ :]+)",s)
            if m: yield (module,lineno,m.group(1),'.'.join(ns+[m.group(2)]))
            elif re.match(r'^\s*(?:@\[[^]]+\] )?(theorem|lemma|def|axiom|opaque|private|unsafe|instance|example)\b',s):
                raise RuntimeError((module,lineno,s))
        assert not ns
def audit():
    parts=['import CombSupport','','/-! Statement, definition, and transitive axiom audit. -/','']
    for module,i,kind,name in decls():
        if kind=='theorem':
            parts.extend(['#check '+name,'#print axioms '+name])
        else:
            parts.append('#print '+name)
    return '\n'.join(parts)+'\n'
def validate(log):
    expected=[name for m,i,k,name in decls() if k=='theorem']
    assert len(expected)==len(set(expected))
    assert Path('src/CombAudit.lean').read_text()==audit()
    text=Path(log).read_text()
    assert not re.search(r'\berror:|\bwarning:|sorryAx',text)
    matches=re.findall(r"'(PartialComb\.[^']+)' (does not depend on any axioms|depends on axioms:\s*\[[^\]]*\])",text)
    assert [name for name,d in matches]==expected, (len(matches),len(expected))
    used=set()
    for name,d in matches:
        axioms=set() if '[' not in d else {x.strip() for x in d.split('[',1)[1][:-1].split(',')}
        assert axioms<={'propext','Classical.choice','Quot.sound'},(name,axioms)
        used|=axioms
        assert re.search(r'^'+re.escape(name)+r'(?:\.| |\n|\{)',text,re.M),name
    print('Verified',len(matches),'explicit theorems. Axiom union',sorted(used))
if __name__=='__main__':
    if sys.argv[1:] == ['--generate']:
        with open('src/CombAudit.lean','x') as f:f.write(audit())
    else:validate(sys.argv[1])
