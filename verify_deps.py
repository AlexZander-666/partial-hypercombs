"""Check the immutable source revisions associated with the local dependency oleans."""
from pathlib import Path
import sys,os,json,subprocess,tomllib
base=Path(sys.argv[1]).resolve(strict=True)
src=Path('src')
toolchain=(src/'lean-toolchain').read_text().strip()
ver=subprocess.check_output(['lean','--version'],text=True).strip()
print(ver,flush=True)
assert 'version '+toolchain.split(':v')[-1]+',' in ver
t=tomllib.loads((src/'lakefile.toml').read_text())
m=json.loads((src/'lake-manifest.json').read_text())
assert t['name']==m['name']
l={p['name']:p['rev'] for p in m['packages']}
assert len(l)==len(m['packages'])==9 and l['mathlib']==t['require'][0]['rev']
assert l['mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
assert (base/'mathlib/lean-toolchain').read_text().strip()==toolchain
assert {e['name']:e['rev'] for e in json.loads((base/'mathlib/lake-manifest.json').read_text())['packages']}=={k:v for k,v in l.items() if k!='mathlib'}
assert sorted(t['lean_lib'][0]['roots'])==sorted(p.stem for p in src.glob('*.lean'))
for name,expected in sorted(l.items()):
    git=['git','--no-optional-locks','-C',str(base/name)]
    actual=subprocess.check_output([*git,'rev-parse','HEAD'],text=True).strip()
    assert actual==expected,(name,actual,expected)
    assert not subprocess.check_output([*git,'status','--porcelain=v1','--untracked-files=no','--ignore-submodules=all'])
    print(name,actual,'tracked-clean')
print('Cached dependency oleans, not recompiled. Build only the current proof modules.')
