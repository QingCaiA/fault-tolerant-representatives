"""Rebuild the epilogue modules in a fresh directory, then check imported theorems."""
from pathlib import Path
import os,re,sys,tempfile,shutil,subprocess
root=Path(__file__).resolve().parent
if len(sys.argv)!=2:raise SystemExit('Expected the path to Lean 4.19.0')
exe=Path(sys.argv[1]).resolve()
modules=['DayTrim', 'Calendar', 'Ledger', 'TableBound', 'Joint', 'Rotation', 'Observation', 'Service', 'Scale', 'ScaleCone', 'ScaleJoint', 'Link', 'LinkPlan', 'LinkTest', 'LinkShare', 'Sharp', 'SharpSync', 'Price', 'ProbePrice', 'ProbePriceCut', 'PriceRun', 'Supply']
allowed={'propext','Classical.choice','Quot.sound'}
def run(*args):
    p=subprocess.run([str(exe),*args],cwd=out,env=env,capture_output=True,encoding='utf8')
    text=p.stdout+p.stderr
    if p.returncode or 'warning:' in text or 'sorryAx' in text:raise RuntimeError(text[-5000:])
    return text
def check(text,names):
    found=set(re.findall(r"'([^']+)' (?:depends on axioms|does not depend on any axioms)",text))
    if found!=set(names):raise ValueError((set(names)-found,found-set(names)))
    used={x.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',text) for x in group.split(',')}
    if not used<=allowed:raise ValueError(used-allowed)
    return sorted(used)
with tempfile.TemporaryDirectory() as out:
    env=dict(os.environ,LEAN_PATH=out)
    version=run('--version').strip()
    print(version,flush=True)
    if not re.search(r'\b4\.19\.0\b',version):raise SystemExit('This check requires Lean 4.19.0')
    entries=[]
    for m in modules:
        src=root/(m+'.lean')
        if m=='DayTrim' and not src.exists():src=root.parent/'E/Lean/DayTrim.lean'
        data=src.read_text('utf-8-sig')
        if re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\b|\b(?:sorry|admit|native_decide|sorryAx)\b',data):raise ValueError(m+' unexpected declaration')
        ns=re.search(r'(?m)^namespace (\S+)',data).group(1)
        public=[ns+'.'+n for n in re.findall(r'(?m)^theorem (\S+)',data)]
        directives=re.findall(r'(?m)^#print axioms (\S+)',data)
        if not public or len(set(public))!=len(public) or set(directives)!=set(public):raise ValueError((m,set(public)^set(directives)))
        shutil.copyfile(src,Path(out)/src.name)
        local=run('-j1','-DwarningAsError=true','-o',m+'.olean',src.name)
        print(m,len(public),check(local,public),flush=True)
        entries.extend(public)
    checks=''.join('import '+m+'\n' for m in modules)+''.join('#print axioms '+n+'\n' for n in entries)
    (Path(out)/'Imported.lean').write_text(checks,'utf8')
    report=run('-j1','-DwarningAsError=true','Imported.lean')
    print('Axioms:',check(report,entries))
    print(report.strip())
    print(f'PASS: {len(entries)} public theorem declarations checked after importing {len(modules)} modules.')
