"""Build in a fresh temporary directory. Usage: python verify_lean.py [path-to-lean]"""
from pathlib import Path
import tempfile,sys,os,shutil,subprocess,re
base=Path(__file__).resolve().parent
lean=sys.argv[1] if len(sys.argv)>1 else shutil.which('lean')
if not lean:raise SystemExit("Lean 4.36.0 is required.")
exe=str(Path(lean).resolve())
modules='Controlled Bad Rate Height Growth Registers Fibre Anchor Joint Machines Saturation'.split()
env=dict(os.environ)
env['LEAN_PATH']='.'
def run(*args):
    p=subprocess.run([exe,*args],cwd=temp,env=env,text=True,encoding='utf8',capture_output=True)
    if p.returncode or 'warning:' in p.stdout+p.stderr or 'sorryAx' in p.stdout:
        raise SystemExit(p.stdout+p.stderr)
    return p.stdout
with tempfile.TemporaryDirectory() as temp:
    print(run('--version').strip())
    public=[]
    for name in modules:
        source=base/'lean'/(name+'.lean')
        body=source.read_text(encoding='utf-8-sig')
        if re.search(r'(?m)^\s*(?:axiom|opaque|unsafe)\b|\b(?:admit|sorry)\b',body):
            raise SystemExit('Unexpected declaration in '+name)
        ns=re.search(r'(?m)^namespace (\S+)',body).group(1)
        public += [ns+'.'+th for th in re.findall(r'(?m)^theorem (\w+)',body)]
        shutil.copyfile(source,Path(temp)/source.name)
        run('-j2','-o',name+'.olean',name+'.lean')
        print(name+'.lean OK',flush=True)
    body=''.join('import '+s+'\n' for s in modules)
    body+=''.join('#print axioms '+s+'\n' for s in public)
    (Path(temp)/'PublicChecks.lean').write_text(body,'utf8')
    answer=run('-j2','PublicChecks.lean')
    if not all("'"+k+"'" in answer for k in public):raise SystemExit('Incomplete theorem report')
    deps={ax.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]+)\]',answer) for ax in group.split(',')}
    if not deps <= {'propext','Classical.choice','Quot.sound'}:raise SystemExit('Additional axioms found: '+str(deps))
    print(answer.strip())
    print(len(public),'public theorem declarations inspected in',len(modules),'modules.')
