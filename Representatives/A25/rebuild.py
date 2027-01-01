"""Rebuild finite proof from C11, compare text exactly, run Python checks."""
import argparse,os,subprocess,sys,tempfile
from pathlib import Path
root=Path(__file__).resolve().parent
default=Path('cc')
p=argparse.ArgumentParser()
p.add_argument('--cc',default=str(default) if default.exists() else 'cc')
p.add_argument('--portable',action='store_true')
p.add_argument('--scratch',type=Path,default=Path(tempfile.gettempdir()))
args=p.parse_args()
args.scratch.mkdir(parents=True,exist_ok=True)
flags=['-std=c11','-O3','-Wall','-Wextra','-Werror']
if sys.flags.optimize:raise RuntimeError('assertions must be enabled')
if Path(args.cc).name.lower()=='leanc.exe':flags+=['-DNO_HEADERS']
with tempfile.TemporaryDirectory(dir=args.scratch) as td:
    t=Path(td).resolve()
    for module,checker,receipt in [('screen','verify','checked'),('positive','menu','positive-check')]:
        print('Building',module,flush=True)
        exe=t/(module+('.exe' if os.name=='nt' else ''))
        subprocess.run([args.cc,*flags,root/(module+'.c'),'-o',exe],cwd=t,check=True)
        log=subprocess.check_output([exe],cwd=t,text=True,encoding='ascii')
        assert log.splitlines()==(root/'evidence'/(module+'.txt')).read_text('ascii').splitlines()
        saved=t/(module+'.txt')
        saved.write_text(log,encoding='ascii')
        out=t/(receipt+'.json')
        subprocess.run([sys.executable,'-B','-X','utf8',root/(checker+'.py'),
                        '--source',saved,'--save',out],cwd=t,check=True)
        if out.read_text('utf8')!=(root/'evidence'/out.name).read_text('utf8'):
            raise RuntimeError('Python evidence differs')
print('PASS: both C logs and Python checks reproduced.')

