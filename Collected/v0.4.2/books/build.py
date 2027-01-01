"""Build all eight books and the Chinese reader from this directory.
python -B build.py --cached        # offline, with a populated Tectonic cache
python -B build.py --collect       # include the collected volumes after compilation
"""
from pathlib import Path
import argparse,subprocess,shutil,sys,re
base=Path(__file__).parent.resolve()
p=argparse.ArgumentParser()
p.add_argument('--cached',action='store_true')
p.add_argument('--collect',action='store_true')
args=p.parse_args()
if not shutil.which('tectonic'):raise SystemExit("Please put Tectonic on PATH.")
for i in range(1,5):
    out=base/f'V{i}'
    for z in ['z','e']+(['g'] if i==1 else (['Ez','Ee'] if i==4 else [])):
        src=out/'tex'/('zh' if z.endswith('z') else '')
        f=next(src.glob('volume*.tex')) if z!='g' else src/'guide-zh.tex'
        if z.startswith('E'):f=next(src.glob('epilogue*.tex'))
        work=base/'build'/(z if z.startswith('E') else str(i)+z)
        work.mkdir(parents=True,exist_ok=True)
        cmd=['tectonic','-X','compile','--untrusted','--keep-logs','--keep-intermediates']
        if args.cached:cmd.append('--only-cached')
        subprocess.run(cmd+['--outdir',str(work),str(f)],cwd=src,check=True)
        log=(work/(f.stem+'.log')).read_text('utf8',errors='replace')
        lines=[t for t in log.splitlines() if re.search('Overfull|Underfull|Missing character|undefined|multiply defined|LaTeX Warning|Font Warning|Package .* Warning',t)]
        if lines:print('Review the log for',f.name,'\n'+'\n'.join(lines[:12]))
        shutil.copyfile(work/(f.stem+'.pdf'),out/(f.stem+'.pdf'))
if args.collect:subprocess.run([sys.executable,'-B','-X','utf8',str(base/'collect.py')],cwd=base,check=True)
