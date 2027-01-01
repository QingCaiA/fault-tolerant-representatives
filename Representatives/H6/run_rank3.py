"""Rebuild every rank-three finite check from source in an empty scratch directory."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from math import comb
import gen, argparse, tempfile, subprocess, shutil, sys, json, re, hashlib
root=Path(__file__).resolve().parent
def verify(x):
    if not x:raise RuntimeError("inconsistent or incomplete enumeration")
def parse(line):
    return {a:int(b) for a,b in re.findall(r'(\w+)=(\d+)',line)}
def run(C,tmp,cli):
    case=''.join(map(str,C));n=len(C)
    temp=tmp/case
    temp.mkdir()
    gen.generate(C,temp/'data.h')
    shutil.copyfile(root/'kernel.c',temp/'kernel.c')
    exe=temp/('run.exe' if sys.platform=='win32' else 'run')
    flags=['-O2','-fsanitize=undefined','-fsanitize-trap=undefined'] if cli.audit else ['-O3']
    subprocess.run([cli.cc,*flags,'-march=native','kernel.c','-o',str(exe)],cwd=temp,check=True)
    jobs=cli.jobs if n>=5 else 1
    def work(i):
        out=subprocess.run([str(exe),str(i),str(jobs),'0'],cwd=temp,stdout=subprocess.PIPE,text=True)
        lines=out.stdout.splitlines()
        (cli.out/(case+'-'+str(i)+'.log')).write_text(out.stdout,encoding='ascii')
        verify(lines[-1].startswith('END '))
        return parse(lines[-1]),[parse(s) for s in lines if s.startswith('singles=')],out.returncode
    with ThreadPoolExecutor(jobs) as ex:parts=list(ex.map(work,range(jobs)))
    total={k:sum(x[k] for x,t,r in parts) for k in ('checked','labelled','nodes','refine','extra','fails')}
    total['max']=max(x['max'] for x,t,r in parts)
    verify(all(x['reps']==total['checked'] and len(t)==n+1 and r==int(x['fails']>0) for x,t,r in parts))
    verify(total['labelled']==18**n)
    rows=[]
    for j in range(n+1):
        verify(all(t[j]['singles']==j for x,t,r in parts))
        row={k:sum(t[j][k] for x,t,r in parts) for k in ('reps','labelled','restored_or_pending')}
        verify(row['labelled']==comb(n,j)*4**j*14**(n-j))
        rows.append(row)
    total['by_number_of_single_demands']=rows
    total['generated_table_sha256']=hashlib.sha256((temp/'data.h').read_bytes()).hexdigest()
    print(case,total,flush=True)
    return total
if __name__=='__main__':
    if not __debug__:raise RuntimeError('run without -O')
    p=argparse.ArgumentParser()
    p.add_argument('--cc',default='clang')
    p.add_argument('--jobs',type=int,default=3)
    p.add_argument('--audit',action='store_true',help='use Clang undefined-behavior traps and -O2')
    p.add_argument('--out',required=True,type=Path)
    cli=p.parse_args()
    verify(1<=cli.jobs<=32)
    cli.out=cli.out.resolve()
    cli.out.mkdir(parents=True,exist_ok=False)
    cases=['1243','1247','12435','124356','1243567']
    results={}
    with tempfile.TemporaryDirectory(dir=cli.out) as workdir:
        for case in cases:
            results[case]=run(tuple(map(int,case)),Path(workdir),cli)
            (cli.out/'rank3.json').write_text(json.dumps(results,indent=2)+'\n',encoding='ascii')
    verify(all(not r['fails'] for r in results.values()))
