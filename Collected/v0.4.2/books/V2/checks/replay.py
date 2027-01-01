"""From a clean extraction, run python -B checks/replay.py. No network or third-party modules."""
import sys, json, copy, hashlib, tempfile, subprocess
from pathlib import Path
if not __debug__: raise SystemExit("Do not disable assertions.")
P=Path(__file__).resolve().parent
ROOT=P.parent

def digest(b):return hashlib.sha256(b).hexdigest()

def execute(script,*args,negative=False):
    cmd=[sys.executable,'-B','-X','utf8',str(P/script),*map(str,args)]
    p=subprocess.run(cmd,capture_output=True,cwd=ROOT,timeout=240)
    if negative:
        assert p.returncode!=0 and b'AssertionError' in p.stderr, (script,p.returncode,p.stderr[-200:])
        return
    if p.returncode:raise RuntimeError((script,p.stderr.decode('utf8','replace')[-500:]))
    print('---',script,'---')
    print(p.stdout.decode('utf8').strip().replace('\r\n','\n'))

def controls(kind, pristine, folder):
    def mutants():
        a=copy.deepcopy(pristine)
        if kind=='exchange':
            a['six']['labelled'].pop()
            yield 'omitted triple',a
            b=copy.deepcopy(pristine)
            r=b['six']['labelled'][0]
            r['bits']=r['bits'][:-1]+str(1-int(r['bits'][-1]))
            yield 'altered vertex bit',b
            c=copy.deepcopy(pristine)
            c['six']['orbits'][0]['size']+=1
            yield 'wrong orbit size',c
        else:
            a['loose_survivors'].pop()
            yield 'omitted loose assignment',a
            b=copy.deepcopy(pristine)
            b['loose_survivors'][0]['minimum_right_given_left_14']=11
            yield 'understated right minimum',b
            c=copy.deepcopy(pristine)
            next(iter(c['construction']['rows_by_pattern_and_target'].values()))[0][0]=1
            yield 'invalid zero witness',c
    for reason,sample in mutants():
        path=folder/'corrupt.json'
        path.write_text(json.dumps(sample),'utf8')
        execute('verify_'+kind+'.py',path,negative=True)
        print('Rejected:',reason)

if __name__=='__main__':
    for kind in ['exchange','tree']:
        with tempfile.TemporaryDirectory() as d:
            folder=Path(d)
            a=ROOT/'evidence'/(kind+'.json')
            b=folder/a.name
            execute('verify_'+kind+'.py',a)
            execute(kind+'_certificate.py',b)
            assert a.read_bytes()==b.read_bytes(),kind
            print('Rebuilt byte-for-byte:',a.name,digest(a.read_bytes()))
            controls(kind,json.loads(a.read_bytes()),folder)
    for script in ['anchor','capacity','exchange','check_lemma53_orbits','tree','two_plans','boundaries']:
        execute(script+'.py')
    print('PASS. Both certificate files and all finite controls agree.')
