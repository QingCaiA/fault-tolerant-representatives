"""Replay the finite checks. Add --lean path/to/lean.exe to also build the Lean modules."""
from pathlib import Path
import argparse,sys,subprocess,hashlib
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument("--lean")
ap.add_argument("--save",action="store_true",help="Update the saved text logs after a successful run")
ap.add_argument("--lean-epilogue",help="Lean 4.19.0 executable for the optional epilogue checks")
ap.add_argument("--integrity",action="store_true",help="Verify the distributed SHA256SUMS before running the checks")
ap.add_argument("--review-only",action="store_true",help="Only run the independent calculations and implementation comparisons")
ap.add_argument("--formal-only",action="store_true",help="Only run the supplied Lean toolchain(s)")
opts=ap.parse_args()
if opts.review_only and opts.formal_only:ap.error("Choose one subset.")
if opts.formal_only and not (opts.lean or opts.lean_epilogue):ap.error("Specify the Lean executable(s).")
if opts.integrity:
    count=0
    for line in (root/'SHA256SUMS').read_text('utf8').splitlines():
        digest,name=line.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise ValueError('Checksum mismatch: '+name)
        count+=1
    print('Integrity OK',count,flush=True)
if not __debug__:raise RuntimeError("Please enable Python assertions")
jobs=[(1,'checks/run.py','replay'),(2,'checks/replay.py','replay'),(2,'checks/verify_marks.py','marks'),(3,'checks/replay.py','replay'),(3,'checks/check8.py','plain-rank','--plain'),(3,'checks/sensitivity.py','sensitivity'),(4,'replay.py','replay')]
if opts.review_only or opts.formal_only:jobs=[]
if opts.lean and not opts.review_only:jobs.append((4,'verify_lean.py','lean',str(Path(opts.lean).resolve())))
for i,script,key,*args in jobs:
    base=root/f'V{i}'
    res=subprocess.run([sys.executable,'-B','-X','utf8',script]+args,cwd=base,capture_output=True,encoding='utf8')
    if res.returncode:
        raise RuntimeError((script,res.stdout[-1000:],res.stderr[-900:]))
    print(f'V{i} {script}',res.stdout.strip().splitlines()[-1],flush=True)
    # Volume IV reads its own replay.txt as a reference input.
    if i==4 and key=='replay':
        if 'Exact match with evidence/replay.txt' not in res.stdout:
            raise RuntimeError('The Volume IV reference log is missing.')
        key='replay-status'
    logs=base/'evidence'; f=logs/(key+'.txt')
    if opts.save:
        logs.mkdir(exist_ok=True)
        f.write_text(res.stdout,encoding='utf8')
    elif f.exists() and f.read_text('utf8').strip()!=res.stdout.strip():
        print('Execution succeeded. Compare saved text for differences in platform, version or ordering.',flush=True)

for script in [] if opts.review_only or opts.formal_only else ['II/replay.py','III/replay.py','notices.py','average.py','E/replay.py','E/test_reader.py','E/fixed.py','E/ring.py','E/lower.py']:
    file=root/'Checks'/script
    res=subprocess.run([sys.executable,'-B','-X','utf8',file.name],cwd=file.parent,capture_output=True,encoding='utf8')
    if res.returncode:raise RuntimeError((script,res.stdout[-1000:],res.stderr[-900:]))
    print("Checks/"+script,"PASS",flush=True)
    if opts.save:
        out=root/'Checks'/'logs'
        out.mkdir(exist_ok=True)
        (out/(script.replace('/','-')+'.txt')).write_text(res.stdout,'utf8')

def extra(file,args,key):
    res=subprocess.run([sys.executable,'-B','-X','utf8',str(root/file),*args],cwd=root,capture_output=True,encoding='utf8')
    if res.returncode:raise RuntimeError((file,res.stdout[-1100:],res.stderr[-3600:]))
    if opts.save:
        out=root/'Checks/logs';out.mkdir(exist_ok=True,parents=True)
        (out/key).write_text(res.stdout,'utf8')
    print(file,res.stdout.strip().splitlines()[-1],flush=True)
if not opts.formal_only:
    extra('Checks/revision.py',[],'Revision.txt')
    extra('Checks/Review/run.py',[],'Review.txt')
    extra('Checks/E/budget.py',[],'Alphabet.txt')
if opts.lean_epilogue and not opts.review_only:
    extra('Checks/Formal/check.py',[str(Path(opts.lean_epilogue).resolve())],'E-Lean.txt')
print('PASS: selected checks finished.')

