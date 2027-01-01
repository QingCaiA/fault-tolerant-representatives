"""Replay the finite checks. Add --lean path/to/lean.exe to also build the Lean modules."""
from pathlib import Path
import argparse,sys,subprocess
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument("--lean")
ap.add_argument("--save",action="store_true",help="Update the saved text logs after a successful run")
opts=ap.parse_args()
jobs=[(1,'checks/run.py','replay'),(2,'checks/replay.py','replay'),(2,'checks/verify_marks.py','marks'),(3,'checks/replay.py','replay'),(3,'checks/check8.py','plain-rank','--plain'),(3,'checks/sensitivity.py','sensitivity'),(4,'replay.py','replay')]
if opts.lean:jobs.append((4,'verify_lean.py','lean',str(Path(opts.lean).resolve())))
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
