"""Regenerate the finite checks and compare their output with the saved log."""
import sys,subprocess,hashlib
from pathlib import Path
if not __debug__:raise SystemExit('Use Python without -O.')
root=Path(__file__).resolve().parent
parts=[]
for name in 'book filters paths fibre onepair machines finite bridge'.split():
    p=subprocess.run([sys.executable,'-B','-X','utf8',str(root/'checks'/(name+'.py'))],
                     capture_output=True,text=True,encoding='utf8',cwd=root)
    if p.returncode or p.stderr:raise RuntimeError(p.stdout+p.stderr)
    parts.extend(['== '+name+' ==',p.stdout.strip()])
    print(name,'OK',flush=True)
text='\n'.join(parts)+'\n'
expected=root/'evidence'/'replay.txt'
if expected.exists():
    if text!=expected.read_text('utf8'):raise SystemExit('Replay differs from the saved output.')
    print('Exact match with evidence/replay.txt')
else:print(text,end='')
