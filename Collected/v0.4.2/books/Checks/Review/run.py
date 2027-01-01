"""Run independent calculations before the comparison with the book implementation."""
from pathlib import Path
import json, subprocess, sys
base=Path(__file__).resolve().parent
if not __debug__: raise RuntimeError('Assertions required')
def run(name):
    res=subprocess.run([sys.executable,'-B','-X','utf8',name+'.py'],cwd=base,capture_output=True,text=True,encoding='utf8')
    if res.returncode:raise RuntimeError((name,res.stdout[-500:],res.stderr[-1400:]))
    print('=== '+name+' ===')
    print(res.stdout.strip(),flush=True)
    return res.stdout
core=json.loads(run('independent'))
assert core['sweep']['inputs']==30720
assert core['sweep']['one_row_trim_comparisons']==128
assert core['sweep']['period_comparisons_1_to_6']==184320
assert core['nine']['fixed_original']==0 and core['nine']['fixed_relaxed']==1
assert core['five']['uvwxx/K1f0']['horizon']==2
assert core['five']['uvwxw/K1f0']['horizon']=='infinite'
run('finite')
assert 'only fifth-day assignments' in run('pentagon')
count=run('counter')
for d,N,p in [(4248,4788,60),(6696,7956,140),(5400,6156,84)]:
    assert f'classes {d} kept {N} phases {p} ' in count
assert 'finite tests 273 right F index 9' in run('star')
run('witness')
volumes=run('volumes12')
for result in ['175 11550 453565','264 20 165','5456 33920','144 2816 9 143 143','(2, 5, 4, 8, 8, 11, 20)']:
    assert result in volumes,result
run('localaudit')
run('boundsaudit')
run('treecheck')
print('Independent calculations complete. Comparing the supplied reader and deployment now.')
reader=json.loads(run('readers'))
assert reader['reader']['prefix_tests']==41778
assert reader['copies']['actual_right_alphabet']==2**65
assert reader['copies']['block_keys'][1][1][1]==2
print('PASS: 10 independent routines and 1 comparison with the book implementation.')
