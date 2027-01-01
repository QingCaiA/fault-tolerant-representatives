"""Print the declared base alphabet and the actual transmitted alphabet."""
import json
import sys
from pathlib import Path

def describe(d):
    L, R, K, f, s = d['budget']
    k = d['copies']
    if any(type(x) != int or x < 0 for x in [L,R,K,f,s,k]) or min(L,R,K) < 1:
        raise ValueError("Invalid communication budget")
    return dict(copies_exponent=k, base_right=R, actual_right=R<<k,
                L1=L, L2=R<<k, K=K, f=f, s=s)

if __name__=='__main__':
    inputs=[Path(x) for x in sys.argv[1:]] or sorted((Path(__file__).resolve().parent/'inputs').glob('*.json'))
    for src in inputs:
        print(src.name,json.dumps(describe(json.loads(src.read_text('utf8'))),sort_keys=True))
