"""Verify the finite steps of III, Section 17. Python 3.10+, standard library only."""
from pathlib import Path
import subprocess
import sys

if __name__ == '__main__':
    for name in ('strategy','opening','rank23','trees'):
        subprocess.run([sys.executable,'-B','-X','utf8',str(Path(__file__).with_name(name+'.py'))], check=True)
    print('PASS: finite checks in III, Section 17')
