"""Use the standard library only. Execute all ten checks in clean subprocesses."""
from pathlib import Path
from subprocess import run
import sys
root = Path(__file__).resolve().parent
tests = sorted(root.glob('check_*.py')) + sorted((root / "review").glob("*.py"))
if len(tests) != 10:
    raise RuntimeError("Incomplete verification bundle")
for test in tests:
    print("Running", test.name, flush=True)
    run([sys.executable, "-I", "-B", "-X", "utf8", str(test)], check=True, cwd=test.parent)
print("All ten checks completed.")
