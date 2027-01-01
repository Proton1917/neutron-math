"""Run each project's module in its own leanchecker process."""
import os
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

entry = Path("PrescribedSum.lean")
modules = re.findall(r"^public import (\w+)$", entry.read_text(), re.M) + [entry.stem]
env = dict(os.environ, LEAN_NUM_THREADS="1")


def replay(name):
    result = subprocess.run(["leanchecker", "-v", name], text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env)
    result.check_returncode()
    if f"replaying {name}" not in result.stdout.splitlines():
        raise RuntimeError(f"missing replay record for {name}")
    return result.stdout


with ThreadPoolExecutor(max_workers=int(os.environ.get("REPLAY_JOBS", "3"))) as pool:
    for log in pool.map(replay, modules):
        print(log, end="", flush=True)
