"""Replay the exact certificates and compare bytes with the bundled stdout."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
NOTES = ROOT / "notes"
DIFFERENT_NAMES = {
    "amplify/verify_kernel_height.py": "kernel_height.out",
    "amplify/verify_kernel_transfer.py": "kernel_transfer.out",
    "rankpair/confocal_sieve.gp": "confocal_sieve_gp.out",
    "surface/verify_triples.py": "verified.txt",
    "surface/verify_cuboid.py": "verified_cuboid.txt",
}


def check(script):
    key = script.relative_to(NOTES).as_posix()
    expected_name = DIFFERENT_NAMES.get(key, script.stem + ".out")
    if key.startswith("effective/"):
        expected_name = script.stem.removeprefix("check_") + ".out"
    expected = script.with_name(expected_name).read_bytes()
    cmd = [sys.executable, script.name] if script.suffix == ".py" else ["gp", "-fq", script.name]
    run = subprocess.run(cmd, cwd=script.parent, capture_output=True, timeout=300)
    if run.returncode or run.stderr or run.stdout != expected:
        raise RuntimeError(f"{key} exit={run.returncode}\nstderr={run.stderr.decode()}\n"
                           f"stdout={run.stdout.decode()}\nexpected={expected.decode()}")
    return f"PASS {key} (exit 0, empty stderr, exact stdout)"


if __name__ == "__main__":
    scripts = sorted(p for p in NOTES.rglob("*") if p.suffix in {".py", ".gp"})
    if not scripts:
        raise SystemExit("No certificate files found")
    with ThreadPoolExecutor(max_workers=4) as pool:
        for status in pool.map(check, scripts):
            print(status)
    print(f"{len(scripts)} programs passed.")
