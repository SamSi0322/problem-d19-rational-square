"""Check the published certificates against their exact stdout in a fresh directory."""

import concurrent.futures
import difflib
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def run(command, cwd):
    env = {**os.environ, "LC_ALL": "C", "PYTHONHASHSEED": "0"}
    env.pop("PYTHONOPTIMIZE", None)
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True)
    if result.returncode or result.stderr:
        detail = result.stderr or result.stdout
        raise ValueError(f"exit={result.returncode}, stderr_bytes={len(result.stderr)}\n"
                         + detail.decode(errors="replace"))
    return result.stdout


def verify(pair):
    source, expected = pair
    with tempfile.TemporaryDirectory(prefix="d19-cert-") as location:
        root = Path(__file__).resolve().parent
        clone = Path(location) / "packet"
        cwd = clone / source.parent.relative_to(root)
        cwd.mkdir(parents=True)
        fresh = cwd / source.name
        shutil.copy2(source, fresh)
        if source.suffix == ".gp":
            command = ["gp", "-s", "320000000", "-fq", fresh.name]
        elif source.suffix == ".py":
            for helper in root.rglob("*.py"):
                if helper not in (source, Path(__file__).resolve()):
                    target = clone / helper.relative_to(root)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(helper, target)
            command = [sys.executable, "-B", fresh.name]
        else:
            executable = cwd / "certificate"
            run([os.environ.get("CXX", "c++"), "-O2", "-std=c++17",
                 fresh.name, "-o", str(executable)], cwd)
            command = [str(executable)]
        actual = run(command, cwd)
    target = expected.read_bytes()
    if actual != target:
        diff = difflib.unified_diff(target.decode(errors="replace").splitlines(),
                                    actual.decode(errors="replace").splitlines(),
                                    fromfile="recorded", tofile="replayed", lineterm="")
        raise ValueError("\n".join(diff))
    return hashlib.sha256(actual).hexdigest()


def main():
    root = Path(__file__).resolve().parent
    pairs = []
    for expected in sorted(root.rglob("*.out")):
        if expected.name == "check_triangle_magma.out":
            continue  # Empty stdout from the explicitly unexecuted Magma comparison.
        sources = [expected.with_suffix(ext) for ext in (".cpp", ".gp", ".py")
                   if expected.with_suffix(ext).is_file()]
        if len(sources) != 1:
            raise SystemExit(f"Expected one certificate beside {expected.relative_to(root)}")
        pairs.append((sources[0], expected))
    if not pairs:
        raise SystemExit("No certificates found")
    with concurrent.futures.ThreadPoolExecutor(max_workers=4) as executor:
        results = [executor.submit(verify, pair) for pair in pairs]
        errors = []
        for (source, _), result in zip(pairs, results):
            try:
                print(f"{result.result()}  {source.relative_to(root)}")
            except (OSError, ValueError) as exc:
                errors.append(f"{source.relative_to(root)}: {exc}")
        if errors:
            raise SystemExit("\n".join(errors))
    print(f"Verified {len(pairs)} exact outputs (zero exit status and empty stderr).")


if __name__ == "__main__":
    main()
