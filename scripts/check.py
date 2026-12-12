"""Replay the comparison with the independent checkers shipped with Lean 4.35.0."""

import json
import os
from pathlib import Path
import subprocess
import tempfile


def main():
    root = Path(__file__).resolve().parents[1]
    prefix = subprocess.check_output(
        ["lean", "--print-prefix"], cwd=root, text=True
    ).strip()
    binaries = Path(prefix) / "bin"
    suffix = ".exe" if os.name == "nt" else ""
    config = json.loads((root / "comparator.json").read_text(encoding="utf-8"))
    kernels = {name: binaries / (binary + suffix)
               for name, binary in (("con-ron", "con-ron"), ("nanoda", "nanoda_bin"))}
    for binary in kernels.values():
        if not binary.is_file():
            raise SystemExit(f"Checker missing from the selected Lean toolchain: {binary}")
    config["external_kernels"] = {name: [str(path)] for name, path in kernels.items()}
    lake_dir = root / ".lake"
    lake_dir.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="comparison-", dir=lake_dir) as temporary:
        path = Path(temporary) / "comparator.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        command = [str(binaries / ("lake" + suffix)), "comparator",
                   "--config", str(path.relative_to(root))]
        print(" ".join(command), flush=True)
        return subprocess.run(command, cwd=root).returncode


if __name__ == "__main__":
    raise SystemExit(main())
