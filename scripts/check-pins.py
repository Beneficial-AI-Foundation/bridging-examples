#!/usr/bin/env python3
"""Check the extraction binaries and Lake checkout revisions before regenerating Lean."""
import argparse
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-only", action="store_true",
                    help="Check Lean dependencies without checking extraction binaries")
args = parser.parse_args()

root = Path(__file__).resolve().parent.parent


def output(*args):
    return subprocess.check_output(args, cwd=root, text=True).strip()


def require(condition, message):
    if not condition:
        raise SystemExit(message)


require((root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.36.0",
        "Unexpected Lean toolchain")
manifest = json.loads((root / "lake-manifest.json").read_text())
expected = {
    "VCVio": "8781becff83faa559bfd1f1abf376d6e3ecd8f2d",
    "aeneas": "bdd300bddcc9704c6c46273d38478ed30af1c5f3",
}
for package in manifest["packages"]:
    name, rev = package["name"], package["rev"]
    require(name not in expected or rev == expected[name], f"Unexpected {name} manifest pin")
    checkout = root / ".lake/packages" / name
    require(output("git", "-C", str(checkout), "rev-parse", "HEAD") == rev,
            f"{name} checkout does not match lake-manifest.json")
require(expected.keys() <= {p["name"] for p in manifest["packages"]},
        "Missing direct dependencies in manifest")
if args.lean_only:
    print("Lean dependency checkouts and pins agree.")
    raise SystemExit(0)

charon_pin = "".join(
    line.strip() for line in (root / ".lake/packages/aeneas/charon-pin").read_text().splitlines()
    if not line.startswith("#")
)
require(charon_pin == "c15e066e00d7e4968a743d5095aa8e14e5a7c530", "Unexpected Charon pin")
require(output(str(root / ".tools/aeneas/charon"), "version") == f"0.1.332 ({charon_pin})",
        "Charon binary does not match the Lean backend's pin")
require(output(str(root / ".tools/aeneas/aeneas"), "-version") ==
        "aeneas nightly-2026.12.04-bdd300b", "Unexpected Aeneas binary")
print("Lean dependency checkouts and extraction binary pins agree.")
