#!/usr/bin/env python3
"""Check the proof sources and the kernel axiom lists of all five results."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RESULTS = (
    "Heat.simultaneous_separation",
    "Heat.equal_spectra",
    "Heat.diagonal_oscillation",
    "Heat.local_comparison",
    "Heat.ground_and_gap",
)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"]
    if names not in (list(RESULTS), list(RESULTS[:3])):
        raise SystemExit("Unexpected comparison targets")
    if set(config["permitted_axioms"]) != ALLOWED:
        raise SystemExit("Unexpected axiom configuration")
    forbidden = re.compile(r"\b(?:sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by)\b")
    for source in [*ROOT.glob("*.lean"), *(ROOT / "Heat").rglob("*.lean")]:
        code = source.read_text(encoding="utf-8")
        if source.name == "RegistryChallenge.lean":
            if code.count(":= by sorry") != len(names):
                raise SystemExit("Unexpected number of comparison templates")
            code = code.replace(":= by sorry", "")
        if forbidden.search(code):
            raise SystemExit(f"Check proof source {source.name}")


def check_axioms():
    result = subprocess.run(
        ["lake", "env", "lean", "PrintAxioms.lean"], cwd=ROOT,
        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    print(result.stdout, end="")
    result.check_returncode()
    probes = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    if [name for name, _ in probes] != list(RESULTS):
        raise SystemExit("Unexpected or missing axiom results")
    for name, axioms in probes:
        if {item.strip() for item in axioms.split(",")} - ALLOWED:
            raise SystemExit(f"Unexpected axioms for {name}")
    print("Axiom audit passed for all five results.")


def main():
    check_sources()
    check_axioms()


if __name__ == "__main__":
    main()
