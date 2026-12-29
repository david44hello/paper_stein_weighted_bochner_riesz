#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Check every declaration in the claim map, including the four in PrintAxioms."""
import csv
import json
from pathlib import Path
import re
import subprocess
import sys


ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check_sources():
    for path in sorted(Path(".").rglob("*.lean")):
        if ".lake" in path.parts:
            continue
        source = path.read_text(encoding="utf-8")
        if path == Path("RegistryChallenge.lean"):
            source, count = re.subn(r":= by sorry$", "", source, flags=re.M)
            if count != 4:
                raise SystemExit("Expected four open statements in the challenge")
        forbidden = re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|debug\.skipKernelTC|csimp)\b", source)
        if forbidden:
            raise SystemExit(f"Unexpected {forbidden.group()} in {path}")


def declarations():
    config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
    with Path("CLAIM_MAP.tsv").open(encoding="utf-8") as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    compared = {row["lean_declaration"] for row in rows if row["comparator"] == "yes"}
    if len(compared) != 4 or compared != set(config["theorem_names"]):
        raise SystemExit("Comparator and claim map disagree")
    if set(config["permitted_axioms"]) != ALLOWED:
        raise SystemExit("Unexpected axiom permissions")
    probe = Path("PrintAxioms.lean").read_text(encoding="utf-8")
    if set(re.findall(r"^#print axioms (\S+)$", probe, flags=re.M)) != compared:
        raise SystemExit("The headline probe is incomplete")
    names = {row["lean_declaration"] for row in rows if row["lean_declaration"]}
    if any(not re.fullmatch(r"Stein\.\w+(?:\.\w+)*", name) for name in names):
        raise SystemExit("Malformed declaration name")
    return compared, names - compared


def audit(names, *args, source=None):
    result = subprocess.run(["lake", "env", "lean", *args], input=source, text=True,
                            stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
    if {name for name, _ in reports} != names:
        raise SystemExit("Incomplete axiom report")
    for name, report in reports:
        extra = {entry.strip() for entry in report.split(",") if entry.strip()} - ALLOWED
        if extra:
            raise SystemExit(f"Unexpected axioms in {name} {extra}")


def main():
    check_sources()
    compared, others = declarations()
    if sys.argv[1:] == ["--test"]:
        return
    audit(compared, "PrintAxioms.lean")
    if others:
        source = "import Stein\n"
        source += "".join(f"#print axioms {name}\n" for name in sorted(others))
        audit(others, "--stdin", source=source)


if __name__ == "__main__":
    main()
