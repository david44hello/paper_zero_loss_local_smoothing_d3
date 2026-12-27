#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
"""Verify the target names, comparison file and axiom reports together."""
import csv
import json
import re
import sys
from pathlib import Path

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def targets():
    config = json.loads(Path("comparator.json").read_text())
    names = config["theorem_names"]
    with Path("CLAIM_MAP.tsv").open() as stream:
        mapped = [row["lean_declaration"] for row in csv.DictReader(stream, delimiter="\t")
                  if row["comparator"] == "yes"]
    listed = re.findall(r"^#print axioms (\S+)", Path("PrintAxioms.lean").read_text(), re.M)
    if len(set(names)) != 11 or names != mapped or names != listed:
        raise ValueError("Expected the same eleven distinct names in the map, configuration and probe")
    if set(config["permitted_axioms"]) != AXIOMS:
        raise ValueError("Unexpected axiom allowlist")
    return names


def validate(names, report):
    matches = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    if [name for name, _ in matches] != names:
        raise ValueError("Missing, repeated or unexpected axiom report")
    for name, found in matches:
        if set(found.replace(",", " ").split()) != AXIOMS:
            raise ValueError(f"Unexpected axiom set for {name}: {found}")


def test():
    names = targets()
    good = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n" for name in names)
    validate(names, good)
    for invalid in (good.split("\n", 1)[1], good.replace("propext", "extra", 1), good + good):
        try:
            validate(names, invalid)
        except ValueError:
            continue
        raise AssertionError("Invalid report accepted")
    print("Target checks passed.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--test"]:
        test()
    else:
        validate(targets(), Path(sys.argv[1]).read_text())
