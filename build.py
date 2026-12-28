#!/usr/bin/env python3
"""Rebuild Tidal-Camouflage.pdf in a temporary directory with Tectonic."""

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "paper" / "paper.tex"
PDF = ROOT / "Tidal-Camouflage.pdf"
# Match the manuscript date at midnight UTC for reproducible PDF metadata.
EPOCH = "1798416000"  # 2026-12-28 00:00:00 UTC
ISSUE = re.compile(
    r"Overfull \\[hv]box|Missing character|undefined references|multiply defined"
    r"|(?:Citation|Reference) .+ undefined|Rerun to get",
    re.IGNORECASE,
)


def build(offline, check):
    with TemporaryDirectory(prefix="tidal-camouflage-") as directory:
        work = Path(directory)
        shutil.copyfile(SOURCE, work / SOURCE.name)
        command = ["tectonic", "--untrusted", "--keep-logs"]
        if offline:
            command.append("--only-cached")
        subprocess.run(
            [*command, SOURCE.name],
            cwd=work,
            env=dict(os.environ, SOURCE_DATE_EPOCH=EPOCH),
            check=True,
        )
        log = (work / "paper.log").read_text(errors="replace")
        problems = [line for line in log.splitlines() if ISSUE.search(line)]
        if problems:
            raise SystemExit("\n".join(problems))
        pages = re.search(r"Output written on .*?\.(?:xdv|pdf) \((\d+) pages?\b", log)
        if not pages or pages[1] != "6":
            count = pages[1] if pages else "unknown"
            raise SystemExit(f"Expected six pages in {PDF.name}, got {count}.")

        rebuilt = work / "paper.pdf"
        if check:
            if not PDF.is_file() or rebuilt.read_bytes() != PDF.read_bytes():
                raise SystemExit(f"{PDF.name} is missing or differs from the rebuild.")
            print(f"Identical rebuild of {PDF.name}")
        else:
            shutil.copyfile(rebuilt, PDF)
            print(f"Built {PDF.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached TeX resources only")
    parser.add_argument("--check", action="store_true", help="compare without replacing the PDF")
    args = parser.parse_args()
    build(args.offline, args.check)
