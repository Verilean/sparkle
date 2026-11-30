#!/usr/bin/env python3
"""Refuse tutorial Markdown lines that hang `xlean-convert --site`.

The site renderer (xeus-lean src/Convert.lean, renderMarkdownBlock) knows
headings `# `..`#### `, fences, `- `/`* ` lists, `> ` quotes, `|` tables
(a `|` line followed by a `|` line containing `-`) and raw `<` HTML.  Any
other line goes to the paragraph branch, which stops before a line that
starts with `#`, `|`, `- `, `* `, `> ` or a fence.  So a line such as
`#190 on main` or `##### x`, or a lone `|` line, is never consumed and the
renderer loops until it runs out of memory (the main-only "Doc: build
tutorial site" step in build.yml is killed with exit 137).  Pull requests
skip that step, so this check runs on every pull request instead.

  python3 -I scripts/ci/tutorial_md_lines.py   # exit 1 and list the lines
"""
import pathlib
import re
import sys

HEADING = re.compile(r"#{1,4} ")


def stuck(lines, i):
    t = lines[i].lstrip(" \t")
    if t.startswith("#"):
        return not HEADING.match(t)
    if t.startswith("|"):
        nxt = lines[i + 1].lstrip(" \t") if i + 1 < len(lines) else ""
        return not (nxt.startswith("|") and "-" in nxt)
    return False


def main():
    bad = []
    files = sorted(pathlib.Path("docs/tutorial/md").glob("Ch*.md"))
    for f in files:
        lines = f.read_text(errors="replace").split("\n")
        fence = False
        i = 0
        while i < len(lines):
            t = lines[i].lstrip(" \t")
            if t.startswith("```"):
                fence = not fence
            elif not fence:
                if t.startswith("|") and not stuck(lines, i):
                    # a table: the renderer consumes every following `|` line
                    i += 2
                    while i < len(lines) and lines[i].lstrip(" \t").startswith("|"):
                        i += 1
                    continue
                if stuck(lines, i):
                    bad.append(f"{f}:{i + 1}: {lines[i][:70]}")
            i += 1
    for b in bad:
        print(b)
    if bad:
        sys.exit("these lines hang xlean-convert --site (see the docstring); "
                 "rewrap so the line does not start with # or a lone |")
    print(f"tutorial Markdown: {len(files)} chapters, no line that hangs the site renderer")


if __name__ == "__main__":
    main()
