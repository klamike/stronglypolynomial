#!/usr/bin/env python3
"""Check the names and links in the repository's Markdown documentation.

For each Markdown file given (default: the documents listed in DEFAULT_FILES that exist):

  1. every relative link must point to an existing file or directory, and a link with a
     fragment into a Markdown file must hit a heading or an explicit <a id="..."> anchor;
  2. every backticked span that is shaped like a path (ends in "/" or in a known extension,
     or starts with a top-level directory of the repository) must exist in the repository,
     or be listed in UPSTREAM_PATHS or UNTRACKED_PATHS below;
  3. every backticked span that is shaped like an identifier (letters, digits, "_", "'",
     subscript digits, dots; at least two characters) must be a declaration of the Lean
     library in formal/SPLP (theorem, definition, structure, structure field), or be listed
     in one of the allowlists below. A single letter with primes, subscript digits or a
     one- or two-character index (`y'`, `r₀`, `H_t`) is a mathematical variable and is
     skipped. Inside a longer span (a formula such as `Dnew d < (d+1)^6`) each word that
     looks like a declaration name (it contains "_", or a dot after a name of two or more
     letters, or is written in camelCase) is checked in the same way; spans that contain a
     command-line option (` -p1`) are commands and are skipped;
  4. FILES.md, if checked, must link every tracked file of formal/SPLP exactly once;
  5. a comment `<!-- counts: files=N lines=M pinned=P -->` in a document must agree with
     the tracked files of formal/ (number of files in formal/SPLP; lines of those files
     plus SPLP.lean and FinalCheck.lean; `#print axioms` lines in FinalCheck.lean).

Rule 3 is deliberately strict: a backticked word is either a declaration of this library or
it is named here, with the reason. Spans inside code blocks are not checked.

A cited name matches a declaration if it equals the declaration's full name or a suffix of
it at a dot (so `probe_cost` matches `SPLP.probe_cost`, and `no_common_label` matches
`SPLP.RoundingExample.no_common_label`). `{a,b}` and `*` in a span are expanded
(`price_search_k{3,5,6}_approx_const`, `total_cells_k*`).

The declaration index is built by reading the Lean sources as text (declaration keywords,
`namespace`/`section`/`end`), not by running Lean. It proves that a name is declared, not
that the statement says what the prose claims.

Standard library only. Exit status 0 if nothing is missing, 1 otherwise.
"""

import fnmatch
import glob
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN_DIRS = [os.path.join(ROOT, "formal", "SPLP")]
LEAN_FILES = [os.path.join(ROOT, "formal", "SPLP.lean"),
              os.path.join(ROOT, "formal", "FinalCheck.lean")]
PORT_DIR = os.path.join(ROOT, "upstream-patches", "port", "SPLPUpstream")

DEFAULT_FILES = ["README.md", "RESULTS.md", "FILES.md", "upstream-patches/README.md"]

# --- Allowlists -----------------------------------------------------------------------

# Declarations of upstream's Lean development (openai/math, lean/OAI/...), or added to it by
# the patches in upstream-patches/. They are not in this repository's Lean sources; the
# documents cite them as the reports in upstream-patches/ do.
UPSTREAM_DECLS = {
    "strongly_polynomial_optimization",
    "strongly_polynomial_feasibility",
    "strongly_polynomial_feasibility_price_range",   # added by range.patch
    "strongly_polynomial_feasibility_log_price_range",   # added by logwidth.patch
    "logMinorBitPolynomial_le", "logMinorBitPolynomial_gt",   # added by logwidth.patch
    "minorBits", "minorBits_le_logPolynomial", "minorBits_le_polynomial",   # logwidth.patch
    "recursive_query_bound",
    "trial_nodes_le",
    "onlineMinorBitFormula",
    "onlineMinorBitFormulaW",                         # added by core-logwidth.patch
    "onlineMinorBitPolynomial.eval",
    "onlineMinorCompression",
    "OnlineMinorLogCompression",
    "ValidMinorAssignment",
    "ValidEpochCommit",
    "validEpochCommit_of_encoded_signs",
    "GoodRequestRows",
    "minor_transcript_guarantees",
    "minor_transcript_guarantees_logWidth",           # added by core-logwidth.patch
    "fiber_manuscript_value_height_coarse",           # added by w8.patch
    "epoch_realization",
    "epoch_commit_extends_accepted",
    "exists_offline_assignment_of_dissociated_bound",
    "log_bound_lt_cutoff",
    "paperWidth",
    "paperRadius",
    "logWidth",                                       # added by core-logwidth.patch
    "subspaceQueryClock",
    "initializeOnlineEpoch",
    "normal_decision_of_primitives",
    "service_of_online",
    "projection_precision",
    "PriceRange",                                     # added by range.patch
    "MinorAssignments", "AdaptiveRequests", "BitBudget", "Offline",   # upstream modules
    "OAI.Optimization.LinearProgramming.PriceGame.Tree",
}

# Upstream source paths (relative to lean/OAI/Optimization/LinearProgramming in openai/math,
# or added there by a patch).
UPSTREAM_PATHS = {
    "lean/OAI/Optimization/LinearProgramming",
    "lean/OAI/Computability",
    "src/lean/",
    "PriceGame/Model.lean",
    "PriceGame/Complexity.lean",
    "BitRAM/NativePriceEpoch.lean",
    "Geometry/DimensionBounds.lean",
    "Geometry/BorderService.lean",
    "Geometry/Triangular.lean",
    "NormalSubspace/Main.lean",
    "Compression/PinnedPoint.lean",                   # added by w8.patch
    "Compression/",
    "Specification.lean",
    "RAM/Basic.lean",
}

# Paths that exist only after a script has run; not tracked by git.
UNTRACKED_PATHS = {"src/", "upstream-build/", "upstream-build*/", ".lake/"}

# Lean keywords, axioms, tactics and Mathlib names: not declarations of this library.
LEAN_WORDS = {
    "sorry", "propext", "Classical.choice", "Quot.sound", "Classical.choose",
    "norm_num", "Nat.size",
}

# Revision identifiers.
REVISIONS = {"d13f23b7"}   # the Mathlib revision of formal/ and of upstream

# Commands, tools and environment variables.
SHELL_WORDS = {"leanchecker", "PATCH", "CLOCK", "RADIUS", "W8", "SIGMA", "RANGE", "ROWS",
               "MOMENT"}

# Mathematical symbols and words set in code font that are not declarations.
MATH_WORDS = {
    "ok",       # the verifier predicate of the hybrid (a variable of the theorems)
    "width",    # upstream's width parameter (a variable of its theorems)
    "spec",     # the bound variable of strongly_polynomial_feasibility_price_range
}

# Names of Lean modules/namespaces of this library cited without the .lean extension.
MODULE_WORDS = {"SPLP", "RoundingStrict", "RoundingGrid"}

ALLOW = UPSTREAM_DECLS | LEAN_WORDS | SHELL_WORDS | MATH_WORDS | MODULE_WORDS | REVISIONS

# --- Lean declaration index -----------------------------------------------------------

SUB = "₀₁₂₃₄₅₆₇₈₉"
ID_PART = r"[A-Za-z_][A-Za-z0-9_'" + SUB + r"]*"
ID_RE = re.compile(r"^" + ID_PART + r"(?:\." + ID_PART + r")*$")
MATH_VAR_RE = re.compile(r"^[A-Za-z](?:'+|[" + SUB + r"]+|_[A-Za-z0-9]{1,2}'?)?$")
TOKEN_RE = re.compile(r"(?<![A-Za-z0-9_.'" + SUB + r"])[A-Za-z][A-Za-z0-9_'" + SUB + r"]*"
                      r"(?:\.[A-Za-z_][A-Za-z0-9_'" + SUB + r"]*)*")
OPTION_RE = re.compile(r"(?:^|\s)-[A-Za-z]")

FIELD_RE = re.compile(r"^\s+((?:" + ID_PART + r"\s+)*" + ID_PART + r")\s*:[^=]")
CTOR_RE = re.compile(r"^\s*\|\s*(" + ID_PART + r")")
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|unsafe|partial|public|scoped|local)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque|instance)\s+"
    r"(?:\{[^}]*\}\s*)?"          # universe binder: def {u} foo
    r"(" + ID_PART + r"(?:\." + ID_PART + r")*)")
NS_RE = re.compile(r"^\s*namespace\s+(\S+)")
SEC_RE = re.compile(r"^\s*(?:(?:noncomputable|public|private)\s+)*(section|mutual)\b\s*(\S*)")
END_RE = re.compile(r"^\s*end\b\s*(\S*)\s*$")


def looks_like_decl(tok):
    """A word inside a formula that is shaped like a Lean declaration name."""
    if MATH_VAR_RE.match(tok):
        return False
    head = tok.split(".")[0]
    if "." in tok:
        return len(head) > 1          # `B.eval`, `I.card`: a projection of a variable
    return "_" in tok or re.search(r"[a-z][A-Z]", tok) is not None


def lean_sources():
    out = list(LEAN_FILES)
    for d in LEAN_DIRS + [PORT_DIR]:
        if os.path.isdir(d):
            out += [os.path.join(d, f) for f in sorted(os.listdir(d)) if f.endswith(".lean")]
    return [f for f in out if os.path.isfile(f)]


def index_declarations():
    """Return the set of full declaration names (dot-separated) found in the sources."""
    decls = set()
    for path in lean_sources():
        stack = []                # entries: (kind, name)
        in_comment = 0
        parent = None             # structure or inductive whose fields are being read
        with open(path, encoding="utf-8") as fh:
            for line in fh:
                # crude block-comment tracking; good enough to skip docstrings
                code = line
                if in_comment:
                    if "-/" in line:
                        in_comment = 0
                        code = line.split("-/", 1)[1]
                    else:
                        continue
                if "/-" in code:
                    head, tail = code.split("/-", 1)
                    if "-/" not in tail:
                        in_comment = 1
                    code = head
                code = code.split("--", 1)[0]
                if parent and code.strip() and not code[0].isspace():
                    parent = None
                if parent:
                    m = FIELD_RE.match(code) or CTOR_RE.match(code)
                    if m:
                        for field in m.group(1).split():
                            decls.add(parent + "." + field)
                    continue
                m = NS_RE.match(code)
                if m:
                    stack.append(("namespace", m.group(1)))
                    continue
                m = END_RE.match(code)
                if m and stack:
                    stack.pop()
                    continue
                m = SEC_RE.match(code)
                if m and not DECL_RE.match(code):
                    stack.append((m.group(1), m.group(2)))
                    continue
                m = DECL_RE.match(code)
                if m:
                    name = m.group(2)
                    if name.startswith("_root_."):
                        full = name[len("_root_."):]
                    else:
                        prefix = [n for k, n in stack if k == "namespace"]
                        full = ".".join(prefix + [name])
                    decls.add(full)
                    if m.group(1) in ("structure", "inductive", "class"):
                        parent = full
    return decls


def suffix_index(decls):
    """All suffixes at a dot of every declaration name."""
    out = set()
    for d in decls:
        parts = d.split(".")
        for i in range(len(parts)):
            out.add(".".join(parts[i:]))
    return out

# --- Markdown scanning ----------------------------------------------------------------

FENCE_RE = re.compile(r"^\s*(```|~~~)")
INDENTED_CODE_RE = re.compile(r"^(?: {4}|\t)\S")
SPAN_RE = re.compile(r"`([^`\n]+)`")
LINK_RE = re.compile(r"\[(?:[^\]\[]|\[[^\]]*\])*\]\(([^)\s]+)\)")
HEADING_RE = re.compile(r"^(#{1,6})\s+(.*?)\s*#*\s*$")
ANCHOR_RE = re.compile(r"<a\s+(?:id|name)=\"([^\"]+)\"")
PATH_EXT = (".lean", ".md", ".sh", ".py", ".patch", ".txt", ".html", ".toml", ".json")


def expand_braces(s):
    m = re.search(r"\{([^{}]*,[^{}]*)\}", s)
    if not m:
        return [s]
    out = []
    for alt in m.group(1).split(","):
        out += expand_braces(s[:m.start()] + alt.strip() + s[m.end():])
    return out


def slug(heading):
    """GitHub's anchor for a heading (approximation: enough for ASCII headings)."""
    text = re.sub(r"`", "", heading)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = text.strip().lower()
    text = "".join(c for c in text if c.isalnum() or c in " -_")
    return text.replace(" ", "-")


def scan_markdown(path):
    """Return (spans, links, anchors): lists of (lineno, text) and the set of anchors."""
    spans, links, anchors = [], [], set()
    seen = {}
    fenced = False
    prev_blank = True
    with open(path, encoding="utf-8") as fh:
        for no, line in enumerate(fh, 1):
            if FENCE_RE.match(line):
                fenced = not fenced
                continue
            if fenced:
                continue
            blank = not line.strip()
            if INDENTED_CODE_RE.match(line) and prev_blank and not line.lstrip().startswith(("-", "*", "|")):
                # an indented code block (four spaces after a blank line): not checked
                continue
            prev_blank = blank
            for a in ANCHOR_RE.findall(line):
                anchors.add(a)
            h = HEADING_RE.match(line)
            if h:
                s = slug(h.group(2))
                n = seen.get(s, 0)
                seen[s] = n + 1
                anchors.add(s if n == 0 else "%s-%d" % (s, n))
            for m in SPAN_RE.finditer(line):
                spans.append((no, m.group(1).strip()))
            for m in LINK_RE.finditer(line):
                links.append((no, m.group(1)))
    return spans, links, anchors


PATH_RE = re.compile(r"^[A-Za-z0-9_.*-]+(?:/[A-Za-z0-9_.*-]+)*/?$")
TOP_DIRS = ("formal", "scripts", "upstream-patches", "docs", "src", "lean", "port", "notes")


def looks_like_path(s):
    """`formal/SPLP/Defs.lean`, `Defs.lean`, `src/`, `*.patch`; not `1/3` or `G/2`."""
    if not PATH_RE.match(s):
        return False
    if s.endswith(PATH_EXT) or s.endswith("/"):
        return True
    return "/" in s and s.split("/")[0] in TOP_DIRS


def path_exists(s, md_dir):
    """A cited path exists relative to the repository root, the document, or formal/SPLP."""
    if s in UPSTREAM_PATHS or s in UNTRACKED_PATHS:
        return True
    cands = [os.path.join(ROOT, s), os.path.join(md_dir, s),
             os.path.join(ROOT, "formal", "SPLP", s), os.path.join(ROOT, "formal", s),
             os.path.join(ROOT, "upstream-patches", s), os.path.join(ROOT, "scripts", s)]
    if "*" in s:
        return any(glob.glob(c) for c in cands)
    return any(os.path.exists(c) for c in cands)


def tracked(prefix):
    """Tracked files under a path of the repository (all files there if git is unavailable)."""
    try:
        out = subprocess.run(["git", "-C", ROOT, "ls-files", prefix], capture_output=True,
                             text=True, check=True).stdout.split("\n")
        files = [f for f in out if f]
        if files:
            return files
    except (OSError, subprocess.CalledProcessError):
        pass
    full = os.path.join(ROOT, prefix)
    if os.path.isdir(full):
        return [prefix + "/" + f for f in sorted(os.listdir(full))]
    return [prefix] if os.path.isfile(full) else []


def count_lines(rel):
    with open(os.path.join(ROOT, rel), "rb") as fh:
        return fh.read().count(b"\n")


def check_files_page(rel, links, missing):
    """Rule 4: every tracked Lean file of formal/SPLP is linked exactly once."""
    want = sorted(f for f in tracked("formal/SPLP") if f.endswith(".lean"))
    got = [t for _, t in links if t.startswith("formal/SPLP/") and t.endswith(".lean")]
    for f in want:
        if got.count(f) == 0:
            missing.append("%s: file of formal/SPLP not listed: %s" % (rel, f))
        elif got.count(f) > 1:
            missing.append("%s: file listed %d times: %s" % (rel, got.count(f), f))
    for f in sorted(set(got) - set(want)):
        missing.append("%s: listed but not a tracked file: %s" % (rel, f))
    return len(want)


COUNTS_RE = re.compile(r"<!--\s*counts:\s*files=(\d+)\s+lines=(\d+)\s+pinned=(\d+)\s*-->")


def check_counts(rel, text, missing):
    """Rule 5: the counts stated in a document agree with the tracked files of formal/."""
    m = COUNTS_RE.search(text)
    if not m:
        return None
    lean = [f for f in tracked("formal/SPLP") if f.endswith(".lean")]
    files = len(lean)
    lines = sum(count_lines(f) for f in lean + ["formal/SPLP.lean", "formal/FinalCheck.lean"])
    with open(os.path.join(ROOT, "formal", "FinalCheck.lean"), encoding="utf-8") as fh:
        pinned = sum(1 for line in fh if "#print axioms" in line)
    actual = (files, lines, pinned)
    stated = tuple(int(x) for x in m.groups())
    if stated != actual:
        missing.append("%s: counts comment says files=%d lines=%d pinned=%d, the repository has "
                       "files=%d lines=%d pinned=%d" % ((rel,) + stated + actual))
    return actual


def main(argv):
    files = argv[1:] or [f for f in DEFAULT_FILES if os.path.isfile(os.path.join(ROOT, f))]
    decls = index_declarations()
    known = suffix_index(decls)
    missing = []
    anchors_of = {}
    counts = {"links": 0, "paths": 0, "names": 0, "allowed": 0}
    used_allow = set()

    def anchors(md):
        md = os.path.normpath(md)
        if md not in anchors_of:
            anchors_of[md] = scan_markdown(md)[2] if os.path.isfile(md) else set()
        return anchors_of[md]

    for rel in files:
        md = rel if os.path.isabs(rel) else os.path.join(ROOT, rel)
        if not os.path.isfile(md):
            missing.append("%s: file not found" % rel)
            continue
        md_dir = os.path.dirname(md)
        spans, links, _ = scan_markdown(md)
        if os.path.basename(md) == "FILES.md":
            n = check_files_page(rel, links, missing)
            print("%s: compared with the %d tracked Lean files of formal/SPLP" % (rel, n))
        with open(md, encoding="utf-8") as fh:
            actual = check_counts(rel, fh.read(), missing)
        if actual:
            print("%s: counts comment compared with files=%d lines=%d pinned=%d" % ((rel,) + actual))
        for no, target in links:
            if re.match(r"^[a-z][a-z0-9+.-]*:", target):      # http:, https:, mailto:
                continue
            counts["links"] += 1
            pathpart, _, frag = target.partition("#")
            dest = os.path.normpath(os.path.join(md_dir, pathpart)) if pathpart else md
            if not os.path.exists(dest):
                missing.append("%s:%d: link target does not exist: %s" % (rel, no, target))
            elif frag and dest.endswith(".md") and frag not in anchors(dest):
                missing.append("%s:%d: no such anchor: %s" % (rel, no, target))
        for no, span in spans:
            for s in expand_braces(span):
                if looks_like_path(s):
                    counts["paths"] += 1
                    if not path_exists(s, md_dir):
                        missing.append("%s:%d: path does not exist: `%s`" % (rel, no, s))
                    continue
                if "*" in s and "_" in s and ID_RE.match(s.replace("*", "x")):
                    counts["names"] += 1
                    if not any(fnmatch.fnmatchcase(k, s) for k in known):
                        missing.append("%s:%d: no declaration matches `%s`" % (rel, no, s))
                    continue
                if not ID_RE.match(s):                         # a formula or a command
                    if OPTION_RE.search(s):
                        continue
                    for tok in TOKEN_RE.findall(s):
                        tok = tok.rstrip("_")
                        if not looks_like_decl(tok):
                            continue
                        if tok in known:
                            counts["names"] += 1
                        elif tok in ALLOW:
                            counts["allowed"] += 1
                            used_allow.add(tok)
                        else:
                            missing.append("%s:%d: in `%s`: not declared in formal/SPLP and "
                                           "not allowlisted: %s" % (rel, no, s, tok))
                    continue
                if len(s) < 2 or MATH_VAR_RE.match(s):
                    continue                                   # a variable
                if s in known:
                    counts["names"] += 1
                elif s in ALLOW:
                    counts["allowed"] += 1
                    used_allow.add(s)
                else:
                    missing.append("%s:%d: not declared in formal/SPLP and not allowlisted: `%s`"
                                   % (rel, no, s))

    print("checked: %s" % ", ".join(files))
    print("Lean declarations indexed: %d (from %d files)" % (len(decls), len(lean_sources())))
    print("relative links checked: %d; path spans: %d; names found in formal/SPLP: %d; "
          "allowlisted spans: %d (%d distinct)"
          % (counts["links"], counts["paths"], counts["names"], counts["allowed"],
             len(used_allow)))
    unused = sorted(ALLOW - used_allow) if len(argv) == 1 else []
    if unused:
        print("allowlist entries not used by these documents: %s" % ", ".join(unused))
    if missing:
        print("NOT FOUND (%d):" % len(missing))
        for m in missing:
            print("  " + m)
        return 1
    print("nothing missing")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
