# Project instructions

This repository works on lowering the complexity of the algorithm in the OpenAI preprint
"Strongly polynomial linear programming" (24 November 2026, github.com/openai/math). Read
`README.md` for the results and `docs/index.html` for the public overview. These instructions
apply to every agent working here, including subagents.

## The ground rule

**An argument counts only if it is a Lean theorem.** A result is a statement that compiles
with no `sorry`, depends only on `propext`, `Classical.choice` and `Quot.sound`, and says what
the prose claims. Everything else (estimates, readings of the preprint, simulations, reports by agents)
stays in `notes/` (git-ignored) and is never presented as a result. The public documents
(`README.md`, `RESULTS.md`, `FILES.md`, `upstream-patches/`, the site) state only theorems,
compiled patches and ideas ruled out by a theorem. Where a theorem takes a hypothesis, or a
question is open, say "not proved". Do not write "not formalized" remarks next to results:
formalize the remark first, or leave it in `notes/`.

## Layout

| Path | What it is |
| --- | --- |
| `formal/` | The Lean library `SPLP` (Lean v4.34.1, Mathlib `d13f23b7`, the same pair as upstream). `SPLP/Summary.lean` holds the statements to read. `FinalCheck.lean` pins the axioms of every headline theorem. |
| `README.md`, `RESULTS.md`, `FILES.md` | The short overview; the full results by topic; the Lean files, one line each. |
| `upstream-patches/` | Patches against upstream's Lean development, one report per patch, and the scripts that rebuild it (`build-full.sh` applies them in order). |
| `upstream-build*/` | Local build trees of upstream's development. Not tracked, large, disposable. |
| `src/` | Reference checkout of openai/math. Not tracked. Never edit it. |
| `docs/` | The project site (GitHub Pages), one static page. |
| `scripts/` | `check-formal.sh` (final check of the library), `fetch-upstream.sh`. |

## Rules for Lean work

1. **Done means:** the build passes, no `sorry`, the three standard axioms only, and no
   statement was changed that you were not asked to change.
2. `sorry` is the only placeholder while working. Never `axiom`, `admit`, `native_decide`,
   `decide +native`, `bv_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`. Do not add
   `macro`, `syntax`, `elab`, `run_cmd` or `#eval` to library files: Lean runs code while it
   elaborates. No `set_option maxHeartbeats` without a comment that says why.
3. **Statements are frozen.** If you were given a statement to prove, prove exactly that. If
   it looks false or unprovable, stop and report it, with a counterexample if you can find
   one. Do not weaken it, add hypotheses, change a definition it uses, or move the difficulty
   into a helper with a `sorry`.
4. A new hypothesis bundle or predicate needs a witness: an instance in Lean showing it can
   hold in a non-degenerate case.
5. Before claiming Mathlib lacks a lemma, try at least three different searches (see the
   tools below), and `#check` every name you intend to use.
6. Stuck means the same file, line and error twice. Then change approach, and if that fails
   report what you tried, the exact goal state, and the best partial result. Leave time to
   write that report.
7. Keep files small (a few hundred lines) and give each a module docstring that says what it
   proves. Put a headline theorem's docstring in terms of what the statement literally says.

## Building

- One `lake build` at a time per directory. Never start a build in a directory another agent
  is using.
- `lake env lean File.lean` checks a single file without writing build outputs, so it is safe
  to run in parallel on leaf files. It reads the existing `.olean` of every import: after an
  imported file changes, its result means nothing until `lake build` has been run.
- Long builds run in the background with a log file. A full rebuild of an upstream tree takes
  20 to 30 minutes.
- Before reporting a result in `formal/`: run `scripts/check-formal.sh` (source scan, build
  with `FinalCheck`, kernel replay with `leanchecker`; `NOCHECKER=1` skips the replay, which
  is slow). Add every new headline theorem to `formal/FinalCheck.lean`.
- Do not run `lake update` or `lake exe cache get`, and do not download or install anything,
  unless the user asked for it.

## Lean tools (MCP server `lean-lsp`)

Configured in `.mcp.json`. If the tools are not available in your session, work without them
and say so; do not try to install anything.

- Always pass **absolute file paths**. The server picks the Lean project from the path, so
  the same tools work in `formal/` and in an `upstream-build*/` tree.
- `lean_goal` (goal before and after a line), `lean_diagnostic_messages`,
  `lean_multi_attempt` (try several tactics at a position without editing the file),
  `lean_code_actions` (resolved `exact?`/`simp?` suggestions), `lean_hover_info`,
  `lean_file_outline`.
- Search: `lean_local_search` (this project and its dependencies, by name) and `lean_loogle`
  (Mathlib by type pattern; it runs locally and never falls back to the remote service).
- `lean_verify` prints a theorem's axioms and scans for unsafe constructs;
  `lean_minimal_hypotheses` reports hypotheses a proof does not need, which is a quick test
  for a vacuous or over-assumed statement.
- Disabled on purpose: `lean_build` (builds are serialized by hand, see above) and the
  remote search tools `lean_leansearch`, `lean_leanfinder`, `lean_hammer_premise`, which send
  queries or goals to outside services.
- A tool result is a hint, not a proof. Only the build counts.

## Working on upstream's development

- The newest verified tree is `upstream-build-logwidth/` (all nine patches). Work on a copy
  of it (`cp -cR`), one copy at a time, and delete the copy when the patch has landed; or
  rebuild a tree with `upstream-patches/build-full.sh`.
- Upstream's statement files must stay byte-identical to `src/lean/`:
  `Specification.lean`, `RAM/Basic.lean`, and the statements of
  `strongly_polynomial_optimization` and `strongly_polynomial_feasibility`. No theorem is
  deleted or weakened. Where the machine-model layer only needs an upper bound, keep the old
  formula and prove `new ≤ old`.
- A patch is finished when: both top-level targets build, `#print axioms` shows the three
  standard axioms for both, the patch (`diff -ruN` against the tree it started from, with
  `a/OAI/...` and `b/OAI/...` headers) round-trips with `patch -p1`, and a report lists every
  edit and every changed statement, saying who supplies each new hypothesis.
- Say whether a change reaches the top-level procedure or only an intermediate theorem. The
  top-level statements are existential in their polynomials, so an improvement is invisible
  there unless a theorem records it.

## Delegating to subagents

- Give each agent its own workspace **and its own scratch directory**. Two agents once
  overwrote each other's helper script in a shared scratch folder.
- **Never copy Mathlib.** A workspace for Lean work is made with
  `scripts/new-workspace.sh DEST`: it copies the sources and the library's own build
  directory (copy-on-write) and links `DEST/.lake/packages` to the one shared
  `formal/.lake/packages`. Do not `cp -R` or `cp -cR` the `formal/` folder or any `.lake`
  folder. In a workspace never run `lake update`, `lake exe cache get` or `lake clean`: they
  act on the shared packages.
- **Clean up.** Delete a workspace as soon as its results are merged or saved; the
  orchestrating session checks for leftovers at the end of every batch. Full copies of an
  upstream build tree are about 13 GB each: keep at most one besides the verified tree, and
  delete it when its patch has landed.
- A brief contains: the exact target (statements in a file, or the quantity to lower), the
  files the agent owns, these rules or a pointer to this file, what is already verified, the
  approaches that already failed, and what to hand back (a report file, a patch, a short
  summary that says explicitly what was built and what was not).
- Processes: stop only processes you started yourself, by PID. Never use `pkill`, `killall`
  or a pattern match; another agent may be running a script with the same name (this has
  happened). Before you finish, check that none of your worker processes is still running;
  orphaned workers have been found using four cores an hour after their agent ended.
- Tell agents that a partial or negative outcome is acceptable and should be reported as
  such.
- For a new conjecture, try to refute it cheaply first (exact arithmetic on small cases,
  extreme parameters, a simulation). A Lean-checked counterexample is a result.
- An agent's report is not evidence. Before a result is committed or described anywhere, the
  orchestrating session rebuilds it, prints the axioms itself, and compares the statements
  with what was asked.

## Writing about results (README, site, commit messages)

- Every claim carries one of three labels: Lean theorem, compiled patch, ruled out (by a
  theorem). An inference drawn from a theorem is not a theorem, and is not written down as
  if it were.
- State bounds with every factor the theorem has (for example `2 r₀ (2N)^46`, not
  `(2N)^46`), and every hypothesis a reader would not assume. Say "at most" only when the
  theorem does.
- Say what is and is not new. If a bound is already in the preprint or in upstream's
  development, say so.
- When a result lands, fails, or a claim turns out to be wrong, update the documents in the
  same batch of commits: the results table in `README.md` (short), the full statement in
  `RESULTS.md` (by topic, with a stable `result-N` anchor), `FILES.md` for new Lean files,
  `upstream-patches/README.md` for patches, and `docs/index.html`. Then run
  `python3 scripts/check-readme-names.py`, which fails if a cited Lean name or link does
  not exist or the counts in `README.md` have drifted. Corrections are dated and left
  visible.
- Record a dead end in the public documents only when a theorem shows why it fails;
  otherwise record it, with the exact reason, in `notes/`.

## Git

- Commit each verified result as it lands and push `main`. Opening pull requests and
  force-pushing need the user's say-so.
- Never commit `upstream-build*/`, `src/`, `.lake/` or build logs.
