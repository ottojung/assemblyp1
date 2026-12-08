# Clean milestone 1 — session 8, 2026-12-08

Scope: #506 only; no change to model, paper, or main.

## Verified progress

- Concrete graph preprocessing now discharges RealizablePrepValid, including actual shared representative assignment, flags, and second-block counts through a bounded terminal-ID table. competitiveClean has only SuffixValid as an implementation correctness hypothesis.
- The representative loop has at most E writes and 3E outer/recursive visits, including terminating visits, without graph-realizability assumptions. This is not yet a full graph-preprocessing runtime bound.
- Integrated actual weighted Euler-stack operation accounting.
- Checked graph regression: all 306 (ternary circular word, read length) cases for word lengths 2–4, against reference assignments and direct counts. Larger interpreted regression was stopped for cost, not counted as a pass.
- Suffix append: class splitting, longest repeated suffix and clone guards, prefix persistence, substring coverage, end-position class identity, live-state chain-image reduction, and the strong invariant at arbitrary initial capacity are verified.
- The combined audit of key theorems uses only propext, Classical.choice, Quot.sound.

## Remaining gate

Prove the actual successful append preserves StrongInv (including transition spelling and prefix representatives); connect it to SuffixValid and chain-image coverage. Then discharge remaining concrete word-RAM runtime costs and run full CI. The suffix write bound remains conditional. Do not merge incomplete results into main. Full CI deferred because workspace disk usage is 98%. Previous full-capacity/shared-label chain argument was replaced with a live-forest argument with explicit cross-append transition hypothesis.
