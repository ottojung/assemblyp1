# L-uniform soundness for the dense `R4` branch at 5% (#506)

Status: **work in progress research note**, session 49, 2026-12-11,
branch `research/506-s49-r4big-20261211`, based on
`origin/optimal-noisy`. It studies `(P-sound)` of the dense branch
covering `R4 = {h >= K4}` at exactly `epsilon = 1/20`, and asks whether
the promise constant can be made absolute in `L`. No Lean
formalization, no manuscript change, no milestone completion.

## 0. Setting (source facts)

Use the benchmark of
[joint-input-linear-goal-506.md](joint-input-linear-goal-506.md):
primitive circular DNA truths of unknown length `h >= L >= 2` with a
singleton own-length `L`-spectrum fibre, `n` iid oriented uniform-start
reads of common length `L` with 5% symmetric substitution
`K(a,a) = 19/20`, `K(a,b) = 1/60` for `a != b`, an estimator that gets
neither `h` nor `B`, and the minimax requirement `N*(B,L,delta)` of
Definition P in [composition3-promise-506.md](composition3-promise-506.md)
Sec. 1.2, whose comparator may use `B`.

Definitions (source facts): `V = 3307/3136`, `D = 4^L`,
`K = ceil(L sqrt(V^L))`,
`K4 = max(64 K, ceil((D K L)^(1/4)))`, `R4 = {h >= K4}`. Thus `R4` is
exactly `{h >= 64K} cap {h^4 >= D K L}` (`X4`).

Definition P and Definition V are those of
[composition3-promise-506.md](composition3-promise-506.md) Sec. 3.2,
audited in [composition3-audit-506.md](composition3-audit-506.md).

## 1. Question

The dense branch [projected-dense-prefix-506.md](projected-dense-prefix-506.md)
(`#553`, P17) gives `(P-complete)` on all of `R4` with an absolute
completeness constant `c_6`, and its `(P-sound)` is listed OPEN in
composition3 Sec. 6.4. The fixed-`L` coordinate-certificate branch
`F*` of [short-read-long-genome-506.md](short-read-long-genome-506.md),
repaired in [short-read-long-genome-final-506.md] (on
`research/506-s49-r4fix-20261211`), proves `(P-sound)` at each fixed
`L` with

```
C0'(L) = 2 C0(L),   C0(L) >= c L^2 (961/196)^L,
```

so its promise constant diverges in `L`. This note asks whether an
`L`-uniform verifier can give an absolute `C0` on all of `R4`, and if
not, what exactly fails.

## 2. What remains

Open. This file is committed as a checkpoint and is extended below.
