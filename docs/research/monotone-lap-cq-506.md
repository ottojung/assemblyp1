# Explicit C_Q for monotone rounded spectra and lap certification (#506)

Status: **proved bound / audit repair note** (R-MLC-1), 2026-12-25.
Repairs the unquantified "sufficiently large fixed integer C=C_Q" in
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md) §1/§2/§5/§6
(row 29 / R-V2-5 in
`list-completeness-map-v2-506.md` (on `origin/research/506-s51-mapv2fix-20261225`, R-V2-5)).
No milestone 2 completion claim; this does not change the note's subclass
theorem, only makes its read constant explicit.

## 1. Question

The monotone-lap note states: "For a sufficiently large fixed integer C=C_Q,
..." and uses C in the dense coarse-estimation guards and in the fine-stage
Chebyshev budgets.  R-V2-5 flags this as unquantified (like rows 17--24).
What explicit integer C_Q(Q) makes every use in the note true as stated?

## 2. Result (proved)

Fix Q>=1 as in the monotone-lap note and let

    K_Q := 8*Q^2*16^Q + 2,
    C_Q(Q) := 160000 * K_Q.

Then C_Q(Q) is an admissible integer value for the constant C=C_Q in
[monotone-lap-certificate-506.md](monotone-lap-certificate-506.md), for
every fixed Q>=1 and every branch (A), (B), (C), (E) of that note.

In particular C_Q(1)=20,800,000 covers (A), (B) and (E); C_Q(4)=1,342,177,280,000
covers Q<=4 as used by the note's (C) construction.  The formula is monotone
in Q.

This is an explicit sufficient bound, not a claimed optimum.

## 3. Derivation (traces every use of C)

Hypotheses (from the note): primitive circular S, |S|=h>=L>=2, singleton
own-length L-spectrum fibre, t>=3 integer, n reads, Q>=1 fixed, and (D):
`h^4 >= L D`, `h^2 >= L^2 V^L`, with `V=3307/3136`, `D=4^L`.  The algorithm
defines U as the largest integer with `C U^4 t <= nL` (saturating binary
search) and falls back to A^L when guards fail.  The target budget is
`n >= C h^4 t/L` (1).

### 3.1  U>=h and basic guards

If (1) holds, `C h^4 t <= nL`, hence U>=h by maximality of U.  Also
`n >= C h^4 t/L >= C*L^3*t >= 24*C >= 48`, so `n>=4` and `n1=floor(n/2) >= n/3`.
Since `U>=h>=L`, the U<L fallback does not trigger.  Since `t <= nL/(C h^4) <= n`,
the t>n fallback does not trigger.

### 3.2  Dense allocation guard D <= n/4

(D) gives `D <= h^4/L`.  With (1) and t>=3, `n >= 3*C*D >= 6*D`, so
`D <= n/6 <= n/4`.  (Needs only C>=2.)

### 3.3  Bernstein/histogram guard

The note requires `n1 >= 16384 * U^2 * V^L * a`, where `a := t+2L+8`.
Using `n1 >= n/3` and `n >= C*U^4*t/L` (by definition of U),

    n1 >= C*U^4*t/(3L).

It suffices that

    C*U^4*t/(3L) >= 16384 * U^2 * V^L * a,
    i.e. C >= 49152 * L * V^L * a / (U^2 * t).

By (D) and U>=h, `V^L <= h^2/L^2 <= U^2/L^2`, hence `L*V^L/U^2 <= 1/L`.
Also `a/t = 1 + (2L+8)/t <= (2L+11)/3` for t>=3.  Therefore

    49152 * L * V^L * a / (U^2 * t) <= 49152 * (2L+11)/(3L) <= 122880

for all L>=2 (the maximum of `(2L+11)/(3L)=2/3+11/(3L)` over L>=2 is 5/2 at L=2).
Thus C>=122880 is sufficient for this guard.  (The note's own looser chain
`a <= 3Lt` gives C>=147456; both are below C_Q(Q).)

### 3.4  Fine-stage group/size guards

The note sets `g := t+4` and `m := floor(n2/g)`.  Since t>=3, `g <= 7t/3`.
Also `n2 = ceil(n/2) >= n/2`.  From (1), `n >= C*h^4*t/L >= 8*C*t`; since
`C>=2` and `t>=3`, this gives `8*C*t >= 4t+16 = 4g`, hence `n2 >= 2g` and

    m = floor(n2/g) >= n2/(2g) >= n/(4g) >= 3n/(28t).

With `n >= C*U^4*t/L` this gives

    m >= 3*C*U^4/(28L).

### 3.5  Short-pattern Chebyshev guard (cases B, C)

For a pattern of degree `r <= 2Q` and span `b <= L/2`, the note proves

    Var(Z) <= r^2*R^2/q + d^2/q^2 <= K_Q * d^2/L,
    R = 2^(2Q), q = L-b >= L/2, K_Q = 8*Q^2*R^2 + 2 = 8*Q^2*16^Q + 2.

Chebyshev at error `d/(16U^2)` gives per-group failure probability <=1/64 if

    m >= 2^14 * K_Q * U^4 / L.

Using 3.4, this is ensured by

    3*C/(28) >= 16384 * K_Q,
    i.e. C >= 458752*K_Q/3.

Since `C_Q(Q)=160000*K_Q >= 458752*K_Q/3` (160000 >= 152917.34...), this holds.

For (B), the common-multiple construction gives degree r<=2 (effective Q=1) or
the same J<=Q construction with Q=1; the fixed Q>=1 bound C_Q(Q) is sufficient.

### 3.6  Large-gap Chebyshev guard (case E)

The large-gap branch needs `m >= 1024 * U^4/L` (from
`16*V^L*U^4/(m*Delta^2) <= 16*U^4/(m*L) <= 1/64`, using Delta^2 >= L*V^L).
By 3.4 this needs `3*C/28 >= 1024`, i.e. C >= 28672/3, which is weaker than 3.5.

### 3.7  Case (A) and the no-fine-stage path

If the eligible-length list is a singleton, the algorithm returns it before
any fine-stage branch; the only C-dependent guards are 3.1--3.3, which are
covered.

## 4. Consequence for R-V2-5

The map's R-V2-5 concern ("row 29's read constant is unquantified/judgement
like rows 17-24") is narrowed: row 29 now has an explicit sufficient formula
`C_Q(Q) = 160000*(8*Q^2*16^Q+2)`.  The constant is exponentially large in Q
(through 16^Q) and is therefore a proof-hygiene constant, not a practical one;
this is the same role as the note's other absolute constants.  The remaining
judgement in the monotone-lap note is mathematical (the subclass hypotheses
and the open full regime), not the read-constant quantification.

## 5. Verifier

Run:

    python3 docs/research/verify_506_monotone_lap_cq.py

The script checks the Bernstein guard bound, the Chebyshev/fine-stage bound,
the small guards (D<=n/4, n2>=2g, t<=n, U>=L), the a<=3Lt bound, the V
sanity, the event-count bound, and representative admissible instances for
Q in {1,2,4,8} (including exact U computation, V^L rational arithmetic, and
all guards).  `--mutate` replaces C_Q(Q) by 160000 (drops the K_Q factor) and
must fail.  Runtime is under a second.

## 6. Evidence

- Proof derivation: this note, §3.1--3.7.
- Finite verifier: `verify_506_monotone_lap_cq.py` (prints `OK`; `--mutate` fails).
- Source audited note: `monotone-lap-certificate-506.md` (PASS, 2026-12-11).
- Map audit flag: `list-completeness-map-v2-506-review.md`, R-V2-5.

## 7. Non-claims

- No claim that C_Q(Q) is optimal.
- No claim that the monotone-lap subclass is widened.
- No milestone 2 completion claim.
- No Lean formalization claim.
