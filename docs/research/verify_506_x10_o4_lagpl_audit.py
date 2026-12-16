#!/usr/bin/env python3
"""Independent exact checks for the audit of x10-o4-lagpl-506.md.

Written for the audit from the definitions in the note; it shares no code
with the author's verify_506_x10_o4_lagpl.py.  Standard library and
fractions.Fraction only; exact integer/rational arithmetic; no floating
point in any decision; the only "random" reads are a deterministic
xorshift pattern in block [C], used to compare three ways of counting.

Blocks:
  [A] Theorem GROW-IMP-PL constants and the gate arithmetic;
  [B] exact variance/covariance of the min-side counts, and the failure
      of Var(X-Z) <= Var X + Var Z at L=20000 (the repaired step);
  [C] position-list counts equal the full double loop, and cost floors;
  [D] literal H_d facts, with the exact mean separation, at L=20000;
  [E] T-conditioned exact means (the labelled-heuristic arithmetic);
  [F] note-text and gap-map facts (repairs, O4 still OPEN, AUDIT-STATUS);
  [G] the u-instantiation algebra.
"""
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent
CHECKS = 0


def need(claim, name):
    global CHECKS
    CHECKS += 1
    if not claim:
        raise AssertionError("failed: " + name)


ALPHA = Q(1, 60)
BETA = Q(14, 15)
L0 = 20000

# ---------------------------------------------------------------- [A]
K_GATE = Q(15000) * 200 * Q(12500, 49)  # coefficient at fixed u
K_PL = K_GATE * Q(7, 6)
K_FWD = Q(15000) * 80 * Q(12500, 49) * Q(7, 6)
K_GROW = Q(20000) * 250 * Q(50, 49) * Q(7, 6)

need(K_PL == Q(6250000000, 7), "K_PL value")
need(K_GATE == Q(37500000000, 49), "fixed-u coefficient")
need(K_PL == K_GATE * Q(7, 6), "K_PL = K_u * 7/6")
need(K_PL == 150 * K_GROW, "K_PL = 150 * K_GROW")
need(K_PL <= 10**9, "K_PL <= 10^9")
need(K_FWD == Q(2500000000, 7), "K_fwd value")
need(K_FWD <= 4 * 10**8, "K_fwd <= 4*10^8")
need(Q(49, 12500) == Q(1, 250) * Q(49, 50), "E[r_d] coefficient identity")
need(Q(1, 250) * L0 * 3600 == 288000, "c0 L u >= 288000 at the smallest gate")
need(Q(3, 4) / Q(1, 200) == 150, "full-loop / min-side ratio 150")

# E[count_T] at L=20000, d=5000
e_count = Q(L0 - 5000) * (ALPHA + BETA / L0)
need(e_count == Q(2507, 10), "E[count_T] = 2507/10")
need(e_count >= Q(L0, 80), "E[count_T] >= L/80")
need(BETA * BETA / 4 <= Q(1, 4), "Var of the start term <= 1/4")
need(Q(L0, 4) + Q(1, 4) - Q(1, 4) == Q(L0, 4), "range term <= L/4")
var_sum = Q(L0, 2) + Q(1, 2)  # Var X + Var Z <= L/2 + 1/2

# repaired min-side step: E[min] >= L/80 - sqrt((L+1)/4) >= L/200
# <=> 3L/400 >= sqrt(L+1)/2 <=> 9L^2 >= 40000(L+1)
need(9 * L0 * L0 >= 40000 * (L0 + 1), "repaired sufficient inequality")
need(18 * L0 + 9 - 40000 > 0, "repaired quadratic increasing at L=20000")
# the pre-repair inequality is true but does not bound the right quantity
need(9 * L0 * L0 >= 20000 * (L0 + 1), "pre-repair inequality (true)")

# ---------------------------------------------------------------- [B]
def exact_moments(L, d, d0):
    """Exact Var(X), Var(Z), Cov(X,Z) for one read of H_{d0}, scan lag d.

    X = #{i in [1,L-d] : Y_i = T}, Z = #{j in [d+1,L] : Y_j = C}.
    """
    def piece(lo, hi):
        npos = hi - lo + 1
        e_var = npos * (ALPHA * (1 - ALPHA)
                        + (BETA * (1 - 2 * ALPHA) - BETA * BETA) / L)
        p = Q(npos, L)
        return e_var + BETA * BETA * p * (1 - p), p

    vx, p_t = piece(1, L - d)
    vz, p_c = piece(d + 1, L)
    overlap = max(0, L - 2 * d)
    cov_cond = -overlap * (ALPHA * ALPHA + 2 * ALPHA * BETA / L)
    both = sum(1 for p in range(L)
               if 1 <= p <= L - d and d + 1 <= (p + d0) % L <= L)
    cov = cov_cond + BETA * BETA * (Q(both, L) - p_t * p_c)
    return vx, vz, cov


def brute_moments(L, d, d0):
    """Same quantities by enumerating the L starts and the literal positions."""
    ex, ez, vx, vz, cv = [], [], [], [], []
    for x in range(L):
        pt = [ALPHA + (BETA if (x + p) % L == 0 else 0) for p in range(L + 1)]
        pc = [ALPHA + (BETA if (x + p) % L == d0 else 0) for p in range(L + 1)]
        ex.append(sum(pt[1:L - d + 1]))
        ez.append(sum(pc[d + 1:L + 1]))
        vx.append(sum(p * (1 - p) for p in pt[1:L - d + 1]))
        vz.append(sum(p * (1 - p) for p in pc[d + 1:L + 1]))
        cv.append(-sum(pt[p] * pc[p] for p in range(d + 1, L - d + 1)))
    def avg(a):
        return sum(a) / len(a)
    m_x, m_z = avg(ex), avg(ez)
    var_x = avg(vx) + avg([(e - m_x) ** 2 for e in ex])
    var_z = avg(vz) + avg([(e - m_z) ** 2 for e in ez])
    cov = avg(cv) + avg([(a - m_x) * (b - m_z) for a, b in zip(ex, ez)])
    return var_x, var_z, cov


for (L, d, d0) in ((20, 5, 1), (24, 6, 2), (30, 7, 1)):
    need(exact_moments(L, d, d0) == brute_moments(L, d, d0),
         f"moment formula agrees with brute force at L={L}")

vx, vz, cov = exact_moments(L0, 5000, 1)
need(vx == Q(12301, 50) and vz == Q(12301, 50), "exact one-read variances")
need(cov == Q(-3203701, 1125000), "exact one-read covariance")
need(cov < 0, "covariance is negative")
need(vx + vz - 2 * cov > vx + vz, "Var(X-Z) <= VarX+VarZ fails")
need(vx + vz <= var_sum, "actual variances below the proved bound")
need((e_count - Q(L0, 200)) ** 2 >= (vx + vz) / 2,
     "repaired min-side conclusion E[min] >= L/200")

# ---------------------------------------------------------------- [C]
def xorshift_reads(n, L, seed):
    state, out = seed, []
    for _ in range(n):
        chars = []
        for _ in range(L):
            state ^= (state << 13) & 0xFFFFFFFF
            state ^= state >> 17
            state ^= (state << 5) & 0xFFFFFFFF
            chars.append("ACGT"[state & 3])
        out.append("".join(chars))
    return out


def full_loop(read, d, a, c):
    return sum(1 for i in range(len(read) - d)
               if read[i] == a and read[i + d] == c)


def forward_scan(read, d, a, c):
    hits = cost = 0
    for i in range(len(read) - d):
        if read[i] == a:
            cost += 1
            hits += read[i + d] == c
    return hits, cost


def backward_scan(read, d, a, c):
    hits = cost = 0
    for j in range(d, len(read)):
        if read[j] == c:
            cost += 1
            hits += read[j - d] == a
    return hits, cost


for (n, L, seed) in ((2, 64, 11), (3, 300, 5), (1, 20000, 9)):
    for read in xorshift_reads(n, L, seed):
        for d in (1, 17, L // 4):
            for (a, c) in (("T", "C"), ("A", "A")):
                full = full_loop(read, d, a, c)
                f_hits, f_cost = forward_scan(read, d, a, c)
                b_hits, b_cost = backward_scan(read, d, a, c)
                need(f_hits == full == b_hits, "list counts = double loop")
                need(min(f_cost, b_cost) <= f_cost <= L - d,
                     "min-side <= forward cost <= L-d")
                need(min(f_cost, b_cost) <= L - d,
                     "full-loop cost is at least the min-side")

# ---------------------------------------------------------------- [D]
def h_word(L, d):
    w = ["A"] * L
    w[0], w[d], w[d + 1] = "T", "C", "G"
    return "".join(w)


def primitive(w):
    return all(w != w[:p] * (len(w) // p)
               for p in range(1, len(w)) if len(w) % p == 0)


mu0 = ALPHA * ALPHA + 2 * ALPHA * BETA / L0
tau_p = Q(98, 225 * L0)
for d in (1, 2, 5000):
    w = h_word(L0, d)
    need(primitive(w), f"H_{d} primitive")
    need((w.count("T"), w.count("C"), w.count("G"), w.count("A"))
         == (1, 1, 1, L0 - 3), f"H_{d} multiplicities A*")
    # a (T,C) pair at read lag dd exists iff dd is a circular gap T -> C
    pos_t, pos_c = w.index("T"), w.index("C")
    gaps = {(pos_c - pos_t) % L0, (pos_t - pos_c) % L0}
    present = sorted(g for g in gaps if 1 <= g <= 5000)
    need(present == [d], f"H_{d} unique (T,C) present lag in [1,5000]")
    need(mu0 + BETA * BETA / L0 > mu0 + tau_p,
         f"true-lag mean above threshold at d={d}")
    need(mu0 < mu0 + tau_p, f"zero-lag mean below threshold at d={d}")

# ---------------------------------------------------------------- [E]
p_t = ALPHA + BETA / L0
p11 = {nd: ALPHA * ALPHA + 2 * ALPHA * BETA / L0 + BETA * BETA * nd / L0
       for nd in (0, 1)}
gap = (p11[1] - p11[0]) / p_t
need(gap == Q(98, 37605), "conditional gap 98/37605")
need(gap == BETA * BETA / (L0 * ALPHA + BETA), "closed form of the gap")
cond0 = p11[0] / p_t
sigma2 = cond0 * (1 - cond0)
need(sigma2 < Q(1, 50), "Bernoulli variance < 1/50")
need(Q(7000) < 3 * sigma2 / gap ** 2 < Q(8000),
     "heuristic examination count at u=3 in (7000,8000)")

# ---------------------------------------------------------------- [F]
note = (HERE / "x10-o4-lagpl-506.md").read_text()
for token in ("GROW-IMP-PL", "kind DS+", "position-list", "10^9",
              "not a general lower bound", "O4 stays **OPEN**",
              "unaudited", "## Ledger", "Repairs from the independent audit",
              "full double loop", "40000 L + 40000"):
    need(token in note, f"note token {token!r}")

gap_map = (HERE / "m2-gap-map-506.md").read_text()
o4 = gap_map.split("### O4.")[1].split("### O5.")[0]
need("x10-o4-lagpl-506.md" in o4, "gap map O4 cites the note")
need("GROW-IMP-PL" in o4, "gap map O4 records GROW-IMP-PL")
need("O4 stays OPEN" in o4 or "O4 stays **OPEN**" in o4,
     "gap map O4 remains OPEN")
need("AUDIT-STATUS" in o4, "gap map O4 carries an AUDIT-STATUS")
need("L-A1-L-A3" in o4 and "PASS with repairs" in o4,
     "gap map O4 carries this audit's verdict")

# ---------------------------------------------------------------- [G]
for x, u in ((Q(1, 3), 2), (Q(5, 6), 5), (1000, 6000), (Q(7, 2), 21)):
    need(u >= 6 * x and 6 * (u + x) <= 7 * u,
         f"u >= 6 ln L => (u+x)/u <= 7/6 at {x}")

print(f"OK ({CHECKS} checks)")
