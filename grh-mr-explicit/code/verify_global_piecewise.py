#!/usr/bin/env python3
"""Independent verifier for global constants, piecewise GRH-MR bounds, and counterexamples.

Uses outward-rounded integer-interval arithmetic (SCALE = 10**40) with Python 3
standard library only. All checks raise RuntimeError on failure (safe under -O).

Covers:
1. Theorem 1: Exhaustive check of all 581,604 odd composites in [15, psi_2),
   confirming optimal global constants 2/(ln 9)^2 and 2/(ln 15)^2.
2. Theorem 2 (counting): Unconditional multiset rational-fraction counting
   inequalities covering ln m > (2/3) ln n at c = 0.190, L_0 = 56.
3. Theorem 2 (analytic): Table A/B/C constants, concave chord lower bound
   tau > 0.607, all 9 finite default segments (0.190..0.270), the c = 0.271
   infinite tail, Table-A-only global bound, all 4 classified branches at
   c = 0.190 and c = 0.1906, and the Schoenfeld tail transition.
4. Counterexamples: Mod-3 partial-order Carmichael numbers, residue coverage
   for q in {3, 5, 7, 11, 13, 17, 19}, the n == 7 (mod 8) difficult subclass
   example, and the 8th-root single-generator counterexample.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction

SCALE = 10**40


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


def floor_div(a: int, b: int) -> int:
    return a // b


def ceil_div(a: int, b: int) -> int:
    return -((-a) // b)


def fmt_lo(val: int, digits: int) -> str:
    """Format val / SCALE rounded strictly downward (toward -infinity)."""
    p = 10**digits
    q = floor_div(val * p, SCALE)
    sign = "-" if q < 0 else ""
    q = abs(q)
    return f"{sign}{q // p}.{q % p:0{digits}d}"


def fmt_hi(val: int, digits: int) -> str:
    """Format val / SCALE rounded strictly upward (toward +infinity)."""
    p = 10**digits
    q = ceil_div(val * p, SCALE)
    sign = "-" if q < 0 else ""
    q = abs(q)
    return f"{sign}{q // p}.{q % p:0{digits}d}"


class Iv:
    """Outward-rounded closed interval [lo / SCALE, hi / SCALE]."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int | None = None) -> None:
        self.lo = lo
        self.hi = lo if hi is None else hi
        if self.lo > self.hi:
            raise RuntimeError(f"Inverted interval: {self.lo} > {self.hi}")

    @staticmethod
    def from_int(n: int) -> "Iv":
        v = n * SCALE
        return Iv(v, v)

    @staticmethod
    def from_frac(num: int, den: int) -> "Iv":
        if den <= 0:
            raise RuntimeError("Denominator must be positive")
        return Iv(floor_div(num * SCALE, den), ceil_div(num * SCALE, den))

    @staticmethod
    def from_f(f: Fraction) -> "Iv":
        return Iv.from_frac(f.numerator, f.denominator)

    def _coerce(self, other: "Iv | int | Fraction") -> "Iv":
        if isinstance(other, Iv):
            return other
        if isinstance(other, int):
            return Iv.from_int(other)
        return Iv.from_f(other)

    def __add__(self, other: "Iv | int | Fraction") -> "Iv":
        o = self._coerce(other)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, other: "Iv | int | Fraction") -> "Iv":
        return self.__add__(other)

    def __sub__(self, other: "Iv | int | Fraction") -> "Iv":
        o = self._coerce(other)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, other: "Iv | int | Fraction") -> "Iv":
        o = self._coerce(other)
        return Iv(o.lo - self.hi, o.hi - self.lo)

    def __neg__(self) -> "Iv":
        return Iv(-self.hi, -self.lo)

    def __mul__(self, other: "Iv | int | Fraction") -> "Iv":
        if isinstance(other, int):
            if other >= 0:
                return Iv(self.lo * other, self.hi * other)
            return Iv(self.hi * other, self.lo * other)
        o = self._coerce(other)
        p = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(floor_div(min(p), SCALE), ceil_div(max(p), SCALE))

    def __rmul__(self, other: "Iv | int | Fraction") -> "Iv":
        return self.__mul__(other)

    def __truediv__(self, other: "Iv | int | Fraction") -> "Iv":
        if isinstance(other, int):
            if other == 0:
                raise RuntimeError("Division by zero")
            if other > 0:
                return Iv(floor_div(self.lo, other), ceil_div(self.hi, other))
            return Iv(floor_div(self.hi, other), ceil_div(self.lo, other))
        o = self._coerce(other)
        if o.lo <= 0 <= o.hi:
            raise RuntimeError("Interval division straddles zero")
        q = (
            floor_div(self.lo * SCALE, o.lo),
            ceil_div(self.lo * SCALE, o.lo),
            floor_div(self.lo * SCALE, o.hi),
            ceil_div(self.lo * SCALE, o.hi),
            floor_div(self.hi * SCALE, o.lo),
            ceil_div(self.hi * SCALE, o.lo),
            floor_div(self.hi * SCALE, o.hi),
            ceil_div(self.hi * SCALE, o.hi),
        )
        return Iv(min(q), max(q))

    def to_float_lo(self) -> float:
        return self.lo / SCALE

    def to_float_hi(self) -> float:
        return self.hi / SCALE

    def __repr__(self) -> str:
        return f"[{fmt_lo(self.lo, 12)}, {fmt_hi(self.hi, 12)}]"


def iv_sqrt(x: Iv) -> Iv:
    require(x.lo >= 0, f"sqrt of negative interval: {x}")
    lo_scaled = x.lo * SCALE
    hi_scaled = x.hi * SCALE
    s_lo = math.isqrt(lo_scaled)
    s_hi = math.isqrt(hi_scaled)
    if s_hi * s_hi < hi_scaled:
        s_hi += 1
    return Iv(s_lo, s_hi)


def iv_ln_point(p: Fraction) -> Iv:
    """Outward-rounded ln(p) for positive Fraction p."""
    num, den = p.numerator, p.denominator
    require(num > 0 and den > 0, "ln domain error")
    k = 0
    while num >= 2 * den:
        den *= 2
        k += 1
    while num < den:
        num *= 2
        k -= 1
    # Now 1 <= num / den < 2, so 0 <= u = (num - den) / (num + den) < 1/3.
    u = Iv.from_frac(num - den, num + den)
    u2 = u * u
    term = u
    total = Iv.from_int(0)
    max_j = 60
    for j in range(max_j):
        total = total + term / (2 * j + 1)
        term = term * u2
    # Tail: sum_{j >= max_j} u^{2j+1} / (2j+1) <= u^{2*max_j+1} / ((2*max_j+1)*(1 - u^2))
    rem_hi = ceil_div(term.hi, (2 * max_j + 1))
    denom_lo = SCALE - u2.hi
    require(denom_lo > 0, "ln tail denom error")
    tail_hi = ceil_div(rem_hi * SCALE, denom_lo)
    ln_r = (total + Iv(0, tail_hi)) * 2
    if k == 0:
        return ln_r
    return ln_r + LN2 * k


def iv_ln(x: Iv) -> Iv:
    require(x.lo > 0, f"ln of non-positive interval: {x}")
    lo = iv_ln_point(Fraction(x.lo, SCALE)).lo
    hi = iv_ln_point(Fraction(x.hi, SCALE)).hi
    return Iv(lo, hi)


def iv_exp_point(p: Fraction) -> Iv:
    """Outward-rounded exp(p) for Fraction p."""
    if p == 0:
        return Iv.from_int(1)
    if p < 0:
        return Iv.from_int(1) / iv_exp_point(-p)
    # Reduce by squaring until x <= 1.
    s = 0
    q = p
    while q > 1:
        q /= 2
        s += 1
    x = Iv.from_f(q)
    total = Iv.from_int(1)
    term = Iv.from_int(1)
    terms = 55
    for k in range(1, terms + 1):
        term = (term * x) / k
        total = total + term
    # Remainder <= (next term) / (1 - x/(terms+2)).
    next_term = (term * x) / (terms + 1)
    denom_lo = SCALE - ceil_div(x.hi, terms + 2)
    require(denom_lo > 0, "exp tail denom error")
    rem_hi = ceil_div(next_term.hi * SCALE, denom_lo)
    res = total + Iv(0, rem_hi)
    for _ in range(s):
        res = res * res
    return res


def iv_exp(x: Iv) -> Iv:
    lo = iv_exp_point(Fraction(x.lo, SCALE)).lo
    hi = iv_exp_point(Fraction(x.hi, SCALE)).hi
    return Iv(lo, hi)


def iv_atan_inv(m: int, terms: int = 80) -> Iv:
    """Outward-rounded arctan(1/m) for integer m >= 2 using alternating series."""
    m2 = m * m
    total = Iv.from_int(0)
    pow_inv = Iv.from_frac(1, m)
    last_err = Iv.from_int(0)
    for j in range(terms):
        t = pow_inv / (2 * j + 1)
        if j % 2 == 0:
            total = total + t
        else:
            total = total - t
        pow_inv = pow_inv / m2
    # Alternating series truncation error bounded by next term magnitude.
    next_hi = ceil_div(pow_inv.hi, 2 * terms + 1)
    return total + Iv(-next_hi, next_hi)


def _bootstrap_ln2() -> Iv:
    # ln(2) = 2 * sum_{j>=0} (1/3)^{2j+1} / (2j+1)
    u = Iv.from_frac(1, 3)
    u2 = u * u
    term = u
    total = Iv.from_int(0)
    max_j = 60
    for j in range(max_j):
        total = total + term / (2 * j + 1)
        term = term * u2
    rem_hi = ceil_div(term.hi, 2 * max_j + 1)
    tail_hi = ceil_div(rem_hi * SCALE, SCALE - u2.hi)
    return (total + Iv(0, tail_hi)) * 2


# Fundamental constants
LN2 = _bootstrap_ln2()
PI = (iv_atan_inv(5, 65) * 4 - iv_atan_inv(239, 30)) * 4
LN2PI = iv_ln(PI * 2)
LN4PI = iv_ln(PI * 4)

# Euler-Mascheroni constant: H_N - ln(N+1) < gamma_E < H_N - ln(N)
def _compute_gamma(n: int = 2048) -> Iv:
    h = Iv.from_int(0)
    for k in range(1, n + 1):
        h = h + Iv.from_frac(1, k)
    lo = (h - iv_ln_point(Fraction(n + 1, 1))).lo
    hi = (h - iv_ln_point(Fraction(n, 1))).hi
    return Iv(lo, hi)


GAMMA_E = _compute_gamma(2048)


def iv_ak(k: int) -> Iv:
    """Compute A_k = (k!)^{1/k} / k via exp(ln(k!)/k) / k."""
    fact = math.factorial(k)
    return iv_exp(iv_ln_point(Fraction(fact, 1)) / k) / k


def is_sprp(n: int, a: int) -> bool:
    """Deterministic strong probable prime test for base a."""
    if n % a == 0:
        return n == a
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    x = pow(a, d, n)
    if x == 1 or x == n - 1:
        return True
    for _ in range(s - 1):
        x = (x * x) % n
        if x == n - 1:
            return True
    return False


def verify_theorem_1() -> None:
    print("=== Part 1: Theorem 1 ([9, psi_2) exhaustive check & global constants) ===")
    psi2 = 1_373_653
    sieve = bytearray(b"\x01") * (psi2 + 1)
    sieve[0] = sieve[1] = 0
    limit = math.isqrt(psi2)
    for p in range(2, limit + 1):
        if sieve[p]:
            sieve[p * p : psi2 + 1 : p] = b"\x00" * ((psi2 - p * p) // p + 1)

    total_15 = 0
    sprp2_after_15 = 0
    sprp23_below = 0
    for n in range(15, psi2, 2):
        if sieve[n]:
            continue
        total_15 += 1
        if is_sprp(n, 2):
            if n > 15:
                sprp2_after_15 += 1
            if is_sprp(n, 3):
                sprp23_below += 1

    require(total_15 == 581_603, f"Expected 581,603 odd composites in [15, psi_2) (581,604 in [15, psi_2]), got {total_15}")
    require(sprp2_after_15 == 58, f"Expected 58 base-2 SPRPs in (15, psi_2) (59 in [15, psi_2]), got {sprp2_after_15}")
    require(sprp23_below == 0, f"Found {sprp23_below} base-{{2,3}} SPRPs below psi_2")
    require(psi2 == 829 * 1657 and sieve[829] and sieve[1657], "psi_2 factorization mismatch")
    require(is_sprp(psi2, 2) and is_sprp(psi2, 3) and not is_sprp(psi2, 5), "psi_2 SPRP signature mismatch")

    for small in (9, 15, 21, 25, 27):
        require(not is_sprp(small, 2), f"{small} should fail base 2")

    ln9 = iv_ln_point(Fraction(9, 1))
    ln15 = iv_ln_point(Fraction(15, 1))
    ln29 = iv_ln_point(Fraction(29, 1))
    ln_psi2 = iv_ln_point(Fraction(psi2, 1))

    c9 = Iv.from_int(2) / (ln9 * ln9)
    c15 = Iv.from_int(2) / (ln15 * ln15)
    c29 = Iv.from_int(3) / (ln29 * ln29)

    require(c29.hi < c15.lo, f"Expected 3/(ln 29)^2 < c_15, got {c29} vs {c15}")
    require(c29.hi < Iv.from_f(Fraction(2646, 10000)).lo, f"Expected 3/(ln 29)^2 < 0.2646, got {c29}")
    require((c15 * ln_psi2 * ln_psi2).lo > 41 * SCALE, "Expected c_15*(ln psi_2)^2 > 41")
    require(Iv.from_frac(271, 1000).hi < c15.lo, "Expected 0.271 < c_15")
    require(c15.hi < c9.lo, "Expected c_15 < c_9")

    # Also verify ln(psi_13) > 56 where psi_13 = 3,317,044,064,679,887,385,961,981
    psi13 = 3_317_044_064_679_887_385_961_981
    ln_psi13 = iv_ln_point(Fraction(psi13, 1))
    require(ln_psi13.lo > 56 * SCALE, f"Expected ln(psi_13) > 56, got {ln_psi13}")

    print(f"  [15, psi_2) odd composites: {total_15} (base-2 SPRPs > 15: {sprp2_after_15}, base-{{2,3}}: {sprp23_below})")
    print(f"  c_9  = 2/(ln 9)^2  in {c9}")
    print(f"  c_15 = 2/(ln 15)^2 in {c15}")
    print(f"  3/(ln 29)^2        in {c29}")
    print(f"  ln(psi_13)         in {ln_psi13}")
    print("  OK")


def verify_multiset_counting() -> None:
    print("=== Part 2: Unconditional large-modulus 0.190 L^2 multiset counting ===")
    c = Fraction(19, 100)
    l0 = Fraction(56, 1)

    def B(v: Fraction) -> Iv:
        m = max(l0, v)
        return iv_ln_point(c * m * m)

    cases = [
        (3, Fraction(112, 3), Fraction(8804, 100), Fraction(1292681, 1000000), Fraction(605707, 1000000)),
        (4, Fraction(3833, 100), Fraction(2806, 100), Fraction(616606, 1000000), Fraction(553341, 1000000)),
        (5, Fraction(5111, 100), Fraction(3596, 100), Fraction(543035, 1000000), Fraction(521035, 1000000)),
        (6, Fraction(6768, 100), Fraction(5475, 100), Fraction(534062, 1000000), Fraction(498966, 1000000)),
        (7, Fraction(8734, 100), Fraction(8924, 100), Fraction(557048, 1000000), Fraction(482860, 1000000)),
    ]
    for k, v0, p_exp, lhs_exp, ak_exp in cases:
        require(v0 > 5 * k, f"k={k}: expected v0 > 5k")
        b_v0 = B(v0)
        if k > 3:
            ratio = Iv.from_f(v0) / (b_v0 * 2)
            require(ratio.hi < (k - 1) * SCALE, f"k={k}: expected v0/(2B(v0)) < {k-1}, got {ratio}")
        t_iv = iv_exp(Iv.from_f(v0) / (2 * k))
        require(t_iv.lo > 67 * SCALE, f"k={k}: expected t > 67 for RS (3.3), got {t_iv}")
        p_lb = (t_iv * (2 * k)) / (Iv.from_f(v0) - k)
        require(p_lb.lo > (k * (k - 1) + 1) * SCALE, f"k={k}: expected P > {k*(k-1)+1}, got {p_lb}")
        require(p_lb.lo > Iv.from_f(p_exp).hi, f"k={k}: expected P > {float(p_exp)}, got {fmt_lo(p_lb.lo, 6)}")
        u_star = iv_sqrt(t_iv)
        lhs = (u_star * 2) / (Iv.from_f(v0) - k) - Iv.from_int(1) / (u_star * k)
        ak = iv_ak(k)
        require(lhs.lo > Iv.from_f(lhs_exp).hi, f"k={k}: expected LHS > {lhs_exp}, got {fmt_lo(lhs.lo, 8)}")
        require(ak.hi < Iv.from_f(ak_exp).lo, f"k={k}: expected A_k < {ak_exp}, got {fmt_hi(ak.hi, 8)}")
        require(lhs.lo > ak.hi, f"k={k}: multiset bound failed {lhs} vs A_k={ak}")
        print(f"  k={k}, v0={float(v0):.2f}: P_lb>{fmt_lo(p_lb.lo, 2)}, LHS>{fmt_lo(lhs.lo, 6)} > A_k<{fmt_hi(ak.hi, 6)}")

    # Tail v >= 100
    v_tail = Fraction(100, 1)
    b_100 = B(v_tail)
    k_lb = Iv.from_f(v_tail) / (b_100 * 2)
    require(k_lb.lo > 6 * SCALE and k_lb.hi <= 7 * SCALE, f"tail: expected 6 < 100/(2B(100)) <= 7, got {k_lb}")
    mono = b_100 * Fraction(96, 100)
    require(mono.lo > 4 * SCALE, f"tail: expected B(100)*(1-4/100) > 4, got {mono}")
    u_100 = iv_exp((Iv.from_f(v_tail) * b_100) / ((Iv.from_f(v_tail) + b_100 * 2) * 2))
    u100_sq = u_100 * u_100
    require(u100_sq.lo > Iv.from_f(Fraction(70571, 100)).hi, f"tail: expected U(100)^2 > 705.71, got {u100_sq}")
    require(u100_sq.lo > 67 * SCALE, f"tail: expected U(100)^2 > 67, got {u100_sq}")
    tail_lhs = (u_100 * 2) / 100 - Iv.from_int(1) / u_100
    a7 = iv_ak(7)
    require(tail_lhs.lo > Iv.from_f(Fraction(493664, 1000000)).hi, f"tail: expected LHS > 0.493664, got {tail_lhs}")
    require(tail_lhs.lo > a7.hi, f"tail: bound failed {tail_lhs} vs A_7={a7}")
    print(f"  tail v>=100: U^2>{fmt_lo(u100_sq.lo, 2)}, LHS>{fmt_lo(tail_lhs.lo, 6)} > A_7<{fmt_hi(a7.hi, 6)}")
    print("  OK")


def _von_mangoldt_table(n_max: int) -> list[int]:
    """Return list of prime powers <= n_max with their base prime p (0 otherwise)."""
    res = [0] * (n_max + 1)
    sieve = [True] * (n_max + 1)
    for p in range(2, n_max + 1):
        if sieve[p]:
            for m in range(p * p, n_max + 1, p):
                sieve[m] = False
            pk = p
            while pk <= n_max:
                res[pk] = p
                pk *= p
    return res


def _table_constants(bs_m: list[Fraction], ws_1000: list[int]) -> dict[str, Iv]:
    require(sum(ws_1000) == 1000, "Weights must sum to 1000")
    ws = [Fraction(w, 1000) for w in ws_1000]
    mu = Iv.from_f(sum(w * b for w, b in zip(ws, bs_m)))
    eta = Iv.from_int(0)
    nu = Iv.from_int(0)
    for w, b in zip(ws, bs_m):
        eta = eta + iv_sqrt(Iv.from_f(b)) * w
        nu = nu + iv_ln_point(b) * w

    n0 = Iv.from_int(0)
    w0 = Iv.from_int(0)
    q_val = Iv.from_int(0)
    s0 = Iv.from_int(0)
    for wi, bi in zip(ws, bs_m):
        for wj, bj in zip(ws, bs_m):
            ww = wi * wj
            n0 = n0 + Iv.from_f(ww * min(bi, bj))
            prod = bi * bj
            if prod > 1:
                ln_p = iv_ln_point(prod)
                w0 = w0 + ln_p * ww
                q_val = q_val + (Iv.from_f(prod - 1) - ln_p) * ww
                s0 = s0 + Iv.from_f(ww)
            else:
                s0 = s0 + iv_sqrt(Iv.from_f(prod)) * ww

    # C = 2 sum_j w_j b_j ln b_j - 3.156 mu - 2 sum_{k>=2} Lambda(k) sum_{i,j} w_i w_j (b_j/k - b_i)_+
    k_max = int(max(bs_m) / min(bs_m))
    lam_tbl = _von_mangoldt_table(k_max)
    c_main = Iv.from_int(0)
    for w, b in zip(ws, bs_m):
        c_main = c_main + iv_ln_point(b) * (w * b * 2)
    c_main = c_main - mu * Fraction(3156, 1000)

    c_sub = Iv.from_int(0)
    for k in range(2, k_max + 1):
        p = lam_tbl[k]
        if p == 0:
            continue
        ln_p = iv_ln_point(Fraction(p, 1))
        coeff = Fraction(0)
        for wi, bi in zip(ws, bs_m):
            for wj, bj in zip(ws, bs_m):
                diff = bj / k - bi
                if diff > 0:
                    coeff += wi * wj * diff
        if coeff > 0:
            c_sub = c_sub + ln_p * (coeff * 2)
    c_val = c_main - c_sub
    return {"mu": mu, "eta": eta, "nu": nu, "N0": n0, "W0": w0, "Q": q_val, "S0": s0, "C": c_val}


def _tau_chord_lower(bs_m: list[Fraction], ws_1000: list[int]) -> Iv:
    """Compute concave chord lower bound tau = 2 int_1^{54} E_chord(t)/(t^2-1) dt."""
    ws = [Fraction(w, 1000) for w in ws_1000]
    nodes = [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(6), Fraction(54)]
    require(iv_exp(Iv.from_int(4)).lo > 54 * SCALE, "Expected 54 < e^4")

    def E_at(t: Fraction) -> Fraction:
        acc = Fraction(0)
        for wi, bi in zip(ws, bs_m):
            for wj, bj in zip(ws, bs_m):
                val = min((t - 1) * bi, bj - bi)
                if val > 0:
                    acc += wi * wj * val
        return acc

    vals = [E_at(t) for t in nodes]
    total = Iv.from_int(0)
    for idx in range(len(nodes) - 1):
        t0, t1 = nodes[idx], nodes[idx + 1]
        y0, y1 = vals[idx], vals[idx + 1]
        slope = (y1 - y0) / (t1 - t0)
        intercept = y0 - slope * t0
        if idx == 0:
            # Since y0 = 0, intercept = -slope, so (slope*t + intercept)/(t^2-1) = slope/(t+1)
            seg = iv_ln_point((t1 + 1) / (t0 + 1)) * (slope * 2)
        else:
            # int (a*t + b)/(t^2 - 1) dt = (a/2)*ln(t^2-1) + (b/2)*ln((t-1)/(t+1))
            ln_sq = iv_ln_point((t1 * t1 - 1) / (t0 * t0 - 1))
            ln_rat = iv_ln_point(((t1 - 1) * (t0 + 1)) / ((t1 + 1) * (t0 - 1)))
            seg = ln_sq * slope + ln_rat * intercept
        total = total + seg
    return total


def _disc_M(
    tc: dict[str, Iv],
    c: Fraction,
    L: Iv,
    h: int,
    r: int,
    alpha: Fraction,
    tau: Fraction,
    lam: Fraction,
    beta: Iv,
    b_psi: Iv | None = None,
) -> tuple[Iv, Iv]:
    if b_psi is None:
        b_psi = Iv.from_frac(94, 100)
    sqrt_c = iv_sqrt(Iv.from_f(c))
    R = L * sqrt_c
    z = iv_ln(R) + tc["nu"]
    D_h = tc["mu"] * tc["mu"] * (h - 1) - tc["Q"] * h
    a_c = D_h * sqrt_c - tc["N0"] * lam
    H_h = (Iv.from_f(alpha) + Fraction(262, 100)) * (h - 1) + (Iv.from_frac(467, 1000) - tc["W0"] * Fraction(183, 100)) * h

    m_val = (
        a_c * L
        + (tc["mu"] * iv_ln(R) * 2 + tc["C"] + tc["N0"] * alpha + tau - tc["mu"] * 2) * (h - 1)
        + Iv.from_f(lam) / sqrt_c
        - beta * tc["N0"]
        - tc["eta"] * tc["eta"] * Fraction(235, 1000)
        - (b_psi * tc["W0"] + tc["S0"] * Fraction(47, 1000)) * h
        - (tc["eta"] * Fraction(94 * (2 * h - 1), 1000)) / iv_sqrt(R)
        - (z * z * (1 - r) + H_h) / R
    )
    return m_val, a_c


def verify_piecewise_analytic() -> None:
    print("=== Part 3: Theorem 2 analytic constants, piecewise bounds & classified bounds ===")
    # Check universal analytic constants quoted in Section 3.
    require((GAMMA_E + 1).hi < Iv.from_frac(1578, 1000).lo, "Expected 1 + gamma_E < 1.578")
    require((LN2PI - (Iv.from_int(1) - LN2)).lo > Iv.from_frac(152, 100).hi, "Expected ln(2pi)-(1-ln2) > 1.52")
    xi_sum = Iv.from_int(2) + GAMMA_E - LN4PI
    require(xi_sum.hi < Iv.from_frac(47, 1000).lo, f"Expected sum |rho|^-2 < 0.047, got {xi_sum}")
    triv_p0 = (PI * PI / 24) * (Iv.from_int(1) + Iv.from_frac(1, 625))
    require(triv_p0.hi < Iv.from_frac(42, 100).lo, f"Expected pi^2/24*(1+1/625) < 0.42, got {triv_p0}")
    require(LN2PI.lo > Iv.from_frac(183, 100).hi, "Expected ln(2pi) > 1.83")

    # Alpha constants:
    # gamma_even = -Psi(1/2) - ln(pi) - 2*exp(-4)/(1-exp(-8)) = gamma_E + 2*ln2 - ln(pi) - ...
    # gamma_gen  = -Psi(1)   - ln(pi) - 2*exp(-4)/(1-exp(-8)) = gamma_E - ln(pi) - ...
    #Wait: in the proof, Psi(alpha_0 + 1/4) with alpha_0 = 1/4 gives Psi(1/2), with alpha_0 = 3/4 gives Psi(1).
    # Subtract ln(pi) + 2e^-4/(1-e^-8): wait, derivation gives +ln(pi) in RHS so negative sign:
    # -ln(1/pi) = +ln(pi) -> alpha_even = gamma_E + 2*ln2 + ln(pi) - 2e^-4/(1-e^-8).
    ln_pi = iv_ln(PI)
    e_m4 = iv_exp(Iv.from_int(-4))
    e_m8 = e_m4 * e_m4
    tail_u8 = (e_m4 * 2) / (Iv.from_int(1) - e_m8)
    alpha_even = GAMMA_E + LN2 * 2 + ln_pi - tail_u8
    alpha_gen = GAMMA_E + ln_pi - tail_u8
    require(alpha_even.lo > Iv.from_frac(307, 100).hi, f"Expected alpha_even > 3.07, got {alpha_even}")
    require(alpha_gen.lo > Iv.from_frac(168, 100).hi, f"Expected alpha_gen > 1.68, got {alpha_gen}")
    e4 = iv_exp(Iv.from_int(4))
    gamma_tail_666 = iv_ln((e4 + 1) / 2) * 2
    require(gamma_tail_666.hi < Iv.from_frac(666, 100).lo, f"Expected 2*ln((e^4+1)/2) < 6.66, got {gamma_tail_666}")
    print(f"  sum |rho|^-2 in {xi_sum}; alpha_even in {alpha_even}; alpha_gen in {alpha_gen}; 2ln((e^4+1)/2) in {gamma_tail_666}")

    # Weight tables from piecewise-bound.md
    b_a = [Fraction(x) for x in ("0.35", "0.5", "0.65", "0.8", "0.95", "1.1", "1.25", "1.45", "1.65", "1.875", "2.125", "2.375", "2.65", "2.95", "3.2")]
    w_a = [42, 107, 114, 104, 91, 79, 79, 75, 68, 61, 55, 46, 41, 31, 7]

    b_b12 = [Fraction(x) for x in ("0.6", "0.7", "0.8", "0.9", "1.0", "1.1", "1.2", "1.3", "1.4", "1.5", "1.6", "1.7")]
    w_b12 = [24, 75, 101, 110, 111, 106, 99, 92, 82, 76, 67, 57]

    b_b5 = [Fraction(x) for x in ("0.75", "1", "1.25", "1.5", "1.75")]
    w_b5 = [200, 240, 240, 220, 100]

    b_c = [Fraction(x) for x in ("0.25", "0.5", "1", "2", "4", "8")]
    w_c = [435, 185, 137, 99, 79, 65]

    ta = _table_constants(b_a, w_a)
    tb12 = _table_constants(b_b12, w_b12)
    tb5 = _table_constants(b_b5, w_b5)
    tc = _table_constants(b_c, w_c)

    # Concave chord lower bound for Table A
    tau_a = _tau_chord_lower(b_a, w_a)
    require(tau_a.lo > Iv.from_frac(607618, 1000000).hi, f"Expected tau_A > 0.607618, got {tau_a}")
    print(f"  Table A concave chord tau in {tau_a}")

    # Concavity and support prerequisites (B < R, R >= 5, R * min(b_i) >= 5)
    R_min = iv_sqrt(Iv.from_frac(190, 1000)) * 56
    require(R_min.lo >= 5 * SCALE, f"Expected R_min >= 5, got {R_min}")
    for name, tbl, bs in (("A", ta, b_a), ("B12", tb12, b_b12), ("B5", tb5, b_b5), ("C", tc, b_c)):
        require(tbl["W0"].hi < Iv.from_frac(429, 1000).lo, f"Table {name}: expected W0 < 0.429, got {tbl['W0']}")
        require(Iv.from_f(max(bs)).hi < R_min.lo, f"Table {name}: expected B < R_min")
        require((R_min * min(bs)).lo >= 5 * SCALE, f"Table {name}: expected R_min * min(b_i) >= 5")
    require(ta["nu"].hi < Iv.from_frac(94, 1000).lo, f"Table A: expected nu < 0.094, got {ta['nu']}")
    require(ta["mu"].lo > SCALE, f"Table A: expected mu > 1, got {ta['mu']}")
    z_min = iv_ln(R_min) + ta["nu"]
    require(z_min.lo > SCALE and z_min.hi < iv_sqrt(R_min).lo, f"Expected 1 < z < sqrt(R) at R={R_min}, got {z_min}")

    # 9 finite default segments (Table A, h=r=4, alpha=3.07, tau=0.60, lambda=2, beta=0)
    seg_bounds = [
        (Iv.from_int(56), LN2 * 96, Fraction(190, 1000), Fraction(25007, 10000)),
        (LN2 * 96, LN2 * 128, Fraction(195, 1000), Fraction(764, 10000)),
        (LN2 * 128, LN2 * 256, Fraction(223, 1000), Fraction(2094, 10000)),
        (LN2 * 256, LN2 * 512, Fraction(242, 1000), Fraction(2351, 10000)),
        (LN2 * 512, LN2 * 1024, Fraction(254, 1000), Fraction(2450, 10000)),
        (LN2 * 1024, LN2 * 2048, Fraction(262, 1000), Fraction(39447, 10000)),
        (LN2 * 2048, LN2 * 4096, Fraction(266, 1000), Fraction(55974, 10000)),
        (LN2 * 4096, LN2 * 8192, Fraction(268, 1000), Fraction(33902, 10000)),
        (LN2 * 8192, LN2 * 16384, Fraction(270, 1000), Fraction(309832, 10000)),
    ]
    for lo_L, hi_L, c, min_exp in seg_bounds:
        m_lo, _ = _disc_M(ta, c, lo_L, 4, 4, Fraction(307, 100), Fraction(60, 100), Fraction(2), Iv.from_int(0))
        m_hi, _ = _disc_M(ta, c, hi_L, 4, 4, Fraction(307, 100), Fraction(60, 100), Fraction(2), Iv.from_int(0))
        m_min = min(m_lo.lo, m_hi.lo)
        require(m_min > Iv.from_f(min_exp).hi, f"Default c={float(c):.3f}: min M={fmt_lo(m_min, 6)} <= {float(min_exp)}")
        print(f"  Default c={float(c):.3f}: M(lo)>{fmt_lo(m_lo.lo, 4)}, M(hi)>{fmt_lo(m_hi.lo, 4)} (table>{fmt_lo(Iv.from_f(min_exp).hi, 4)})")

    # Default infinite tail c = 0.271 (Table A, h=4, r=0, alpha=1.68, tau=0)
    m_tail, a_tail = _disc_M(ta, Fraction(271, 1000), LN2 * 16384, 4, 0, Fraction(168, 100), Fraction(0), Fraction(2), Iv.from_int(0))
    require(m_tail.lo > Iv.from_f(Fraction(627681, 10000)).hi and a_tail.lo > Iv.from_f(Fraction(61562, 10**8)).hi, f"Default tail c=0.271 failed: {m_tail}, {a_tail}")
    print(f"  Default tail c=0.271: M(16384 ln2)>{fmt_lo(m_tail.lo, 4)}, a_c>{fmt_lo(a_tail.lo, 8)}")

    # Simplified Table-A-only global bound at c = 0.271, L_0 = 56
    m_a2, a_a2 = _disc_M(ta, Fraction(271, 1000), Iv.from_int(56), 2, 0, Fraction(168, 100), Fraction(0), Fraction(1, 2), iv_ln_point(Fraction(3)) / 2)
    m_a4, a_a4 = _disc_M(ta, Fraction(271, 1000), Iv.from_int(56), 4, 0, Fraction(168, 100), Fraction(0), Fraction(2), Iv.from_int(0))
    require(m_a2.lo > Iv.from_frac(40935, 10000).hi and a_a2.lo > Iv.from_frac(177, 10000).hi, f"Table-A-only h=2 failed: {m_a2}, {a_a2}")
    require(m_a4.lo > Iv.from_frac(140447, 10000).hi and a_a4.lo > Iv.from_frac(615, 1000000).hi, f"Table-A-only h=4 failed: {m_a4}, {a_a4}")
    print(f"  Table-A-only c=0.271: h=2 M(56)>{fmt_lo(m_a2.lo, 4)} (a_c>{fmt_lo(a_a2.lo, 6)}); h=4 M(56)>{fmt_lo(m_a4.lo, 4)} (a_c>{fmt_lo(a_a4.lo, 6)})")

    # Classified 4 branches (excluding equal-v2 3-prime Carmichael, r=0, alpha=1.68, tau=0)
    classified = [
        ("A (h=4, lam=3/2)", ta, 4, Fraction(3, 2), Iv.from_int(0)),
        ("B12 (h=2, lam=1/2)", tb12, 2, Fraction(1, 2), LN2 / 2),
        ("B5 (h=3, lam=1)", tb5, 3, Fraction(1), iv_ln_point(Fraction(31))),
        ("C (h=32, lam=62/3)", tc, 32, Fraction(62, 3), Iv.from_int(0)),
    ]
    min_ac_1906 = None
    for name, tbl, h, lam, beta in classified:
        m56_190, _ = _disc_M(tbl, Fraction(190, 1000), Iv.from_int(56), h, 0, Fraction(168, 100), Fraction(0), lam, beta)
        mhi_190, _ = _disc_M(tbl, Fraction(190, 1000), LN2 * 16384, h, 0, Fraction(168, 100), Fraction(0), lam, beta)
        m56_1906, ac_1906 = _disc_M(tbl, Fraction(1906, 10000), Iv.from_int(56), h, 0, Fraction(168, 100), Fraction(0), lam, beta)
        require(m56_190.lo > 0 and mhi_190.lo > 0, f"{name} c=0.190 failed: {m56_190}, {mhi_190}")
        require(m56_1906.lo > 0 and ac_1906.lo > 0, f"{name} c=0.1906 failed: {m56_1906}, {ac_1906}")
        if min_ac_1906 is None or ac_1906.lo < min_ac_1906.lo:
            min_ac_1906 = ac_1906
        print(f"  Classified {name}: c=0.190 [{fmt_lo(m56_190.lo, 3)}, {fmt_lo(mhi_190.lo, 3)}]; c=0.1906 M(56)>{fmt_lo(m56_1906.lo, 3)}, a_c>{fmt_lo(ac_1906.lo, 8)}")

    require(min_ac_1906 is not None and min_ac_1906.lo > Iv.from_frac(8, 10**7).hi, f"Expected min a_c > 8e-7, got {min_ac_1906}")

    # Schoenfeld transition check at L = 6e9 (where X = c*L^2 < 10^19 for both c=0.1906 and c=0.271)
    L_sw = 6 * 10**9
    require(Fraction(1906, 10000) * L_sw * L_sw < 10**19, "Expected 0.1906 * (6e9)^2 < 1e19")
    require(Fraction(271, 1000) * L_sw * L_sw < 10**19, "Expected 0.271 * (6e9)^2 < 1e19")
    ln_L_sw = iv_ln_point(Fraction(L_sw, 1))
    schoenfeld_loss_ub = (ln_L_sw * ln_L_sw * Iv.from_frac(32 * 429, 1000)) / (PI * 2)
    linear_margin_lb = Iv.from_frac(4, 10**7) * L_sw
    require(schoenfeld_loss_ub.hi < 1108 * SCALE, f"Expected Schoenfeld loss < 1108, got {schoenfeld_loss_ub}")
    require(schoenfeld_loss_ub.hi < 3 * (ln_L_sw * ln_L_sw).lo, "Expected Schoenfeld loss < 3*(ln L)^2")
    require(linear_margin_lb.lo > schoenfeld_loss_ub.hi, "Expected linear margin > Schoenfeld loss at L=6e9")
    print(f"  Schoenfeld transition at L=6e9: loss<{fmt_hi(schoenfeld_loss_ub.hi, 2)} < margin>{fmt_lo(linear_margin_lb.lo, 2)}")
    print("  OK")


def verify_counterexamples() -> None:
    print("=== Part 4: Counterexamples & residue-coverage checks ===")
    # 1. Three mod-3 partial-order Carmichael numbers
    mod3_ex = [
        (961_809_124_231, (4003, 12007, 20011), 2, 1, 2),
        (11_997_415_267_111, (9283, 27847, 46411), 2, 1, 1),
        (826_496_889_249_781, (38053, 114157, 190261), 6, 2, 0),
    ]
    def v_p(x: int, p: int) -> int:
        c = 0
        while x % p == 0:
            x //= p
            c += 1
        return c

    for n, (p1, p2, p3), v3_exp, ord3_exp, k_mod3_exp in mod3_ex:
        require(p1 * p2 * p3 == n, f"Product mismatch for {n}")
        require(all((n - 1) % (p - 1) == 0 for p in (p1, p2, p3)), f"Not Carmichael: {n}")
        require(v_p(n - 1, 3) == v3_exp, f"v3 mismatch for {n}")
        require(is_sprp(n, 3), f"{n} should pass base-3 MR")
        lam = math.lcm(p1 - 1, p2 - 1, p3 - 1)
        K = (n - 1) // lam
        require(K % 3 == k_mod3_exp, f"K mod 3 mismatch for {n}: got {K % 3}")
        # Check exact 3-adic valuation of ord_n(3)
        t = v_p(n - 1, 3)
        d_no3 = (n - 1) // (3**t)
        x = pow(3, d_no3, n)
        ord3 = 0
        while x != 1:
            x = pow(x, 3, n)
            ord3 += 1
        require(ord3 == ord3_exp, f"v3(ord_n(3)) mismatch for {n}: got {ord3}")
    print("  Mod-3 partial-order Carmichael counterexamples: 3/3 verified")

    # 2. Residue coverage of (u1+u2+u3)/(u1*u2*u3) mod q for q in {3,5,7,11,13,17,19}
    for q in (3, 5, 7, 11, 13, 17, 19):
        seen = set()
        for u1 in range(1, q):
            for u2 in range(1, q):
                for u3 in range(1, q):
                    val = ((u1 + u2 + u3) * pow(u1 * u2 * u3, -1, q)) % q
                    seen.add(val)
        if q == 3:
            require(seen == {0, 2}, f"q=3 expected {{0,2}}, got {seen}")
        else:
            require(len(seen) == q, f"q={q} expected full coverage, got {len(seen)}/{q}")
    print("  Residue coverage for q in {3,5,7,11,13,17,19}: only q=3 misses a residue ({0,2})")

    # 3. Difficult subclass n == 7 (mod 8), 3 nmid n-1 counterexample
    n7 = 1666249981374925914727061303
    f7 = (128082263, 1665069407, 7813017983)
    require(f7[0] * f7[1] * f7[2] == n7, "n7 product mismatch")
    require(n7 % 8 == 7 and (n7 - 1) % 3 != 0 and n7 % 5 == 3, "n7 residue mismatch")
    require(all(v_p(p - 1, 2) == 1 for p in f7), "n7 v2 mismatch")
    first10 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    require(all(is_sprp(n7, a) for a in first10), "n7 should pass first 10 primes")
    require(not is_sprp(n7, 31), "n7 should fail prime 31")
    print("  n == 7 (mod 8) counterexample: passes first 10 primes, fails 31")

    # 4. 8th-root single-generator counterexample
    n8 = 170143888292870558381447069306812622761
    f8 = (2246854923433, 6740564770297, 11234274617161)
    require(f8[0] * f8[1] * f8[2] == n8, "n8 product mismatch")
    require(all((n8 - 1) % (p - 1) == 0 for p in f8), "n8 not Carmichael")
    require(v_p(n8 - 1, 2) == 3 and all(v_p(p - 1, 2) == 3 for p in f8), "n8 v2 mismatch")
    d8 = (n8 - 1) // 8
    c = pow(2, d8, n8)
    require(pow(c, 2, n8) == n8 - 1, "n8 expected 2^(2d) == -1")
    x = pow(19, d8, n8)
    y = pow(41, d8, n8)
    require(is_sprp(n8, 2) and is_sprp(n8, 19) and is_sprp(n8, 41), "n8 should pass 2, 19, 41")
    require(pow(x, 4, n8) == n8 - 1 and pow(y, 4, n8) == n8 - 1, "n8 expected x^4 == y^4 == -1")
    require((pow(x, 2, n8) * pow(y, 2, n8)) % n8 == 1, "n8 expected x^2*y^2 == 1 (so x^2 == -y^2 * (-1))")
    require(pow(x, 2, n8) not in (c, n8 - c) and pow(y, 2, n8) not in (c, n8 - c), "n8 expected CRT sign flip against c")
    g = math.gcd(x * y - 1, n8)
    require(g == 6740564770297, f"n8 expected gcd=6740564770297, got {g}")
    require(math.gcd(x * y + 1, n8) == f8[0] * f8[2], "n8 expected gcd(xy+1, n) = p1*p3")
    print("  8th-root single-generator counterexample: verified (gcd = 6740564770297)")
    print("  OK")


def main() -> None:
    t0 = time.perf_counter()
    verify_theorem_1()
    verify_multiset_counting()
    verify_piecewise_analytic()
    verify_counterexamples()
    elapsed = time.perf_counter() - t0
    print(f"ALL CHECKS PASSED in {elapsed:.2f}s (SCALE = 10^40)")


if __name__ == "__main__":
    main()
