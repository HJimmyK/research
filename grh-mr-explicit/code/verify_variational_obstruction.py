#!/usr/bin/env python3
"""Independent interval verifier for Theorem 4 (sharp variational & Fourier obstructions).

Uses outward-rounded integer-interval arithmetic (SCALE = 10**45) with Python 3
standard library only. All checks raise RuntimeError on failure (safe under -O).

Covers:
1. Root bracketing of B > 1 solving 2*sqrt(B^2 - 1/4)*ln(B) = arccos(-1/(2B)),
   proving B in (1.74493886536930855, 1.74493886536930856) and
   c_crit = B^2 / 16 > 0.190300727742 > 0.190.
2. Sign-changing phi with W >= 0: delay-ODE initial-value check B^2 - 2 > 0,
   zero-free threshold 5*pi/(2d) > B for D(s) = s + 1/2 + B*exp(-ds), and the
   explicit polynomial witness P(z) = 1 + 2z - 2z^2 + 4z^3 + 4z^4.
3. Six-interval Fourier dual certificate q(u) allowing W to change sign:
   verifies |c_j| <= 1, second-derivative bound M_2 < 19, high-frequency tail
   (|xi| >= 16) < 0.676, and all 8,001 grid points xi_m = m/500 on [0, 16],
   proving ||q_hat||_inf < 1.147 and c_crit >= 1/(4*1.147^2) > 0.190026 > 0.190.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction

SCALE = 10**45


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

    def __sub__(self, other: "Iv | int | Fraction") -> "Iv":
        o = self._coerce(other)
        return Iv(self.lo - o.hi, self.hi - o.lo)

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
        return f"[{fmt_lo(self.lo, 18)}, {fmt_hi(self.hi, 18)}]"


def iv_sqrt(x: Iv) -> Iv:
    require(x.lo >= 0, f"sqrt of negative interval: {x}")
    lo_s = x.lo * SCALE
    hi_s = x.hi * SCALE
    s_lo = math.isqrt(lo_s)
    s_hi = math.isqrt(hi_s)
    if s_hi * s_hi < hi_s:
        s_hi += 1
    return Iv(s_lo, s_hi)


def iv_ln_point(p: Fraction) -> Iv:
    num, den = p.numerator, p.denominator
    k = 0
    while num >= 2 * den:
        den *= 2
        k += 1
    while num < den:
        num *= 2
        k -= 1
    u = Iv.from_frac(num - den, num + den)
    u2 = u * u
    term = u
    total = Iv.from_int(0)
    max_j = 68
    for j in range(max_j):
        total = total + term / (2 * j + 1)
        term = term * u2
    rem_hi = ceil_div(term.hi, 2 * max_j + 1)
    tail_hi = ceil_div(rem_hi * SCALE, SCALE - u2.hi)
    ln_r = (total + Iv(0, tail_hi)) * 2
    return ln_r if k == 0 else ln_r + LN2 * k


def iv_exp_point(p: Fraction) -> Iv:
    if p == 0:
        return Iv.from_int(1)
    if p < 0:
        return Iv.from_int(1) / iv_exp_point(-p)
    s = 0
    q = p
    while q > 1:
        q /= 2
        s += 1
    x = Iv.from_f(q)
    total = Iv.from_int(1)
    term = Iv.from_int(1)
    terms = 60
    for k in range(1, terms + 1):
        term = (term * x) / k
        total = total + term
    next_term = (term * x) / (terms + 1)
    rem_hi = ceil_div(next_term.hi * SCALE, SCALE - ceil_div(x.hi, terms + 2))
    res = total + Iv(0, rem_hi)
    for _ in range(s):
        res = res * res
    return res


def iv_atan_inv(m: int, terms: int = 80) -> Iv:
    m2 = m * m
    total = Iv.from_int(0)
    pow_inv = Iv.from_frac(1, m)
    for j in range(terms):
        t = pow_inv / (2 * j + 1)
        total = total + t if j % 2 == 0 else total - t
        pow_inv = pow_inv / m2
    err = ceil_div(pow_inv.hi, 2 * terms + 1)
    return total + Iv(-err, err)


def iv_arcsin(x: Iv, terms: int = 80) -> Iv:
    """Outward-rounded arcsin(x) for 0 <= x <= 1/2."""
    require(x.lo >= 0 and x.hi * 2 <= SCALE, f"arcsin domain: {x}")
    x2 = x * x
    total = x
    coeff = x
    for n in range(1, terms):
        coeff = (coeff * x2 * (2 * n - 1)) / (2 * n)
        total = total + coeff / (2 * n + 1)
    # Tail bounded by (next term) / (1 - x^2)
    next_c = (coeff * x2 * (2 * terms - 1)) / (2 * terms)
    rem_hi = ceil_div(next_c.hi, 2 * terms + 1)
    tail_hi = ceil_div(rem_hi * SCALE, SCALE - x2.hi)
    return total + Iv(0, tail_hi)


def iv_cos_sin_small(x: Iv, terms: int = 24) -> tuple[Iv, Iv]:
    """Outward-rounded (cos x, sin x) for 0 <= x <= 1/100."""
    require(x.lo >= 0 and x.hi * 100 <= SCALE, f"small angle domain: {x}")
    x2 = x * x
    cos_v = Iv.from_int(1)
    sin_v = x
    cterm = Iv.from_int(1)
    sterm = x
    for k in range(1, terms):
        cterm = (cterm * x2) / (2 * k * (2 * k - 1))
        sterm = (sterm * x2) / (2 * k * (2 * k + 1))
        if k % 2 == 1:
            cos_v = cos_v - cterm
            sin_v = sin_v - sterm
        else:
            cos_v = cos_v + cterm
            sin_v = sin_v + sterm
    cterm_n = (cterm * x2) / (2 * terms * (2 * terms - 1))
    sterm_n = (sterm * x2) / (2 * terms * (2 * terms + 1))
    return (
        cos_v + Iv(-cterm_n.hi, cterm_n.hi),
        sin_v + Iv(-sterm_n.hi, sterm_n.hi),
    )


def _bootstrap_ln2() -> Iv:
    u = Iv.from_frac(1, 3)
    u2 = u * u
    term = u
    total = Iv.from_int(0)
    max_j = 68
    for j in range(max_j):
        total = total + term / (2 * j + 1)
        term = term * u2
    rem_hi = ceil_div(term.hi, 2 * max_j + 1)
    tail_hi = ceil_div(rem_hi * SCALE, SCALE - u2.hi)
    return (total + Iv(0, tail_hi)) * 2


LN2 = _bootstrap_ln2()
PI = (iv_atan_inv(5, 75) * 4 - iv_atan_inv(239, 35)) * 4


def verify_part1_and_part2() -> tuple[Iv, Iv]:
    print("=== Part 1: Root bracketing of B and c_crit = B^2 / 16 ===")
    b_lo = Fraction("1.74493886536930855")
    b_hi = Fraction("1.74493886536930856")

    def F_at(bf: Fraction) -> Iv:
        b = Iv.from_f(bf)
        omega = iv_sqrt(b * b - Fraction(1, 4))
        lhs = omega * iv_ln_point(bf) * 2
        rhs = PI / 2 + iv_arcsin(Iv.from_int(1) / (b * 2))
        return lhs - rhs

    f_lo = F_at(b_lo)
    f_hi = F_at(b_hi)
    require(f_lo.hi < 0, f"Expected F(B_lo) < 0, got {f_lo}")
    require(f_hi.lo > 0, f"Expected F(B_hi) > 0, got {f_hi}")

    B = Iv(Iv.from_f(b_lo).lo, Iv.from_f(b_hi).hi)
    rho = Iv.from_int(2) / B
    c_crit = (B * B) / 16
    require(c_crit.lo > Iv.from_f(Fraction("0.190300727742")).hi, f"Unexpected c_crit: {c_crit}")
    print(f"  B      in {B}")
    print(f"  rho    in {rho}")
    print(f"  c_crit in {c_crit} (> 0.190)")

    print("=== Part 2: Signed phi with W >= 0 (delay ODE & polynomial witness) ===")
    b2_m2 = B * B - 2
    require(b2_m2.lo > Iv.from_f(Fraction("1.044")).hi, f"Expected B^2 - 2 > 1.044, got {b2_m2}")
    d = Iv(iv_ln_point(b_lo).lo * 2, iv_ln_point(b_hi).hi * 2)
    branch_lb = (PI * 5) / (d * 2)
    require(branch_lb.lo > B.hi, f"Expected 5*pi/(2d) > B, got {branch_lb} vs {B}")
    print(f"  B^2 - 2   in {b2_m2}")
    print(f"  d = 2ln B in {d}")
    print(f"  5pi/(2d)  in {branch_lb} > B")

    # Verify polynomial witness P(z) = 1 + 2z - 2z^2 + 4z^3 + 4z^4
    p_coef = [1, 2, -2, 4, 4]
    sq = [0] * (2 * len(p_coef) - 1)
    for i, ai in enumerate(p_coef):
        for j, aj in enumerate(p_coef):
            sq[i + j] += ai * aj
    require(sq == [1, 4, 0, 0, 28, 0, 0, 32, 16], f"P(z)^2 mismatch: {sq}")
    require(all(v >= 0 for v in sq), "P(z)^2 must have nonnegative coefficients")
    autocorr_2 = sum(p_coef[i] * p_coef[i + 2] for i in range(len(p_coef) - 2))
    require(autocorr_2 == -2, f"Expected autocorrelation at lag 2 to be -2, got {autocorr_2}")
    print("  Polynomial witness P(z)^2 >= 0 with lag-2 autocorrelation = -2: OK")
    return B, c_crit


def verify_part3_fourier_dual() -> None:
    print("=== Part 3: Six-interval Fourier dual certificate (W may change sign) ===")
    knots = [
        Fraction(0, 1),
        Fraction(95, 100),
        Fraction(135, 100),
        Fraction(165, 100),
        Fraction(2, 1),
        Fraction(25, 10),
        Fraction(3, 1),
    ]
    coeffs = [
        Fraction(1, 1),
        Fraction(-928854, 1_000_000),
        Fraction(677952, 1_000_000),
        Fraction(-178142, 1_000_000),
        Fraction(16345, 1_000_000),
        Fraction(-1144, 1_000_000),
    ]
    for j, cj in enumerate(coeffs, 1):
        require(abs(cj) <= 1, f"|c_{j}| > 1")

    # Jumps alpha_k in integration by parts:
    # q(u) = e^{u/2} for u < 0, and -c_j e^{u/2} on [u_{j-1}, u_j).
    # q_hat(xi) = int q(u) e^{-i xi u} du = (1 / (1/2 - i xi)) sum_{k=0}^6 alpha_k e^{(1/2 - i xi) u_k}
    alphas = [Fraction(1, 1) + coeffs[0]]
    for j in range(1, len(coeffs)):
        alphas.append(coeffs[j] - coeffs[j - 1])
    alphas.append(-coeffs[-1])

    # Exact formula for int u^2 e^{u/2} du = e^{u/2} (2u^2 - 8u + 16).
    exp_u = [iv_exp_point(u / 2) for u in knots]
    m2 = Iv.from_int(16)
    for j, cj in enumerate(coeffs):
        u0, u1 = knots[j], knots[j + 1]
        p0 = 2 * u0 * u0 - 8 * u0 + 16
        p1 = 2 * u1 * u1 - 8 * u1 + 16
        seg = exp_u[j + 1] * p1 - exp_u[j] * p0
        m2 = m2 + seg * abs(cj)
    require(m2.hi < Iv.from_f(Fraction(189504, 10000)).lo, f"Expected M_2 < 18.9504, got {m2}")
    require(m2.hi < 19 * SCALE, f"Expected M_2 < 19, got {m2}")
    print(f"  Second-derivative bound M_2 in {m2} (< 18.9504 < 19)")

    # High-frequency tail |xi| >= 16
    sum_jump = Iv.from_int(0)
    for ak, ek in zip(alphas, exp_u):
        sum_jump = sum_jump + ek * abs(ak)
    tail_ub = sum_jump / iv_sqrt(Iv.from_frac(1, 4) + 16 * 16)
    require(tail_ub.hi < Iv.from_f(Fraction(675033, 1000000)).lo, f"Expected tail < 0.675033, got {tail_ub}")
    require(tail_ub.hi < Iv.from_f(Fraction("0.676")).lo, f"Expected tail < 0.676, got {tail_ub}")
    print(f"  Tail bound (|xi| >= 16)     in {tail_ub} (< 0.675033 < 0.676)")

    # Grid evaluation on [0, 16] with step h = 1/500 (8,001 points)
    step_inv = 500
    n_steps = 16 * step_inv
    # Store weighted phasors alpha_k * e^{u_k/2} * e^{-i m u_k / 500}
    re_z = [ek * ak for ak, ek in zip(alphas, exp_u)]
    im_z = [Iv.from_int(0) for _ in alphas]
    step_cs = [iv_cos_sin_small(Iv.from_f(u / step_inv)) for u in knots]

    # For k = 0 (u_0 = 0), phasor is constant real alpha_0.
    max_mod_hi = 0
    max_xi = 0.0
    for m in range(n_steps + 1):
        sr_lo = sr_hi = 0
        si_lo = si_hi = 0
        for rz, iz in zip(re_z, im_z):
            sr_lo += rz.lo
            sr_hi += rz.hi
            si_lo += iz.lo
            si_hi += iz.hi
        sr = Iv(sr_lo, sr_hi)
        si = Iv(si_lo, si_hi)
        num_sq = sr * sr + si * si
        xi = Fraction(m, step_inv)
        den = Iv.from_f(Fraction(1, 4) + xi * xi)
        mod_sq = num_sq / den
        mod_hi = math.isqrt(mod_sq.hi * SCALE)
        if mod_hi * mod_hi < mod_sq.hi * SCALE:
            mod_hi += 1
        if mod_hi > max_mod_hi:
            max_mod_hi = mod_hi
            max_xi = float(xi)

        if m < n_steps:
            # Advance e^{-i xi u_k} by e^{-i u_k / 500} = (c - i s)
            for k in range(1, len(knots)):
                ck, sk = step_cs[k]
                rz, iz = re_z[k], im_z[k]
                # (r + i y) * (c - i s) = (r*c + y*s) + i*(y*c - r*s)
                re_z[k] = rz * ck + iz * sk
                im_z[k] = iz * ck - rz * sk

    # Interpolation error: h^2 / 8 * M_2
    interp_err = (m2 / (8 * step_inv * step_inv))
    total_ub = Iv(0, max_mod_hi) + interp_err
    target = Iv.from_f(Fraction("1.147"))
    require(max_mod_hi <= Iv.from_f(Fraction(1146891686961, 10**12)).lo, f"Grid max exceeded 1.146891686961: {fmt_hi(max_mod_hi, 15)}")
    require(interp_err.hi <= Iv.from_f(Fraction(948, 10**8)).lo, f"Interp error exceeded 0.00000948: {fmt_hi(interp_err.hi, 12)}")
    require(total_ub.hi < Iv.from_f(Fraction(114690117, 10**8)).lo, f"Total ub exceeded 1.14690117: {fmt_hi(total_ub.hi, 12)}")
    require(total_ub.hi < target.lo, f"Expected ||q_hat||_inf < 1.147, got {fmt_hi(total_ub.hi, 12)}")

    c_dual = Iv.from_int(1) / (target * target * 4)
    require(c_dual.lo > Iv.from_f(Fraction(1900260639, 10**10)).hi, f"Unexpected dual bound: {c_dual}")
    cmqr_ub = Iv.from_f(Fraction(114731, 100000))
    cmqr_c = Iv.from_int(1) / (cmqr_ub * cmqr_ub * 4)
    require(cmqr_c.lo > Iv.from_f(Fraction(18992338, 10**8)).hi and cmqr_c.hi < Iv.from_f(Fraction(1899234, 10**7)).lo, f"Unexpected CMQR bound: {cmqr_c}")
    print(f"  Grid max |q_hat(xi_m)| <= {fmt_hi(max_mod_hi, 12)} (at xi={max_xi:.3f})")
    print(f"  Interp error h^2*M2/8  <= {fmt_hi(interp_err.hi, 12)}")
    print(f"  Certified ||q_hat||_inf < {fmt_hi(total_ub.hi, 12)} < 1.147")
    print(f"  Certified c_crit       >= 1/(4*1.147^2) > {fmt_lo(c_dual.lo, 10)} > 0.190")
    print(f"  CMQR Thm 5 comparison  : 1/(4*1.14731^2) in [{fmt_lo(cmqr_c.lo, 10)}, {fmt_hi(cmqr_c.hi, 10)}]")
    print("  OK")


def main() -> None:
    t0 = time.perf_counter()
    verify_part1_and_part2()
    verify_part3_fourier_dual()
    elapsed = time.perf_counter() - t0
    print(f"ALL CHECKS PASSED in {elapsed:.2f}s (SCALE = 10^45)")


if __name__ == "__main__":
    main()
