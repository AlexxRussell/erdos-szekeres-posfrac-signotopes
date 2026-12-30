"""Standalone deterministic verification script for posfrac-signotopes.tex.

Replays all numerical inequalities, explicit large-t thresholds (T_0 = 2^120),
the five-element (0,3,2,1,4) substitution theorem at small sizes, and the
(2w-1)-element blow-up construction at t=4, w in {2,3}.
Uses Python 3 standard library only, with assertions enabled.
"""
from fractions import Fraction
from itertools import combinations, permutations
import math
import random


def packet_ok(s1, s2, s3, s4):
    seq = (s1, s2, s3, s4)
    return sum(1 for a, b in zip(seq, seq[1:]) if a != b) <= 1


def is_signotope(signs, n):
    for a, b, c, d in combinations(range(n), 4):
        if not packet_ok(signs[a, b, c], signs[a, b, d], signs[a, c, d], signs[b, c, d]):
            return False
    return True


def alt_sign(signs, i, j, k):
    vals = [i, j, k]
    inv = 0
    for a in range(3):
        for b in range(a + 1, 3):
            if vals[a] > vals[b]:
                inv += 1
    s = sorted(vals)
    base = signs[s[0], s[1], s[2]]
    return base if inv % 2 == 0 else -base


def is_cyclic_convex(signs, cyc):
    m = len(cyc)
    for i in range(m):
        for j in range(i + 1, m):
            for k in range(j + 1, m):
                if alt_sign(signs, cyc[i], cyc[j], cyc[k]) != 1:
                    return False
    return True


def has_convex_set(signs, n, t):
    for sub in combinations(range(n), t):
        # Fix first element sub[0] to break cyclic symmetry
        for perm in permutations(sub[1:]):
            if is_cyclic_convex(signs, (sub[0],) + perm):
                return True
    return False


def all_signotopes(n):
    triples = list(combinations(range(n), 3))
    out = []
    cur = {}

    def rec(idx):
        if idx == len(triples):
            out.append(dict(cur))
            return
        a, b, c = triples[idx]
        for s in (1, -1):
            cur[a, b, c] = s
            ok = True
            for x in range(a):
                if (x, a, b) in cur and (x, a, c) in cur and (x, b, c) in cur:
                    if not packet_ok(cur[x, a, b], cur[x, a, c], cur[x, b, c], s):
                        ok = False
                        break
            if ok:
                rec(idx + 1)

    rec(0)
    return out


def check_direct_and_mark_constants():
    # Direct cup-or-cap constants
    for t in range(3, 200):
        D = 64 * t
        L = 32
        H = 8 * L
        F = (1 << 18) * t
        G0 = (1 << 29) * (t ** 3)
        eps = Fraction(1, 16 * t)
        assert F // 4 > 2 * D * H
        assert 2 * D * F == eps * G0
        assert 2 * F + 6 * G0 < 8 * G0
        assert (1 - eps) ** (2 * t) > Fraction(1, 2)
        assert 16 * G0 == (1 << 33) * (t ** 3)
        # Common-mark stage loss
        assert (1 - eps) ** (2 * t + 10) >= Fraction(2, 3)
        assert 1600 * (1 << 69) < (1 << 82)
        assert 2 * 3 * (1 << 82) < (1 << 94)
        assert 2 * (1 << 94) <= (1 << 100)
        # Two-anchor Q bound
        Q = 64 * (2 * t) ** 2 * (t ** 2) * (32 * t + 1) ** 2
        assert Q <= (2 * t) ** 15
        # Sec 6 log loss bound
        assert 1 + 1 + 2 + 30 * math.log2(2 * t) + 2 * math.log2(t) <= 36 * (math.log2(t) + 3)
        # Terminal thick factor
        assert (1 << 4) * Fraction(t + 1, t) ** 3 < (1 << 7)
    # Leaf J sum bound F(p,q) <= 3 * C(p+q-4, p-2)
    memo = {}

    def leaf_sum(p, q):
        if p == 3 or q == 3:
            return max(p, q)
        if (p, q) not in memo:
            memo[p, q] = leaf_sum(p - 1, q) + leaf_sum(p, q - 1)
        return memo[p, q]

    for p in range(3, 25):
        for q in range(3, 25):
            assert leaf_sum(p, q) <= 3 * math.comb(p + q - 4, p - 2)
    print("PASS direct, common-mark, and two-anchor constants")


def check_energy_and_contraction_constants():
    # Check moment constants
    assert math.log(2) < Fraction(7, 10)
    assert Fraction(7, 16) / math.log(2) > Fraction(5, 8)
    assert (1 << 106) * 15 * 16 < (1 << 114)
    assert 15 < (1 << 4)
    # Check adaptive energy bound
    assert Fraction(8, 5) * (1 + 2 ** (-16) + 2 ** (-7) * (28 / 9)) ** 2 < Fraction(17, 10)
    # Check j >= 1 exponent checks
    for A in (4, 114):
        a0 = A + 26
        assert 19 + A - a0 == -7
        for j in range(1, 50):
            assert 19 + 4 * j + 2 * A - (j + 1) * a0 <= -7
            assert 3 - 4 * (j + 1) <= -1
            assert A - 128 * (j + 1) <= -14 - j
    # Check contraction for E >= 1000
    for E in range(1000, 100001, 17):
        R = (3 * E + 4) // 5
        assert (E + R + 11) / 2 <= 0.81 * E
    # Check finite all-t constants (1024 thick, 891.04 <= 1024 ordinary)
    for label, c, L, A, a0, b0, term in (
        ("thick", 256, 40, 114, 140, 15, 106),
        ("ordinary", 100, 20, 4, 30, 13, 0),
    ):
        cond_E = 1.7 * (1 + ((a0 + 4) * 30 + 128) / (c ** 1.5))
        assert cond_E < 4.0, (label, cond_E)
        u0 = math.sqrt(c)
        E0 = c ** 1.5
        t0 = u0 ** 3
        lhs = A * (2 * L + 1) + 2 * L * math.log2(2 * t0 + 1) + 3
        rhs = ((5 / 8) * 0.149 * L - 1) * E0
        assert lhs <= rhs, (label, lhs, rhs)
        assert math.log2(t0) + 3 <= b0 + 1e-12
        coeff = c + (1800 + (36 + 2 * L) * (4.2 * b0 + 25.8) + term) / math.sqrt(c)
        assert coeff < 1024.0, (label, coeff)
        print(f"  all-t {label}: cond_E={cond_E:.4f} < 4, coeff={coeff:.3f} < 1024")
    # Check large-t constants at T0 = 2^120 (u = 2^40)
    assert 0.81 ** 7 < 0.25
    for label, c, A, a0, limit in (
        ("thick_large", 112, 114, 140, 172),
        ("ord_large", 48, 4, 30, 140),
    ):
        L = 2048
        saving = (5 / 8) * L * (0.03 ** 2) / 0.6
        assert saving > 1.0
        cond_lim = 1.7 * (1 + (a0 + 4) * (2 / 0.19) / (c ** 1.5))
        assert cond_lim < 4.0
        coeff_lim = c + 60 * (2 / 0.19) / math.sqrt(c)
        assert coeff_lim < limit
        # Check explicit T0 = 2^120 slack
        u = 2 ** 40
        t = 2 ** 120
        v = math.log2(u / math.sqrt(c))
        steps = 1 + 7 * v
        log_term = steps * (36 + 2 * L) * (math.log2(t) + 3) / u
        flag_lhs = A * (2 * L + 1) + 2 * L * math.log2(2 * t + 1) + 3
        flag_rhs = (saving - 1.0) * (c * u)
        assert flag_lhs <= flag_rhs
        assert coeff_lim + log_term + 106 / u < limit
        print(f"  large-t {label} (T0=2^120): cond={cond_lim:.4f}, lim={coeff_lim:.3f}, at_T0={coeff_lim+log_term:.3f} < {limit}")
    # Check integer floor margins (no-step case u >= 1 and worst-case backward sum u <= 2000)
    for label, c, L, term in (("thick", 256, 40, 106), ("ordinary", 100, 20, 0)):
        assert c * (1 + 1) + term <= 1024 * 1
        assert c <= 1024
        u0 = math.isqrt(c) if math.isqrt(c) ** 2 == c else math.isqrt(c) + 1
        worst_ratio = 0.0
        for u in range(u0, 2001):
            t = (u + 1) ** 3 - 1
            E0 = c * u
            E = t
            loss = 0
            while E >= E0:
                h = E // 10
                K = math.ceil(2 * math.sqrt(2 * t * E) / h)
                loss += 6 * K + (36 + 2 * L) * ((t - 1).bit_length() + 3)
                R = (3 * E + 4) // 5
                E = (E + R + 11) // 2
            ratio = (E + term + loss) / u
            assert E + term + loss <= 1024 * u, (label, u, ratio)
            if ratio > worst_ratio:
                worst_ratio = ratio
        print(f"  integer-floor {label} (u <= 2000): worst total/u = {worst_ratio:.3f} < 1024")
    print("PASS energy, exit, contraction, and all-t / large-t constants")


def five_block_blowup(base_signs, m):
    perm = (0, 3, 2, 1, 4)

    def sigma(p, q):
        return 1 if perm[p] < perm[q] else -1

    out = {}
    for a, b, c in combinations(range(5 * m), 3):
        ba, pa = divmod(a, 5)
        bb, pb = divmod(b, 5)
        bc, pc = divmod(c, 5)
        if ba == bb:
            out[a, b, c] = sigma(pa, pb)
        elif bb == bc:
            out[a, b, c] = -sigma(pb, pc)
        else:
            out[a, b, c] = base_signs[ba, bb, bc]
    return out


def check_five_block_and_blowup():
    # Check local both-signs property for (0,3,2,1,4)
    perm = (0, 3, 2, 1, 4)
    for cut in (2, 3):
        left = list(range(cut))
        right = list(range(cut, 5))
        for p1, p2 in combinations(left, 2):
            for q1, q2 in combinations(right, 2):
                vals = {1 if perm[x] < perm[y] else -1 for x in (p1, p2) for y in (q1, q2)}
                assert vals == {1, -1}
    # Check packet validity on all bases of sizes 3, 4, 5
    for m in (3, 4, 5):
        bases = all_signotopes(m)
        for bs in bases:
            sg = five_block_blowup(bs, m)
            assert is_signotope(sg, 5 * m)
    # Check all 4-label avoiders (M(4)=5): no 4 separated pairs in common convex type
    avoid4 = [bs for bs in all_signotopes(4) if not has_convex_set(bs, 4, 4)]
    assert len(avoid4) == 4
    tested = 0
    for bs in avoid4:
        sg = five_block_blowup(bs, 4)
        for cuts in combinations(range(20), 8):
            parts = [cuts[0:2], cuts[2:4], cuts[4:6], cuts[6:8]]
            # Test whether one cyclic order of the 4 parts makes all 16 transversals positive
            for cyc in ((0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3), (0, 2, 3, 1), (0, 3, 1, 2), (0, 3, 2, 1)):
                ok = True
                for i0 in range(2):
                    for i1 in range(2):
                        for i2 in range(2):
                            for i3 in range(2):
                                idx = (i0, i1, i2, i3)
                                tup = tuple(parts[c][idx[c]] for c in cyc)
                                if not is_cyclic_convex(sg, tup):
                                    ok = False
                                    break
                            if not ok:
                                break
                        if not ok:
                            break
                    if not ok:
                        break
                assert not ok
            tested += 1
    assert tested == 4 * math.comb(20, 8)
    print(f"PASS five-label substitution (all bases 3..5 valid; {tested} 4-pair tests at t=4)")

    # Check (2w-1) blow-up at t=4, w=2 (size 12) and w=3 (size 20)
    rng = random.Random(20261230)
    bs = avoid4[0]
    for w in (2, 3):
        bsize = 2 * w - 1
        n = 4 * bsize
        sg = {}
        internal = [all_signotopes(bsize)[0] if bsize <= 3 else None for _ in range(4)]
        for i in range(4):
            if internal[i] is None:
                # All-positive cup inside block
                internal[i] = {tri: 1 for tri in combinations(range(bsize), 3)}
        for a, b, c in combinations(range(n), 3):
            ba, pa = divmod(a, bsize)
            bb, pb = divmod(b, bsize)
            bc, pc = divmod(c, bsize)
            if ba == bb == bc:
                sg[a, b, c] = internal[ba][pa, pb, pc]
            elif ba == bb:
                sg[a, b, c] = -1
            elif bb == bc:
                sg[a, b, c] = 1
            else:
                sg[a, b, c] = bs[ba, bb, bc]
        assert is_signotope(sg, n)
        # Check Theorem 1.4(3) transversal condition across separated width-w parts
        tested_blowup = 0
        for ends in combinations(range(n), 4 * w):
            if w == 3 and rng.random() > 0.01:
                continue
            parts = [ends[k * w : (k + 1) * w] for k in range(4)]
            rep = (parts[0][0], parts[1][-1], parts[2][0], parts[3][-1])
            blocks = [x // bsize for x in rep]
            sub4 = {(i, j, k): sg[rep[i], rep[j], rep[k]] for i, j, k in combinations(range(4), 3)}
            assert not has_convex_set(sub4, 4, 4)
            if len(set(blocks)) == 4:
                base_sub = {(i, j, k): bs[blocks[i], blocks[j], blocks[k]] for i, j, k in combinations(range(4), 3)}
                assert not has_convex_set(base_sub, 4, 4)
            tested_blowup += 1
        assert tested_blowup >= 100
        print(f"  blow-up t=4, w={w}, N={n}: {tested_blowup} width-{w} tests, 0 convex")
    print("PASS (2w-1) blow-up validity and transversal obstruction checks (t=4, w=2,3)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_direct_and_mark_constants()
    check_energy_and_contraction_constants()
    check_five_block_and_blowup()
    print("ALL VERIFY_BOUNDS CHECKS PASSED.")
