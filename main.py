import os
import sys


class _Restart(Exception):
    pass


POP = [bin(i).count("1") for i in range(256)]
DIGITS = bytes.maketrans(bytes(range(9)), b"012345678")
_cache = {}


def tables(n):
    t = _cache.get(n)
    if t is None:
        nn = n * n
        peers = []
        for i in range(nn):
            r, c = divmod(i, n)
            row_ps = tuple(r * n + cc for cc in range(n) if cc != c)
            col_ps = tuple(rr * n + c for rr in range(n) if rr != r)
            peers.append((row_ps, col_ps))
        units = []
        for r in range(n):
            units.append(tuple(r * n + c for c in range(n)))
        for c in range(n):
            units.append(tuple(r * n + c for r in range(n)))
        row_of = tuple(i // n for i in range(nn))
        col_of = tuple(i % n for i in range(nn))
        full = (1 << n) - 1
        # gm[v]: values > v; lm[v]: values < v (indexed by value 0..n+1)
        gm = [full] + [full & ~((1 << v) - 1) for v in range(1, n + 1)]
        lm = [0] + [(1 << (v - 1)) - 1 for v in range(1, n + 1)] + [full]
        # Output template: digit slots at even offsets, spaces between,
        # newline at each row end.
        template = bytearray(b" " * (nn * 2))
        for r in range(n):
            template[(r + 1) * 2 * n - 1] = 10
        t = (peers, units, row_of, col_of, gm, lm, bytes(template))
        _cache[n] = t
    return t


def solve_one(n, ints, p, k):
    # ints[p:p+n*n] are the givens, followed by k inequality quadruples.
    nn = n * n
    full = (1 << n) - 1
    peers, units, row_of, col_of, gm_tab, lm_tab, template = tables(n)
    greater = [[] for _ in range(nn)]
    smaller = [[] for _ in range(nn)]
    has_ineq = bytearray(nn)
    ineq = []
    q = p + nn
    for _ in range(k):
        a = ints[q] * n + ints[q + 1]
        b = ints[q + 2] * n + ints[q + 3]
        q += 4
        ineq.append((a, b))
        greater[a].append(b)
        smaller[b].append(a)
        has_ineq[a] = 1
        has_ineq[b] = 1
    dom = [full] * nn
    for i in range(nn):
        g = ints[p + i]
        if g:
            dom[i] = 1 << (g - 1)

    # Static bounds from inequality chains, by relaxing edges a < b:
    # lo[b] >= lo[a] + 1 and hi[a] <= hi[b] - 1 until stable.
    if ineq:
        lo = [1] * nn
        hi = [n] * nn
        changed = True
        while changed:
            changed = False
            for a, b in ineq:
                if lo[b] <= lo[a]:
                    lo[b] = lo[a] + 1
                    changed = True
                if hi[a] >= hi[b]:
                    hi[a] = hi[b] - 1
                    changed = True
        for i in range(nn):
            if lo[i] > 1 or hi[i] < n:
                dom[i] &= gm_tab[lo[i] - 1] & lm_tab[hi[i] + 1]

    def propagate(dom, stack):
        inq = bytearray(nn)
        rowd = bytearray(n)
        cold = bytearray(n)
        pop = stack.pop
        append = stack.append
        peers_l = peers
        greater_l = greater
        smaller_l = smaller
        row_of_l = row_of
        col_of_l = col_of
        gm_tab_l = gm_tab
        lm_tab_l = lm_tab
        has_ineq_l = has_ineq
        units_l = units
        popcnt = POP
        for x in stack:
            inq[x] = 1
            rowd[row_of_l[x]] = 1
            cold[col_of_l[x]] = 1
        while True:
            while stack:
                x = pop()
                inq[x] = 0
                d = dom[x]
                if d == 0:
                    return False
                if d & (d - 1) == 0:
                    v = d.bit_length()
                    gmv = gm_tab_l[v]
                    dm1 = d - 1
                    # x's own row/column are already dirty (marked when x
                    # was queued), so row peers only dirty their column
                    # and column peers only their row.
                    for p in peers_l[x][0]:
                        dp = dom[p]
                        if dp & d:
                            dp ^= d
                            if dp == 0:
                                return False
                            dom[p] = dp
                            cold[col_of_l[p]] = 1
                            # Queue only if the change can affect others:
                            # p became a singleton, or its min/max moved
                            # and it has inequality neighbours.
                            if not inq[p] and (
                                    dp & (dp - 1) == 0 or
                                    (has_ineq_l[p] and
                                     (dp & dm1 == 0 or dp & gmv == 0))):
                                inq[p] = 1
                                append(p)
                    for p in peers_l[x][1]:
                        dp = dom[p]
                        if dp & d:
                            dp ^= d
                            if dp == 0:
                                return False
                            dom[p] = dp
                            rowd[row_of_l[p]] = 1
                            if not inq[p] and (
                                    dp & (dp - 1) == 0 or
                                    (has_ineq_l[p] and
                                     (dp & dm1 == 0 or dp & gmv == 0))):
                                inq[p] = 1
                                append(p)
                gx = greater_l[x]
                if gx:
                    gm = gm_tab_l[(d & -d).bit_length()]
                    for g in gx:
                        dg = dom[g]
                        nd = dg & gm
                        if nd != dg:
                            if nd == 0:
                                return False
                            dom[g] = nd
                            rowd[row_of_l[g]] = 1
                            cold[col_of_l[g]] = 1
                            if not inq[g] and (
                                    nd & (nd - 1) == 0 or
                                    (greater_l[g] and (dg & -dg) & gm == 0)):
                                inq[g] = 1
                                append(g)
                sx = smaller_l[x]
                if sx:
                    lm = lm_tab_l[d.bit_length()]
                    for s in sx:
                        ds = dom[s]
                        nd = ds & lm
                        if nd != ds:
                            if nd == 0:
                                return False
                            dom[s] = nd
                            rowd[row_of_l[s]] = 1
                            cold[col_of_l[s]] = 1
                            if not inq[s] and (
                                    nd & (nd - 1) == 0 or
                                    (smaller_l[s] and
                                     (1 << (ds.bit_length() - 1)) & lm == 0)):
                                inq[s] = 1
                                append(s)
            # Hidden singles, only in units touched since the last scan:
            # a value that fits in only one cell of a unit is assigned.
            changed = False
            for u in range(2 * n):
                if u < n:
                    if not rowd[u]:
                        continue
                    rowd[u] = 0
                else:
                    if not cold[u - n]:
                        continue
                    cold[u - n] = 0
                unit = units_l[u]
                once = 0
                twice = 0
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                singles = once & ~twice
                if singles:
                    for i in unit:
                        d = dom[i]
                        if d & (d - 1) and d & singles:
                            nd = d & singles
                            if popcnt[nd] != 1:
                                # Two values fit only in this cell: dead end.
                                return False
                            dom[i] = nd
                            changed = True
                            rowd[row_of_l[i]] = 1
                            cold[col_of_l[i]] = 1
                            if not inq[i]:
                                inq[i] = 1
                                append(i)
            if not changed:
                return True

    # Search state for restarts: [value-order mode, node budget, rng state].
    # Mode 0 = ascending values, 1 = descending, >=2 = shuffled (seeded).
    state = [1, 0, 0]

    def search(dom, stack):
        state[1] -= 1
        if state[1] < 0:
            raise _Restart
        if not propagate(dom, stack):
            return None
        best = -1
        bestc = 99
        for i, d in enumerate(dom):
            c = POP[d]
            if 1 < c < bestc:
                bestc = c
                best = i
                if c == 2:
                    break
        if best < 0:
            return dom
        d = dom[best]
        mode = state[0]
        if mode == 1:
            while d:
                bit = 1 << (d.bit_length() - 1)
                d ^= bit
                nd = dom.copy()
                nd[best] = bit
                r = search(nd, [best])
                if r is not None:
                    return r
        elif mode == 0:
            while d:
                bit = d & -d
                d ^= bit
                nd = dom.copy()
                nd[best] = bit
                r = search(nd, [best])
                if r is not None:
                    return r
        else:
            bits = []
            while d:
                bit = d & -d
                d ^= bit
                bits.append(bit)
            s = state[2]
            for i in range(len(bits) - 1, 0, -1):
                s = (s * 1103515245 + 12345) & 0x7FFFFFFF
                j = s % (i + 1)
                bits[i], bits[j] = bits[j], bits[i]
            state[2] = s
            for bit in bits:
                nd = dom.copy()
                nd[best] = bit
                r = search(nd, [best])
                if r is not None:
                    return r
        return None

    # Initial queue: singletons and inequality cells can affect others.
    # Diagonal cells are added so every row/column starts dirty for the
    # hidden-singles scan.
    stack = [i for i in range(nn)
             if has_ineq[i] or dom[i] & (dom[i] - 1) == 0 or row_of[i] == col_of[i]]

    def probe(dom):
        # Failed-literal probing: if assigning a value to a cell leads to
        # a propagation contradiction, that value can be eliminated.
        # Expensive, so only used to rescue exploding searches.
        if not propagate(dom, list(stack)):
            return None
        improved = True
        while improved:
            improved = False
            for i in range(nn):
                d = dom[i]
                if d & (d - 1) == 0:
                    continue
                while d:
                    bit = d & -d
                    d ^= bit
                    if not dom[i] & bit:
                        continue
                    trial = dom.copy()
                    trial[i] = bit
                    if not propagate(trial, [i]):
                        dom[i] &= ~bit
                        if dom[i] == 0 or not propagate(dom, [i]):
                            return None
                        improved = True
                        if dom[i] & (dom[i] - 1) == 0:
                            break
        return dom

    # Descending values first (fastest on hard inequality-heavy puzzles);
    # if a puzzle explodes under one ordering, restart with another, then
    # with probing. Budgets are far above normal node counts, so easy
    # puzzles never restart. The final attempt is unbounded.
    sol = None
    for mode, budget, do_probe in ((1, 1500, False), (0, 800, False),
                                   (1, 30000, True), (0, 1 << 62, False)):
        state[0] = mode
        state[1] = budget
        state[2] = 12345 + mode * 99991 + nn
        base = probe(dom.copy()) if do_probe else dom.copy()
        if base is None:
            continue
        try:
            sol = search(base, [] if do_probe else list(stack))
            break
        except _Restart:
            continue
    buf = bytearray(template)
    buf[0::2] = bytes(d.bit_length() for d in sol).translate(DIGITS)
    return buf


def solve_all(data):
    a = list(map(int, data.split()))
    if not a:
        return b""
    t = a[0]
    p = 1
    out = bytearray()
    for _ in range(t):
        n = a[p]
        k = a[p + 1]
        p += 2
        out += solve_one(n, a, p, k)
        p += n * n + 4 * k
    return bytes(out)


def main():
    try:
        names = os.listdir("/input")
    except OSError:
        names = []
    if names:
        name = names[0]
        with open("/input/" + name, "rb") as f:
            data = f.read()
        result = solve_all(data)
        out_name = name.rsplit(".", 1)[0] + ".out"
        os.makedirs("/output", exist_ok=True)
        with open("/output/" + out_name, "wb") as f:
            f.write(result)
    else:
        data = sys.stdin.buffer.read()
        sys.stdout.buffer.write(solve_all(data))


if __name__ == "__main__":
    main()
