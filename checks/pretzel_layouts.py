"""Diagrams with six pours of the pretzel knots P(a1, a2, a3, a4), identified with SnapPy.

The position of the knot is the one in Figure 2 of the paper, with the critical points in the order
    low, low, low | high, low | high, high, high.
The two lower columns are pushed down into the three lows and the two upper columns up into the last three highs, as in
the proof of Theorem A. Needs numpy and SnapPy.
"""
import sys
import warnings

import numpy as np

# The places where the strands of the four columns meet a level plane, round a circle: left and right strand of each.
NAMES = ["4L", "4R", "1L", "1R", "2L", "2R", "3L", "3R"]
KNOTS = [(3, 3, 3, 2), (3, 3, 3, -2), (3, 3, 3, 6), (3, -5, 3, 4), (5, 3, -3, 2)]


def on_circle(degrees):
    return np.array([np.cos(np.radians(degrees)), np.sin(np.radians(degrees))])


PLACE = {name: on_circle(90 * (i // 2) + (12 if i % 2 else -12)) for i, name in enumerate(NAMES)}


def segment(a, b, bow, points):
    """A curve from place a to place b, straight or bowed outwards."""
    t = np.linspace(0, 1, points)[:, None]
    out = PLACE[a] + PLACE[b]
    return (1 - t) * PLACE[a] + t * PLACE[b] + bow * np.sin(np.pi * t) * out / np.linalg.norm(out)


def twist(curve, a, b, half_turns):
    """Turns a disc that holds the places a and b, and no other place, and lets the turn fade out around it."""
    centre = (PLACE[a] + PLACE[b]) / 2
    inner = 1.15 * np.linalg.norm(PLACE[a] - PLACE[b]) / 2
    outer = 0.62
    x = curve - centre
    angle = np.pi * half_turns * np.clip((outer - np.linalg.norm(x, axis=1)) / (outer - inner), 0, 1)
    c, s = np.cos(angle), np.sin(angle)
    return centre + np.c_[c * x[:, 0] - s * x[:, 1], s * x[:, 0] + c * x[:, 1]]


def join(first, second):
    """Shortens two curves with a common end to the point near this end where they cross, so that no kink is left."""
    n = len(first) // 12
    a, b = first[-n:], second[:n]
    da, db = np.diff(a, axis=0), np.diff(b, axis=0)
    for i in range(len(da) - 1):
        w = b[:-1] - a[i]
        with np.errstate(divide="ignore", invalid="ignore"):
            det = da[i, 0] * db[:, 1] - da[i, 1] * db[:, 0]
            t = (w[:, 0] * db[:, 1] - w[:, 1] * db[:, 0]) / det
            u = (w[:, 0] * da[i, 1] - w[:, 1] * da[i, 0]) / det
        hits = np.where((0 < t) & (t < 1) & (0 < u) & (u < 1))[0]
        if len(hits):
            j = hits[-1]
            x = a[i] + t[j] * da[i]
            return np.vstack([first[:len(first) - n + i + 1], x]), np.vstack([x, second[j + 1:]])
    return first, second


def layout(a, points=160):
    """The six pours. Returns the vertices P of a closed polygon and the heights H[i] of the ends of its edge i.

    Pour number k has heights between k - 1 and k.
    """
    def lower(x):
        return twist(twist(segment(*x, 0, points), "1L", "1R", a[0]), "2L", "2R", a[1])

    def upper(x):
        return twist(twist(segment(*x, 0, points), "3L", "3R", -a[2]), "4L", "4R", -a[3])

    lows = [lower(x) for x in (("4R", "1L"), ("1R", "2L"), ("2R", "3L"))]
    first_high, last_low = segment("1R", "2L", 0.3, points), segment("3R", "4L", 0.3, points)
    highs = [upper(x) for x in (("2R", "3L"), ("3R", "4L"), ("4R", "1L"))]
    arcs = lows + [first_high, last_low] + highs        # numbers 0-2, 3, 4, 5-7

    def nearest(x):
        return min(PLACE, key=lambda name: np.linalg.norm(PLACE[name] - x))

    ends = [(nearest(x[0]), nearest(x[-1])) for x in arcs]
    at = {}
    for i, pair in enumerate(ends):
        for place in pair:
            at.setdefault(place, []).append(i)
    walk, i, place = [], 0, ends[0][0]                  # once round the knot: (arc, is it run forwards?)
    while True:
        forwards = ends[i][0] == place
        walk.append((i, forwards))
        place = ends[i][1] if forwards else ends[i][0]
        i = next(j for j in at[place] if j != i)
        if i == 0:
            break
    if len(walk) != 8:
        raise ValueError("not a knot")
    order = [i for i, _ in walk]

    def neighbour(i, candidates):
        k = order.index(i)
        return next(j for j in (order[(k + 1) % 8], order[k - 1]) if j in candidates)

    # the first high shares a pour with a low that it is joined to, and the last low with a high
    low, high = neighbour(3, (0, 1, 2)), neighbour(4, (5, 6, 7))
    pours = [[i] for i in (0, 1, 2) if i != low] + [[low, 3], [4, high]] + [[i] for i in (5, 6, 7) if i != high]
    span, partner = {}, {}
    for k, pour in enumerate(pours):
        for j, i in enumerate(pour):
            span[i] = (k + j / len(pour), k + (j + 1) / len(pour))
        if len(pour) == 2:
            partner[pour[0]], partner[pour[1]] = (pour[1], True), (pour[0], False)
    for i, j in ((low, 3), (4, high)):                  # the two halves of a pour, as they follow each other on the knot
        k = order.index(i)
        if order[(k + 1) % 8] != j:
            i, j = j, i
            k = order.index(i)
        forwards, forwards2 = walk[k][1], walk[(k + 1) % 8][1]
        first, second = join(arcs[i][::1 if forwards else -1], arcs[j][::1 if forwards2 else -1])
        arcs[i], arcs[j] = first[::1 if forwards else -1], second[::1 if forwards2 else -1]
    P, H = [], []
    for k, (i, forwards) in enumerate(walk):
        curve = arcs[i] if forwards else arcs[i][::-1]
        bottom, top = span[i]
        rising = True
        if i in partner:                                # the lower half of a pour rises towards the upper half
            other, is_lower = partner[i]
            rising = (order[(k + 1) % 8] == other) == is_lower
        h = np.linspace(bottom, top, len(curve))
        h = h if rising else h[::-1]
        P.extend(curve[:-1])
        H.extend(zip(h[:-1], h[1:]))
    noise = np.random.default_rng(3).normal(size=(len(P), 2))
    return np.array(P) + 1e-7 * noise, np.array(H)


def crossings(P, H):
    """The crossings of the polygon: (edge i, edge j, position on i, position on j, sign, is edge i above?)."""
    n = len(P)
    d = np.roll(P, -1, axis=0) - P
    found = []
    for i in range(n):
        j = np.arange(i + 2, n if i else n - 1)
        if len(j) == 0:
            continue
        w = P[j] - P[i]
        det = d[i, 0] * d[j, 1] - d[i, 1] * d[j, 0]
        ti = (w[:, 0] * d[j, 1] - w[:, 1] * d[j, 0]) / det
        tj = (w[:, 0] * d[i, 1] - w[:, 1] * d[i, 0]) / det
        for k in np.where((0 < ti) & (ti < 1) & (0 < tj) & (tj < 1))[0]:
            e = int(j[k])
            hi = H[i, 0] + ti[k] * (H[i, 1] - H[i, 0])
            hj = H[e, 0] + tj[k] * (H[e, 1] - H[e, 0])
            found.append((i, e, ti[k], tj[k], 1 if det[k] > 0 else -1, hi > hj))
    return found


def pd_code(found):
    """The planar diagram code of the polygon."""
    visits = sorted([(i + ti, c, i_above) for c, (i, j, ti, tj, _, i_above) in enumerate(found)] +
                    [(j + tj, c, not i_above) for c, (i, j, ti, tj, _, i_above) in enumerate(found)])
    position = {(c, over): k for k, (_, c, over) in enumerate(visits)}
    code = []
    for c, (_, _, _, _, sign, i_above) in enumerate(found):
        u, o, size = position[c, False], position[c, True], len(visits)
        u2, o2 = (u + 1) % size, (o + 1) % size
        positive = (sign if i_above else -sign) > 0
        code.append((u, o2, u2, o) if positive else (u, o, u2, o2))
    return code


def pretzel(a):
    """The pretzel knot, put together from rational tangles by SnapPy."""
    from spherogram import RationalTangle
    tangle = RationalTangle(1, a[0])
    for x in a[1:]:
        tangle = tangle + RationalTangle(1, x)
    return tangle.numerator_closure()


def main():
    warnings.filterwarnings("ignore")
    import snappy
    good = True
    for a in KNOTS:
        P, H = layout(a)
        found = crossings(P, H)
        link = snappy.Link(pd_code(found))
        link.simplify("global")
        same = link.exterior().is_isometric_to(pretzel(a).exterior())
        pours = len({int(sum(h) / 2) for h in H})
        print(f"P{a}: {pours} pours, {len(found)} crossings, complement isometric to that of the pretzel knot: {same}")
        good = good and same and pours == 6
    sys.exit(0 if good else 1)


if __name__ == "__main__":
    main()
