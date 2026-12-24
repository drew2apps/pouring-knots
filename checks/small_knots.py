"""Search all layouts of small knot diagrams for one with fewer pours than the theorems allow.

The knots with 3 to 10 crossings have bridge number 2 or 3, so they need 3 or 5 pours (Theorem B). For each diagram the
program fewest_pours.c tries all cuts and all orders of the pieces. Needs SnapPy and a C compiler; takes a few seconds.
"""
import itertools
import os
import random
import subprocess
import sys
import tempfile
import warnings
from collections import Counter

warnings.filterwarnings("ignore")
import snappy

HERE = os.path.dirname(os.path.abspath(__file__))
NUMBER_OF_KNOTS = {3: 1, 4: 1, 5: 2, 6: 3, 7: 7, 8: 21, 9: 49, 10: 165}
TWO_BRIDGE = {                              # the knots n_i with bridge number 2, in Rolfsen's numbering
    3: {1}, 4: {1}, 5: {1, 2}, 6: {1, 2, 3}, 7: set(range(1, 8)),
    8: {1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 13, 14},
    9: set(range(1, 16)) | {17, 18, 19, 20, 21, 23, 26, 27, 31},
    10: set(range(1, 46)),
}


def compile_search():
    program = os.path.join(tempfile.mkdtemp(), "fewest_pours")
    subprocess.run([os.environ.get("CC", "cc"), "-O3", "-o", program, os.path.join(HERE, "fewest_pours.c")], check=True)
    return program


def visits(link):
    """The crossings of a knot diagram in the order of travel, each with 1 for over and 0 for under."""
    number = {c: i for i, c in enumerate(link.crossings)}
    return [(number[entry.crossing], int(entry.is_over_crossing())) for entry in link.link_components[0]]


def fewest_pours(program, links, most):
    """The fewest pours for each diagram, or 0 where more than `most` are needed."""
    lines = []
    for link in links:
        v = visits(link)
        lines.append(f"{len(v)} {most} " + " ".join(f"{c} {over}" for c, over in v))
    out = subprocess.run([program], input="\n".join(lines), capture_output=True, text=True, check=True).stdout
    result = [int(line.split()[0]) for line in out.splitlines()]
    assert len(result) == len(links)
    return result


def count_layouts(link, k):
    """The number of layouts with k pours, up to moving the cuts between crossings: cuts, order and directions."""
    v = visits(link)
    partner = {i: j for i in range(len(v)) for j in range(len(v)) if i != j and v[i][0] == v[j][0]}
    count = 0
    for cuts in itertools.combinations(range(len(v)), k):
        ends = cuts[1:] + (cuts[0] + len(v),)
        arcs = [[i % len(v) for i in range(a, b)] for a, b in zip(cuts, ends)]
        for order in itertools.permutations(range(k)):
            for direction in itertools.product((1, -1), repeat=k):
                time = {i: (order[j], n) for j, arc in enumerate(arcs) for n, i in enumerate(arc[::direction[j]])}
                count += all((time[i] > time[partner[i]]) == bool(v[i][1]) for i in time)
    return count


def redrawn(knots, rounds):
    """Diagrams with at most 20 crossings, made from the table diagrams by random Reidemeister moves."""
    random.seed(1)
    for turn in range(rounds):
        for name, need in knots:
            if turn > 2 and int(name.split("_")[0]) < 8:
                continue
            link = snappy.Link(name)
            link.backtrack(steps=random.choice([3, 6, 10]))
            if len(link.crossings) <= 20:
                yield link, need


def report(kind, found, needed, most):
    below = sum(0 < k < p for k, p in zip(found, needed))
    print(f"{len(found)} {kind}, searched up to {most} pours; with fewer pours than the theorem: {below}")
    for need in sorted(set(needed)):
        count = Counter(k for k, p in zip(found, needed) if p == need)
        text = ", ".join(f"{k} pours: {count[k]}" for k in sorted(count) if k)
        print(f"  knots that need {need}:  {text or 'none found'}" + (f", more than {most}: {count[0]}" if count[0] else ""))
    return below


def main():
    program = compile_search()
    knots = [(f"{n}_{i}", 3 if i in TWO_BRIDGE[n] else 5) for n, size in NUMBER_OF_KNOTS.items() for i in range(1, size + 1)]
    need = [p for _, p in knots]
    below = report("table diagrams", fewest_pours(program, [snappy.Link(name) for name, _ in knots], 6), need, 6)
    links, need = zip(*redrawn(knots, 6))
    below += report("redrawn diagrams", fewest_pours(program, links, 4), need, 4)
    for p, q in ((3, 4), (4, 5)):
        braid = snappy.Link(braid_closure=list(range(1, p)) * q)
        k = fewest_pours(program, [braid], 8)[0]
        print(f"closed braid diagram of T({p},{q}): {k} pours, the theorem says {2 * p - 1}")
        below += k != 2 * p - 1
    print(f"layouts of the table diagram of the trefoil with 2 and 3 pours: "
          f"{count_layouts(snappy.Link('3_1'), 2)} and {count_layouts(snappy.Link('3_1'), 3)}")
    sys.exit(1 if below else 0)


if __name__ == "__main__":
    main()
