/* The fewest pours with which a given knot diagram can be laid down, by trying all ways to cut it.

   A diagram is read as the list of its crossings in the order of travel, with a 1 where the knot passes over and a 0
   where it passes under.

   Input, one diagram per line:   m kmax  c0 o0  c1 o1 ... c(m-1) o(m-1)
     m      number of visits to crossings (twice the number of crossings, at most 128)
     kmax   largest number of pours to try
     c, o   crossing (0 to 63), and 1 for over or 0 for under
   Output, one line per diagram:  k p1 ... pk
     k      the fewest pours, or 0 if more than kmax are needed
     p      the pours begin just before these visits

   The definition that is tested (Definition 1.1 of the paper): the diagram is cut into k arcs. At its crossings with
   itself an arc passes over in the part laid later, for one of its two directions. The arcs can be numbered so that
   where two arcs cross, the one with the larger number is on top. */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { MAX_VISITS = 128, MAX_POURS = 20 };
typedef uint64_t set;                       /* a set of crossings */

static int m, crossing[MAX_VISITS], is_over[MAX_VISITS];

/* The arc [a, b) consists of the visits a, a+1, ..., b-1, counted modulo m. */
static set over[MAX_VISITS][MAX_VISITS], under[MAX_VISITS][MAX_VISITS];   /* where the arc passes over, under */
static int single[MAX_VISITS][MAX_VISITS];                                /* can the arc be one pour? */

static int start[MAX_POURS];                /* start[i] is the first visit of arc i */

/* Goes along the arc of the given length that starts at a. Returns whether it can be one pour. */
static int walk(int a, int length, set *o, set *u) {
    int forwards = 1, backwards = 1;
    *o = *u = 0;
    for (int i = 0; i < length; i++) {
        int v = (a + i) % m;
        set c = (set)1 << crossing[v];
        if ((*o | *u) & c) {                /* second visit: it is on top if the arc is laid forwards */
            if (is_over[v]) backwards = 0; else forwards = 0;
        }
        if (is_over[v]) *o |= c; else *u |= c;
    }
    return forwards || backwards;
}

static int above(int i, int j, int k) {     /* does arc i pass over arc j somewhere? */
    return (over[start[i]][start[(i + 1) % k]] & under[start[j]][start[(j + 1) % k]]) != 0;
}

/* Can the k arcs be numbered from bottom to top? Takes away, again and again, an arc with nothing left below it. */
static int can_be_stacked(int k) {
    unsigned left = (1u << k) - 1;
    while (left) {
        int lowest = -1;
        for (int i = 0; i < k && lowest < 0; i++) {
            if (!(left >> i & 1)) continue;
            int is_free = 1;
            for (int j = 0; j < k; j++)
                if (j != i && (left >> j & 1) && above(i, j, k)) is_free = 0;
            if (is_free) lowest = i;
        }
        if (lowest < 0) return 0;           /* the remaining arcs lie on each other in a cycle */
        left &= ~(1u << lowest);
    }
    return 1;
}

/* Arcs 0 to i-2 are fixed, and arc i-1 begins at start[i-1]. Tries all ways to go on. */
static int search(int i, int k) {
    if (i == k) return single[start[k - 1]][start[0]] && can_be_stacked(k);
    for (int v = start[i - 1] + 1; v <= m - (k - i); v++) {
        if (!single[start[i - 1]][v]) continue;
        start[i] = v;
        if (search(i + 1, k)) return 1;
    }
    return 0;
}

static int fewest_pours(int kmax) {
    set o, u;
    for (int a = 0; a < m; a++)
        for (int length = 1; length < m; length++) {
            int b = (a + length) % m;
            single[a][b] = walk(a, length, &o, &u);
            over[a][b] = o;
            under[a][b] = u;
        }
    if (m == 0) { start[0] = 0; return 1; }
    for (int a = 0; a < m; a++)
        if (walk(a, m, &o, &u)) { start[0] = a; return 1; }
    for (int k = 2; k <= kmax; k++)
        for (int a = 0; a <= m - k; a++) {
            start[0] = a;
            if (search(1, k)) return k;
        }
    return 0;
}

int main(void) {
    int kmax;
    while (scanf("%d %d", &m, &kmax) == 2) {
        if (m < 0 || m > MAX_VISITS || kmax > MAX_POURS) { fprintf(stderr, "diagram too large\n"); return 1; }
        for (int i = 0; i < m; i++)
            if (scanf("%d %d", &crossing[i], &is_over[i]) != 2) { fprintf(stderr, "bad input\n"); return 1; }
        int k = fewest_pours(kmax);
        printf("%d", k);
        for (int i = 0; i < k; i++) printf(" %d", start[i]);
        printf("\n");
    }
    return 0;
}
