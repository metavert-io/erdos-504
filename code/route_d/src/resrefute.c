/* Route D solver-free refuter (independent; written from the definition of the model and its own derivation).

   Family S_1..S_k of maximal valid sets of Z/L (L = 2M). Variables: one residue x_pq per index pair p < q, with
   x_pq in D(p,q) = S_q & (S_p + M). Constraint per index triple u < v < w: the residues
   { x_uv, x_vw, x_uw + M } (mod L) have all three circular gaps <= M.

   Lemma (Lemma 4 of the note, "linear to cyclic"; see REPRODUCE.md): if the family is TB-realisable (order + integer labels with residues in
   S_q & (S_p + M) for p below q, TB, CL), then setting x_pq = label mod L if p is below q, else label + M mod L,
   satisfies every constraint. So "no assignment" (UNSAT here) => not TB-realisable.

   Search: depth-first, forward checking on triangles, smallest domain first. No SAT solver.

   Input lines: k S_1 ... S_k   (masks as decimal ints). Output per line: index, k, verdict (REFUTED | FEASIBLE),
   search nodes. With a witness for FEASIBLE.
   Usage: resrefute M < masks.txt > out.tsv
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int M, L;
static uint32_t FULL;
static uint32_t OK[64][64];           /* OK[a][b] = mask of c with {a,b,c} all circular gaps <= M */
#define KMAX 16
#define PMAX (KMAX * (KMAX - 1) / 2)
static int k, np;
static int pid[KMAX][KMAX];
static int pu[PMAX], pv[PMAX];
static uint32_t dom[PMAX];
static int val[PMAX];                 /* -1 unassigned */
static long long nodes;
static long long nodelimit;

static uint32_t rot(uint32_t S, int r) {
    r = ((r % L) + L) % L;
    if (!r) return S;
    return ((S << r) | (S >> (L - r))) & FULL;
}

static int gaps_ok(int a, int b, int c) {
    int t[3] = {a, b, c}, i, j;
    for (i = 0; i < 3; i++) for (j = i + 1; j < 3; j++) if (t[j] < t[i]) { int x = t[i]; t[i] = t[j]; t[j] = x; }
    int g1 = t[1] - t[0], g2 = t[2] - t[1], g3 = L - (t[2] - t[0]);
    return g1 <= M && g2 <= M && g3 <= M;
}

/* triangle u<v<w with pairs e_uv, e_vw, e_uw: residues r1 = x_uv, r2 = x_vw, r3 = x_uw + M */
static uint32_t allowed_for(int target, int u, int v, int w) {
    int e_uv = pid[u][v], e_vw = pid[v][w], e_uw = pid[u][w];
    if (target == e_vw) return OK[val[e_uv]][(val[e_uw] + M) % L];
    if (target == e_uv) return OK[val[e_vw]][(val[e_uw] + M) % L];
    /* target == e_uw: need x + M in OK[r1][r2] => x in OK[r1][r2] - M */
    return rot(OK[val[e_uv]][val[e_vw]], -M);
}

static int search(int nassigned) {
    nodes++;
    if (nodelimit && nodes > nodelimit) return -1;
    if (nassigned == np) return 1;
    int best = -1, bc = 99, e;
    for (e = 0; e < np; e++) if (val[e] < 0) {
        int c = __builtin_popcount(dom[e]);
        if (c < bc) { bc = c; best = e; }
    }
    if (bc == 0) return 0;
    int p = pu[best], q = pv[best];
    uint32_t d = dom[best];
    uint32_t saved[PMAX];
    while (d) {
        int x = __builtin_ctz(d); d &= d - 1;
        memcpy(saved, dom, sizeof(uint32_t) * np);
        val[best] = x;
        int fail = 0, r;
        for (r = 0; r < k && !fail; r++) {
            if (r == p || r == q) continue;
            int t[3] = {p, q, r}, i, j;
            for (i = 0; i < 3; i++) for (j = i + 1; j < 3; j++) if (t[j] < t[i]) { int y = t[i]; t[i] = t[j]; t[j] = y; }
            int u = t[0], v = t[1], w = t[2];
            int es[3] = {pid[u][v], pid[v][w], pid[u][w]};
            int un = -1, cnt = 0;
            for (i = 0; i < 3; i++) if (val[es[i]] < 0) { un = es[i]; cnt++; }
            if (cnt == 0) {
                if (!gaps_ok(val[es[0]], val[es[1]], (val[es[2]] + M) % L)) fail = 1;
            } else if (cnt == 1) {
                dom[un] &= allowed_for(un, u, v, w);
                if (!dom[un]) fail = 1;
            }
        }
        if (!fail) {
            int s = search(nassigned + 1);
            if (s != 0) { if (s == 1) return 1; val[best] = -1; memcpy(dom, saved, sizeof(uint32_t) * np); return -1; }
        }
        val[best] = -1;
        memcpy(dom, saved, sizeof(uint32_t) * np);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: resrefute M [nodelimit] < masks\n"); return 2; }
    M = atoi(argv[1]); L = 2 * M; FULL = (L == 32) ? 0xffffffffu : ((1u << L) - 1);
    nodelimit = argc > 2 ? atoll(argv[2]) : 0;
    int a, b, c;
    for (a = 0; a < L; a++) for (b = 0; b < L; b++) {
        uint32_t m = 0;
        for (c = 0; c < L; c++) if (gaps_ok(a, b, c)) m |= 1u << c;
        OK[a][b] = m;
    }
    char line[4096];
    long idx = 0;
    long nref = 0, nfeas = 0, nlim = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *s = line, *end;
        k = (int)strtol(s, &end, 10); s = end;
        if (k < 2 || k > KMAX) { fprintf(stderr, "bad k at line %ld\n", idx); return 3; }
        uint32_t S[KMAX];
        int i, j;
        for (i = 0; i < k; i++) { S[i] = (uint32_t)strtoul(s, &end, 10); s = end; }
        np = 0;
        for (j = 1; j < k; j++) for (i = 0; i < j; i++) { pid[i][j] = pid[j][i] = np; pu[np] = i; pv[np] = j; np++; }
        for (i = 0; i < np; i++) { dom[i] = S[pv[i]] & rot(S[pu[i]], M); val[i] = -1; }
        nodes = 0;
        int r = search(0);
        if (r == 0) { printf("%ld\t%d\tREFUTED\t%lld\n", idx, k, nodes); nref++; }
        else if (r == 1) {
            printf("%ld\t%d\tFEASIBLE\t%lld\t", idx, k, nodes);
            for (i = 0; i < np; i++) printf("%d%c", val[i], i + 1 < np ? ',' : '\n');
            nfeas++;
        } else { printf("%ld\t%d\tLIMIT\t%lld\n", idx, k, nodes); nlim++; }
        idx++;
    }
    fprintf(stderr, "total %ld: REFUTED %ld FEASIBLE %ld LIMIT %ld\n", idx, nref, nfeas, nlim);
    return 0;
}
