// tri3.c: label model for M = 2m+1 (Z/L, L = 2M): enumerate maximal valid sets, compatibility, and all
// compatible triples that are NOT TB-realisable (3-point brute force).  Output: vertex list and forbidden triples.
// usage: tri3 m out_prefix
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static int M, L;
static uint32_t FULL;
static uint32_t rot(uint32_t s, int k) { k %= L; if (k < 0) k += L; if (!k) return s; return ((s << k) | (s >> (L - k))) & FULL; }
static int valid(uint32_t s) { return !(s & (rot(s, M - 1) | rot(s, M) | rot(s, M + 1))); }
static int maximal(uint32_t s) { return s && valid(s) && ((s | rot(s, M - 1) | rot(s, M) | rot(s, M + 1)) == FULL); }
// careful: maximal <=> valid and every x not in s is blocked: x in rot(s, M-1)|rot(s,M)|rot(s,M+1) (differences symmetric)
static int lifts(int r, int lo, int hi, int *out) { int n = 0; for (int v = r - 3 * L; v <= hi; v += L) if (v >= lo) out[n++] = v; return n; }
static int realisable3(uint32_t S0, uint32_t S1, uint32_t S2) {
  uint32_t S[3] = {S0, S1, S2};
  int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  for (int pi = 0; pi < 6; pi++) {
    int lo = perms[pi][0], mid = perms[pi][1], hi = perms[pi][2];
    uint32_t RA = S[mid] & rot(S[lo], M), RB = S[hi] & rot(S[mid], M), RC = S[hi] & rot(S[lo], M);
    if (!RA || !RB || !RC) continue;
    for (int rc = 0; rc < L; rc++) if (RC >> rc & 1) {
      int C = rc, la[8], lb[8];
      for (int ra = 0; ra < L; ra++) if (RA >> ra & 1) {
        int na = lifts(ra, C - (M - 2), C + (M - 2), la);
        for (int rb = 0; rb < L; rb++) if (RB >> rb & 1) {
          int nb = lifts(rb, C - (M - 2), C + (M - 2), lb);
          for (int x = 0; x < na; x++) for (int y = 0; y < nb; y++) {
            int A = la[x], B = lb[y];
            int mn = A < B ? A : B, mx = A < B ? B : A;
            if (mn <= C && C <= mx && mx - mn >= 2 && mx - mn <= M) return 1;
          }
        }
      }
    }
  }
  return 0;
}
int main(int argc, char **argv) {
  int m = atoi(argv[1]); M = 2 * m + 1; L = 2 * M; if (L > 31) { fprintf(stderr, "L = %d too large for 32-bit masks (need L <= 31)\n", L); return 2; } FULL = (1u << L) - 1;  /* L <= 31 */
  char fn[512];
  uint32_t *V = malloc(sizeof(uint32_t) * 100000); int n = 0;
  for (uint32_t s = 1; s <= FULL; s++) { if (maximal(s)) { if (n >= 100000) { fprintf(stderr, "too many sets\n"); return 2; } V[n++] = s; } if (s == FULL) break; }
  fprintf(stderr, "m=%d M=%d: %d maximal valid sets\n", m, M, n);
  sprintf(fn, "%s.vertices", argv[2]); FILE *fv = fopen(fn, "w");
  for (int i = 0; i < n; i++) { for (int x = 0; x < L; x++) fputc((V[i] >> x & 1) ? 'F' : ((V[i] >> ((x - M + L) % L) & 1) ? 'T' : '.'), fv); fputc('\n', fv); }
  fclose(fv);
  unsigned char *comp = calloc((size_t)n * n, 1);
  long ne = 0;
  for (int i = 0; i < n; i++) for (int j = 0; j < n; j++) if (i != j && (V[i] & rot(V[j], M))) { comp[(size_t)i * n + j] = 1; if (i < j) ne++; }
  fprintf(stderr, "compatible pairs: %ld\n", ne);
  sprintf(fn, "%s.forb3", argv[2]); FILE *ff = fopen(fn, "w");
  long nt = 0, nf = 0;
  for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) if (comp[(size_t)i * n + j])
    for (int k = j + 1; k < n; k++) if (comp[(size_t)i * n + k] && comp[(size_t)j * n + k]) {
      nt++;
      if (!realisable3(V[i], V[j], V[k])) { nf++; fprintf(ff, "%d %d %d\n", i, j, k); }
    }
  fclose(ff);
  fprintf(stderr, "compatible triples: %ld, non-realisable: %ld\n", nt, nf);
  return 0;
}
