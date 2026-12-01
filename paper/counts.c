// Copyright 2026 Touko Ursin. Licensed under the Apache License, Version 2.0; see the file LICENSE.
//
// Counts for the numerical table of paper/note.md. Build and run: gcc -O2 -o counts counts.c && ./counts
// (about one minute and 400 MB for the default bound 10^8; another bound can be given as the argument).
//
// Counts for the closed forms: for integers A, B, L with A^2 + B^2 = L^2, the point (A/L, B/L) of the circle and the
// number a = (A + B i)/L of absolute value one. For each prime p not dividing 2L, the order of a in (F_p[x]/(x^2+1))^*
// is computed (it divides p - 1 if p = 1 mod 4 and p + 1 if p = 3 mod 4); p is counted when the order is exactly that.
// The primes 2 and those dividing L are skipped. Shares no code with the Lean development.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint32_t u32;
static u32 *spf; static u64 P;
typedef struct { u64 u, v; } el;
static inline el mul(el a, el b) { el r; r.u = (a.u * b.u + (P - a.v) * b.v) % P; r.v = (a.u * b.v + a.v * b.u) % P; return r; }
static el pw(el a, u64 e) { el r = {1, 0}; while (e) { if (e & 1) r = mul(r, a); a = mul(a, a); e >>= 1; } return r; }
static u64 pwm(u64 a, u64 e) { u64 r = 1; a %= P; while (e) { if (e & 1) r = r * a % P; a = a * a % P; e >>= 1; } return r; }
int main(int argc, char **argv) {
  u64 N = argc > 1 ? strtoull(argv[1], 0, 10) : 100000000ULL;
  spf = calloc(N + 3, sizeof(u32)); if (!spf) return 2;
  for (u64 i = 2; i <= N + 2; i++) if (!spf[i]) { for (u64 j = i; j <= N + 2; j += i) if (!spf[j]) spf[j] = (u32)i; }
  static const long par[][3] = { {3, 4, 5}, {5, 12, 13}, {15, 8, 17}, {-7, 24, 25}, {21, 20, 29} };
  int np = 5;
  double artin = 1.0;
  u64 cs[5] = {0}, ci[5] = {0}, pi = 0, pi1 = 0, bad[5] = {0};
  u64 cp[] = {10000ULL, 100000ULL, 1000000ULL, 10000000ULL, 30000000ULL, 100000000ULL}; int k = 0;
  for (u64 p = 2; p <= N; p++) {
    if (spf[p] == p) {
      pi++; artin *= 1.0 - 1.0 / ((double)p * (double)(p - 1));
      if (p % 4 == 1) pi1++;
      for (int t = 0; t < np; t++) {
        long A = par[t][0], B = par[t][1], L = par[t][2];
        if (p == 2 || L % (long)p == 0) continue;            // skipped
        P = p; u64 Li = pwm((u64)L, p - 2);
        el a; a.u = (u64)(((A % (long)p) + (long)p) % (long)p) * Li % p; a.v = (u64)(B % (long)p) * Li % p;
        u64 n = (p % 4 == 1) ? p - 1 : p + 1, m = n; int gen = 1;
        el one = pw(a, n); if (one.u != 1 || one.v != 0) { bad[t]++; }
        while (m > 1) { u64 q = spf[m]; while (m % q == 0) m /= q; el r = pw(a, n / q); if (r.u == 1 && r.v == 0) { gen = 0; break; } }
        if (gen) { if (p % 4 == 1) cs[t]++; else ci[t]++; }
      }
    }
    if (k < 6 && p == cp[k]) {
      printf("N=%llu pi=%llu pi_split=%llu artin_partial=%.12f\n", (unsigned long long)p, (unsigned long long)pi, (unsigned long long)pi1, artin);
      for (int t = 0; t < np; t++)
        printf("  (%ld,%ld)/%ld: split_gen=%llu inert_gen=%llu circle=%llu  split/pi=%.6f inert/pi=%.6f circle/pi=%.6f  (a^n != 1 at %llu primes)\n",
               par[t][0], par[t][1], par[t][2], (unsigned long long)cs[t], (unsigned long long)ci[t], (unsigned long long)(cs[t] + ci[t]),
               (double)cs[t] / pi, (double)ci[t] / pi, (double)(cs[t] + ci[t]) / pi, (unsigned long long)bad[t]);
      k++;
    }
  }
  printf("Artin constant (product over p <= %llu): %.12f\n", (unsigned long long)N, artin);
  double ls[] = {5, 13, 17, 29};
  for (int t = 0; t < 4; t++) printf("  l=%g: predicted circle density A(1+1/(l^2-l-1)) = %.6f, half = %.6f\n", ls[t], artin * (1 + 1 / (ls[t] * ls[t] - ls[t] - 1)), artin * (1 + 1 / (ls[t] * ls[t] - ls[t] - 1)) / 2);
  return 0;
}
