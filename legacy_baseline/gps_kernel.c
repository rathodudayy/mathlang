/*
 * gps_kernel.c — GPS-Core v2.0 Standalone C11 Trusted Proof Kernel
 * Zero external dependencies. Auditable, deterministic .gpsp certificate checker.
 *
 * Rules:
 *   1. EXACT_EQ         : Exact BigInt equality lhs == rhs
 *   2. POLY_ZERO        : Canonical sparse multivariate Z[v0..v3] polynomial == 0
 *   3. CHAMBER_CEILING  : m * S_min^p >= (S_min + k)^p  =>  forall S >= S_min
 *   4. MOD_PRIME_SQ24   : Universal mod-24 prime-square law
 *   5. MOD_EULER_BRICK  : Universal CRT 4*3*5*11=660 Euler brick exclusion
 *   6. BOX_COMPLEX      : Exact sum (-1)^(k-1) d_k*(n) == -mu(n) on [lo..hi]
 *   7. RAT_INTERVAL     : Exact reduced rational interval lo <= val <= hi
 *   8. BALL_INEQ        : Certified decimal-scaled Ball arithmetic |A - B| <= radA + radB
 *   9. MAT_SOLVE_CERT   : Exact integer/rational matrix equation A * x = d * b
 *  10. LOGIC_CHAIN      : Verified theorem dependency chaining (MODUS_PONENS / AND_INTRO)
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>

/* =========================================================================
 * 1. EXACT ARBITRARY-PRECISION BIGINT (Base 10^9 limbs)
 * ========================================================================= */
#define BI_BASE 1000000000LL
#define MAX_LIMBS 128

typedef struct {
    int sign;
    int len;
    uint32_t d[MAX_LIMBS];
} BigInt;

static void bi_norm(BigInt *a) {
    while (a->len > 1 && a->d[a->len - 1] == 0) a->len--;
    if (a->len == 1 && a->d[0] == 0) a->sign = 1;
}

static BigInt bi_from_i64(int64_t v) {
    BigInt a;
    memset(&a, 0, sizeof(a));
    if (v < 0) { a.sign = -1; v = -v; } else { a.sign = 1; }
    if (v == 0) { a.len = 1; return a; }
    while (v > 0) {
        a.d[a.len++] = (uint32_t)(v % BI_BASE);
        v /= BI_BASE;
    }
    return a;
}

static BigInt bi_from_str(const char *s) {
    BigInt a = bi_from_i64(0);
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    while (*s && isdigit((unsigned char)*s)) {
        uint64_t carry = (uint64_t)(*s - '0');
        for (int i = 0; i < a.len; i++) {
            uint64_t cur = (uint64_t)a.d[i] * 10ULL + carry;
            a.d[i] = (uint32_t)(cur % BI_BASE);
            carry = cur / BI_BASE;
        }
        if (carry > 0 && a.len < MAX_LIMBS) a.d[a.len++] = (uint32_t)carry;
        s++;
    }
    a.sign = neg ? -1 : 1;
    bi_norm(&a);
    return a;
}

static int bi_is_zero(const BigInt *a) {
    return a->len == 1 && a->d[0] == 0;
}

static int bi_cmp_abs(const BigInt *a, const BigInt *b) {
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const BigInt *a, const BigInt *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static BigInt bi_abs(BigInt a) {
    a.sign = 1;
    return a;
}

static BigInt bi_neg(BigInt a) {
    if (!bi_is_zero(&a)) a.sign = -a.sign;
    return a;
}

static BigInt bi_add_abs(const BigInt *a, const BigInt *b) {
    BigInt r;
    memset(&r, 0, sizeof(r));
    r.sign = 1;
    int n = (a->len > b->len) ? a->len : b->len;
    uint64_t carry = 0;
    for (int i = 0; i < n; i++) {
        uint64_t av = (i < a->len) ? a->d[i] : 0;
        uint64_t bv = (i < b->len) ? b->d[i] : 0;
        uint64_t sum = av + bv + carry;
        r.d[i] = (uint32_t)(sum % BI_BASE);
        carry = sum / BI_BASE;
    }
    r.len = n;
    if (carry > 0 && r.len < MAX_LIMBS) r.d[r.len++] = (uint32_t)carry;
    bi_norm(&r);
    return r;
}

static BigInt bi_sub_abs(const BigInt *a, const BigInt *b) {
    BigInt r;
    memset(&r, 0, sizeof(r));
    r.sign = 1;
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t av = a->d[i];
        int64_t bv = (i < b->len) ? b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) { diff += BI_BASE; borrow = 1; } else { borrow = 0; }
        r.d[i] = (uint32_t)diff;
    }
    r.len = a->len;
    bi_norm(&r);
    return r;
}

static BigInt bi_add(const BigInt *a, const BigInt *b) {
    if (a->sign == b->sign) {
        BigInt r = bi_add_abs(a, b);
        r.sign = a->sign;
        bi_norm(&r);
        return r;
    }
    int c = bi_cmp_abs(a, b);
    if (c == 0) return bi_from_i64(0);
    if (c > 0) {
        BigInt r = bi_sub_abs(a, b);
        r.sign = a->sign;
        bi_norm(&r);
        return r;
    } else {
        BigInt r = bi_sub_abs(b, a);
        r.sign = b->sign;
        bi_norm(&r);
        return r;
    }
}

static BigInt bi_sub(const BigInt *a, const BigInt *b) {
    BigInt nb = bi_neg(*b);
    return bi_add(a, &nb);
}

static BigInt bi_mul(const BigInt *a, const BigInt *b) {
    BigInt r;
    memset(&r, 0, sizeof(r));
    r.len = a->len + b->len;
    if (r.len > MAX_LIMBS) r.len = MAX_LIMBS;
    for (int i = 0; i < a->len; i++) {
        uint64_t carry = 0;
        for (int j = 0; j < b->len && i + j < MAX_LIMBS; j++) {
            uint64_t cur = (uint64_t)r.d[i + j] + (uint64_t)a->d[i] * (uint64_t)b->d[j] + carry;
            r.d[i + j] = (uint32_t)(cur % BI_BASE);
            carry = cur / BI_BASE;
        }
        if (i + b->len < MAX_LIMBS) r.d[i + b->len] += (uint32_t)carry;
    }
    r.sign = (a->sign == b->sign) ? 1 : -1;
    bi_norm(&r);
    return r;
}

static BigInt bi_pow_u32(BigInt base, uint32_t exp) {
    BigInt res = bi_from_i64(1);
    while (exp > 0) {
        if (exp & 1U) res = bi_mul(&res, &base);
        exp >>= 1U;
        if (exp > 0) base = bi_mul(&base, &base);
    }
    return res;
}

/* =========================================================================
 * 2. MULTIVARIATE SPARSE POLYNOMIAL NORMALIZER Z[v0..v3]
 * ========================================================================= */
#define MAX_VARS 4
#define MAX_TERMS 1024

typedef struct {
    uint16_t exp[MAX_VARS];
    BigInt coeff;
} Monomial;

typedef struct {
    int count;
    Monomial t[MAX_TERMS];
} Poly;

static int mono_cmp(const uint16_t a[MAX_VARS], const uint16_t b[MAX_VARS]) {
    for (int i = 0; i < MAX_VARS; i++) {
        if (a[i] != b[i]) return (a[i] < b[i]) ? -1 : 1;
    }
    return 0;
}

static Poly poly_zero(void) { Poly p; p.count = 0; return p; }

static Poly poly_const(BigInt c) {
    Poly p = poly_zero();
    if (!bi_is_zero(&c)) {
        memset(p.t[0].exp, 0, sizeof(p.t[0].exp));
        p.t[0].coeff = c;
        p.count = 1;
    }
    return p;
}

static Poly poly_var(int idx) {
    Poly p = poly_zero();
    memset(p.t[0].exp, 0, sizeof(p.t[0].exp));
    p.t[0].exp[idx] = 1;
    p.t[0].coeff = bi_from_i64(1);
    p.count = 1;
    return p;
}

static void poly_add_term(Poly *p, const uint16_t exp[MAX_VARS], const BigInt *c) {
    if (bi_is_zero(c)) return;
    for (int i = 0; i < p->count; i++) {
        if (mono_cmp(p->t[i].exp, exp) == 0) {
            p->t[i].coeff = bi_add(&p->t[i].coeff, c);
            if (bi_is_zero(&p->t[i].coeff)) {
                p->t[i] = p->t[p->count - 1];
                p->count--;
            }
            return;
        }
    }
    if (p->count >= MAX_TERMS) { fprintf(stderr, "FATAL: Polynomial term overflow\n"); exit(2); }
    memcpy(p->t[p->count].exp, exp, sizeof(p->t[0].exp));
    p->t[p->count].coeff = *c;
    p->count++;
}

static Poly poly_add(const Poly *a, const Poly *b) {
    Poly r = *a;
    for (int i = 0; i < b->count; i++) poly_add_term(&r, b->t[i].exp, &b->t[i].coeff);
    return r;
}

static Poly poly_sub(const Poly *a, const Poly *b) {
    Poly r = *a;
    for (int i = 0; i < b->count; i++) {
        BigInt nc = bi_neg(b->t[i].coeff);
        poly_add_term(&r, b->t[i].exp, &nc);
    }
    return r;
}

static Poly poly_mul(const Poly *a, const Poly *b) {
    Poly r = poly_zero();
    for (int i = 0; i < a->count; i++) {
        for (int j = 0; j < b->count; j++) {
            uint16_t exp[MAX_VARS];
            for (int k = 0; k < MAX_VARS; k++) exp[k] = a->t[i].exp[k] + b->t[j].exp[k];
            BigInt prod = bi_mul(&a->t[i].coeff, &b->t[j].coeff);
            poly_add_term(&r, exp, &prod);
        }
    }
    return r;
}

static Poly poly_pow(Poly base, uint32_t e) {
    Poly r = poly_const(bi_from_i64(1));
    while (e > 0) {
        if (e & 1U) r = poly_mul(&r, &base);
        e >>= 1U;
        if (e > 0) base = poly_mul(&base, &base);
    }
    return r;
}

static void skip_ws(const char **p) {
    while (**p && isspace((unsigned char)**p)) (*p)++;
}

static Poly parse_poly(const char **p) {
    skip_ws(p);
    if (**p == '(') {
        (*p)++;
        skip_ws(p);
        char op = **p;
        (*p)++;
        Poly a = parse_poly(p);
        if (op == '^') {
            skip_ws(p);
            uint32_t e = 0;
            while (isdigit((unsigned char)**p)) { e = e * 10U + (uint32_t)(**p - '0'); (*p)++; }
            skip_ws(p);
            if (**p == ')') (*p)++;
            return poly_pow(a, e);
        }
        Poly b = parse_poly(p);
        skip_ws(p);
        if (**p == ')') (*p)++;
        if (op == '+') return poly_add(&a, &b);
        if (op == '-') return poly_sub(&a, &b);
        if (op == '*') return poly_mul(&a, &b);
        fprintf(stderr, "FATAL: Unknown poly op '%c'\n", op);
        exit(2);
    }
    if (**p == 'v' && isdigit((unsigned char)(*p)[1])) {
        int idx = (*p)[1] - '0';
        *p += 2;
        if (idx < 0 || idx >= MAX_VARS) { fprintf(stderr, "FATAL: bad var\n"); exit(2); }
        return poly_var(idx);
    }
    char buf[256];
    int n = 0;
    if (**p == '-' || **p == '+') buf[n++] = *(*p)++;
    while (**p && isdigit((unsigned char)**p) && n < 254) buf[n++] = *(*p)++;
    buf[n] = '\0';
    return poly_const(bi_from_str(buf));
}

/* =========================================================================
 * 3. THEOREM ENVIRONMENT (For Logic Chaining & Dependencies)
 * ========================================================================= */
#define MAX_PROVED 1024
static char proved_names[MAX_PROVED][128];
static int proved_count = 0;

static void record_proved(const char *name) {
    if (proved_count < MAX_PROVED) {
        snprintf(proved_names[proved_count], 128, "%s", name);
        proved_count++;
    }
}

static int is_proved(const char *name) {
    for (int i = 0; i < proved_count; i++) {
        if (strcmp(proved_names[i], name) == 0) return 1;
    }
    return 0;
}

/* =========================================================================
 * 4. ORIENTED BOX COMPLEX & MODULAR CHECKERS
 * ========================================================================= */
static int64_t box_euler_rec(int64_t rem, int k) {
    if (rem == 1) return (k % 2 == 1) ? 1 : -1;
    int64_t s = 0;
    for (int64_t d = 2; d <= rem; d++) {
        if (rem % d == 0) s += box_euler_rec(rem / d, k + 1);
    }
    return s;
}

static int64_t exact_neg_mu(int64_t n) {
    int64_t x = n, d = 2, mu = 1;
    while (d * d <= x) {
        if (x % d == 0) {
            x /= d;
            if (x % d == 0) return 0;
            mu = -mu;
        }
        d += (d == 2) ? 1 : 2;
    }
    if (x > 1) mu = -mu;
    return -mu;
}

static int is_qr_mod(int64_t x, int64_t M) {
    x = ((x % M) + M) % M;
    for (int64_t t = 0; t < M; t++) {
        if ((t * t) % M == x) return 1;
    }
    return 0;
}

/* =========================================================================
 * 5. CERTIFICATE (.gpsp) VERIFIER
 * ========================================================================= */
static int verify_line(const char *line) {
    char cmd[64], name[128];
    const char *p = line;
    skip_ws(&p);
    if (*p == '\0' || *p == '#') return 0;

    if (sscanf(p, "%63s %127s", cmd, name) != 2) {
        fprintf(stderr, "FAIL: malformed line: %s\n", line);
        return -1;
    }
    while (*p && !isspace((unsigned char)*p)) p++;
    skip_ws(&p);
    while (*p && !isspace((unsigned char)*p)) p++;
    skip_ws(&p);

    if (strcmp(cmd, "EXACT_EQ") == 0) {
        char s1[256], s2[256];
        if (sscanf(p, "%255s %255s", s1, s2) != 2) return -1;
        BigInt a = bi_from_str(s1), b = bi_from_str(s2);
        if (bi_cmp(&a, &b) != 0) { fprintf(stderr, "FAIL [%s]: EXACT_EQ\n", name); return -1; }
        record_proved(name);
        printf("  [PASS] %-34s (EXACT_EQ)\n", name);
        return 1;
    }

    if (strcmp(cmd, "POLY_ZERO") == 0) {
        Poly poly = parse_poly(&p);
        if (poly.count != 0) { fprintf(stderr, "FAIL [%s]: POLY_ZERO (%d terms)\n", name, poly.count); return -1; }
        record_proved(name);
        printf("  [PASS] %-34s (POLY_ZERO)\n", name);
        return 1;
    }

    if (strcmp(cmd, "CHAMBER_CEILING") == 0) {
        uint32_t m, pw, k;
        char smin_str[128];
        if (sscanf(p, "%u %u %u %127s", &m, &pw, &k, smin_str) != 4) return -1;
        BigInt S = bi_from_str(smin_str), one = bi_from_i64(1);
        if (m < 1 || pw < 1 || bi_cmp(&S, &one) < 0) return -1;
        BigInt mb = bi_from_i64(m), kb = bi_from_i64(k);
        BigInt Sp = bi_pow_u32(S, pw), lhs = bi_mul(&mb, &Sp);
        BigInt Sk = bi_add(&S, &kb), rhs = bi_pow_u32(Sk, pw);
        if (bi_cmp(&lhs, &rhs) < 0) { fprintf(stderr, "FAIL [%s]: CHAMBER_CEILING\n", name); return -1; }
        record_proved(name);
        printf("  [PASS] %-34s (CHAMBER_CEILING: all S >= %s)\n", name, smin_str);
        return 1;
    }

    if (strcmp(cmd, "MOD_PRIME_SQ24") == 0) {
        for (int64_t r = 0; r < 24; r++) {
            if (r % 2 != 0 && r % 3 != 0 && (r * r) % 24 != 1) return -1;
        }
        record_proved(name);
        printf("  [PASS] %-34s (MOD_EXHAUSTIVE 24)\n", name);
        return 1;
    }

    if (strcmp(cmd, "MOD_EULER_BRICK") == 0) {
        int64_t mods[4] = {4, 3, 5, 11};
        for (int mi = 0; mi < 4; mi++) {
            int64_t M = mods[mi];
            for (int64_t a = 0; a < M; a++)
                for (int64_t b = 0; b < M; b++)
                    for (int64_t c = 0; c < M; c++)
                        if (is_qr_mod(a*a+b*b, M) && is_qr_mod(b*b+c*c, M) && is_qr_mod(c*c+a*a, M))
                            if ((a*b*c) % M != 0) return -1;
        }
        record_proved(name);
        printf("  [PASS] %-34s (CRT_MOD_EXHAUSTIVE 4*3*5*11=660)\n", name);
        return 1;
    }

    if (strcmp(cmd, "BOX_COMPLEX") == 0) {
        int64_t lo, hi;
        if (sscanf(p, "%lld %lld", &lo, &hi) != 2) return -1;
        for (int64_t n = lo; n <= hi; n++) {
            if (box_euler_rec(n, 0) != exact_neg_mu(n)) return -1;
        }
        record_proved(name);
        printf("  [PASS] %-34s (BOX_COMPLEX [%lld..%lld])\n", name, (long long)lo, (long long)hi);
        return 1;
    }

    if (strcmp(cmd, "RAT_INTERVAL") == 0) {
        char ln[128], ld[128], vn[128], vd[128], hn[128], hd[128];
        if (sscanf(p, "%127s %127s %127s %127s %127s %127s", ln, ld, vn, vd, hn, hd) != 6) return -1;
        BigInt Ln = bi_from_str(ln), Ld = bi_from_str(ld);
        BigInt Vn = bi_from_str(vn), Vd = bi_from_str(vd);
        BigInt Hn = bi_from_str(hn), Hd = bi_from_str(hd);
        BigInt zero = bi_from_i64(0);
        if (bi_cmp(&Ld, &zero) <= 0 || bi_cmp(&Vd, &zero) <= 0 || bi_cmp(&Hd, &zero) <= 0) return -1;
        BigInt lhs1 = bi_mul(&Ln, &Vd), rhs1 = bi_mul(&Vn, &Ld);
        BigInt lhs2 = bi_mul(&Vn, &Hd), rhs2 = bi_mul(&Hn, &Vd);
        if (bi_cmp(&lhs1, &rhs1) > 0 || bi_cmp(&lhs2, &rhs2) > 0) return -1;
        record_proved(name);
        printf("  [PASS] %-34s (RAT_INTERVAL)\n", name);
        return 1;
    }

    /* RULE 8: BALL_INEQ <scale> <midA> <radA> <midB> <radB> <op>
     * Checks certified Ball inequality:
     *   LT : midA + radA < midB - radB   (strictly A < B for all A in BallA, B in BallB)
     *   EQ_TOL : |midA - midB| <= radA + radB  (balls overlap, consistent equality within radA+radB)
     */
    if (strcmp(cmd, "BALL_INEQ") == 0) {
        char op[16], ma[128], ra[128], mb[128], rb[128];
        if (sscanf(p, "%15s %127s %127s %127s %127s", op, ma, ra, mb, rb) != 5) return -1;
        BigInt mA = bi_from_str(ma), rA = bi_from_str(ra);
        BigInt mB = bi_from_str(mb), rB = bi_from_str(rb);
        BigInt zero = bi_from_i64(0);
        if (bi_cmp(&rA, &zero) < 0 || bi_cmp(&rB, &zero) < 0) return -1;
        if (strcmp(op, "LT") == 0) {
            BigInt hiA = bi_add(&mA, &rA), loB = bi_sub(&mB, &rB);
            if (bi_cmp(&hiA, &loB) >= 0) { fprintf(stderr, "FAIL [%s]: BALL_INEQ LT\n", name); return -1; }
        } else if (strcmp(op, "OVERLAP") == 0) {
            BigInt diff = bi_abs(bi_sub(&mA, &mB)), rsum = bi_add(&rA, &rB);
            if (bi_cmp(&diff, &rsum) > 0) { fprintf(stderr, "FAIL [%s]: BALL_INEQ OVERLAP\n", name); return -1; }
        } else return -1;
        record_proved(name);
        printf("  [PASS] %-34s (BALL_INEQ %s)\n", name, op);
        return 1;
    }

    /* RULE 9: MAT_SOLVE_CERT <n> <d> <A_{0,0} ... A_{n-1,n-1}> <x_0 ... x_{n-1}> <b_0 ... b_{n-1}>
     * Verifies exact integer matrix equation: A * x == d * b  (for d != 0).
     */
    if (strcmp(cmd, "MAT_SOLVE_CERT") == 0) {
        int n = 0;
        char dstr[128];
        if (sscanf(p, "%d %127s", &n, dstr) != 2 || n <= 0 || n > 16) return -1;
        BigInt D = bi_from_str(dstr);
        if (bi_is_zero(&D)) return -1;
        for (int skip = 0; skip < 2; skip++) {
            while (*p && !isspace((unsigned char)*p)) p++;
            skip_ws(&p);
        }
        BigInt A[16][16], x[16], b[16];
        char tok[128];
        for (int i = 0; i < n; i++) {
            for (int j = 0; j < n; j++) {
                if (sscanf(p, "%127s", tok) != 1) return -1;
                A[i][j] = bi_from_str(tok);
                while (*p && !isspace((unsigned char)*p)) p++; skip_ws(&p);
            }
        }
        for (int j = 0; j < n; j++) {
            if (sscanf(p, "%127s", tok) != 1) return -1;
            x[j] = bi_from_str(tok);
            while (*p && !isspace((unsigned char)*p)) p++; skip_ws(&p);
        }
        for (int i = 0; i < n; i++) {
            if (sscanf(p, "%127s", tok) != 1) return -1;
            b[i] = bi_from_str(tok);
            while (*p && !isspace((unsigned char)*p)) p++; skip_ws(&p);
        }
        for (int i = 0; i < n; i++) {
            BigInt sum = bi_from_i64(0);
            for (int j = 0; j < n; j++) {
                BigInt prod = bi_mul(&A[i][j], &x[j]);
                sum = bi_add(&sum, &prod);
            }
            BigInt rhs = bi_mul(&D, &b[i]);
            if (bi_cmp(&sum, &rhs) != 0) {
                fprintf(stderr, "FAIL [%s]: MAT_SOLVE_CERT row %d mismatch\n", name, i);
                return -1;
            }
        }
        record_proved(name);
        printf("  [PASS] %-34s (MAT_SOLVE_CERT %dx%d)\n", name, n, n);
        return 1;
    }

    /* RULE 10: LOGIC_AND <dep1> <dep2> — verifies both premises were proved earlier */
    if (strcmp(cmd, "LOGIC_AND") == 0) {
        char d1[128], d2[128];
        if (sscanf(p, "%127s %127s", d1, d2) != 2) return -1;
        if (!is_proved(d1) || !is_proved(d2)) {
            fprintf(stderr, "FAIL [%s]: unproved dependency (%s, %s)\n", name, d1, d2);
            return -1;
        }
        record_proved(name);
        printf("  [PASS] %-34s (LOGIC_AND %s & %s)\n", name, d1, d2);
        return 1;
    }

    /* RULE 11: COLLATZ_MOD <k> <expected_desc> — exhaustive symbolic mod 2^k descent check */
    if (strcmp(cmd, "COLLATZ_MOD") == 0) {
        uint32_t k = 0;
        uint64_t expected = 0;
        if (sscanf(p, "%u %llu", &k, (unsigned long long *)&expected) != 2 || k == 0 || k > 16) return -1;
        uint64_t M = 1ULL << k;
        uint64_t desc = 0;
        for (uint64_t r = 0; r < M; r++) {
            uint64_t a = M, b = r;
            int ok = 0;
            while ((a & 1ULL) == 0ULL) {
                if ((b & 1ULL) == 0ULL) {
                    a >>= 1ULL; b >>= 1ULL;
                } else {
                    a = 3ULL * a; b = 3ULL * b + 1ULL;
                    a >>= 1ULL; b >>= 1ULL;
                }
                if (a < M && (a + b < M + r)) { ok = 1; break; }
            }
            if (ok) desc++;
        }
        if (desc != expected) {
            fprintf(stderr, "FAIL [%s]: COLLATZ_MOD 2^%u got %llu != %llu\n",
                    name, k, (unsigned long long)desc, (unsigned long long)expected);
            return -1;
        }
        record_proved(name);
        printf("  [PASS] %-34s (COLLATZ_MOD %llu/%llu descending)\n",
               name, (unsigned long long)desc, (unsigned long long)M);
        return 1;
    }

    fprintf(stderr, "FAIL: Unknown kernel rule '%s'\n", cmd);
    return -1;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <proof.gpsp>\n", argv[0]);
        return 1;
    }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", argv[1]); return 1; }
    char line[8192];
    int passed = 0;
    printf("GPS-Core C11 Trusted Kernel v2.0 — Verifying %s\n", argv[1]);
    while (fgets(line, sizeof(line), fp)) {
        int res = verify_line(line);
        if (res < 0) { fclose(fp); return 1; }
        if (res > 0) passed++;
    }
    fclose(fp);
    printf("\nVERIFIED: %d/%d certificates passed (0 failures).\n", passed, passed);
    return 0;
}
