#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Zero-libm C99 interval certifier for the 1D Kronig-Penney signed finite-cluster
 * inertia theorem. Uses pure integer Q96.96 fixed-point interval arithmetic
 * (6 x uint32_t limbs: 3 integer limbs, 3 fractional limbs; resolution 2^-96).
 * No <math.h>, no -lm, no FMA, no floating-point rounding dependencies.
 */

#define NLIMBS 6
#define FRAC_LIMBS 3
#define MAX_K 8

typedef struct {
    int sign; /* 1 = nonneg, -1 = neg (zero always normalized to sign=1, m=0) */
    uint32_t m[NLIMBS];
} fp_t;

typedef struct {
    fp_t lo;
    fp_t hi;
} iv_t;

static void umag_zero(uint32_t a[NLIMBS]) {
    int i;
    for (i = 0; i < NLIMBS; i++) a[i] = 0u;
}

static int umag_is_zero(const uint32_t a[NLIMBS]) {
    int i;
    for (i = 0; i < NLIMBS; i++) {
        if (a[i] != 0u) return 0;
    }
    return 1;
}

static int umag_cmp(const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    int i;
    for (i = NLIMBS - 1; i >= 0; i--) {
        if (a[i] < b[i]) return -1;
        if (a[i] > b[i]) return 1;
    }
    return 0;
}

static void umag_add_checked(uint32_t out[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    uint64_t carry = 0u;
    int i;
    for (i = 0; i < NLIMBS; i++) {
        uint64_t s = (uint64_t)a[i] + (uint64_t)b[i] + carry;
        out[i] = (uint32_t)(s & 0xFFFFFFFFu);
        carry = s >> 32;
    }
    if (carry != 0u) {
        fprintf(stderr, "FATAL: Q96.96 addition overflow\n");
        exit(3);
    }
}

static void umag_sub(uint32_t out[NLIMBS], const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    uint64_t borrow = 0u;
    int i;
    for (i = 0; i < NLIMBS; i++) {
        uint64_t av = (uint64_t)a[i];
        uint64_t bv = (uint64_t)b[i] + borrow;
        if (av >= bv) {
            out[i] = (uint32_t)(av - bv);
            borrow = 0u;
        } else {
            out[i] = (uint32_t)((1ULL << 32) + av - bv);
            borrow = 1u;
        }
    }
    if (borrow != 0u) {
        fprintf(stderr, "FATAL: Q96.96 subtraction underflow\n");
        exit(3);
    }
}

static void umag_add_ulp(uint32_t a[NLIMBS]) {
    uint32_t one[NLIMBS];
    umag_zero(one);
    one[0] = 1u;
    umag_add_checked(a, a, one);
}

static fp_t fp_zero(void) {
    fp_t r;
    r.sign = 1;
    umag_zero(r.m);
    return r;
}

static fp_t fp_from_u64(uint64_t v) {
    fp_t r = fp_zero();
    r.m[FRAC_LIMBS] = (uint32_t)(v & 0xFFFFFFFFu);
    r.m[FRAC_LIMBS + 1] = (uint32_t)(v >> 32);
    return r;
}

static fp_t fp_from_i64(int64_t v) {
    fp_t r = fp_zero();
    if (v < 0) {
        uint64_t uv = (uint64_t)(-(v + 1)) + 1ULL;
        r = fp_from_u64(uv);
        r.sign = -1;
    } else {
        r = fp_from_u64((uint64_t)v);
    }
    return r;
}

static fp_t fp_norm(fp_t a) {
    if (umag_is_zero(a.m)) a.sign = 1;
    return a;
}

static fp_t fp_neg(fp_t a) {
    a = fp_norm(a);
    if (!umag_is_zero(a.m)) a.sign = -a.sign;
    return a;
}

static int fp_cmp(fp_t a, fp_t b) {
    a = fp_norm(a);
    b = fp_norm(b);
    if (a.sign != b.sign) return (a.sign < b.sign) ? -1 : 1;
    int c = umag_cmp(a.m, b.m);
    return (a.sign > 0) ? c : -c;
}

static fp_t fp_add_exact(fp_t a, fp_t b) {
    fp_t r = fp_zero();
    a = fp_norm(a);
    b = fp_norm(b);
    if (a.sign == b.sign) {
        r.sign = a.sign;
        umag_add_checked(r.m, a.m, b.m);
    } else {
        int c = umag_cmp(a.m, b.m);
        if (c == 0) return fp_zero();
        if (c > 0) {
            r.sign = a.sign;
            umag_sub(r.m, a.m, b.m);
        } else {
            r.sign = b.sign;
            umag_sub(r.m, b.m, a.m);
        }
    }
    return fp_norm(r);
}

static fp_t fp_sub_exact(fp_t a, fp_t b) {
    return fp_add_exact(a, fp_neg(b));
}

static fp_t fp_step_up(fp_t a) {
    fp_t u = fp_zero();
    u.m[0] = 1u;
    return fp_add_exact(a, u);
}

static void umag_mul_bounds(uint32_t lo[NLIMBS], uint32_t hi[NLIMBS],
                            const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    uint32_t p[2 * NLIMBS];
    int i, j;
    for (i = 0; i < 2 * NLIMBS; i++) p[i] = 0u;
    for (i = 0; i < NLIMBS; i++) {
        uint64_t carry = 0u;
        for (j = 0; j < NLIMBS; j++) {
            uint64_t cur = (uint64_t)p[i + j] + (uint64_t)a[i] * (uint64_t)b[j] + carry;
            p[i + j] = (uint32_t)(cur & 0xFFFFFFFFu);
            carry = cur >> 32;
        }
        p[i + NLIMBS] = (uint32_t)carry;
    }
    for (i = NLIMBS + FRAC_LIMBS; i < 2 * NLIMBS; i++) {
        if (p[i] != 0u) {
            fprintf(stderr, "FATAL: Q96.96 multiplication overflow\n");
            exit(3);
        }
    }
    int rem = 0;
    for (i = 0; i < FRAC_LIMBS; i++) {
        if (p[i] != 0u) rem = 1;
    }
    for (i = 0; i < NLIMBS; i++) {
        lo[i] = p[i + FRAC_LIMBS];
        hi[i] = lo[i];
    }
    if (rem) umag_add_ulp(hi);
}

static void umag_div_bounds(uint32_t lo[NLIMBS], uint32_t hi[NLIMBS],
                            const uint32_t a[NLIMBS], const uint32_t b[NLIMBS]) {
    if (umag_is_zero(b)) {
        fprintf(stderr, "FATAL: Q96.96 division by zero\n");
        exit(3);
    }
    /* Compute floor((a * 2^96) / b) and remainder != 0 via 192-bit long division */
    uint32_t rem[NLIMBS + 1];
    int i, bit;
    for (i = 0; i <= NLIMBS; i++) rem[i] = 0u;
    umag_zero(lo);

    /* Total bits of dividend (a << 96) is (NLIMBS + FRAC_LIMBS) * 32 = 288 bits */
    int total_bits = (NLIMBS + FRAC_LIMBS) * 32;
    for (bit = total_bits - 1; bit >= 0; bit--) {
        /* Shift rem left by 1 */
        uint32_t carry = 0u;
        int src_word = bit / 32;
        int src_bit = bit % 32;
        uint32_t in_bit = 0u;
        if (src_word >= FRAC_LIMBS) {
            in_bit = (a[src_word - FRAC_LIMBS] >> src_bit) & 1u;
        }
        carry = in_bit;
        for (i = 0; i <= NLIMBS; i++) {
            uint32_t next_carry = rem[i] >> 31;
            rem[i] = (rem[i] << 1) | carry;
            carry = next_carry;
        }
        /* Compare rem >= b */
        int ge = 0;
        if (rem[NLIMBS] != 0u) {
            ge = 1;
        } else {
            ge = (umag_cmp(rem, b) >= 0);
        }
        if (ge) {
            uint64_t borrow = 0u;
            for (i = 0; i < NLIMBS; i++) {
                uint64_t rv = (uint64_t)rem[i];
                uint64_t bv = (uint64_t)b[i] + borrow;
                if (rv >= bv) {
                    rem[i] = (uint32_t)(rv - bv);
                    borrow = 0u;
                } else {
                    rem[i] = (uint32_t)((1ULL << 32) + rv - bv);
                    borrow = 1u;
                }
            }
            rem[NLIMBS] -= (uint32_t)borrow;
            if (bit >= NLIMBS * 32) {
                fprintf(stderr, "FATAL: Q96.96 division overflow\n");
                exit(3);
            }
            lo[bit / 32] |= (1u << (bit % 32));
        }
    }
    for (i = 0; i < NLIMBS; i++) hi[i] = lo[i];
    if (rem[NLIMBS] != 0u || !umag_is_zero(rem)) {
        umag_add_ulp(hi);
    }
}

static iv_t iv_point(fp_t x) {
    iv_t r;
    x = fp_norm(x);
    r.lo = x;
    r.hi = x;
    return r;
}

static iv_t iv_from_i64(int64_t v) {
    return iv_point(fp_from_i64(v));
}

static iv_t iv_neg(iv_t a) {
    iv_t r;
    r.lo = fp_neg(a.hi);
    r.hi = fp_neg(a.lo);
    return r;
}

static iv_t iv_add(iv_t a, iv_t b) {
    iv_t r;
    r.lo = fp_add_exact(a.lo, b.lo);
    r.hi = fp_add_exact(a.hi, b.hi);
    return r;
}

static iv_t iv_sub(iv_t a, iv_t b) {
    return iv_add(a, iv_neg(b));
}

static iv_t iv_mul_fp(fp_t a, fp_t b) {
    iv_t r;
    a = fp_norm(a);
    b = fp_norm(b);
    if (umag_is_zero(a.m) || umag_is_zero(b.m)) return iv_point(fp_zero());
    uint32_t lo[NLIMBS], hi[NLIMBS];
    umag_mul_bounds(lo, hi, a.m, b.m);
    int s = a.sign * b.sign;
    if (s > 0) {
        r.lo.sign = 1; memcpy(r.lo.m, lo, sizeof(lo));
        r.hi.sign = 1; memcpy(r.hi.m, hi, sizeof(hi));
    } else {
        r.lo.sign = -1; memcpy(r.lo.m, hi, sizeof(hi));
        r.hi.sign = -1; memcpy(r.hi.m, lo, sizeof(lo));
    }
    r.lo = fp_norm(r.lo);
    r.hi = fp_norm(r.hi);
    return r;
}

static iv_t iv_mul(iv_t a, iv_t b) {
    iv_t p1 = iv_mul_fp(a.lo, b.lo);
    iv_t p2 = iv_mul_fp(a.lo, b.hi);
    iv_t p3 = iv_mul_fp(a.hi, b.lo);
    iv_t p4 = iv_mul_fp(a.hi, b.hi);
    iv_t r = p1;
    if (fp_cmp(p2.lo, r.lo) < 0) r.lo = p2.lo;
    if (fp_cmp(p3.lo, r.lo) < 0) r.lo = p3.lo;
    if (fp_cmp(p4.lo, r.lo) < 0) r.lo = p4.lo;
    if (fp_cmp(p2.hi, r.hi) > 0) r.hi = p2.hi;
    if (fp_cmp(p3.hi, r.hi) > 0) r.hi = p3.hi;
    if (fp_cmp(p4.hi, r.hi) > 0) r.hi = p4.hi;
    return r;
}

static iv_t iv_div_fp(fp_t a, fp_t b) {
    iv_t r;
    a = fp_norm(a);
    b = fp_norm(b);
    if (umag_is_zero(b.m)) {
        fprintf(stderr, "FATAL: interval division by zero\n");
        exit(3);
    }
    if (umag_is_zero(a.m)) return iv_point(fp_zero());
    uint32_t lo[NLIMBS], hi[NLIMBS];
    umag_div_bounds(lo, hi, a.m, b.m);
    int s = a.sign * b.sign;
    if (s > 0) {
        r.lo.sign = 1; memcpy(r.lo.m, lo, sizeof(lo));
        r.hi.sign = 1; memcpy(r.hi.m, hi, sizeof(hi));
    } else {
        r.lo.sign = -1; memcpy(r.lo.m, hi, sizeof(hi));
        r.hi.sign = -1; memcpy(r.hi.m, lo, sizeof(lo));
    }
    r.lo = fp_norm(r.lo);
    r.hi = fp_norm(r.hi);
    return r;
}

static iv_t iv_div(iv_t a, iv_t b) {
    fp_t z = fp_zero();
    if (fp_cmp(b.lo, z) <= 0 && fp_cmp(b.hi, z) >= 0) {
        fprintf(stderr, "FATAL: interval divisor straddles zero\n");
        exit(3);
    }
    iv_t q1 = iv_div_fp(a.lo, b.lo);
    iv_t q2 = iv_div_fp(a.lo, b.hi);
    iv_t q3 = iv_div_fp(a.hi, b.lo);
    iv_t q4 = iv_div_fp(a.hi, b.hi);
    iv_t r = q1;
    if (fp_cmp(q2.lo, r.lo) < 0) r.lo = q2.lo;
    if (fp_cmp(q3.lo, r.lo) < 0) r.lo = q3.lo;
    if (fp_cmp(q4.lo, r.lo) < 0) r.lo = q4.lo;
    if (fp_cmp(q2.hi, r.hi) > 0) r.hi = q2.hi;
    if (fp_cmp(q3.hi, r.hi) > 0) r.hi = q3.hi;
    if (fp_cmp(q4.hi, r.hi) > 0) r.hi = q4.hi;
    return r;
}

static iv_t iv_rat(int64_t num, int64_t den) {
    return iv_div(iv_from_i64(num), iv_from_i64(den));
}

static iv_t iv_mid(iv_t a) {
    iv_t s = iv_add(a, iv_point(a.lo)); /* Wait: use (lo + hi) / 2 */
    (void)s;
    fp_t two = fp_from_i64(2);
    fp_t sum = fp_add_exact(a.lo, a.hi);
    iv_t m = iv_div_fp(sum, two);
    return m;
}

/* Certified pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239) */
static iv_t compute_atan_inv(uint64_t q, int terms) {
    /* atan(1/q) = sum_{j=0}^{terms-1} (-1)^j / ((2j+1) * q^(2j+1)) + R */
    iv_t sum = iv_from_i64(0);
    iv_t q2 = iv_from_i64((int64_t)(q * q));
    iv_t inv_pow = iv_div(iv_from_i64(1), iv_from_i64((int64_t)q));
    int j;
    for (j = 0; j < terms; j++) {
        iv_t term = iv_div(inv_pow, iv_from_i64(2 * j + 1));
        if (j % 2 == 0) {
            sum = iv_add(sum, term);
        } else {
            sum = iv_sub(sum, term);
        }
        inv_pow = iv_div(inv_pow, q2);
    }
    /* Alternating series error bound: first omitted term has sign (-1)^terms */
    iv_t err = iv_div(inv_pow, iv_from_i64(2 * terms + 1));
    if (terms % 2 == 0) {
        sum.hi = fp_add_exact(sum.hi, err.hi);
    } else {
        sum.lo = fp_sub_exact(sum.lo, err.hi);
    }
    return sum;
}

static iv_t g_pi;
static iv_t g_pi_half;
static iv_t g_pi_quarter;

static void init_pi(void) {
    iv_t a5 = compute_atan_inv(5, 25);
    iv_t a239 = compute_atan_inv(239, 10);
    g_pi = iv_sub(iv_mul(iv_from_i64(16), a5), iv_mul(iv_from_i64(4), a239));
    g_pi_half = iv_div(g_pi, iv_from_i64(2));
    g_pi_quarter = iv_div(g_pi, iv_from_i64(4));
}

/* Taylor enclosure of sin(v) and cos(v) for a point v in [0, pi/4 + eps] */
static iv_t sin_taylor_pt(fp_t v) {
    /* sin(v) = sum_{j=0}^{13} (-1)^j v^(2j+1)/(2j+1)! ; v <= 0.8 -> v^29/29! < 2^-100 */
    iv_t x = iv_point(v);
    iv_t x2 = iv_mul(x, x);
    iv_t term = x;
    iv_t sum = term;
    int j;
    for (j = 1; j <= 14; j++) {
        int64_t denom = (int64_t)(2 * j) * (int64_t)(2 * j + 1);
        term = iv_div(iv_mul(term, x2), iv_from_i64(denom));
        if (j % 2 == 0) {
            sum = iv_add(sum, term);
        } else {
            sum = iv_sub(sum, term);
        }
    }
    /* Next term (j=15) is negative, magnitude bounded by |term| * x^2 / (30*31) */
    iv_t rem = iv_div(iv_mul(term, x2), iv_from_i64(30 * 31));
    sum.lo = fp_sub_exact(sum.lo, rem.hi);
    return sum;
}

static iv_t cos_taylor_pt(fp_t v) {
    iv_t x = iv_point(v);
    iv_t x2 = iv_mul(x, x);
    iv_t term = iv_from_i64(1);
    iv_t sum = term;
    int j;
    for (j = 1; j <= 14; j++) {
        int64_t denom = (int64_t)(2 * j - 1) * (int64_t)(2 * j);
        term = iv_div(iv_mul(term, x2), iv_from_i64(denom));
        if (j % 2 == 0) {
            sum = iv_add(sum, term);
        } else {
            sum = iv_sub(sum, term);
        }
    }
    /* Next term (j=15) is negative */
    iv_t rem = iv_div(iv_mul(term, x2), iv_from_i64(29 * 30));
    sum.lo = fp_sub_exact(sum.lo, rem.hi);
    return sum;
}

/* Certified sin(t) and cos(t) for a point t in (0, pi) */
static void sincos_zero_to_pi_pt(fp_t t, iv_t *out_sin, iv_t *out_cos) {
    iv_t ti = iv_point(t);
    /* Reduce to [0, pi/2] by reflection t -> pi - t if t > pi/2 */
    int flipped_half = 0;
    iv_t u = ti;
    if (fp_cmp(t, g_pi_half.hi) > 0) {
        u = iv_sub(g_pi, ti);
        flipped_half = 1;
    } else if (fp_cmp(t, g_pi_half.lo) >= 0) {
        /* Safe overlap near pi/2: compute via u in [pi/2 - eps, pi/2 + eps] directly if <= pi/4 fails;
         * actually we only evaluate at bisection points inside (0, pi) and endpoints;
         * if u is near pi/2, cos(u) = sin(pi/2 - u), sin(u) = cos(pi/2 - u) works for |pi/2 - u| < pi/4! */
        iv_t d = iv_sub(g_pi_half, ti);
        /* For small |d|, use sin(pi/2 - d) = cos(d), cos(pi/2 - d) = sin(d) */
        fp_t abs_d1 = (fp_cmp(d.hi, fp_zero()) >= 0) ? d.hi : fp_neg(d.hi);
        fp_t abs_d2 = (fp_cmp(d.lo, fp_zero()) >= 0) ? d.lo : fp_neg(d.lo);
        fp_t abs_d_hi = (fp_cmp(abs_d1, abs_d2) >= 0) ? abs_d1 : abs_d2;
        iv_t c_hi = cos_taylor_pt(fp_zero());
        iv_t c_lo = cos_taylor_pt(abs_d_hi);
        out_sin->lo = c_lo.lo;
        out_sin->hi = c_hi.hi;
        if (fp_cmp(d.lo, fp_zero()) >= 0) {
            *out_cos = (iv_t){sin_taylor_pt(d.lo).lo, sin_taylor_pt(d.hi).hi};
        } else if (fp_cmp(d.hi, fp_zero()) <= 0) {
            iv_t s = (iv_t){sin_taylor_pt(fp_neg(d.hi)).lo, sin_taylor_pt(fp_neg(d.lo)).hi};
            *out_cos = iv_neg(s);
        } else {
            iv_t s_pos = sin_taylor_pt(d.hi);
            iv_t s_neg = sin_taylor_pt(fp_neg(d.lo));
            out_cos->lo = fp_neg(s_neg.hi);
            out_cos->hi = s_pos.hi;
        }
        return;
    }
    /* Now u is inside [0, pi/2]. Reduce to [0, pi/4] */
    iv_t su, cu;
    if (fp_cmp(u.hi, g_pi_quarter.lo) <= 0) {
        if (fp_cmp(u.lo, fp_zero()) < 0) u.lo = fp_zero();
        su.lo = sin_taylor_pt(u.lo).lo;
        su.hi = sin_taylor_pt(u.hi).hi;
        cu.lo = cos_taylor_pt(u.hi).lo;
        cu.hi = cos_taylor_pt(u.lo).hi;
    } else if (fp_cmp(u.lo, g_pi_quarter.hi) >= 0) {
        iv_t v = iv_sub(g_pi_half, u);
        if (fp_cmp(v.lo, fp_zero()) < 0) v.lo = fp_zero();
        su.lo = cos_taylor_pt(v.hi).lo;
        su.hi = cos_taylor_pt(v.lo).hi;
        cu.lo = sin_taylor_pt(v.lo).lo;
        cu.hi = sin_taylor_pt(v.hi).hi;
    } else {
        /* Near pi/4: directly evaluate Taylor on u (u <= 0.85 < 1, still converges fast!) */
        if (fp_cmp(u.lo, fp_zero()) < 0) u.lo = fp_zero();
        su.lo = sin_taylor_pt(u.lo).lo;
        su.hi = sin_taylor_pt(u.hi).hi;
        cu.lo = cos_taylor_pt(u.hi).lo;
        cu.hi = cos_taylor_pt(u.lo).hi;
    }
    if (flipped_half) {
        *out_sin = su;
        *out_cos = iv_neg(cu);
    } else {
        *out_sin = su;
        *out_cos = cu;
    }
}

/*
 * Evaluate Phi_m(k) = 2 * k * sin((k - m*pi)/2) - alpha * cos((k - m*pi)/2)
 * at a point k in (m*pi, (m+1)*pi). Since k - m*pi in (0, pi), theta = (k - m*pi)/2 in (0, pi/2).
 */
static iv_t eval_phi_m(int m, iv_t alpha, fp_t k_pt) {
    iv_t ki = iv_point(k_pt);
    iv_t mpi = iv_mul(iv_from_i64(m), g_pi);
    iv_t theta = iv_div(iv_sub(ki, mpi), iv_from_i64(2));
    if (fp_cmp(theta.lo, fp_zero()) <= 0 || fp_cmp(theta.hi, g_pi_half.lo) >= 0) {
        fprintf(stderr, "FATAL: theta out of (0, pi/2)\n");
        exit(3);
    }
    iv_t s_lo, c_lo, s_hi, c_hi;
    sincos_zero_to_pi_pt(theta.lo, &s_lo, &c_lo);
    sincos_zero_to_pi_pt(theta.hi, &s_hi, &c_hi);
    /* sin increasing, cos decreasing on (0, pi/2) */
    iv_t st = {s_lo.lo, s_hi.hi};
    iv_t ct = {c_hi.lo, c_lo.hi};
    return iv_sub(iv_mul(iv_mul(iv_from_i64(2), ki), st), iv_mul(alpha, ct));
}

static iv_t certify_c_m(int m, iv_t alpha, iv_t *out_k) {
    iv_t mpi = iv_mul(iv_from_i64(m), g_pi);
    iv_t m1pi = iv_mul(iv_from_i64(m + 1), g_pi);
    /* Safe interior bracket [m*pi + 1e-6, (m+1)*pi - 1e-6] */
    iv_t eps = iv_rat(1, 1000000);
    fp_t lo = fp_add_exact(mpi.hi, eps.hi);
    fp_t hi = fp_sub_exact(m1pi.lo, eps.hi);

    iv_t phi_lo = eval_phi_m(m, alpha, lo);
    iv_t phi_hi = eval_phi_m(m, alpha, hi);
    if (fp_cmp(phi_lo.hi, fp_zero()) >= 0 || fp_cmp(phi_hi.lo, fp_zero()) <= 0) {
        fprintf(stderr, "FATAL: initial bisection bracket invalid for m=%d\n", m);
        exit(3);
    }
    int iter;
    for (iter = 0; iter < 75; iter++) {
        iv_t mid_iv = iv_mid((iv_t){lo, hi});
        fp_t mid = mid_iv.lo;
        if (fp_cmp(mid, lo) <= 0 || fp_cmp(mid, hi) >= 0) break;
        iv_t phi_mid = eval_phi_m(m, alpha, mid);
        if (fp_cmp(phi_mid.hi, fp_zero()) < 0) {
            lo = mid;
        } else if (fp_cmp(phi_mid.lo, fp_zero()) > 0) {
            hi = mid;
        } else {
            /* Midpoint interval straddles 0 (e.g. exact half-period alpha=3*pi on iter 0):
             * probe quarter points (lo+mid)/2 and (mid+hi)/2 to keep shrinking [lo, hi]
             * down to the interval-zero plateau width instead of stopping early. */
            int moved = 0;
            fp_t q1 = iv_mid((iv_t){lo, mid}).lo;
            fp_t q3 = iv_mid((iv_t){mid, hi}).lo;
            if (fp_cmp(q1, lo) > 0 && fp_cmp(q1, hi) < 0) {
                iv_t pq1 = eval_phi_m(m, alpha, q1);
                if (fp_cmp(pq1.hi, fp_zero()) < 0) {
                    lo = q1;
                    moved = 1;
                }
            }
            if (fp_cmp(q3, lo) > 0 && fp_cmp(q3, hi) < 0) {
                iv_t pq3 = eval_phi_m(m, alpha, q3);
                if (fp_cmp(pq3.lo, fp_zero()) > 0) {
                    hi = q3;
                    moved = 1;
                }
            }
            if (!moved) break;
        }
    }
    /* Re-verify root enclosure */
    phi_lo = eval_phi_m(m, alpha, lo);
    phi_hi = eval_phi_m(m, alpha, hi);
    if (fp_cmp(phi_lo.hi, fp_zero()) >= 0 || fp_cmp(phi_hi.lo, fp_zero()) <= 0) {
        fprintf(stderr, "FATAL: final root enclosure failed for m=%d\n", m);
        exit(3);
    }
    iv_t kh = {lo, hi};
    if (out_k) *out_k = kh;

    /* c_m = k_high^2 / alpha + alpha / 4 */
    iv_t cm1 = iv_add(iv_div(iv_mul(kh, kh), alpha), iv_div(alpha, iv_from_i64(4)));

    /* Cross-check against k / |sin(k)| = k / sin(k - m*pi) */
    iv_t t_iv = iv_sub(kh, mpi);
    iv_t s1, c1, s2, c2;
    sincos_zero_to_pi_pt(t_iv.lo, &s1, &c1);
    sincos_zero_to_pi_pt(t_iv.hi, &s2, &c2);
    iv_t sin_t;
    sin_t.lo = (fp_cmp(s1.lo, s2.lo) < 0) ? s1.lo : s2.lo;
    sin_t.hi = (fp_cmp(s1.hi, s2.hi) > 0) ? s1.hi : s2.hi;
    if (fp_cmp(g_pi_half.lo, t_iv.hi) <= 0 && fp_cmp(t_iv.lo, g_pi_half.hi) <= 0) {
        sin_t.hi = fp_from_i64(1);
    }
    iv_t cm2 = iv_div(kh, sin_t);
    /* Require cm1 and cm2 to overlap */
    if (fp_cmp(cm1.hi, cm2.lo) < 0 || fp_cmp(cm2.hi, cm1.lo) < 0) {
        fprintf(stderr, "FATAL: c_m algebraic vs trig mismatch\n");
        exit(3);
    }
    return cm1;
}

typedef enum {
    STURM_CERTIFIED = 0,
    STURM_UNRESOLVED = 1
} sturm_status_t;

/*
 * Exact Sylvester/Sturm principal-minor negative-inertia count for M = diag(beta) + c_m * L.
 * Handles interior principal minor zeros (p_r straddling 0 when p_{r-1} * p_{r+1} < 0)
 * and explicitly returns STURM_UNRESOLVED if det(M) = p_K straddles 0.
 */
static sturm_status_t sturm_neg_inertia(int K, const int sites[], const iv_t betas[],
                                        iv_t cm, int negate_b2_sabotage, int *out_neg) {
    iv_t a[MAX_K];
    iv_t b2[MAX_K];
    iv_t p[MAX_K + 1];
    int i;
    for (i = 0; i < K; i++) a[i] = betas[i];
    for (i = 0; i < K - 1; i++) {
        int d = sites[i + 1] - sites[i];
        iv_t g = iv_div(cm, iv_from_i64(d));
        a[i] = iv_add(a[i], g);
        a[i + 1] = iv_add(a[i + 1], g);
        b2[i] = iv_mul(g, g);
        if (negate_b2_sabotage) b2[i] = iv_neg(b2[i]);
    }
    p[0] = iv_from_i64(1);
    p[1] = a[0];
    for (i = 1; i < K; i++) {
        p[i + 1] = iv_sub(iv_mul(a[i], p[i]), iv_mul(b2[i - 1], p[i - 1]));
    }
    fp_t z = fp_zero();
    /* Full determinant p[K] must have a definite nonzero sign */
    if (fp_cmp(p[K].lo, z) <= 0 && fp_cmp(p[K].hi, z) >= 0) {
        return STURM_UNRESOLVED;
    }
    int signs[MAX_K + 1];
    for (i = 0; i <= K; i++) {
        if (fp_cmp(p[i].lo, z) > 0) signs[i] = 1;
        else if (fp_cmp(p[i].hi, z) < 0) signs[i] = -1;
        else signs[i] = 0;
    }
    int neg = 0;
    i = 0;
    while (i < K) {
        if (signs[i + 1] != 0) {
            if (signs[i] * signs[i + 1] < 0) neg++;
            i++;
        } else {
            /* Interior principal minor p[i+1] straddles 0: for irreducible tridiagonal,
             * if p[i] and p[i+2] have opposite definite signs, (p[i], p[i+1], p[i+2])
             * contributes exactly 1 sign change regardless of the perturbation of p[i+1]. */
            if (i + 2 <= K && signs[i] * signs[i + 2] < 0) {
                neg++;
                i += 2;
            } else {
                return STURM_UNRESOLVED;
            }
        }
    }
    *out_neg = neg;
    return STURM_CERTIFIED;
}

static void print_fp_outward(fp_t a, int round_up, int digits) {
    /* Print exact outward-rounded decimal with `digits` fractional places using integer arithmetic only.
     * round_up = 0 -> floor (toward -inf), round_up = 1 -> ceil (toward +inf). */
    fp_t n = fp_norm(a);
    int is_neg = (n.sign < 0);
    if (n.m[FRAC_LIMBS + 2] != 0u) {
        fprintf(stderr, "FATAL: value exceeds 64-bit decimal print range\n");
        exit(3);
    }
    uint64_t ipart = ((uint64_t)n.m[FRAC_LIMBS + 1] << 32) | (uint64_t)n.m[FRAC_LIMBS];
    int ipart_carry = 0;
    uint32_t frac[FRAC_LIMBS];
    int dec[32];
    int i, d;
    if (digits > 32) digits = 32;
    for (i = 0; i < FRAC_LIMBS; i++) frac[i] = n.m[i];
    for (d = 0; d < digits; d++) {
        uint64_t carry = 0u;
        for (i = 0; i < FRAC_LIMBS; i++) {
            uint64_t prod = (uint64_t)frac[i] * 10ULL + carry;
            frac[i] = (uint32_t)(prod & 0xFFFFFFFFu);
            carry = prod >> 32;
        }
        dec[d] = (int)carry;
    }
    int has_rem = 0;
    for (i = 0; i < FRAC_LIMBS; i++) {
        if (frac[i] != 0u) has_rem = 1;
    }
    int nonzero_dec = 0;
    for (d = 0; d < digits; d++) {
        if (dec[d] != 0) nonzero_dec = 1;
    }
    /* Outward rounding away from 0 if (!is_neg && round_up) or (is_neg && !round_up) */
    int bump_mag = has_rem && ((is_neg && !round_up) || (!is_neg && round_up));
    if (bump_mag) {
        int carry = 1;
        for (d = digits - 1; d >= 0 && carry; d--) {
            dec[d] += carry;
            if (dec[d] >= 10) {
                dec[d] -= 10;
                carry = 1;
            } else {
                carry = 0;
            }
        }
        if (carry) {
            if (ipart == UINT64_MAX) {
                ipart_carry = 1;
            } else {
                ipart += 1ULL;
            }
        }
    }
    if (is_neg && (ipart_carry || ipart != 0ULL || nonzero_dec || has_rem)) putchar('-');
    if (ipart_carry) {
        printf("18446744073709551616.");
    } else {
        printf("%" PRIu64 ".", ipart);
    }
    for (d = 0; d < digits; d++) putchar('0' + dec[d]);
}

typedef struct {
    const char *label;
    int64_t alpha_num, alpha_den;
    int m;
    int K;
    int sites[MAX_K];
    int64_t beta_num[MAX_K], beta_den[MAX_K];
    int expected_neg; /* -1 means UNRESOLVED_BOUNDARY expected */
} cluster_case_t;

static int run_case(const cluster_case_t *tc, iv_t cm_shift, int negate_b2) {
    iv_t alpha = iv_rat(tc->alpha_num, tc->alpha_den);
    iv_t kh = iv_from_i64(0);
    iv_t cm = certify_c_m(tc->m, alpha, &kh);
    cm = iv_add(cm, cm_shift);
    iv_t betas[MAX_K];
    int i;
    for (i = 0; i < tc->K; i++) {
        betas[i] = iv_rat(tc->beta_num[i], tc->beta_den[i]);
    }
    int neg = -1;
    sturm_status_t st = sturm_neg_inertia(tc->K, tc->sites, betas, cm, negate_b2, &neg);
    printf("CASE %-28s m=%d K=%d c_m=[", tc->label, tc->m, tc->K);
    print_fp_outward(cm.lo, 0, 16); printf(", "); print_fp_outward(cm.hi, 1, 16);
    printf("] status=%s neg=%d expected=%d\n",
           (st == STURM_CERTIFIED ? "CERTIFIED" : "UNRESOLVED"), neg, tc->expected_neg);
    if (tc->expected_neg < 0) {
        return (st == STURM_UNRESOLVED) ? 0 : 1;
    }
    return (st == STURM_CERTIFIED && neg == tc->expected_neg) ? 0 : 1;
}

static int run_boundary_k2_checks(void) {
    iv_t alpha = iv_from_i64(4);
    iv_t kh = iv_from_i64(0);
    iv_t c1 = certify_c_m(1, alpha, &kh);
    int sites[2] = {0, 2};
    /* For d=2, threshold is -2*c_1/d = -c_1.
     * 1) beta = fp_step_up(-c_1.lo) = -c_1.lo + 2^-96 > -c_1 -> strictly in (-2*c_1/d, 0) -> neg = 1
     * 2) beta = -c_1.hi - 1e-12 < -c_1 -> strictly < -2*c_1/d -> neg = 2
     * 3) beta = -mid(c_1) inside [-c_1.hi, -c_1.lo] -> UNRESOLVED */
    iv_t b_above[2] = {iv_point(fp_step_up(fp_neg(c1.lo))), iv_point(fp_step_up(fp_neg(c1.lo)))};
    iv_t eps = iv_rat(1, 1000000000000LL);
    iv_t b_below[2] = {iv_sub(iv_point(fp_neg(c1.hi)), eps), iv_sub(iv_point(fp_neg(c1.hi)), eps)};
    iv_t mid_c1 = iv_mid(c1);
    iv_t b_mid[2] = {iv_neg(mid_c1), iv_neg(mid_c1)};

    int n1 = -1, n2 = -1, n3 = -1;
    sturm_status_t s1 = sturm_neg_inertia(2, sites, b_above, c1, 0, &n1);
    sturm_status_t s2 = sturm_neg_inertia(2, sites, b_below, c1, 0, &n2);
    sturm_status_t s3 = sturm_neg_inertia(2, sites, b_mid, c1, 0, &n3);
    printf("CASE k2_boundary_alpha4_d2_above  s=%d neg=%d (expect CERTIFIED, 1)\n", s1, n1);
    printf("CASE k2_boundary_alpha4_d2_below  s=%d neg=%d (expect CERTIFIED, 2)\n", s2, n2);
    printf("CASE k2_boundary_alpha4_d2_strad  s=%d neg=%d (expect UNRESOLVED)\n", s3, n3);
    if (s1 != STURM_CERTIFIED || n1 != 1) return 1;
    if (s2 != STURM_CERTIFIED || n2 != 2) return 1;
    if (s3 != STURM_UNRESOLVED) return 1;

    /* Strong-barrier alpha = 3*pi overlap check: k_high^(1) = 3*pi/2, c_1 = 3*pi/2 */
    iv_t alpha_3pi = iv_mul(iv_from_i64(3), g_pi);
    iv_t kh_3pi = iv_from_i64(0);
    iv_t c1_3pi = certify_c_m(1, alpha_3pi, &kh_3pi);
    iv_t expected_kh = iv_mul(iv_from_i64(3), g_pi_half);
    if (fp_cmp(kh_3pi.hi, expected_kh.lo) < 0 || fp_cmp(expected_kh.hi, kh_3pi.lo) < 0) return 1;
    int sites_d1[2] = {0, 1};
    iv_t b_3pi[2] = {iv_from_i64(-3), iv_from_i64(-3)};
    int n_3pi = -1;
    if (sturm_neg_inertia(2, sites_d1, b_3pi, c1_3pi, 0, &n_3pi) != STURM_CERTIFIED || n_3pi != 1) return 1;
    printf("CASE strong_barrier_3pi_overlap  m=1 K=2 c_m=[");
    print_fp_outward(c1_3pi.lo, 0, 16); printf(", "); print_fp_outward(c1_3pi.hi, 1, 16);
    printf("] neg=%d (expect 1)\n", n_3pi);

    /* Consecutive gap-edge spacing assertion (> pi/2) at alpha = 3*pi and alpha = 10 */
    iv_t kh2_3pi = iv_from_i64(0);
    (void)certify_c_m(2, alpha_3pi, &kh2_3pi);
    iv_t spacing_3pi = iv_sub(kh2_3pi, kh_3pi);
    if (fp_cmp(spacing_3pi.lo, g_pi_half.hi) <= 0) return 1;
    iv_t kh1_a10 = iv_from_i64(0), kh2_a10 = iv_from_i64(0);
    (void)certify_c_m(1, iv_from_i64(10), &kh1_a10);
    (void)certify_c_m(2, iv_from_i64(10), &kh2_a10);
    iv_t spacing_a10 = iv_sub(kh2_a10, kh1_a10);
    if (fp_cmp(spacing_a10.lo, g_pi_half.hi) <= 0) return 1;
    printf("CASE strong_barrier_spacing      3pi=[");
    print_fp_outward(spacing_3pi.lo, 0, 12); printf("] a10=[");
    print_fp_outward(spacing_a10.lo, 0, 12); printf("] (> pi/2)\n");

    /* Decimal printer edge-case regressions: -0.5 and +/-(2^64 - 2^-96) */
    fp_t neg_half = iv_rat(-1, 2).lo;
    fp_t max64_minus_ulp = fp_zero();
    max64_minus_ulp.m[FRAC_LIMBS] = 0xFFFFFFFFu;
    max64_minus_ulp.m[FRAC_LIMBS + 1] = 0xFFFFFFFFu;
    for (int k = 0; k < FRAC_LIMBS; k++) max64_minus_ulp.m[k] = 0xFFFFFFFFu;
    fp_t neg_max64_minus_ulp = fp_neg(max64_minus_ulp);
    printf("PRINT_REG neg_half="); print_fp_outward(neg_half, 0, 16);
    printf(" max64_ceil="); print_fp_outward(max64_minus_ulp, 1, 16);
    printf(" neg_max64_floor="); print_fp_outward(neg_max64_minus_ulp, 0, 16);
    putchar('\n');
    return 0;
}

static int run_suite(int wrong_count_mutant, int shift_cm_mutant, int negate_b2_mutant) {
    cluster_case_t cases[12] = {
        {"post_astra_k2_below",     4, 1, 1, 2, {0, 2},          {-51, -51},          {10, 10},       1},
        {"post_astra_k2_above",     4, 1, 1, 2, {0, 2},          {-52, -52},          {10, 10},       2},
        {"post_astra_k4_m1",        7, 2, 1, 4, {0, 1, 4, 6},    {-3, 2, -9, -1},     {1, 1, 2, 1},   2},
        {"post_astra_k4_m2",        7, 2, 2, 4, {0, 1, 4, 6},    {-3, 2, -9, -1},     {1, 1, 2, 1},   1},
        {"post_astra_k5_m1",        2, 1, 1, 5, {0, 2, 5, 9, 10},{-3, -20, 10, -16, 2},{2, 2, 2, 2, 2},2},
        {"post_astra_k5_m3",        2, 1, 3, 5, {0, 2, 5, 9, 10},{-3, -20, 10, -16, 2},{2, 2, 2, 2, 2},1},
        {"zero_sum_dipole_k2_m1",   4, 1, 1, 2, {0, 1},          {-1, 1},             {2, 2},         1},
        {"zero_sum_dipole_k2_m4",   4, 1, 4, 2, {0, 1},          {-1, 1},             {2, 2},         1},
        {"zero_sum_quad_k4_m3",     3, 1, 3, 4, {0, 2, 5, 6},    {2, -3, 4, -3},      {1, 1, 1, 1},   1},
        {"pos_sum_escape_k3_m3",    2, 1, 3, 3, {0, 1, 3},       {-10, 11, 1},        {1, 1, 1},      1},
        {"pos_sum_escape_k3_m4",    2, 1, 4, 3, {0, 1, 3},       {-10, 11, 1},        {1, 1, 1},      0},
        {"strong_barrier_a10_m1",  10, 1, 1, 2, {0, 1},          {-21, -21},          {2, 2},         2},
    };
    if (wrong_count_mutant) {
        cases[0].expected_neg += 1;
    }
    iv_t cm_shift = shift_cm_mutant ? iv_rat(-1, 10) : iv_from_i64(0);
    int i, fails = 0;
    for (i = 0; i < 12; i++) {
        if (run_case(&cases[i], cm_shift, negate_b2_mutant) != 0) fails++;
    }
    if (run_boundary_k2_checks() != 0) fails++;
    return fails == 0 ? 0 : 1;
}

int main(int argc, char **argv) {
    init_pi();
    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        printf("=== UNSABOTAGED CONTROL ===\n");
        int rc_control = run_suite(0, 0, 0);
        if (rc_control != 0) return 1;
        printf("PASS: unsabotaged control passed (12/12)\n");

        printf("\n=== SABOTAGE MUTANT 1 (wrong expected inertia count) ===\n");
        int rc_m1 = run_suite(1, 0, 0);
        if (rc_m1 == 0) return 1;
        printf("PASS: mutant 1 rejected as expected (rc=%d)\n", rc_m1);

        printf("\n=== SABOTAGE MUTANT 2 (corrupted c_m shift -0.1) ===\n");
        int rc_m2 = run_suite(0, 1, 0);
        if (rc_m2 == 0) return 1;
        printf("PASS: mutant 2 rejected as expected (rc=%d)\n", rc_m2);

        printf("\n=== SABOTAGE MUTANT 3 (negated squared coupling in Sturm recurrence) ===\n");
        int rc_m3 = run_suite(0, 0, 1);
        if (rc_m3 == 0) return 1;
        printf("PASS: mutant 3 rejected as expected (rc=%d)\n", rc_m3);

        printf("\nSELFTEST PASS: control=0, mutant1!=0, mutant2!=0, mutant3!=0\n");
        return 0;
    }
    return run_suite(0, 0, 0);
}
