spec examples.jacobian_2026;
import "std/algebra/ring.mspec";

// July 2026 Alpoge-Fable counterexample to the 1939 Jacobian Conjecture (dim >= 3).
// ZERO new axioms: every theorem is proved strictly over std.algebra.ring.
//
// Polynomial map F = (F1, F2, F3):
//   F1(x, y, z) = (1 + x*y)^3 * z + y^2 * (1 + x*y) * (4 + 3*x*y)
//   F2(x, y, z) = y + 3*x*(1 + x*y)^2 * z + 3*x*y^2 * (4 + 3*x*y)
//   F3(x, y, z) = 2*x - 3*x^2*y - x^3*z

// Zero-axiom derived arithmetic helpers (for compact ring certificates; no new axioms).
theorem eq_cong_succ (a: R) (b: R) [h: a = b] |- succ(a) = succ(b);
theorem r_add_succ (a: R) (b: R) |- a + succ(b) = succ(a + b);
theorem r_mul_succ (a: R) (b: R) |- a * succ(b) = a * b + a;
theorem r_add_10 (a: R)
    |- a + 10 = succ(succ(succ(succ(succ(succ(succ(succ(succ(succ(a))))))))));
theorem add_sub_cancel_r (a: R) (b: R) |- a = (a + b) - b;
theorem j33_distrib (x: R) (a: R) (b: R) (c: R) (d: R)
    |- (-(x^3)) * (a * b - c * d) = -((x^3 * a) * b) + (x * c) * (x^2 * d);
theorem j11_ts (x: R) (y: R) (z: R)
    |- x^3 * (3 * y * (1 + x * y)^2 * z + y^3 * (7 + 6 * x * y))
       = 3 * (x * y) * (1 + x * y)^2 * (x^2 * z) + (x * y)^3 * (7 + 6 * (x * y));
theorem j22_ts (x: R) (y: R) (z: R)
    |- 1 + 6 * x^2 * (1 + x * y) * z + 24 * x * y + 27 * x^2 * y^2
       = 1 + 6 * (x^2 * z) * (1 + x * y) + 24 * (x * y) + 27 * (x * y)^2;
theorem j12_ts (x: R) (y: R) (z: R)
    |- x * (3 * x * (1 + x * y)^2 * z + y * (8 + 21 * x * y + 12 * x^2 * y^2))
       = 3 * (x^2 * z) * (1 + x * y)^2 + (x * y) * (8 + 21 * (x * y) + 12 * (x * y)^2);
theorem j21_ts (x: R) (y: R) (z: R)
    |- x^2 * (3 * (1 + x * y) * (1 + 3 * x * y) * z + 6 * y^2 * (2 + 3 * x * y))
       = 3 * (x^2 * z) * (1 + x * y) * (1 + 3 * (x * y)) + 6 * (x * y)^2 * (2 + 3 * (x * y));
theorem neg_sub_mul_l (p: R) (q: R) (r: R) (s: R)
    |- p - q * r + s = p + (-q) * r + s;

// Generic row-3 cofactor expansion for any 3x3 matrix over a commutative ring.
theorem det_row3_cofactor
    (a11: R) (a12: R) (a13: R)
    (a21: R) (a22: R) (a23: R)
    (a31: R) (a32: R) (a33: R)
    |- a11 * (a22 * a33 - a23 * a32) - a12 * (a21 * a33 - a23 * a31) + a13 * (a21 * a32 - a22 * a31)
       = a31 * (a12 * a23 - a13 * a22) - a32 * (a11 * a23 - a13 * a21) + a33 * (a11 * a22 - a12 * a21);

// Cofactor lemmas under t = x*y, u = 1 + x*y, s = x^2*z.
theorem m31_ts (x: R) (y: R) (z: R)
    |- (3 * x * (1 + x * y)^2 * z + y * (8 + 21 * x * y + 12 * x^2 * y^2)) * (3 * x * (1 + x * y)^2)
       - (1 + x * y)^3 * (1 + 6 * x^2 * (1 + x * y) * z + 24 * x * y + 27 * x^2 * y^2)
       = (1 + x * y)^2 * (3 * (x^2 * z) * (1 + x * y)^2 - 1 - x * y + 12 * (x * y)^2 + 9 * (x * y)^3);

theorem neg_j32_m32_ts (x: R) (y: R) (z: R)
    |- -(-3 * x^2) * ((3 * y * (1 + x * y)^2 * z + y^3 * (7 + 6 * x * y)) * (3 * x * (1 + x * y)^2)
       - (1 + x * y)^3 * (3 * (1 + x * y) * (1 + 3 * x * y) * z + 6 * y^2 * (2 + 3 * x * y)))
       = -9 * (1 + x * y)^2 * ((x^2 * z) * (1 + x * y)^2 + (x * y)^2 * (4 + 3 * x * y));

theorem j33_m33_ts (x: R) (y: R) (z: R)
    |- (-(x^3)) * ((3 * y * (1 + x * y)^2 * z + y^3 * (7 + 6 * x * y)) * (1 + 6 * x^2 * (1 + x * y) * z + 24 * x * y + 27 * x^2 * y^2)
       - (3 * x * (1 + x * y)^2 * z + y * (8 + 21 * x * y + 12 * x^2 * y^2)) * (3 * (1 + x * y) * (1 + 3 * x * y) * z + 6 * y^2 * (2 + 3 * x * y)))
       = -(3 * (x * y) * (1 + x * y)^2 * (x^2 * z) + (x * y)^3 * (7 + 6 * (x * y))) * (1 + 6 * (x^2 * z) * (1 + x * y) + 24 * (x * y) + 27 * (x * y)^2)
         + (3 * (x^2 * z) * (1 + x * y)^2 + (x * y) * (8 + 21 * (x * y) + 12 * (x * y)^2)) * (3 * (x^2 * z) * (1 + x * y) * (1 + 3 * (x * y)) + 6 * (x * y)^2 * (2 + 3 * (x * y)));

// 2-variable (t, s) collapse proving the full determinant equals -2.
// Split into degree-in-s coefficients (s^2, s^1, s^0) to keep proof bytes and WASM gas tiny.
theorem collapse_ts (t: R) (s: R)
    |- (2 - 6 * t - 3 * s) * ((1 + t)^2 * (3 * s * (1 + t)^2 - 1 - t + 12 * t^2 + 9 * t^3))
       + (-9 * (1 + t)^2 * (s * (1 + t)^2 + t^2 * (4 + 3 * t)))
       + (-(3 * t * (1 + t)^2 * s + t^3 * (7 + 6 * t)) * (1 + 6 * s * (1 + t) + 24 * t + 27 * t^2)
          + (3 * s * (1 + t)^2 + t * (8 + 21 * t + 12 * t^2)) * (3 * s * (1 + t) * (1 + 3 * t) + 6 * t^2 * (2 + 3 * t)))
       = -2;

// Top-level theorem: direct un-abbreviated 3x3 determinant of J_ij equals -2 identically.
theorem jacobian_det_eq_neg2 (x: R) (y: R) (z: R)
    |- (3 * y * (1 + x * y)^2 * z + y^3 * (7 + 6 * x * y))
         * ((1 + 6 * x^2 * (1 + x * y) * z + 24 * x * y + 27 * x^2 * y^2) * (-(x^3)) - (3 * x * (1 + x * y)^2) * (-3 * x^2))
       - (3 * x * (1 + x * y)^2 * z + y * (8 + 21 * x * y + 12 * x^2 * y^2))
         * ((3 * (1 + x * y) * (1 + 3 * x * y) * z + 6 * y^2 * (2 + 3 * x * y)) * (-(x^3)) - (3 * x * (1 + x * y)^2) * (2 - 6 * x * y - 3 * x^2 * z))
       + (1 + x * y)^3
         * ((3 * (1 + x * y) * (1 + 3 * x * y) * z + 6 * y^2 * (2 + 3 * x * y)) * (-3 * x^2) - (1 + 6 * x^2 * (1 + x * y) * z + 24 * x * y + 27 * x^2 * y^2) * (2 - 6 * x * y - 3 * x^2 * z))
       = -2;

// Part B.1: Unconditional evaluation of F at p1 = (0, 0, -h^2).
theorem eval_p1_f1 (h: R)
    |- (1 + 0 * 0)^3 * (-(h^2)) + 0^2 * (1 + 0 * 0) * (4 + 3 * 0 * 0) = -(h^2);
theorem eval_p1_f2 (h: R)
    |- 0 + 3 * 0 * (1 + 0 * 0)^2 * (-(h^2)) + 3 * 0 * 0^2 * (4 + 3 * 0 * 0) = 0;
theorem eval_p1_f3 (h: R)
    |- 2 * 0 - 3 * 0^2 * 0 - 0^3 * (-(h^2)) = 0;

// Part B.1: Unconditional polynomial remainder factorizations at p2 = (1, -3*h, 13*h) and p3 = (-1, 3*h, 13*h).
theorem rem_p2_f1 (h: R)
    |- (1 + 1 * (-3 * h))^3 * (13 * h) + (-3 * h)^2 * (1 + 1 * (-3 * h)) * (4 + 3 * 1 * (-3 * h)) + h^2
       = h * (13 - 54 * h + 54 * h^2) * (1 - 2 * h);
theorem rem_p2_f2 (h: R)
    |- (-3 * h) + 3 * 1 * (1 + 1 * (-3 * h))^2 * (13 * h) + 3 * 1 * (-3 * h)^2 * (4 + 3 * 1 * (-3 * h))
       = 18 * h * (2 - 3 * h) * (1 - 2 * h);
theorem rem_p2_f3 (h: R)
    |- 2 * 1 - 3 * 1^2 * (-3 * h) - 1^3 * (13 * h)
       = -2 * (2 * h - 1);

theorem rem_p3_f1 (h: R)
    |- (1 + (-1) * (3 * h))^3 * (13 * h) + (3 * h)^2 * (1 + (-1) * (3 * h)) * (4 + 3 * (-1) * (3 * h)) + h^2
       = h * (13 - 54 * h + 54 * h^2) * (1 - 2 * h);
theorem rem_p3_f2 (h: R)
    |- (3 * h) + 3 * (-1) * (1 + (-1) * (3 * h))^2 * (13 * h) + 3 * (-1) * (3 * h)^2 * (4 + 3 * (-1) * (3 * h))
       = -18 * h * (2 - 3 * h) * (1 - 2 * h);
theorem rem_p3_f3 (h: R)
    |- 2 * (-1) - 3 * (-1)^2 * (3 * h) - (-1)^3 * (13 * h)
       = 2 * (2 * h - 1);

// Part B.2: Conditional 3-to-1 collision theorems under 2*h = 1 (covering Z[1/2], Q, R, C).
theorem collision_p2_f1 (h: R) [h2: 2 * h = 1]
    |- (1 + 1 * (-3 * h))^3 * (13 * h) + (-3 * h)^2 * (1 + 1 * (-3 * h)) * (4 + 3 * 1 * (-3 * h)) = -(h^2);
theorem collision_p2_f2 (h: R) [h2: 2 * h = 1]
    |- (-3 * h) + 3 * 1 * (1 + 1 * (-3 * h))^2 * (13 * h) + 3 * 1 * (-3 * h)^2 * (4 + 3 * 1 * (-3 * h)) = 0;
theorem collision_p2_f3 (h: R) [h2: 2 * h = 1]
    |- 2 * 1 - 3 * 1^2 * (-3 * h) - 1^3 * (13 * h) = 0;

theorem collision_p3_f1 (h: R) [h2: 2 * h = 1]
    |- (1 + (-1) * (3 * h))^3 * (13 * h) + (3 * h)^2 * (1 + (-1) * (3 * h)) * (4 + 3 * (-1) * (3 * h)) = -(h^2);
theorem collision_p3_f2 (h: R) [h2: 2 * h = 1]
    |- (3 * h) + 3 * (-1) * (1 + (-1) * (3 * h))^2 * (13 * h) + 3 * (-1) * (3 * h)^2 * (4 + 3 * (-1) * (3 * h)) = 0;
theorem collision_p3_f3 (h: R) [h2: 2 * h = 1]
    |- 2 * (-1) - 3 * (-1)^2 * (3 * h) - (-1)^3 * (13 * h) = 0;
