spec examples.anti_slop_fixtures.opaque_lagrange;
import "std/algebra/ring.mspec";

theorem opaque_lagrange_3sq (a: R) (b: R) (c: R) (x: R) (y: R) (z: R)
    |- (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (a * x + b * y + c * z) ^ 2
       = (a * y - b * x) ^ 2 + (b * z - c * y) ^ 2 + (c * x - a * z) ^ 2;
