spec examples.nat_bin_stress;
import "std/core/nat_bin.mspec";

theorem bin_300_plus_300 |- 300 + 300 = 600;
theorem bin_ramanujan_7 |- 5040 + 1 = 71 * 71;
theorem bin_million_add |- 1000000 + 1000000 = 2000000;
theorem bin_big_mul |- 12345 * 67890 = 838102050;
theorem bin_pow2_30 |- 1024 * 1024 * 1024 = 1073741824;
