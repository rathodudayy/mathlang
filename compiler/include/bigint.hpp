#pragma once
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <cstdio>

namespace mathlang {

struct RuntimeTrap : std::runtime_error {
    explicit RuntimeTrap(const std::string& m) : std::runtime_error(m) {}
};

// Dynamic base-2^32 arbitrary-precision integer - matches mathrt.h exactly.
class BigInt {
public:
    int sign = 1; // +1 or -1 (0 always has sign=+1, d.empty())
    std::vector<uint32_t> d;

    BigInt() = default;
    static BigInt from_u64(uint64_t v) {
        BigInt r;
        if (v == 0) return r;
        r.d.push_back(uint32_t(v & 0xFFFFFFFFu));
        if (v >> 32) r.d.push_back(uint32_t(v >> 32));
        return r;
    }
    static BigInt from_i64(int64_t v) {
        if (v < 0) {
            uint64_t m = (v == INT64_MIN) ? (uint64_t(INT64_MAX) + 1u) : uint64_t(-v);
            BigInt r = from_u64(m); r.sign = -1; return r;
        }
        return from_u64(uint64_t(v));
    }
    static BigInt from_str(const std::string& s) {
        size_t i = 0; bool neg = false;
        if (i < s.size() && (s[i] == '-' || s[i] == '+')) { neg = (s[i] == '-'); i++; }
        if (s.size() - i >= 2 && s[i] == '0' && (s[i+1] == 'x' || s[i+1] == 'X' || s[i+1] == 'b' || s[i+1] == 'B')) {
            uint64_t base = (s[i+1] == 'x' || s[i+1] == 'X') ? 16 : 2;
            i += 2; BigInt r;
            for (; i < s.size(); i++) {
                if (s[i] == '_') continue;
                uint64_t dig = 0;
                char c = s[i];
                if (c >= '0' && c <= '9') dig = uint64_t(c - '0');
                else if (c >= 'a' && c <= 'f') dig = uint64_t(c - 'a' + 10);
                else if (c >= 'A' && c <= 'F') dig = uint64_t(c - 'A' + 10);
                else throw RuntimeTrap("invalid integer literal");
                if (dig >= base) throw RuntimeTrap("invalid integer digit");
                uint64_t carry = dig;
                for (auto& limb : r.d) { uint64_t cur = uint64_t(limb) * base + carry; limb = uint32_t(cur); carry = cur >> 32; }
                if (carry) r.d.push_back(uint32_t(carry));
            }
            r.sign = neg ? -1 : 1; r.norm(); return r;
        }
        BigInt r;
        for (; i < s.size(); i++) {
            if (s[i] == '_') continue;
            if (s[i] < '0' || s[i] > '9') throw RuntimeTrap("invalid decimal integer");
            uint64_t carry = uint64_t(s[i] - '0');
            for (auto& limb : r.d) { uint64_t cur = uint64_t(limb) * 10u + carry; limb = uint32_t(cur); carry = cur >> 32; }
            if (carry) r.d.push_back(uint32_t(carry));
        }
        r.sign = neg ? -1 : 1; r.norm(); return r;
    }
    void norm() { while (!d.empty() && d.back() == 0) d.pop_back(); if (d.empty()) sign = 1; }
    bool is_zero() const { return d.empty(); }
    BigInt abs() const { BigInt r = *this; r.sign = 1; return r; }
    BigInt neg() const { BigInt r = *this; if (!r.d.empty()) r.sign = -r.sign; return r; }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (size_t i = a.d.size(); i > 0; i--)
            if (a.d[i-1] != b.d[i-1]) return a.d[i-1] < b.d[i-1] ? -1 : 1;
        return 0;
    }
    static int cmp(const BigInt& a, const BigInt& b) {
        if (a.d.empty() && b.d.empty()) return 0;
        if (a.sign != b.sign) return a.sign < b.sign ? -1 : 1;
        int c = cmp_abs(a, b);
        return a.sign > 0 ? c : -c;
    }
    static BigInt add_abs(const BigInt& a, const BigInt& b) {
        size_t n = std::max(a.d.size(), b.d.size());
        BigInt r; r.d.assign(n, 0); uint64_t carry = 0;
        for (size_t i = 0; i < n; i++) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0u) + (i < b.d.size() ? b.d[i] : 0u);
            r.d[i] = uint32_t(s); carry = s >> 32;
        }
        if (carry) r.d.push_back(uint32_t(carry));
        r.norm(); return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b) {
        BigInt r; r.d.assign(a.d.size(), 0); int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); i++) {
            int64_t diff = int64_t(a.d[i]) - (i < b.d.size() ? int64_t(b.d[i]) : 0) - borrow;
            if (diff < 0) { diff += (int64_t(1) << 32); borrow = 1; } else borrow = 0;
            r.d[i] = uint32_t(diff);
        }
        r.norm(); return r;
    }
    static BigInt add(const BigInt& a, const BigInt& b) {
        if (a.sign == b.sign) { BigInt r = add_abs(a, b); r.sign = a.sign; r.norm(); return r; }
        int c = cmp_abs(a, b);
        if (c == 0) return {};
        if (c > 0) { BigInt r = sub_abs(a, b); r.sign = a.sign; r.norm(); return r; }
        BigInt r = sub_abs(b, a); r.sign = b.sign; r.norm(); return r;
    }
    static BigInt sub(const BigInt& a, const BigInt& b) { return add(a, b.neg()); }
    static BigInt mul(const BigInt& a, const BigInt& b) {
        if (a.is_zero() || b.is_zero()) return {};
        BigInt r; r.sign = (a.sign == b.sign) ? 1 : -1;
        r.d.assign(a.d.size() + b.d.size(), 0);
        for (size_t i = 0; i < a.d.size(); i++) {
            uint64_t carry = 0;
            for (size_t j = 0; j < b.d.size(); j++) {
                uint64_t cur = uint64_t(r.d[i+j]) + uint64_t(a.d[i]) * uint64_t(b.d[j]) + carry;
                r.d[i+j] = uint32_t(cur); carry = cur >> 32;
            }
            size_t k = i + b.d.size();
            while (carry) { uint64_t cur = uint64_t(r.d[k]) + carry; r.d[k] = uint32_t(cur); carry = cur >> 32; k++; }
        }
        r.norm(); return r;
    }
    static std::pair<BigInt, BigInt> divmod_abs(const BigInt& a, const BigInt& b) {
        if (b.is_zero()) throw RuntimeTrap("Int division by zero");
        if (cmp_abs(a, b) < 0) return {{}, a.abs()};
        BigInt q; q.d.assign(a.d.size(), 0);
        BigInt r;
        for (size_t i = a.d.size(); i > 0; i--) {
            uint32_t limb = a.d[i-1];
            for (int bit = 31; bit >= 0; bit--) {
                uint64_t carry = (limb >> bit) & 1u;
                for (auto& rl : r.d) { uint64_t cur = (uint64_t(rl) << 1) | carry; rl = uint32_t(cur); carry = cur >> 32; }
                if (carry) r.d.push_back(uint32_t(carry));
                r.norm();
                if (cmp_abs(r, b) >= 0) { r = sub_abs(r, b); q.d[i-1] |= (1u << bit); }
            }
        }
        q.norm(); r.norm();
        return {q, r};
    }
    static BigInt div(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b); (void)r;
        if (!q.is_zero()) q.sign = (a.sign == b.sign) ? 1 : -1;
        return q;
    }
    static BigInt mod(const BigInt& a, const BigInt& b) {
        auto [q, r] = divmod_abs(a, b); (void)q;
        if (!r.is_zero()) r.sign = a.sign;
        return r;
    }
    static BigInt pow(const BigInt& base, const BigInt& exp) {
        if (exp.sign < 0) throw RuntimeTrap("Int negative exponent");
        if (exp.d.size() > 2) throw RuntimeTrap("Int exponent too large");
        uint64_t e = 0;
        if (!exp.d.empty()) e |= uint64_t(exp.d[0]);
        if (exp.d.size() == 2) e |= uint64_t(exp.d[1]) << 32;
        BigInt res = from_u64(1), cur = base;
        while (e > 0) {
            if (e & 1u) res = mul(res, cur);
            e >>= 1u;
            if (e > 0) cur = mul(cur, cur);
        }
        return res;
    }
    static BigInt gcd(const BigInt& a, const BigInt& b) {
        BigInt x = a.abs(), y = b.abs();
        while (!y.is_zero()) { auto [q, r] = divmod_abs(x, y); (void)q; x = std::move(y); y = std::move(r); }
        return x;
    }
    std::string to_str() const {
        if (is_zero()) return "0";
        BigInt tmp = abs();
        std::vector<uint32_t> chunks;
        while (!tmp.is_zero()) {
            uint64_t rem = 0;
            for (size_t i = tmp.d.size(); i > 0; i--) {
                uint64_t cur = (rem << 32) | uint64_t(tmp.d[i-1]);
                tmp.d[i-1] = uint32_t(cur / 1000000000u);
                rem = cur % 1000000000u;
            }
            tmp.norm();
            chunks.push_back(uint32_t(rem));
        }
        std::string out;
        if (sign < 0) out.push_back('-');
        char buf[16];
        std::snprintf(buf, sizeof(buf), "%u", chunks.back());
        out += buf;
        for (size_t i = chunks.size() - 1; i > 0; i--) {
            std::snprintf(buf, sizeof(buf), "%09u", chunks[i-1]);
            out += buf;
        }
        return out;
    }
    bool operator==(const BigInt& o) const { return cmp(*this, o) == 0; }
};

class BigRat {
public:
    BigInt num, den;
    BigRat() : num(BigInt::from_u64(0)), den(BigInt::from_u64(1)) {}
    static BigRat make(const BigInt& n, const BigInt& d) {
        if (d.is_zero()) throw RuntimeTrap("Rat division by zero");
        if (n.is_zero()) return {};
        int sgn = (n.sign == d.sign) ? 1 : -1;
        BigInt an = n.abs(), ad = d.abs();
        BigInt g = BigInt::gcd(an, ad);
        BigRat r; r.num = BigInt::div(an, g); r.num.sign = sgn; r.den = BigInt::div(ad, g); r.den.sign = 1;
        return r;
    }
    static BigRat add(const BigRat& a, const BigRat& b) {
        return make(BigInt::add(BigInt::mul(a.num, b.den), BigInt::mul(b.num, a.den)), BigInt::mul(a.den, b.den));
    }
    static BigRat sub(const BigRat& a, const BigRat& b) {
        return make(BigInt::sub(BigInt::mul(a.num, b.den), BigInt::mul(b.num, a.den)), BigInt::mul(a.den, b.den));
    }
    static BigRat mul(const BigRat& a, const BigRat& b) {
        return make(BigInt::mul(a.num, b.num), BigInt::mul(a.den, b.den));
    }
    static BigRat div(const BigRat& a, const BigRat& b) {
        if (b.num.is_zero()) throw RuntimeTrap("Rat division by zero");
        return make(BigInt::mul(a.num, b.den), BigInt::mul(a.den, b.num));
    }
    static int cmp(const BigRat& a, const BigRat& b) {
        return BigInt::cmp(BigInt::mul(a.num, b.den), BigInt::mul(b.num, a.den));
    }
    std::string to_str() const {
        if (den.d.size() == 1 && den.d[0] == 1) return num.to_str();
        return num.to_str() + "/" + den.to_str();
    }
};

} // namespace mathlang
