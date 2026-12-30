# MathLang Quickstart (5 Minutes)

## Option 0: Try It Without Installing Anything

Open the live static verifier at [https://rathodudayy.github.io/mathlang/](https://rathodudayy.github.io/mathlang/), pick any theorem (Peano, GPS, Ring identities, finite magma countermodels, notebooks, or Metamath `set.mm` ZFC), and click **Verify WASM**. Everything runs locally in your browser using the 52 KB zero-import `libmathv.wasm` kernel.

## Setup

- **Windows:** Unpack `mathlang-v0.3.0-windows-x64.zip` from [Releases](https://github.com/rathodudayy/mathlang/releases/tag/v0.3.0) (no MSYS2 needed). Run commands from the unpacked folder with `.\math.exe`.
- **Linux / macOS:** Build from source with `./scripts/build.sh` (requires `gcc`, `g++`, Rust `cargo`, and Node.js), then replace `.\math.exe` below with `./compiler/build/math`.

---

## 1. Run an Exact-Arithmetic Program

`math run` runs immediately on the built-in bytecode VM (`mathvm`):

```powershell
.\math.exe run examples/collatz_exact.math
```

Or compile to a native executable via the C11 backend (`gcc` required on `PATH` only for `math build`):

```powershell
.\math.exe build examples/prime_sieve.math -o prime_sieve.exe
.\prime_sieve.exe
```

## 2. Write a Deterministic `pure fn`

Save this as `demo.math`:

```mathlang
pure fn square_plus_one(n: Int) -> Int {
    return n * n + Int(1);
}

fn main() {
    let big: Int = Int(1000000000000000000);
    println("n^2 + 1 = " + str(square_plus_one(big)));
}
```

A `pure fn` forbids `f64`, file/console I/O, randomness, and calling impure `fn` functions. The compiler checks those rules statically before running anything, so results match bit-for-bit between `mathvm` and native C11.

## 3. Explore With a Math-First Notebook (`.mnb`)

Notebooks let you combine formulas, empirical sanity checks, and step-by-step formal proofs without memorizing internal lemma names:

```powershell
.\math.exe notebook run examples/notebooks/gps_oppermann_exploration.mnb
.\math.exe notebook check examples/notebooks/gps_oppermann_exploration.mnb
.\math.exe notebook bundle examples/notebooks/gps_oppermann_exploration.mnb -o .mathlang/gps_bundle
.\math.exe verify-bundle .mathlang/gps_bundle
```

Empirical `test for` loops are clearly labeled as **not** formal proofs. Only `.mpb` certificates checked by both C11 and Rust get a `DUAL-VERIFIED` receipt.

## 4. Write & Verify Your First Formal Theorem

Save `my_id.mspec` (statement only, zero proofs):

```mathlang
spec my.identity;
sort Prop : provable strict;
sort G;
term e : G;
term mul(a: G, b: G) : G;
term eq(a: G, b: G) : Prop;
infix 20 "=" => eq;
infixl 60 "*" => mul;
axiom eq_refl (x: G) |- x = x;
axiom eq_symm (x: G) (y: G) [h: x = y] |- y = x;
axiom eq_trans (x: G) (y: G) (z: G) [h1: x = y] [h2: y = z] |- x = z;
axiom eq_cong_mul (a: G) (b: G) (c: G) (d: G) [h1: a = b] [h2: c = d] |- a * c = b * d;
axiom mul_one (a: G) |- a * e = a;
theorem id_unique (u: G) [hu: u * e = e] |- u = e;
```

And `my_id.math`:

```mathlang
import "my_id.mspec";

proof my.identity.id_unique (u: G) [hu: u * e = e] |- u = e := by {
    calc {
        u = u * e by { rw <- mul_one; };
          = e     by { rw hu; };
    };
};
```

Verify it through **both** frozen kernels (`libmathv-c` and `libmathv-rs`):

```powershell
.\math.exe check my_id.math --spec my_id.mspec --json
```

## 5. Export LaTeX / MathML & Open MathLang Studio

```powershell
.\math.exe export std/gps/chamber.mspec --latex > chamber.tex
.\math.exe export std/gps/chamber.mspec --mathml > chamber.html
.\math.exe studio
```

Open **http://127.0.0.1:8765** (requires Node.js, zero `npm install`) to browse all modules, click auto-generated math keyboard tabs, edit notebooks, run scripts, and verify proofs client-side in **libmathv.wasm**.

Next stops: [docs/AUDIT.md](AUDIT.md) (how the two-lock trust model works) and [docs/TEXTBOOK_PREVIEW.md](TEXTBOOK_PREVIEW.md) (rendered formulas from `std/`).
