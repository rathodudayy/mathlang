# MathLang Quickstart (5 Minutes)

This guide assumes you either unpacked `mathlang-v0.1.0-windows-x64.zip` or built `math.exe` from source. Run commands from the `mathlang/` root directory.

## 1. Run a Standalone Program

`math run` executes immediately on the built-in `.mxb` bytecode VM (`mathvm`):

```powershell
.\math.exe run examples/collatz_exact.math
```

Or compile to a native executable via the C11 backend (`gcc` required on `PATH` only for `math build`):

```powershell
.\math.exe build examples/prime_sieve.math -o prime_sieve.exe
.\prime_sieve.exe
```

## 2. Write Your First `pure fn`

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

`pure fn` forbids `f64`, file/console I/O, randomness, and calling impure `fn` functions — guaranteed deterministic at compile time.

## 3. Prove Your First Textbook Theorem

Save `my_id.mspec`:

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

## 4. Export Publication-Ready LaTeX & MathML Core

```powershell
.\math.exe export std/gps/chamber.mspec --latex > chamber.tex
.\math.exe export std/gps/chamber.mspec --mathml > chamber.html
```

## 5. Open MathLang Studio

Requires Node.js (zero `npm install` needed):

```powershell
.\math.exe studio
```

Open **http://127.0.0.1:8765** in your browser to browse `Core`, `Algebra`, `Number Theory`, `GPS`, and `Examples`, click auto-generated math keyboard tabs, verify proofs with native C11 + Rust, and click **Verify in Browser (WASM)** to re-verify `.mpb` certificates client-side inside the 53 KB `libmathv.wasm` kernel.
