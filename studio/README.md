# MathLang Studio

Local book-style visual editor, textbook MathML Core preview, auto-generated on-screen math keyboard, Notebook Mode (`.mnb`) editor, execution console, and live `VerifyReceipt` inspector. Runs completely offline with zero `npm install`.

*(Want zero setup? Try the static browser WASM verifier at [https://rathodudayy.github.io/mathlang/](https://rathodudayy.github.io/mathlang/).)*

## Launch (One Command)

```powershell
# Recommended unified launcher:
.\compiler\build\math.exe studio

# Custom port:
.\compiler\build\math.exe studio --port 9000

# Directly via Node (zero npm dependencies):
node studio/server.js --port 8765
```

On Linux/macOS, use `./compiler/build/math studio`. Then open **http://127.0.0.1:8765** in your browser.

## In-Browser WASM Verification

The **52 KB zero-import `libmathv.wasm`** kernel (`studio/wasm/libmathv.wasm`) is bundled directly in the repository. `studio/public/wasm_adapter.js` auto-detects it on startup, so clicking **Verify in Browser (WASM)** checks canonical `.mspb` + `.mpb` certificates client-side in milliseconds with no backend trust required.

To rebuild `libmathv.wasm` from the frozen Rust kernel:

```bash
cargo build --release --no-default-features --target wasm32-unknown-unknown --lib --manifest-path kernel/mathv-rs/Cargo.toml
cp kernel/mathv-rs/target/wasm32-unknown-unknown/release/mathv_rs.wasm studio/wasm/libmathv.wasm
```
