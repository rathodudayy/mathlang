# MathLang Studio (Phase 5)

Book-style visual editor, textbook MathML Core preview, auto-generated on-screen maths keyboard, standalone execution console, and live Layer 0 `VerifyReceipt` inspector - **100% standalone and Lean-independent**.

## Launch (One Command)

```powershell
# Recommended unified launcher:
.\compiler\build\math.exe studio

# Or custom port:
.\compiler\build\math.exe studio --port 9000

# Or directly via Node (zero npm dependencies):
node studio/server.js --port 8765
```

Then open **http://127.0.0.1:8765** in any modern browser.

## Plug-and-Play WASM Verification Slot

Today, `studio/server.js` bridges directly to your standalone `math.exe` (in-process frozen `libmathv-c`).

Once Rust (`rustup target add wasm32-unknown-unknown`) or MSYS2 Clang (`clang --target=wasm32`) is installed, place the compiled binary at:

```text
mathlang/studio/wasm/libmathv.wasm
```

`studio/public/wasm_adapter.js` auto-detects it via `/api/status` and switches to in-browser verification automatically.
