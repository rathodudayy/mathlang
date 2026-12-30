/**
 * Live Layer 0 WASM Verifier Adapter (studio/public/wasm_adapter.js)
 *
 * Calls `studio/wasm/libmathv.wasm` (53 KB zero-import Rust no_std kernel)
 * directly in WebAssembly linear memory using the frozen v1 C ABI (`mathv_abi.h`),
 * producing byte-for-byte identical VerifyReceipt fields to native C11 and Rust.
 *
 * wasm32 C ABI layout (4-byte pointers, 8-byte aligned u64):
 *   VerifyLimits  (32 bytes): max_bytes@0, max_steps@8, max_stack@16, _res@20, max_arena@24
 *   VerifyReceipt (160 bytes): verdict@0, error_code@4, abi@8, kernel_id@12, error_offset@16,
 *     spec_hash@24[32], theorem_hash@56[32], proof_hash@88[32],
 *     ax_ptr@120, ax_cap@124, ax_len@128, dp_ptr@132, dp_cap@136, dp_len@140,
 *     step_gas_used@144, byte_size@152
 */
(function (global) {
  'use strict';

  function b64ToBytes(b64) {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  function hexOf(u8) {
    let s = '';
    for (let i = 0; i < u8.length; i++) s += u8[i].toString(16).padStart(2, '0');
    return s;
  }

  function readCStr(u8, ptr) {
    let end = ptr;
    while (end < u8.length && u8[end] !== 0) end++;
    return new TextDecoder().decode(u8.subarray(ptr, end));
  }

  const adapter = {
    mode: 'server',
    wasmReady: false,
    wasmInstance: null,
    wasmBytesLen: 0,
    scratchBase: 0,
    statusLabel: 'Bridge: math.exe (libmathv-c)',

    async init(serverStatus) {
      if (serverStatus && serverStatus.wasm_available) {
        try {
          const res = await fetch('/wasm/libmathv.wasm');
          if (res.ok) {
            const bytes = await res.arrayBuffer();
            this.wasmBytesLen = bytes.byteLength;
            const instantiated = await WebAssembly.instantiate(bytes, {});
            this.wasmInstance = instantiated.instance;
            // Reserve a dedicated heap region strictly above WASM static data/stack
            const mem = this.wasmInstance.exports.memory;
            const arenaNeeded = 16 * 1024 * 1024;
            const reserveBytes = 512 * 1024 + arenaNeeded;
            const pages = Math.ceil(reserveBytes / 65536);
            this.scratchBase = mem.buffer.byteLength;
            mem.grow(pages);
            this.wasmReady = true;
            this.mode = 'wasm';
            this.statusLabel = `In-Browser: libmathv.wasm (${Math.round(bytes.byteLength / 1024)} KB)`;
            return this;
          }
        } catch {
          // Fall through cleanly to local math.exe bridge
        }
      }
      this.mode = 'server';
      this.wasmReady = false;
      this.statusLabel = serverStatus && serverStatus.rust_available
        ? 'Bridge: math.exe (C11 + Rust)'
        : 'Bridge: math.exe (C11)';
      return this;
    },

    verifyBytes(specBytes, mpbBytes) {
      if (!this.wasmReady || !this.wasmInstance) {
        throw new Error('libmathv.wasm is not loaded');
      }
      const ex = this.wasmInstance.exports;
      const mem = ex.memory;
      const align8 = (n) => (n + 7) & ~7;
      let cur = align8(this.scratchBase);

      const alloc = (len) => {
        const ptr = cur;
        cur = align8(cur + len);
        return ptr;
      };

      const specPtr = alloc(specBytes.length);
      const mpbPtr = alloc(mpbBytes.length);
      const limitsPtr = alloc(32);
      const rcptPtr = alloc(160);
      const axCap = 256, dpCap = 256;
      const axPtr = alloc(axCap * 32);
      const dpPtr = alloc(dpCap * 32);
      const arenaLen = 16 * 1024 * 1024;
      const arenaPtr = alloc(arenaLen);

      if (cur > mem.buffer.byteLength) {
        throw new Error('WASM scratch region overflow');
      }

      const u8 = new Uint8Array(mem.buffer);
      const dv = new DataView(mem.buffer);
      u8.set(specBytes, specPtr);
      u8.set(mpbBytes, mpbPtr);
      u8.fill(0, limitsPtr, limitsPtr + 32);
      u8.fill(0, rcptPtr, rcptPtr + 160);

      // VerifyLimits
      dv.setBigUint64(limitsPtr + 0, 16n * 1024n * 1024n, true);
      dv.setBigUint64(limitsPtr + 8, 10000000n, true);
      dv.setUint32(limitsPtr + 16, 4096, true);
      dv.setUint32(limitsPtr + 20, 0, true);
      dv.setBigUint64(limitsPtr + 24, BigInt(arenaLen), true);

      // Pre-wire output hash arrays inside VerifyReceipt
      dv.setUint32(rcptPtr + 120, axPtr, true);
      dv.setUint32(rcptPtr + 124, axCap, true);
      dv.setUint32(rcptPtr + 132, dpPtr, true);
      dv.setUint32(rcptPtr + 136, dpCap, true);

      const t0 = performance.now();
      ex.mathv_verify(specPtr, specBytes.length, mpbPtr, mpbBytes.length, 0, limitsPtr, arenaPtr, arenaLen, rcptPtr);
      const elapsedMs = Number((performance.now() - t0).toFixed(2));

      const verdictNum = dv.getInt32(rcptPtr + 0, true);
      const errorCode = dv.getInt32(rcptPtr + 4, true);
      const errNamePtr = ex.mathv_error_name(errorCode);
      const errorName = readCStr(u8, errNamePtr);
      const abiVer = dv.getUint32(rcptPtr + 8, true);
      const kernelId = dv.getUint32(rcptPtr + 12, true);
      const errorOffset = Number(dv.getBigUint64(rcptPtr + 16, true));
      const specHash = hexOf(u8.subarray(rcptPtr + 24, rcptPtr + 56));
      const theoremHash = hexOf(u8.subarray(rcptPtr + 56, rcptPtr + 88));
      const proofHash = hexOf(u8.subarray(rcptPtr + 88, rcptPtr + 120));
      const axLen = dv.getUint32(rcptPtr + 128, true);
      const dpLen = dv.getUint32(rcptPtr + 140, true);
      const stepGas = Number(dv.getBigUint64(rcptPtr + 144, true));
      const byteSize = Number(dv.getBigUint64(rcptPtr + 152, true));

      const axiomHashes = [];
      for (let i = 0; i < axLen; i++) axiomHashes.push(hexOf(u8.subarray(axPtr + i * 32, axPtr + (i + 1) * 32)));
      const depHashes = [];
      for (let i = 0; i < dpLen; i++) depHashes.push(hexOf(u8.subarray(dpPtr + i * 32, dpPtr + (i + 1) * 32)));

      return {
        verdict: verdictNum === 1 ? 'ACCEPT' : 'REJECT',
        error_code: errorCode,
        error_name: errorName,
        error_offset: errorOffset,
        kernel_abi_version: abiVer,
        kernel_id: kernelId,
        spec_hash: specHash,
        theorem_hash: theoremHash,
        proof_hash: proofHash,
        axiom_hashes: axiomHashes,
        dependency_hashes: depHashes,
        step_gas_used: stepGas,
        byte_size: byteSize,
        elapsed_ms: elapsedMs,
      };
    },

    async verifyInBrowser(specHash, proofHash) {
      const resp = await fetch(`/api/proof-bundle?spec_hash=${encodeURIComponent(specHash)}&proof_hash=${encodeURIComponent(proofHash)}`);
      const bundle = await resp.json();
      if (!bundle.ok) throw new Error(bundle.error || 'Failed to fetch proof bundle');
      return this.verifyBytes(b64ToBytes(bundle.spec_b64), b64ToBytes(bundle.mpb_b64));
    },

    async checkProof(payload) {
      const resp = await fetch('/api/check', {
        method: 'POST',
        headers: { 'Content-Type': 'application/json' },
        body: JSON.stringify(payload),
      });
      const data = await resp.json();
      data.adapter_mode = this.mode;
      return data;
    },
  };

  global.MathLangVerifier = adapter;
})(window);
