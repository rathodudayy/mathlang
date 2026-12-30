/* Standalone single-threaded WASM verifier adapter for MathLang v0.3.0 (zero imports, zero backend) */
(function (global) {
  'use strict';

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
    wasmReady: false,
    wasmInstance: null,
    wasmBytesLen: 0,
    scratchBase: 0,

    async init(wasmUrl) {
      const res = await fetch(wasmUrl || './wasm/libmathv.wasm');
      if (!res.ok) throw new Error('Failed to fetch ' + (wasmUrl || './wasm/libmathv.wasm') + ' (HTTP ' + res.status + ')');
      const bytes = await res.arrayBuffer();
      this.wasmBytesLen = bytes.byteLength;
      const instantiated = await WebAssembly.instantiate(bytes, {});
      this.wasmInstance = instantiated.instance;
      const mem = this.wasmInstance.exports.memory;
      const reserveBytes = 512 * 1024 + 16 * 1024 * 1024;
      this.scratchBase = mem.buffer.byteLength;
      mem.grow(Math.ceil(reserveBytes / 65536));
      this.wasmReady = true;
      return this;
    },

    verifyBytes(specBytes, mpbBytes) {
      if (!this.wasmReady || !this.wasmInstance) throw new Error('libmathv.wasm is not loaded');
      const ex = this.wasmInstance.exports;
      const mem = ex.memory;
      const align8 = (n) => (n + 7) & ~7;
      let cur = align8(this.scratchBase);
      const alloc = (len) => { const p = cur; cur = align8(cur + len); return p; };

      const specPtr = alloc(specBytes.length);
      const mpbPtr = alloc(mpbBytes.length);
      const limitsPtr = alloc(32);
      const rcptPtr = alloc(160);
      const axCap = 256, dpCap = 256;
      const axPtr = alloc(axCap * 32);
      const dpPtr = alloc(dpCap * 32);
      const arenaLen = 16 * 1024 * 1024;
      const arenaPtr = alloc(arenaLen);
      if (cur > mem.buffer.byteLength) throw new Error('WASM scratch overflow');

      const u8 = new Uint8Array(mem.buffer);
      const dv = new DataView(mem.buffer);
      u8.set(specBytes, specPtr);
      u8.set(mpbBytes, mpbPtr);
      u8.fill(0, limitsPtr, limitsPtr + 32);
      u8.fill(0, rcptPtr, rcptPtr + 160);

      dv.setBigUint64(limitsPtr + 0, 16n * 1024n * 1024n, true);
      dv.setBigUint64(limitsPtr + 8, 10000000n, true);
      dv.setUint32(limitsPtr + 16, 4096, true);
      dv.setUint32(limitsPtr + 20, 0, true);
      dv.setBigUint64(limitsPtr + 24, BigInt(arenaLen), true);
      dv.setUint32(rcptPtr + 120, axPtr, true);
      dv.setUint32(rcptPtr + 124, axCap, true);
      dv.setUint32(rcptPtr + 132, dpPtr, true);
      dv.setUint32(rcptPtr + 136, dpCap, true);

      const t0 = performance.now();
      ex.mathv_verify(specPtr, specBytes.length, mpbPtr, mpbBytes.length, 0, limitsPtr, arenaPtr, arenaLen, rcptPtr);
      const elapsedMs = Number((performance.now() - t0).toFixed(2));

      const verdictNum = dv.getInt32(rcptPtr + 0, true);
      const errorCode = dv.getInt32(rcptPtr + 4, true);
      const errorName = readCStr(u8, ex.mathv_error_name(errorCode));
      const abiVer = dv.getUint32(rcptPtr + 8, true);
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
  };

  global.MathLangWasm = adapter;
})(window);
