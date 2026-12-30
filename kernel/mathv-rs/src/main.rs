//! Thin CLI wrapper over no_std-capable libmathv-rs.
use std::env;
use std::fs;
use std::process;
use std::ffi::CStr;
use mathv_rs::*;

fn hex(h: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in h { s.push_str(&format!("{:02x}", b)); }
    s
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        eprintln!("Usage: {} <spec.mspb> <proof.mpb> [--json] [--max-steps N] [--max-stack N] [--max-arena N]", args[0]);
        process::exit(2);
    }
    let mut as_json = false;
    let mut lim = VerifyLimits {
        max_bytes: 16 * 1024 * 1024,
        max_steps: 10_000_000,
        max_stack_depth: 4096,
        _reserved: 0,
        max_arena_bytes: 16 * 1024 * 1024,
    };
    let mut i = 3;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => as_json = true,
            "--max-steps" if i + 1 < args.len() => { i += 1; lim.max_steps = args[i].parse().unwrap_or(0); }
            "--max-stack" if i + 1 < args.len() => { i += 1; lim.max_stack_depth = args[i].parse().unwrap_or(0); }
            "--max-arena" if i + 1 < args.len() => { i += 1; lim.max_arena_bytes = args[i].parse().unwrap_or(0); }
            "--max-bytes" if i + 1 < args.len() => { i += 1; lim.max_bytes = args[i].parse().unwrap_or(0); }
            other => { eprintln!("Unknown arg: {}", other); process::exit(2); }
        }
        i += 1;
    }
    let spec = fs::read(&args[1]).unwrap_or_else(|_| { eprintln!("Failed to read spec"); process::exit(2); });
    let mpb  = fs::read(&args[2]).unwrap_or_else(|_| { eprintln!("Failed to read mpb"); process::exit(2); });
    let mut arena = vec![0u8; lim.max_arena_bytes as usize];
    let mut ax_out = vec![[0u8; 32]; 1024];
    let mut dp_out = vec![[0u8; 32]; 1024];
    let mut rc = VerifyReceipt {
        verdict: 0, error_code: 0, kernel_abi_version: 0, kernel_id: 0, error_offset: 0,
        spec_hash: [0; 32], theorem_hash: [0; 32], proof_hash: [0; 32],
        axiom_hashes: ax_out.as_mut_ptr(), axiom_hashes_cap: ax_out.len() as u32, axiom_hashes_len: 0,
        dependency_hashes: dp_out.as_mut_ptr(), dependency_hashes_cap: dp_out.len() as u32, dependency_hashes_len: 0,
        step_gas_used: 0, byte_size: 0,
    };
    let v = unsafe { mathv_verify(spec.as_ptr(), spec.len(), mpb.as_ptr(), mpb.len(), 0, &lim, arena.as_mut_ptr(), arena.len(), &mut rc) };
    let ename = unsafe { CStr::from_ptr(mathv_error_name(rc.error_code)).to_string_lossy() };
    if as_json {
        let ax_list: Vec<String> = (0..rc.axiom_hashes_len as usize).map(|k| format!("\"{}\"", hex(&ax_out[k]))).collect();
        let dp_list: Vec<String> = (0..rc.dependency_hashes_len as usize).map(|k| format!("\"{}\"", hex(&dp_out[k]))).collect();
        println!("{{\n  \"verdict\": \"{}\",\n  \"error_code\": {},\n  \"error_name\": \"{}\",\n  \"error_offset\": {},\n  \"kernel_abi_version\": {},\n  \"kernel_id\": {},\n  \"spec_hash\": \"{}\",\n  \"theorem_hash\": \"{}\",\n  \"proof_hash\": \"{}\",\n  \"axiom_hashes\": [{}],\n  \"dependency_hashes\": [{}],\n  \"step_gas_used\": {},\n  \"byte_size\": {}\n}}",
            if v == MATHV_VERDICT_ACCEPT { "ACCEPT" } else { "REJECT" },
            rc.error_code, ename, rc.error_offset, rc.kernel_abi_version, rc.kernel_id,
            hex(&rc.spec_hash), hex(&rc.theorem_hash), hex(&rc.proof_hash),
            ax_list.join(", "), dp_list.join(", "), rc.step_gas_used, rc.byte_size);
    } else {
        println!("{} ({}) offset={} gas={} bytes={} axioms={} deps={}",
            if v == MATHV_VERDICT_ACCEPT { "ACCEPT" } else { "REJECT" },
            ename, rc.error_offset, rc.step_gas_used, rc.byte_size,
            rc.axiom_hashes_len, rc.dependency_hashes_len);
    }
    process::exit(if v == MATHV_VERDICT_ACCEPT { 0 } else { 4 });
}
