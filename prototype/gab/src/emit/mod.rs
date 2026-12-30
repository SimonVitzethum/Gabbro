//! The test compiler: from the typed program (`vc::prog`) to LLVM IR text, then clang/llc.
//! Trusted by nobody and part of no proof; it runs what the checker accepts and watches whether
//! what was proved still holds. The real compiler comes later and is another.
pub mod agree;
pub mod aead;
pub mod bin;
pub mod call;
pub mod checkfuzz;
pub mod chacha;

pub mod crypto;
pub mod gcm;
pub mod session;
pub mod ed25519;
pub mod sha256;
pub mod sha512;
pub mod x25519;
pub mod case;
pub mod cx;
pub mod dump;
pub mod driver;
pub mod expr;
pub mod func;
pub mod fuzz;
pub mod runtime;
pub mod stmt;
pub mod types;
pub mod val;
pub mod gpu;
pub mod ptxcheck;
pub mod reference;
pub mod llty;
pub mod ops;
pub mod own;

use crate::base::doc::Doc;
use crate::base::tree::Reader;
use crate::sem::{self, Sem};
use crate::vc::prog::Prog;
use std::sync::Arc;

pub fn load(d: &Doc, reader: &Arc<Reader>, files: &[(String, String)]) -> (Sem, Prog) {
    let mut s = sem::top::check(sem::source::sources_emit(d, files), reader);
    let p = crate::vc::convert::program(&mut s);
    (s, p)
}

pub fn run(d: &Doc, reader: &Arc<Reader>, args: &[String]) -> bool {
    match args.first().map(String::as_str) {
        Some("emit") if args.get(1).map(String::as_str) == Some("dump") => dump::run(d, reader, &args[2..]),
        Some("emit") => driver::emit(d, reader, &args[1..]),
        Some("build") => driver::build_prog(d, reader, &args[1..]),
        Some("run") => driver::run_prog(d, reader, &args[1..]),
        Some("run-tests") => driver::run_tests(d, reader, &args[1..]),
        Some("run-fuzz") => driver::run_fuzz(d, reader, &args[1..]),
        Some("run-race-fuzz") => driver::run_race_fuzz(d, reader, &args[1..]),
        Some("run-mix-fuzz") => driver::run_mix_fuzz(d, reader, &args[1..]),
        Some("run-wide-fuzz") => driver::run_wide_fuzz(d, reader, &args[1..]),
        Some("run-borrow-temp") => fuzz::run_borrow_temp(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("run-uninit-temp") => fuzz::run_uninit_temp(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("run-race-temp") => fuzz::run_race_temp(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("run-mixbig-fuzz") => fuzz::run_mixbig(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("run-uninit-fuzz") => driver::run_uninit_fuzz(d, reader, &args[1..]),
        Some("lean") => driver::lean(d, reader, &args[1..]),
        Some("gir") => driver::gir(d, reader, &args[1..]),
        Some("gpu-tests") => driver::gpu_tests(d, reader, &args[1..]),
        Some("gpu-one") => driver::gpu_one(&args[1..]),
        Some("run-kernel-fuzz") => fuzz::run_kernel_fuzz(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(10)),
        Some("run-front-fuzz") => driver::run_front_fuzz(d, reader, &args[1..]),
        Some("run-check-fuzz") => checkfuzz::run(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(2000)),
        Some("run-check-fuzz-loanprobe") => checkfuzz::loan_probe(d, reader, args.get(1).and_then(|x| x.parse().ok()).unwrap_or(0), args.get(2).and_then(|x| x.parse().ok()).unwrap_or(400)),
        _ => {
            eprintln!("usage: gab emit FILE... [--target x86_64|nvptx64] [-o OUT.ll] [--check] [--unchecked]");
            eprintln!("       gab build PROJECT-FILE -o BINARY [--release] [--check] [--asan|--tsan] [--refused-too]");
            eprintln!("       gab run FILE... [-- args] [--check] [--unchecked] [--gpu]");
            eprintln!("       gab run-tests [FILE...] [--check] [--refused-too]");
            eprintln!("       gab run-fuzz SEED N");
            eprintln!("       gab run-race-fuzz SEED N");
            eprintln!("       gab run-mix-fuzz SEED N");
            eprintln!("       gab run-wide-fuzz SEED N");
            eprintln!("       gab run-uninit-fuzz SEED N");
            eprintln!("       gab lean FILE... --out DIR [--only NAME,...]   (definitions for proofs in Lean)");
            eprintln!("       gab gpu-tests [--fake] [FILE...]");
            eprintln!("       gab gpu-one SPEC (one kernel launch, internal)");
            eprintln!("       gab run-kernel-fuzz SEED N");
            eprintln!("       gab run-front-fuzz SEED FILES");
            false
        }
    }
}
