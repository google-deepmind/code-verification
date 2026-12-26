// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Cargo build script for `sail-x86` (`[TEST ONLY]`).
//!
//! Ensures the SHA-256-verified `shina-lab/sail-x86` model archive and prebuilt Sail `0.20.3`
//! toolchain are unpacked in `$ARM64_UPSTREAM_CACHE/sail-x86/`, locates `libgmp`, and delegates
//! C++ model generation + cached static archive compilation to `csrc/Makefile`.

use std::collections::hash_map::DefaultHasher;
use std::env;
use std::fs;
use std::hash::{Hash, Hasher};
use std::path::{Path, PathBuf};
use std::process::Command;

const SAIL_X86_CACHE_ID: &str = "39a07cb6d2e3e5a2";
const SAIL_BIN_VER: &str = "0.20.3";

fn upstream_cache_dir() -> PathBuf {
    if let Some(dir) = env::var_os("ARM64_UPSTREAM_CACHE") {
        return PathBuf::from(dir);
    }
    if let Some(xdg) = env::var_os("XDG_CACHE_HOME") {
        return PathBuf::from(xdg).join("arm64-verification-engine");
    }
    let home = env::var_os("HOME").expect("HOME must be set");
    PathBuf::from(home)
        .join(".cache")
        .join("arm64-verification-engine")
}

fn host_sail_toolchain_info() -> (&'static str, &'static str) {
    match env::consts::ARCH {
        "x86_64" => ("x86_64", "8d7cd75624ece407"),
        "aarch64" => ("aarch64", "bdb1d68ca6b3a9eb"),
        other => panic!("unsupported host arch `{other}` for prebuilt Sail {SAIL_BIN_VER}"),
    }
}

fn ensure_sail_x86_sources(repo_root: &Path, cache_dir: &Path) -> (PathBuf, PathBuf) {
    let (arch, bin_id) = host_sail_toolchain_info();
    let src_dir = env::var_os("SAIL_X86_SRC_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            cache_dir
                .join("sail-x86")
                .join(format!("src-{SAIL_X86_CACHE_ID}"))
        });
    let toolchain_dir = env::var_os("SAIL_X86_TOOLCHAIN_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            cache_dir
                .join("sail-x86")
                .join(format!("sail-{SAIL_BIN_VER}-{arch}-{bin_id}"))
        });

    if src_dir.join("model/x86.sail_project").is_file()
        && toolchain_dir.join("bin/sail").is_file()
        && toolchain_dir.join("share/sail/lib/sail.c").is_file()
    {
        return (src_dir, toolchain_dir);
    }

    let script = repo_root.join("scripts").join("fetch-upstream-sources.sh");
    let status = Command::new(&script)
        .arg("sail-x86")
        .current_dir(repo_root)
        .status()
        .expect("failed to execute `scripts/fetch-upstream-sources.sh sail-x86`");
    assert!(
        status.success(),
        "`scripts/fetch-upstream-sources.sh sail-x86` exited with {status}"
    );
    (src_dir, toolchain_dir)
}

fn ensure_gmp(cache_dir: &Path, out_dir: &Path) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let home = env::var_os("HOME").map(PathBuf::from);
    let cached_gmp_root = cache_dir.join("sail-armv9").join("gmp");

    let mut candidate_inc = vec![
        PathBuf::from("/usr/include"),
        PathBuf::from("/usr/include/x86_64-linux-gnu"),
        PathBuf::from("/usr/include/aarch64-linux-gnu"),
    ];
    if let Some(h) = &home {
        candidate_inc.push(h.join(".local/include"));
    }
    candidate_inc.push(cached_gmp_root.join("usr/include"));
    candidate_inc.push(cached_gmp_root.join("usr/include/x86_64-linux-gnu"));
    candidate_inc.push(cached_gmp_root.join("usr/include/aarch64-linux-gnu"));

    let inc_dirs: Vec<PathBuf> = candidate_inc
        .into_iter()
        .filter(|p| p.join("gmp.h").is_file())
        .collect();
    assert!(
        !inc_dirs.is_empty(),
        "gmp.h not found in system include paths or ~/.local/include; install libgmp-dev"
    );

    let mut candidate_lib = vec![
        PathBuf::from("/usr/lib/x86_64-linux-gnu"),
        PathBuf::from("/usr/lib/aarch64-linux-gnu"),
        PathBuf::from("/usr/lib64"),
        PathBuf::from("/usr/lib"),
    ];
    if let Some(h) = &home {
        candidate_lib.push(h.join(".local/lib"));
    }
    candidate_lib.push(cached_gmp_root.join("usr/lib/x86_64-linux-gnu"));
    candidate_lib.push(cached_gmp_root.join("usr/lib/aarch64-linux-gnu"));

    let mut lib_dirs: Vec<PathBuf> = candidate_lib
        .iter()
        .filter(|p| p.join("libgmp.so").exists() || p.join("libgmp.a").exists())
        .cloned()
        .collect();

    if lib_dirs.is_empty() {
        for dir in &candidate_lib {
            let so10 = dir.join("libgmp.so.10");
            if so10.exists() {
                let link_path = out_dir.join("libgmp.so");
                let _ = fs::remove_file(&link_path);
                #[cfg(unix)]
                std::os::unix::fs::symlink(&so10, &link_path)
                    .expect("failed to symlink libgmp.so -> libgmp.so.10");
                lib_dirs.push(out_dir.to_path_buf());
                break;
            }
        }
    }
    assert!(
        !lib_dirs.is_empty(),
        "libgmp not found in system library paths or ~/.local/lib; install libgmp-dev"
    );

    (inc_dirs, lib_dirs)
}

fn platform_base_hash(manifest_dir: &Path) -> u64 {
    let hdr = fs::read(manifest_dir.join("csrc/x86-platform-base.h"))
        .expect("read csrc/x86-platform-base.h");
    let mut h = DefaultHasher::new();
    hdr.hash(&mut h);
    h.finish()
}

fn main() {
    let manifest_dir = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap());
    let repo_root = manifest_dir
        .parent()
        .and_then(|p| p.parent())
        .expect("tools/sail-x86 must be two levels below repo root");
    let out_dir = PathBuf::from(env::var("OUT_DIR").unwrap());
    let cache_dir = upstream_cache_dir();
    let sail_cache_dir = cache_dir.join("sail-x86");
    fs::create_dir_all(&sail_cache_dir).expect("failed to create sail-x86 cache dir");

    let (src_dir, toolchain_dir) = ensure_sail_x86_sources(repo_root, &cache_dir);
    let (inc_dirs, lib_dirs) = ensure_gmp(&cache_dir, &out_dir);

    let (arch, _) = host_sail_toolchain_info();
    let gen_dir = sail_cache_dir.join(format!("gen-{SAIL_X86_CACHE_ID}-{SAIL_BIN_VER}"));
    let base_hash = platform_base_hash(&manifest_dir);
    let sail_cache_lib = sail_cache_dir.join(format!(
        "libsail_x86-{SAIL_X86_CACHE_ID}-{SAIL_BIN_VER}-{arch}-{base_hash:016x}.a"
    ));

    let extra_inc = inc_dirs
        .iter()
        .map(|d| format!("-I{}", d.display()))
        .collect::<Vec<_>>()
        .join(" ");

    let status = Command::new("make")
        .arg("-C")
        .arg(manifest_dir.join("csrc"))
        .arg(format!("SAIL_SRC_DIR={}", src_dir.display()))
        .arg(format!("SAIL_TOOLCHAIN_DIR={}", toolchain_dir.display()))
        .arg(format!("SAIL_GEN_DIR={}", gen_dir.display()))
        .arg(format!("SAIL_CACHE_LIB={}", sail_cache_lib.display()))
        .arg(format!("OUT_DIR={}", out_dir.display()))
        .arg(format!("EXTRA_INC={extra_inc}"))
        .status()
        .expect("failed to run `make -C csrc` in tools/sail-x86");
    assert!(status.success(), "`make -C csrc` failed with {status}");

    println!("cargo:rustc-link-search=native={}", out_dir.display());
    for dir in &lib_dirs {
        println!("cargo:rustc-link-search=native={}", dir.display());
    }
    println!("cargo:rustc-link-lib=static=sail_x86_ffi");
    println!("cargo:rustc-link-lib=gmp");
    println!("cargo:rustc-link-lib=stdc++");
    println!("cargo:rustc-link-lib=m");

    println!("cargo:rerun-if-changed=build.rs");
    println!("cargo:rerun-if-changed=csrc/Makefile");
    println!("cargo:rerun-if-changed=csrc/x86-platform-base.h");
    println!("cargo:rerun-if-changed=csrc/sail_x86_ffi.cpp");
}
