// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Structured differential test suites for x86-64 Wave 1 ISA extensions (`BMI1`, `BMI2`, `ADX`,
//! `MOVBE`, `PUSHF`/`PUSHFQ`/`POPF`/`POPFQ`, `LAHF`/`SAHF`, `CMPXCHG16B`, `PREFETCH*`, `LODS`)
//! and Lean-specific `CpuProfile` feature-gating / `CPUID` / `XGETBV` tests (`[TEST ONLY]`).

use std::time::Instant;

use anyhow::Result;
use isa_oracle::x86::{
    PERM_RW, PERM_RX, RFLAGS_AF, RFLAGS_CF, RFLAGS_DEFAULT, RFLAGS_DF, RFLAGS_OF, RFLAGS_PF,
    RFLAGS_SF, RFLAGS_STATUS_MASK, RFLAGS_ZF, X86_NO_EXIT_RIP, X86FaultKind, X86Oracle,
    X86Outcome, X86TestInput, reg,
};

use crate::x86_compare::{X86CampaignReport, X86CaseMismatch, format_hex};
use crate::x86_lean::LeanX86Oracle;
use crate::x86_suite::{
    X86_CODE_BASE, X86_DATA_BASE, X86_DATA_LEN, X86_STACK_TOP, X86Assembler, X86TestCase,
    clean_state, filled_state,
};

/// Append all Wave 1 (`BMI1`, `BMI2`, `ADX`, `MOVBE`, flags stack, `LAHF`/`SAHF`, `CMPXCHG16B`,
/// `PREFETCH*`, `LODS`) structured multi-oracle differential test cases to `cases`.
pub fn add_wave1_cases(cases: &mut Vec<X86TestCase>) {
    add_bmi1_cases(cases);
    add_bmi2_cases(cases);
    add_adx_cases(cases);
    add_movbe_cases(cases);
    add_flags_stack_and_lahf_sahf_cases(cases);
    add_cmpxchg16b_cases(cases);
    add_prefetch_cases(cases);
    add_lods_cases(cases);
}

fn add_bmi1_cases(cases: &mut Vec<X86TestCase>) {
    // 1. ANDN (32/64-bit, reg & mem, dual-fill on 32-bit, CF/OF cleared)
    let andn_pairs: &[(&str, u64, u64)] = &[
        ("zero_zero", 0, 0),
        ("zero_ones", 0, u64::MAX),
        ("ones_ones", u64::MAX, u64::MAX),
        ("self_eq", 0xdead_beef_cafe_babe, 0xdead_beef_cafe_babe),
        ("sign_set", 0x0f0f_0f0f_0f0f_0f0f, 0x8000_0000_8000_0000),
        ("alt_bits", 0x5555_5555_5555_5555, 0xaaaa_aaaa_aaaa_aaaa),
        ("hi_only", 0x0000_0000_ffff_ffff, 0xdead_beef_0000_0000),
    ];
    for &(vtag, s1, s2) in andn_pairs {
        for &(form, asm, fill_ones) in &[
            ("r32", "andn eax, ebx, ecx", true),
            ("r32_hi", "andn r8d, r9d, r10d", true),
            ("r64", "andn rax, rbx, rcx", false),
            ("r64_hi", "andn r8, r9, r10", false),
            ("m32", "andn eax, ebx, dword ptr [rsi]", true),
            ("m64", "andn rax, rbx, qword ptr [rsi]", false),
        ] {
            let mut st = filled_state(fill_ones);
            st.set_gpr(reg::RBX, s1);
            st.set_gpr(reg::RCX, s2);
            st.set_gpr(reg::R9, s1);
            st.set_gpr(reg::R10, s2);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_OF | RFLAGS_ZF | RFLAGS_SF;
            cases.push(
                X86TestCase::asm("wave1_bmi1", format!("andn_{form}_{vtag}"), asm, st)
                    .with_mem(X86_DATA_BASE + 0x10, s2.to_le_bytes().to_vec()),
            );
        }
    }

    // 2. BEXTR (32/64-bit, reg & mem, normal, len=0, start>=w, start+len>w, high ctrl bits)
    let bextr_ctrls: &[(&str, u64)] = &[
        ("s0_l1", 0x0100),
        ("s4_l8", 0x0804),
        ("s0_l32", 0x2000),
        ("s0_l64", 0x4000),
        ("s31_l1", 0x011f),
        ("s63_l1", 0x013f),
        ("len0_s0", 0x0000),
        ("len0_s7", 0x0007),
        ("start32_l8", 0x0820),
        ("start64_l8", 0x0840),
        ("start255_l255", 0xffff),
        ("wrap32_s28_l16", 0x101c),
        ("wrap64_s60_l16", 0x103c),
        ("hi_ctrl_ignored", 0xdead_beef_0000_0804),
        ("zero_extract", 0x0400),
    ];
    for &(ctag, ctrl) in bextr_ctrls {
        let src_val = if ctag == "zero_extract" {
            0xdead_beef_cafe_bab0
        } else {
            0xf012_3456_89ab_cdef
        };
        for &(form, asm, fill_ones) in &[
            ("r32", "bextr eax, ebx, ecx", true),
            ("r64", "bextr rax, rbx, rcx", false),
            ("m32", "bextr eax, dword ptr [rsi], ecx", true),
            ("m64", "bextr r8, qword ptr [rsi], r9", false),
        ] {
            let mut st = filled_state(fill_ones);
            st.set_gpr(reg::RBX, src_val);
            st.set_gpr(reg::RCX, ctrl);
            st.set_gpr(reg::R9, ctrl);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_OF;
            cases.push(
                X86TestCase::asm("wave1_bmi1", format!("bextr_{form}_{ctag}"), asm, st)
                    .with_mem(X86_DATA_BASE + 0x10, src_val.to_le_bytes().to_vec()),
            );
        }
    }

    // 3. BLSI, BLSMSK, BLSR (32/64-bit, reg & mem, zero & nonzero, verifying CF/ZF/SF/OF!)
    let bls_vals: &[(&str, u64)] = &[
        ("zero", 0),
        ("one", 1),
        ("bit31", 0x8000_0000),
        ("bit31_and_0", 0x8000_0001),
        ("bit63", 0x8000_0000_0000_0000),
        ("bit63_and_0", 0x8000_0000_0000_0001),
        ("mid", 0x0010_0100),
        ("hi32_only", 0xdead_beef_0000_0000),
        ("all_ones", u64::MAX),
    ];
    for &op in &["blsi", "blsmsk", "blsr"] {
        for &(vtag, v) in bls_vals {
            for (form, asm_fmt, fill_ones) in [
                ("r32", format!("{op} eax, ebx"), true),
                ("r64", format!("{op} rax, rbx"), false),
                ("m32", format!("{op} r8d, dword ptr [rsi]"), true),
                ("m64", format!("{op} r8, qword ptr [rsi]"), false),
            ] {
                let mut st = filled_state(fill_ones);
                st.set_gpr(reg::RBX, v);
                st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                // Invert initial CF/OF to confirm they are actively set/cleared.
                st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_OF | RFLAGS_ZF | RFLAGS_SF;
                cases.push(
                    X86TestCase::asm(
                        "wave1_bmi1",
                        format!("{op}_{form}_{vtag}"),
                        asm_fmt.as_str(),
                        st,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, v.to_le_bytes().to_vec()),
                );
            }
        }
    }
}

fn add_bmi2_cases(cases: &mut Vec<X86TestCase>) {
    // 1. BZHI (32/64-bit, reg & mem, N=0, N<w, N==w, N>w including N=255 and N=0x100!)
    let bzhi_ns: &[(&str, u64)] = &[
        ("n0", 0),
        ("n1", 1),
        ("n7", 7),
        ("n31", 31),
        ("n32", 32),
        ("n33", 33),
        ("n63", 63),
        ("n64", 64),
        ("n65", 65),
        ("n255", 255),
        ("n256_wraps0", 0x100),
        ("nhi_low4", 0xdead_beef_0000_0004),
    ];
    for &(ntag, n) in bzhi_ns {
        for &(stag, src) in &[
            ("nonzero", 0xdead_beef_cafe_babeu64),
            ("zero", 0u64),
            ("msb32", 0x0000_0000_8000_0001u64),
        ] {
            for &(form, asm, fill_ones) in &[
                ("r32", "bzhi eax, ebx, ecx", true),
                ("r64", "bzhi rax, rbx, rcx", false),
                ("m32", "bzhi r8d, dword ptr [rsi], r9d", true),
                ("m64", "bzhi r8, qword ptr [rsi], r9", false),
            ] {
                // Keep Cartesian size focused: test all srcs on reg forms, nonzero on mem forms.
                if form.starts_with('m') && stag != "nonzero" {
                    continue;
                }
                let mut st = filled_state(fill_ones);
                st.set_gpr(reg::RBX, src);
                st.set_gpr(reg::RCX, n);
                st.set_gpr(reg::R9, n);
                st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_OF;
                cases.push(
                    X86TestCase::asm(
                        "wave1_bmi2",
                        format!("bzhi_{form}_{stag}_{ntag}"),
                        asm,
                        st,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, src.to_le_bytes().to_vec()),
                );
            }
        }
    }

    // 2. MULX (32/64-bit, distinct dst, dstHi==dstLo, aliasing RDX, mem, flags untouched)
    let mulx_pairs: &[(&str, u64, u64)] = &[
        ("zero", 0, u64::MAX),
        ("one", 1, 0xdead_beef_cafe_babe),
        ("max_max", u64::MAX, u64::MAX),
        ("hi_carry", 0x8000_0000_0000_0000, 2),
        ("u32_max", 0xffff_ffff, 0xffff_ffff),
        ("mixed", 0xdead_beef_cafe_babe, 0x0123_4567_89ab_cdef),
    ];
    for &(vtag, lhs, rhs) in mulx_pairs {
        for &(form, asm, fill_ones) in &[
            ("r32_distinct", "mulx r8d, r9d, ebx", true),
            ("r64_distinct", "mulx r8, r9, rbx", false),
            ("r32_same_dst", "mulx r8d, r8d, ebx", true),
            ("r64_same_dst", "mulx r8, r8, rbx", false),
            ("r64_hi_rdx", "mulx rdx, r9, rbx", false),
            ("r64_lo_rdx", "mulx r8, rdx, rbx", false),
            ("m32", "mulx r8d, r9d, dword ptr [rsi]", true),
            ("m64", "mulx r8, r9, qword ptr [rsi]", false),
        ] {
            let mut st = filled_state(fill_ones);
            st.set_gpr(reg::RDX, lhs);
            st.set_gpr(reg::RBX, rhs);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
            cases.push(
                X86TestCase::asm("wave1_bmi2", format!("mulx_{form}_{vtag}"), asm, st)
                    .with_mem(X86_DATA_BASE + 0x10, rhs.to_le_bytes().to_vec()),
            );
        }
    }

    // 3. PDEP & PEXT (32/64-bit, reg & mem, dual-fill, flags untouched)
    let pdep_pext_masks: &[(&str, u64)] = &[
        ("zero", 0),
        ("all_ones", u64::MAX),
        ("alt55", 0x5555_5555_5555_5555),
        ("altAA", 0xaaaa_aaaa_aaaa_aaaa),
        ("msb32", 0x8000_0000),
        ("msb64", 0x8000_0000_0000_0000),
        ("sparse", 0x0f00_f000_00ff_0001),
    ];
    for &op in &["pdep", "pext"] {
        for &(mtag, mask) in pdep_pext_masks {
            for (form, asm, fill_ones) in [
                ("r32", format!("{op} eax, ebx, ecx"), true),
                ("r64", format!("{op} rax, rbx, rcx"), false),
                ("r64_hi", format!("{op} r8, r9, r10"), false),
                ("m32", format!("{op} eax, ebx, dword ptr [rsi]"), true),
                ("m64", format!("{op} rax, rbx, qword ptr [rsi]"), false),
            ] {
                let mut st = filled_state(fill_ones);
                st.set_gpr(reg::RBX, 0xdead_beef_cafe_babe);
                st.set_gpr(reg::R9, 0x0123_4567_89ab_cdef);
                st.set_gpr(reg::RCX, mask);
                st.set_gpr(reg::R10, mask);
                st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
                cases.push(
                    X86TestCase::asm(
                        "wave1_bmi2",
                        format!("{op}_{form}_{mtag}"),
                        asm.as_str(),
                        st,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, mask.to_le_bytes().to_vec()),
                );
            }
        }
    }

    // 4. RORX (32/64-bit, reg & mem, imm = 0, 1, 7, 31, 32, 63, 64, 255)
    for &imm in &[0u8, 1, 7, 31, 32, 63, 64, 255] {
        for (form, asm, fill_ones) in [
            ("r32", format!("rorx eax, ebx, {imm}"), true),
            ("r64", format!("rorx rax, rbx, {imm}"), false),
            ("m32", format!("rorx r8d, dword ptr [rsi], {imm}"), true),
            ("m64", format!("rorx r8, qword ptr [rsi], {imm}"), false),
        ] {
            let mut st = filled_state(fill_ones);
            let src = 0x8012_3456_9abc_def1u64;
            st.set_gpr(reg::RBX, src);
            st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
            cases.push(
                X86TestCase::asm("wave1_bmi2", format!("rorx_{form}_i{imm}"), asm.as_str(), st)
                    .with_mem(X86_DATA_BASE + 0x10, src.to_le_bytes().to_vec()),
            );
        }
    }

    // 5. SHLX, SHRX, SARX (32/64-bit, reg & mem, count = 0, 1, 31, 32, 63, 64, 255)
    for &op in &["shlx", "shrx", "sarx"] {
        for &cnt in &[0u64, 1, 7, 31, 32, 63, 64, 0xff] {
            for &(stag, src) in &[
                ("neg", 0x8000_0001_8000_0001u64),
                ("pos", 0x7fff_fffe_7fff_fffeu64),
            ] {
                for (form, asm, fill_ones) in [
                    ("r32", format!("{op} eax, ebx, ecx"), true),
                    ("r64", format!("{op} rax, rbx, rcx"), false),
                    ("m32", format!("{op} r8d, dword ptr [rsi], r9d"), true),
                    ("m64", format!("{op} r8, qword ptr [rsi], r9"), false),
                ] {
                    if form.starts_with('m') && stag == "pos" {
                        continue;
                    }
                    let mut st = filled_state(fill_ones);
                    st.set_gpr(reg::RBX, src);
                    st.set_gpr(reg::RCX, cnt);
                    st.set_gpr(reg::R9, cnt);
                    st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                    st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
                    cases.push(
                        X86TestCase::asm(
                            "wave1_bmi2",
                            format!("{op}_{form}_{stag}_c{cnt}"),
                            asm.as_str(),
                            st,
                        )
                        .with_mem(X86_DATA_BASE + 0x10, src.to_le_bytes().to_vec()),
                    );
                }
            }
        }
    }
}

fn add_adx_cases(cases: &mut Vec<X86TestCase>) {
    // ADCX & ADOX (32/64-bit, reg & mem, all 4 CF/OF combos verifying independent carry chains!)
    let pairs: &[(&str, u64, u64)] = &[
        ("zero", 0, 0),
        ("max_zero", u64::MAX, 0),
        ("max_one", u64::MAX, 1),
        ("signed_ovf_no_carry", 0x7fff_ffff_7fff_ffff, 1),
        ("mixed", 0xdead_beef_cafe_babe, 0x5555_5555_5555_5555),
    ];
    for &op in &["adcx", "adox"] {
        for &(vtag, dst, src) in pairs {
            for &(cf, of) in &[(false, false), (true, false), (false, true), (true, true)] {
                for (form, asm, fill_ones) in [
                    ("r32", format!("{op} eax, ebx"), true),
                    ("r64", format!("{op} rax, rbx"), false),
                    ("m32", format!("{op} r8d, dword ptr [rsi]"), true),
                    ("m64", format!("{op} r8, qword ptr [rsi]"), false),
                ] {
                    if form.starts_with('m') && vtag != "max_zero" && vtag != "mixed" {
                        continue;
                    }
                    let mut st = filled_state(fill_ones);
                    st.set_gpr(reg::RAX, dst);
                    st.set_gpr(reg::R8, dst);
                    st.set_gpr(reg::RBX, src);
                    st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
                    // Preserve SF/ZF/AF/PF/DF while varying CF and OF independently.
                    st.rflags = RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_ZF | RFLAGS_AF | RFLAGS_PF;
                    if cf {
                        st.rflags |= RFLAGS_CF;
                    }
                    if of {
                        st.rflags |= RFLAGS_OF;
                    }
                    cases.push(
                        X86TestCase::asm(
                            "wave1_adx",
                            format!("{op}_{form}_{vtag}_cf{}_of{}", cf as u8, of as u8),
                            asm.as_str(),
                            st,
                        )
                        .with_mem(X86_DATA_BASE + 0x10, src.to_le_bytes().to_vec()),
                    );
                }
            }
        }
    }

    // Interleaved dual carry-chain sequence: CF propagates through ADCX while OF propagates through ADOX!
    let mut st_chain = clean_state();
    st_chain.set_gpr(reg::RAX, u64::MAX);
    st_chain.set_gpr(reg::RBX, 1);
    st_chain.set_gpr(reg::RCX, 0);
    st_chain.set_gpr(reg::RDX, u64::MAX);
    st_chain.set_gpr(reg::R8, 5);
    st_chain.set_gpr(reg::R9, 0x10);
    st_chain.rflags = RFLAGS_DEFAULT | RFLAGS_ZF | RFLAGS_SF; // CF=0, OF=0
    cases.push(
        X86TestCase::asm(
            "wave1_adx",
            "interleaved_adcx_adox_chain_64",
            "adcx rax, rbx\nadox rdx, r8\nadcx rcx, rbx\nadox r9, r8",
            st_chain,
        )
        .with_steps(8, true),
    );
}

fn add_movbe_cases(cases: &mut Vec<X86TestCase>) {
    let mem_bytes: Vec<u8> = vec![0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];

    // MOVBE loads: 16-bit preserves upper 48 bits, 32-bit zero-extends upper 32 bits, 64-bit full!
    for &(tag, asm, fill_ones) in &[
        ("load_16_ones", "movbe ax, word ptr [rsi]", true),
        ("load_16_zero", "movbe ax, word ptr [rsi]", false),
        ("load_16_r8w", "movbe r8w, word ptr [rsi]", true),
        ("load_32_ones", "movbe eax, dword ptr [rsi]", true),
        ("load_32_r8d", "movbe r8d, dword ptr [rsi]", true),
        ("load_64", "movbe rax, qword ptr [rsi]", true),
        ("load_64_r12_sib", "movbe r12, qword ptr [rsi + rcx*4]", false),
    ] {
        let mut st = filled_state(fill_ones);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10);
        st.set_gpr(reg::RCX, 0);
        st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
        cases.push(
            X86TestCase::asm("wave1_scalar", format!("movbe_{tag}"), asm, st)
                .with_mem(X86_DATA_BASE + 0x10, mem_bytes.clone()),
        );
    }

    // MOVBE stores: 16/32/64-bit, verifying adjacent memory bytes are untouched and flags untouched.
    for &(tag, asm) in &[
        ("store_16", "movbe word ptr [rdi], ax"),
        ("store_16_r8w", "movbe word ptr [rdi], r8w"),
        ("store_32", "movbe dword ptr [rdi], eax"),
        ("store_32_r8d", "movbe dword ptr [rdi], r8d"),
        ("store_64", "movbe qword ptr [rdi], rax"),
        ("store_64_r12_sib", "movbe qword ptr [rdi + rcx*8 + 8], r12"),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x0123_4567_89ab_cdef);
        st.set_gpr(reg::R8, 0xfedc_ba98_7654_3210);
        st.set_gpr(reg::R12, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RDI, X86_DATA_BASE + 0x20);
        st.set_gpr(reg::RCX, 1);
        st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
        cases.push(
            X86TestCase::asm("wave1_scalar", format!("movbe_{tag}"), asm, st)
                .with_mem(X86_DATA_BASE + 0x20, vec![0xa5; 0x20]),
        );
    }
}

fn add_flags_stack_and_lahf_sahf_cases(cases: &mut Vec<X86TestCase>) {
    // 1. Standalone POPFQ & POPF from known stack memory (TF=0, IF=1, reserved bit 1=1).
    let popf_vals: &[(&str, u64)] = &[
        ("default_clear", 0x0202),
        ("all_user_flags", 0x0202 | RFLAGS_STATUS_MASK | RFLAGS_DF),
        ("df_only", 0x0202 | RFLAGS_DF),
        ("of_cf_zf", 0x0202 | RFLAGS_OF | RFLAGS_CF | RFLAGS_ZF),
        ("sf_af_pf", 0x0202 | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF),
        ("priv_bits_ignored", 0x0000_0000_0000_3202 | RFLAGS_CF | RFLAGS_OF),
    ];
    for &(vtag, val) in popf_vals {
        let mut st64 = clean_state();
        st64.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
        cases.push(
            X86TestCase::asm("wave1_scalar", format!("popfq_{vtag}"), "popfq", st64)
                .with_mem(X86_STACK_TOP, val.to_le_bytes().to_vec()),
        );

        let mut st16 = clean_state();
        st16.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF;
        cases.push(
            X86TestCase::asm("wave1_scalar", format!("popf_{vtag}"), "popf", st16)
                .with_mem(X86_STACK_TOP, (val as u16).to_le_bytes().to_vec()),
        );
    }

    // 2. PUSHFQ / PUSHF tested via masked register read + stack-slot scrub (so `NativeX86Oracle`'s
    // ptrace `TF=1` / `ID=1` bits in hardware `RFLAGS` never pollute watched stack memory!), plus
    // full `PUSHFQ -> clobber -> POPFQ` and `PUSHF -> clobber -> POPF` round-trips.
    let pushf_flag_combos: &[(&str, u64)] = &[
        ("clear", RFLAGS_DEFAULT),
        ("all_set", RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF),
        ("cf_zf_of", RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF | RFLAGS_OF),
        ("sf_af_pf_df", RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_AF | RFLAGS_PF | RFLAGS_DF),
    ];
    for &(ftag, rf) in pushf_flag_combos {
        // PUSHFQ -> POP RAX -> mask to user flags + reserved bit 1 + IF (`0x0ed7`) -> scrub stack slot.
        let mut st1 = clean_state();
        st1.rflags = rf;
        cases.push(
            X86TestCase::asm(
                "wave1_scalar",
                format!("pushfq_masked_{ftag}"),
                "pushfq\npop rax\nand rax, 0x0ed7\nmov qword ptr [rsp - 8], 0",
                st1,
            )
            .with_steps(8, true),
        );

        // PUSHF (16-bit) -> POP AX -> mask low 16 bits -> scrub stack slot.
        let mut st2 = clean_state();
        st2.rflags = rf;
        cases.push(
            X86TestCase::asm(
                "wave1_scalar",
                format!("pushf_masked_{ftag}"),
                "pushf\npop ax\nand ax, 0x0ed7\nmov word ptr [rsp - 2], 0",
                st2,
            )
            .with_steps(8, true),
        );

        // PUSHFQ -> clear/flip flags -> POPFQ round-trip (scrubbing stack slot afterwards).
        // Mask out `TF` (bit 8) before `popfq` so single-stepped native silicon never re-arms
        // an unexpected user trap flag on the subsequent instruction.
        let mut st3 = clean_state();
        st3.rflags = rf;
        cases.push(
            X86TestCase::asm(
                "wave1_scalar",
                format!("pushfq_popfq_roundtrip_{ftag}"),
                "pushfq\nand qword ptr [rsp], 0xfffffffffffffeff\nxor eax, eax\nstd\npopfq\nmov qword ptr [rsp - 8], 0",
                st3,
            )
            .with_steps(10, true),
        );

        // PUSHF -> clear/flip flags -> POPF (16-bit) round-trip.
        let mut st4 = clean_state();
        st4.rflags = rf;
        cases.push(
            X86TestCase::asm(
                "wave1_scalar",
                format!("pushf_popf_roundtrip_{ftag}"),
                "pushf\nand word ptr [rsp], 0xfeff\nxor eax, eax\nstd\npopf\nmov word ptr [rsp - 2], 0",
                st4,
            )
            .with_steps(10, true),
        );
    }

    // 3. LAHF (preserves AL and upper 48 bits of RAX, leaves RFLAGS untouched)
    for &(ftag, rf) in &[
        ("all_clear", RFLAGS_DEFAULT),
        ("all_set", RFLAGS_DEFAULT | RFLAGS_STATUS_MASK | RFLAGS_DF),
        ("cf_only", RFLAGS_DEFAULT | RFLAGS_CF),
        ("sf_zf_of", RFLAGS_DEFAULT | RFLAGS_SF | RFLAGS_ZF | RFLAGS_OF),
        ("af_pf_df", RFLAGS_DEFAULT | RFLAGS_AF | RFLAGS_PF | RFLAGS_DF),
    ] {
        for &fill_ones in &[false, true] {
            let mut st = filled_state(fill_ones);
            st.set_gpr(reg::RAX, if fill_ones { 0xdead_beef_cafe_00ab } else { 0x1234_5678_9abc_ff42 });
            st.rflags = rf;
            cases.push(X86TestCase::asm(
                "wave1_scalar",
                format!("lahf_{ftag}_f{}", fill_ones as u8),
                "lahf",
                st,
            ));
        }
    }

    // 4. SAHF (updates SF/ZF/AF/PF/CF from AH, MUST leave OF and DF completely untouched!)
    for &(ahtag, ah) in &[
        ("zero", 0x00u8),
        ("all_ones", 0xff),
        ("status_mask", 0xd5),
        ("sf_cf", 0x81),
        ("zf_af_pf", 0x54),
        ("reserved_only", 0x2a),
    ] {
        for &(of, df) in &[(false, false), (true, false), (false, true), (true, true)] {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, 0xdead_beef_cafe_0055 | ((ah as u64) << 8));
            st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_ZF;
            if of {
                st.rflags |= RFLAGS_OF;
            }
            if df {
                st.rflags |= RFLAGS_DF;
            }
            cases.push(X86TestCase::asm(
                "wave1_scalar",
                format!("sahf_{ahtag}_of{}_df{}", of as u8, df as u8),
                "sahf",
                st,
            ));
        }
    }
}

fn add_cmpxchg16b_cases(cases: &mut Vec<X86TestCase>) {
    let mem_lo: u64 = 0x0123_4567_89ab_cdef;
    let mem_hi: u64 = 0xfedc_ba98_7654_3210;
    let mut mem16 = Vec::with_capacity(16);
    mem16.extend_from_slice(&mem_lo.to_le_bytes());
    mem16.extend_from_slice(&mem_hi.to_le_bytes());

    let new_lo: u64 = 0x1111_2222_3333_4444;
    let new_hi: u64 = 0x5555_6666_7777_8888;
    let aligned_addr = X86_DATA_BASE + 0x20; // 16-byte aligned

    for &(prefix_tag, asm) in &[
        ("plain", "cmpxchg16b xmmword ptr [rsi]"),
        ("lock", "lock cmpxchg16b xmmword ptr [rsi]"),
        ("lock_r8", "lock cmpxchg16b xmmword ptr [r8]"),
    ] {
        for &(mtag, init_rax, init_rdx) in &[
            ("match", mem_lo, mem_hi),
            ("mismatch_lo", mem_lo ^ 1, mem_hi),
            ("mismatch_hi", mem_lo, mem_hi ^ 1),
            ("mismatch_both", 0, 0),
        ] {
            let mut st = clean_state();
            st.set_gpr(reg::RAX, init_rax);
            st.set_gpr(reg::RDX, init_rdx);
            st.set_gpr(reg::RBX, new_lo);
            st.set_gpr(reg::RCX, new_hi);
            st.set_gpr(reg::RSI, aligned_addr);
            st.set_gpr(reg::R8, aligned_addr);
            // Set other flags to verify CMPXCHG16B only modifies ZF.
            st.rflags = RFLAGS_DEFAULT | RFLAGS_CF | RFLAGS_OF | RFLAGS_SF | RFLAGS_PF | RFLAGS_AF;
            cases.push(
                X86TestCase::asm(
                    "wave1_scalar",
                    format!("cmpxchg16b_{prefix_tag}_{mtag}"),
                    asm,
                    st,
                )
                .with_mem(aligned_addr, mem16.clone()),
            );
        }
    }

    // Unaligned CMPXCHG16B must fault `#GP(0)` (`Other` in Lean/Sail/Unicorn; `SIGSEGV` on Linux ptrace).
    for &(utag, offset, asm) in &[
        ("plain_off8", 8u64, "cmpxchg16b xmmword ptr [rsi]"),
        ("lock_off8", 8, "lock cmpxchg16b xmmword ptr [rsi]"),
        ("lock_off1", 1, "lock cmpxchg16b xmmword ptr [rsi]"),
    ] {
        let mut st = clean_state();
        st.set_gpr(reg::RAX, mem_lo);
        st.set_gpr(reg::RDX, mem_hi);
        st.set_gpr(reg::RBX, new_lo);
        st.set_gpr(reg::RCX, new_hi);
        st.set_gpr(reg::RSI, aligned_addr + offset);
        cases.push(
            X86TestCase::asm("wave1_scalar", format!("cmpxchg16b_unaligned_{utag}"), asm, st)
                .with_mem(aligned_addr, vec![0xaa; 0x20])
                .with_gp_sigsegv(),
        );
    }

    // Read-only 16-byte aligned page (code page) faults `#PF` even on mismatch!
    let mut st_ro = clean_state();
    st_ro.set_gpr(reg::RAX, 0xdead_beef);
    st_ro.set_gpr(reg::RDX, 0xcafe_babe);
    st_ro.set_gpr(reg::RBX, new_lo);
    st_ro.set_gpr(reg::RCX, new_hi);
    st_ro.set_gpr(reg::RSI, X86_CODE_BASE + 0x100);
    cases.push(X86TestCase::asm(
        "wave1_scalar",
        "cmpxchg16b_readonly_pf",
        "lock cmpxchg16b xmmword ptr [rsi]",
        st_ro,
    ));
}

fn add_prefetch_cases(cases: &mut Vec<X86TestCase>) {
    // PREFETCH* and PREFETCHW must NEVER fault, even on NULL or unmapped addresses!
    for &(ptag, asm) in &[
        ("prefetchnta", "prefetchnta byte ptr [rbx]"),
        ("prefetcht0", "prefetcht0 byte ptr [rbx]"),
        ("prefetcht1", "prefetcht1 byte ptr [rbx]"),
        ("prefetcht2", "prefetcht2 byte ptr [rbx]"),
        ("prefetchw", "prefetchw byte ptr [rbx]"),
    ] {
        for &(atag, addr) in &[
            ("mapped", X86_DATA_BASE + 0x10),
            ("null_unmapped", 0u64),
            ("low_unmapped", 0x1000u64),
        ] {
            let mut st = clean_state();
            st.set_gpr(reg::RBX, addr);
            st.rflags = RFLAGS_DEFAULT | RFLAGS_STATUS_MASK;
            cases.push(X86TestCase::asm(
                "wave1_scalar",
                format!("{ptag}_{atag}"),
                asm,
                st,
            ));
        }
    }
}

fn add_lods_cases(cases: &mut Vec<X86TestCase>) {
    let buf: Vec<u8> = (0u8..0x40).map(|i| 0x10u8.wrapping_add(i.wrapping_mul(3))).collect();

    // Single LODSB / LODSW / LODSD / LODSQ with DF=0 and DF=1, dual-fill verifying merge vs zero-ext!
    for &(wtag, asm) in &[
        ("lodsb", "lodsb"),
        ("lodsw", "lodsw"),
        ("lodsd", "lodsd"),
        ("lodsq", "lodsq"),
    ] {
        for &df in &[false, true] {
            for &fill_ones in &[false, true] {
                let mut st = filled_state(fill_ones);
                st.set_gpr(reg::RSI, X86_DATA_BASE + if df { 0x30 } else { 0x10 });
                if df {
                    st.rflags |= RFLAGS_DF;
                }
                cases.push(
                    X86TestCase::asm(
                        "wave1_scalar",
                        format!("{wtag}_df{}_f{}", df as u8, fill_ones as u8),
                        asm,
                        st,
                    )
                    .with_mem(X86_DATA_BASE + 0x10, buf.clone()),
                );
            }
        }
    }

    // REP LODS: RCX=0 (including unmapped RSI=0!), RCX=1, RCX=4, DF=0/1, plus single-step RCX=5.
    for &(tag, asm, df, rcx, rsi, steps, exit_end) in &[
        ("rep_lodsb_rcx0_unmapped", "rep lodsb", false, 0u64, 0u64, 1usize, false),
        ("rep_lodsq_rcx0_unmapped", "rep lodsq", true, 0, 0, 1, false),
        ("rep_lodsb_fwd_4", "rep lodsb", false, 4, X86_DATA_BASE + 0x10, 10, true),
        ("rep_lodsb_bwd_4", "rep lodsb", true, 4, X86_DATA_BASE + 0x30, 10, true),
        ("rep_lodsw_fwd_3", "rep lodsw", false, 3, X86_DATA_BASE + 0x10, 10, true),
        ("rep_lodsw_bwd_3", "rep lodsw", true, 3, X86_DATA_BASE + 0x30, 10, true),
        ("rep_lodsd_fwd_3", "rep lodsd", false, 3, X86_DATA_BASE + 0x10, 10, true),
        ("rep_lodsd_bwd_3", "rep lodsd", true, 3, X86_DATA_BASE + 0x30, 10, true),
        ("rep_lodsq_fwd_3", "rep lodsq", false, 3, X86_DATA_BASE + 0x10, 10, true),
        ("rep_lodsq_bwd_3", "rep lodsq", true, 3, X86_DATA_BASE + 0x30, 10, true),
        ("rep_lodsb_step1", "rep lodsb", false, 5, X86_DATA_BASE + 0x10, 1, false),
    ] {
        let mut st = filled_state(true);
        st.set_gpr(reg::RCX, rcx);
        st.set_gpr(reg::RSI, rsi);
        if df {
            st.rflags |= RFLAGS_DF;
        }
        cases.push(
            X86TestCase::asm("wave1_scalar", tag, asm, st)
                .with_mem(X86_DATA_BASE + 0x10, buf.clone())
                .with_steps(steps, exit_end),
        );
    }
}

/// Run Lean-specific `CpuProfile` feature-gating, `CPUID`, and `XGETBV` tests against
/// `LeanX86Oracle` across `"baseline"`, `"x86_64_v2"`, `"x86_64_v3"`, `"x86_64_v3_crypto"`,
/// and `"x86_64_v4_crypto"`.
pub fn run_x86_cpu_profile_suite(
    lean: &mut LeanX86Oracle,
    asm: &X86Assembler,
    filter: Option<&str>,
) -> Result<X86CampaignReport> {
    let start = Instant::now();
    let mut report = X86CampaignReport {
        oracle_mode: "LeanX86(CpuProfile)".to_string(),
        ..Default::default()
    };

    let should_run = |name: &str| match filter {
        Some(f) => name.contains(f) || "cpu_profile".contains(f),
        None => true,
    };

    let mut record_check = |name: &str, bytes: &[u8], out: &X86Outcome, diffs: Vec<String>| {
        report.counts.total_cases += 1;
        *report
            .family_counts
            .entry("cpu_profile".to_string())
            .or_insert(0) += 1;
        if diffs.is_empty() {
            if matches!(out, X86Outcome::Fault(_)) {
                report.counts.fault_compared += 1;
            } else {
                report.counts.executed_compared += 1;
            }
        } else {
            report.mismatches.push(X86CaseMismatch {
                family: "cpu_profile".to_string(),
                case_name: name.to_string(),
                bytes_hex: format_hex(bytes),
                step_index: None,
                lean_outcome: out.summary(),
                sail_outcome: None,
                unicorn_outcome: None,
                native_outcome: None,
                oracle_name: "CpuProfileSpec".to_string(),
                diffs,
            });
        }
    };

    // Assemble all needed probe snippets in a single `llvm-mc` batch.
    let probe_snips: Vec<String> = vec![
        "cpuid".to_string(),                         // 0
        "xgetbv".to_string(),                        // 1
        "popcnt rax, rbx".to_string(),               // 2
        "tzcnt rax, rbx".to_string(),                // 3
        "tzcnt eax, ebx".to_string(),                // 4
        "lzcnt rax, rbx".to_string(),                // 5
        "lzcnt eax, ebx".to_string(),                // 6
        "andn rax, rbx, rcx".to_string(),            // 7
        "bextr rax, rbx, rcx".to_string(),           // 8
        "blsi rax, rbx".to_string(),                 // 9
        "blsmsk rax, rbx".to_string(),               // 10
        "blsr rax, rbx".to_string(),                 // 11
        "bzhi rax, rbx, rcx".to_string(),            // 12
        "mulx r8, r9, rbx".to_string(),              // 13
        "pdep rax, rbx, rcx".to_string(),            // 14
        "pext rax, rbx, rcx".to_string(),            // 15
        "rorx rax, rbx, 7".to_string(),              // 16
        "shlx rax, rbx, rcx".to_string(),            // 17
        "shrx rax, rbx, rcx".to_string(),            // 18
        "sarx rax, rbx, rcx".to_string(),            // 19
        "adcx rax, rbx".to_string(),                 // 20
        "adox rax, rbx".to_string(),                 // 21
        "movbe rax, qword ptr [rsi]".to_string(),    // 22
        "movbe qword ptr [rsi], rax".to_string(),    // 23
        "cmpxchg16b xmmword ptr [rsi]".to_string(),    // 24
        "lahf".to_string(),                          // 25
        "sahf".to_string(),                          // 26
    ];
    let probe_bytes = asm.assemble_batch(&probe_snips)?;

    let make_input = |bytes: &[u8],
                      st: isa_oracle::x86::X86State,
                      mem: Vec<(u64, Vec<u8>)>,
                      profile: Option<&str>| {
        X86TestInput {
            code: vec![(X86_CODE_BASE, bytes.to_vec())],
            mem,
            mapped: vec![
                (X86_CODE_BASE, 0x1000, PERM_RX),
                (X86_DATA_BASE, X86_DATA_LEN, PERM_RW),
            ],
            watch: vec![(X86_DATA_BASE, 0x40)],
            initial: st,
            exit_rip: X86_NO_EXIT_RIP,
            max_steps: 1,
            cpu_profile: profile.map(str::to_string),
        }
    };

    // 1. CPUID leaves 0, 1, 7.0, 7.1, 0x80000000, 0x80000001 across all 5 profiles (+ default None).
    const LEAF1_EDX_BASE: u64 = (1 << 0)
        | (1 << 4)
        | (1 << 8)
        | (1 << 15)
        | (1 << 19)
        | (1 << 23)
        | (1 << 24)
        | (1 << 25)
        | (1 << 26);
    const LEAF1_ECX_V2: u64 =
        (1 << 0) | (1 << 9) | (1 << 13) | (1 << 19) | (1 << 20) | (1 << 23);
    const LEAF1_ECX_V3: u64 =
        LEAF1_ECX_V2 | (1 << 12) | (1 << 22) | (1 << 26) | (1 << 27) | (1 << 28) | (1 << 29);
    const LEAF1_ECX_V3_CRYPTO: u64 = LEAF1_ECX_V3 | (1 << 1) | (1 << 25) | (1 << 30);

    const LEAF7_EBX_V3: u64 = (1 << 3) | (1 << 5) | (1 << 8);
    const LEAF7_EBX_V3_CRYPTO: u64 =
        LEAF7_EBX_V3 | (1 << 0) | (1 << 9) | (1 << 18) | (1 << 19) | (1 << 29);
    const LEAF7_EBX_V4_CRYPTO: u64 = LEAF7_EBX_V3_CRYPTO
        | (1 << 16)
        | (1 << 17)
        | (1 << 21)
        | (1 << 23)
        | (1 << 24)
        | (1 << 28)
        | (1 << 30)
        | (1 << 31);
    const LEAF7_ECX_V4_CRYPTO: u64 = (1 << 1)
        | (1 << 6)
        | (1 << 8)
        | (1 << 9)
        | (1 << 10)
        | (1 << 11)
        | (1 << 12)
        | (1 << 14)
        | (1 << 22);
    const LEAF7_EDX_V4_CRYPTO: u64 = 1 << 4;

    const EXT1_EDX_BASE: u64 = (1 << 11) | (1 << 20) | (1 << 29);
    const EXT1_EDX_CRYPTO: u64 = EXT1_EDX_BASE | (1 << 27);
    const EXT1_ECX_V2: u64 = 1 << 0;
    const EXT1_ECX_V3: u64 = EXT1_ECX_V2 | (1 << 5);
    const EXT1_ECX_V3_CRYPTO: u64 = EXT1_ECX_V3 | (1 << 8);

    struct CpuidExpect {
        label: &'static str,
        profile: Option<&'static str>,
        leaf1_ecx: u64,
        leaf7_ebx: u64,
        leaf7_ecx: u64,
        leaf7_edx: u64,
        ext1_ecx: u64,
        ext1_edx: u64,
    }
    let cpuid_profiles = [
        CpuidExpect {
            label: "baseline",
            profile: Some("baseline"),
            leaf1_ecx: 0,
            leaf7_ebx: 0,
            leaf7_ecx: 0,
            leaf7_edx: 0,
            ext1_ecx: 0,
            ext1_edx: EXT1_EDX_BASE,
        },
        CpuidExpect {
            label: "x86_64_v2",
            profile: Some("x86_64_v2"),
            leaf1_ecx: LEAF1_ECX_V2,
            leaf7_ebx: 0,
            leaf7_ecx: 0,
            leaf7_edx: 0,
            ext1_ecx: EXT1_ECX_V2,
            ext1_edx: EXT1_EDX_BASE,
        },
        CpuidExpect {
            label: "x86_64_v3",
            profile: Some("x86_64_v3"),
            leaf1_ecx: LEAF1_ECX_V3,
            leaf7_ebx: LEAF7_EBX_V3,
            leaf7_ecx: 0,
            leaf7_edx: 0,
            ext1_ecx: EXT1_ECX_V3,
            ext1_edx: EXT1_EDX_BASE,
        },
        CpuidExpect {
            label: "x86_64_v3_crypto",
            profile: Some("x86_64_v3_crypto"),
            leaf1_ecx: LEAF1_ECX_V3_CRYPTO,
            leaf7_ebx: LEAF7_EBX_V3_CRYPTO,
            leaf7_ecx: 0,
            leaf7_edx: 0,
            ext1_ecx: EXT1_ECX_V3_CRYPTO,
            ext1_edx: EXT1_EDX_CRYPTO,
        },
        CpuidExpect {
            label: "default_omitted",
            profile: None,
            leaf1_ecx: LEAF1_ECX_V3_CRYPTO,
            leaf7_ebx: LEAF7_EBX_V3_CRYPTO,
            leaf7_ecx: 0,
            leaf7_edx: 0,
            ext1_ecx: EXT1_ECX_V3_CRYPTO,
            ext1_edx: EXT1_EDX_CRYPTO,
        },
        CpuidExpect {
            label: "x86_64_v4_crypto",
            profile: Some("x86_64_v4_crypto"),
            leaf1_ecx: LEAF1_ECX_V3_CRYPTO,
            leaf7_ebx: LEAF7_EBX_V4_CRYPTO,
            leaf7_ecx: LEAF7_ECX_V4_CRYPTO,
            leaf7_edx: LEAF7_EDX_V4_CRYPTO,
            ext1_ecx: EXT1_ECX_V3_CRYPTO,
            ext1_edx: EXT1_EDX_CRYPTO,
        },
    ];

    for p in &cpuid_profiles {
        let leaves: &[(&str, u32, u32, [u64; 4])] = &[
            ("leaf0", 0x0000_0000, 0, [7, 0, 0, 0]),
            (
                "leaf1",
                0x0000_0001,
                0,
                [0x0000_0f00, 0x0000_0800, p.leaf1_ecx, LEAF1_EDX_BASE],
            ),
            (
                "leaf7_0",
                0x0000_0007,
                0,
                [0, p.leaf7_ebx, p.leaf7_ecx, p.leaf7_edx],
            ),
            ("leaf7_1", 0x0000_0007, 1, [0, 0, 0, 0]),
            ("leaf80000000", 0x8000_0000, 0, [0x8000_0001, 0, 0, 0]),
            (
                "leaf80000001",
                0x8000_0001,
                0,
                [0, 0, p.ext1_ecx, p.ext1_edx],
            ),
        ];
        for &(ltag, in_eax, in_ecx, [exp_a, exp_b, exp_c, exp_d]) in leaves {
            let case_name = format!("cpuid_{}_{ltag}", p.label);
            if !should_run(&case_name) {
                continue;
            }
            let mut st = clean_state();
            // Fill upper 32 bits to confirm CPUID zero-extends all four 32-bit outputs!
            st.set_gpr(reg::RAX, 0xdead_beef_0000_0000 | (in_eax as u64));
            st.set_gpr(reg::RBX, 0xdead_beef_cafe_babe);
            st.set_gpr(reg::RCX, 0xdead_beef_0000_0000 | (in_ecx as u64));
            st.set_gpr(reg::RDX, 0xdead_beef_1234_5678);
            let inp = make_input(&probe_bytes[0], st, Vec::new(), p.profile);
            let out = lean.run(&inp);
            let mut diffs = Vec::new();
            match &out {
                X86Outcome::Ok(o) => {
                    for (rname, got, exp) in [
                        ("RAX", o.state.gpr(reg::RAX), exp_a),
                        ("RBX", o.state.gpr(reg::RBX), exp_b),
                        ("RCX", o.state.gpr(reg::RCX), exp_c),
                        ("RDX", o.state.gpr(reg::RDX), exp_d),
                    ] {
                        if got != exp {
                            diffs.push(format!("{rname}: got=0x{got:016x} expected=0x{exp:016x}"));
                        }
                    }
                }
                other => diffs.push(format!("expected Ok, got {}", other.summary())),
            }
            record_check(&case_name, &probe_bytes[0], &out, diffs);
        }
    }

    // 2. XGETBV checks: ECX=0 on v3 (XCR0=7), v4_crypto (XCR0=0xe7), #UD on baseline/v2, #GP on ECX=1.
    enum ExpectResult {
        OkRegs(Vec<(usize, &'static str, u64)>),
        Fault(X86FaultKind),
    }
    let xgetbv_cases: &[(&str, &str, u32, ExpectResult)] = &[
        (
            "xgetbv_v3_ecx0",
            "x86_64_v3",
            0,
            ExpectResult::OkRegs(vec![(reg::RAX, "RAX", 7), (reg::RDX, "RDX", 0)]),
        ),
        (
            "xgetbv_v3_crypto_ecx0",
            "x86_64_v3_crypto",
            0,
            ExpectResult::OkRegs(vec![(reg::RAX, "RAX", 7), (reg::RDX, "RDX", 0)]),
        ),
        (
            "xgetbv_v4_crypto_ecx0",
            "x86_64_v4_crypto",
            0,
            ExpectResult::OkRegs(vec![(reg::RAX, "RAX", 0xe7), (reg::RDX, "RDX", 0)]),
        ),
        (
            "xgetbv_baseline_ud",
            "baseline",
            0,
            ExpectResult::Fault(X86FaultKind::Undefined),
        ),
        (
            "xgetbv_v2_ud",
            "x86_64_v2",
            0,
            ExpectResult::Fault(X86FaultKind::Undefined),
        ),
        (
            "xgetbv_v3_ecx1_gp",
            "x86_64_v3",
            1,
            ExpectResult::Fault(X86FaultKind::Other),
        ),
    ];
    for (name, profile, ecx, expect) in xgetbv_cases {
        if !should_run(name) {
            continue;
        }
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RDX, 0xdead_beef_cafe_babe);
        st.set_gpr(reg::RCX, *ecx as u64);
        let inp = make_input(&probe_bytes[1], st, Vec::new(), Some(profile));
        let out = lean.run(&inp);
        let mut diffs = Vec::new();
        match (expect, &out) {
            (ExpectResult::OkRegs(checks), X86Outcome::Ok(o)) => {
                for &(ridx, rname, exp) in checks {
                    let got = o.state.gpr(ridx);
                    if got != exp {
                        diffs.push(format!("{rname}: got=0x{got:016x} expected=0x{exp:016x}"));
                    }
                }
            }
            (ExpectResult::Fault(ek), X86Outcome::Fault(gk)) if ek == gk => {}
            (ExpectResult::Fault(ek), other) => {
                diffs.push(format!("expected Fault({ek:?}), got {}", other.summary()));
            }
            (ExpectResult::OkRegs(_), other) => {
                diffs.push(format!("expected Ok, got {}", other.summary()));
            }
        }
        record_check(name, &probe_bytes[1], &out, diffs);
    }

    // 3. POPCNT: #UD on baseline, succeeds on x86_64_v2.
    for &(name, profile, expect_ok) in &[
        ("popcnt_baseline_ud", "baseline", false),
        ("popcnt_v2_ok", "x86_64_v2", true),
    ] {
        if !should_run(name) {
            continue;
        }
        let mut st = clean_state();
        st.set_gpr(reg::RBX, 0xdead_beef); // 24 set bits
        let inp = make_input(&probe_bytes[2], st, Vec::new(), Some(profile));
        let out = lean.run(&inp);
        let mut diffs = Vec::new();
        if expect_ok {
            match &out {
                X86Outcome::Ok(o) => {
                    if o.state.gpr(reg::RAX) != 24 {
                        diffs.push(format!("RAX: got={} expected=24", o.state.gpr(reg::RAX)));
                    }
                    if o.state.flag_zf() || o.state.flag_cf() {
                        diffs.push(format!("flags: rflags=0x{:x}", o.state.rflags));
                    }
                }
                other => diffs.push(format!("expected Ok, got {}", other.summary())),
            }
        } else if !matches!(out, X86Outcome::Fault(X86FaultKind::Undefined)) {
            diffs.push(format!("expected Fault(Undefined), got {}", out.summary()));
        }
        record_check(name, &probe_bytes[2], &out, diffs);
    }

    // 4. TZCNT / LZCNT fallback to BSF / BSR on baseline vs native TZCNT / LZCNT on x86_64_v3!
    let bitcnt_cases: &[(&str, usize, &str, u64, u64, u64, bool, bool)] = &[
        // (name, probe_idx, profile, init_rax, src_rbx, exp_rax, exp_zf, exp_cf)
        // src = 0: baseline executes BSF/BSR -> preserves RAX & sets ZF=1; v3 writes width & sets CF=1, ZF=0!
        ("tzcnt64_zero_baseline_bsf", 3, "baseline", 0x1234_5678_9abc_def0, 0, 0x1234_5678_9abc_def0, true, false),
        ("tzcnt64_zero_v3_native", 3, "x86_64_v3", 0x1234_5678_9abc_def0, 0, 64, false, true),
        ("tzcnt32_zero_baseline_bsf", 4, "baseline", 0x1234_5678_9abc_def0, 0, 0x1234_5678_9abc_def0, true, false),
        ("tzcnt32_zero_v3_native", 4, "x86_64_v3", 0x1234_5678_9abc_def0, 0, 32, false, true),
        ("lzcnt64_zero_baseline_bsr", 5, "baseline", 0x1234_5678_9abc_def0, 0, 0x1234_5678_9abc_def0, true, false),
        ("lzcnt64_zero_v3_native", 5, "x86_64_v3", 0x1234_5678_9abc_def0, 0, 64, false, true),
        // src = 8 (bit 3): baseline BSR returns bit index 3; v3 LZCNT returns leading zeros (60 or 28)!
        ("lzcnt64_nonzero_baseline_bsr", 5, "baseline", 0xdead_beef, 8, 3, false, false),
        ("lzcnt64_nonzero_v3_native", 5, "x86_64_v3", 0xdead_beef, 8, 60, false, false),
        ("lzcnt32_nonzero_baseline_bsr", 6, "baseline", 0xdead_beef_1111_2222, 8, 3, false, false),
        ("lzcnt32_nonzero_v3_native", 6, "x86_64_v3", 0xdead_beef_1111_2222, 8, 28, false, false),
    ];
    for &(name, pidx, profile, init_rax, src_rbx, exp_rax, exp_zf, exp_cf) in bitcnt_cases {
        if !should_run(name) {
            continue;
        }
        let mut st = clean_state();
        st.set_gpr(reg::RAX, init_rax);
        st.set_gpr(reg::RBX, src_rbx);
        let inp = make_input(&probe_bytes[pidx], st, Vec::new(), Some(profile));
        let out = lean.run(&inp);
        let mut diffs = Vec::new();
        match &out {
            X86Outcome::Ok(o) => {
                if o.state.gpr(reg::RAX) != exp_rax {
                    diffs.push(format!(
                        "RAX: got=0x{:016x} expected=0x{exp_rax:016x}",
                        o.state.gpr(reg::RAX)
                    ));
                }
                if o.state.flag_zf() != exp_zf {
                    diffs.push(format!("ZF: got={} expected={exp_zf}", o.state.flag_zf()));
                }
                // Check CF only on native TZCNT/LZCNT (BSF/BSR leaves CF undefined).
                if profile != "baseline" && o.state.flag_cf() != exp_cf {
                    diffs.push(format!("CF: got={} expected={exp_cf}", o.state.flag_cf()));
                }
            }
            other => diffs.push(format!("expected Ok, got {}", other.summary())),
        }
        record_check(name, &probe_bytes[pidx], &out, diffs);
    }

    // 5. Wave 1 per-instruction CPUID feature gates across profiles!
    // (label, probe_idx, profile, expect_ok)
    let gate_cases: &[(&str, usize, &str, bool)] = &[
        // BMI1: #UD on baseline & v2, Ok on v3
        ("andn_baseline_ud", 7, "baseline", false),
        ("andn_v2_ud", 7, "x86_64_v2", false),
        ("andn_v3_ok", 7, "x86_64_v3", true),
        ("bextr_baseline_ud", 8, "baseline", false),
        ("bextr_v3_ok", 8, "x86_64_v3", true),
        ("blsi_baseline_ud", 9, "baseline", false),
        ("blsi_v3_ok", 9, "x86_64_v3", true),
        ("blsmsk_baseline_ud", 10, "baseline", false),
        ("blsmsk_v3_ok", 10, "x86_64_v3", true),
        ("blsr_baseline_ud", 11, "baseline", false),
        ("blsr_v3_ok", 11, "x86_64_v3", true),
        // BMI2: #UD on baseline & v2, Ok on v3 & v3_crypto
        ("bzhi_baseline_ud", 12, "baseline", false),
        ("bzhi_v3_ok", 12, "x86_64_v3", true),
        ("mulx_baseline_ud", 13, "baseline", false),
        ("mulx_v2_ud", 13, "x86_64_v2", false),
        ("mulx_v3_ok", 13, "x86_64_v3", true),
        ("mulx_v3_crypto_ok", 13, "x86_64_v3_crypto", true),
        ("pdep_baseline_ud", 14, "baseline", false),
        ("pdep_v3_ok", 14, "x86_64_v3", true),
        ("pext_baseline_ud", 15, "baseline", false),
        ("pext_v3_ok", 15, "x86_64_v3", true),
        ("rorx_baseline_ud", 16, "baseline", false),
        ("rorx_v3_ok", 16, "x86_64_v3", true),
        ("shlx_baseline_ud", 17, "baseline", false),
        ("shlx_v3_ok", 17, "x86_64_v3", true),
        ("shrx_baseline_ud", 18, "baseline", false),
        ("shrx_v3_ok", 18, "x86_64_v3", true),
        ("sarx_baseline_ud", 19, "baseline", false),
        ("sarx_v3_ok", 19, "x86_64_v3", true),
        // ADX: #UD on baseline, v2, AND v3; Ok on v3_crypto!
        ("adcx_baseline_ud", 20, "baseline", false),
        ("adcx_v2_ud", 20, "x86_64_v2", false),
        ("adcx_v3_ud", 20, "x86_64_v3", false),
        ("adcx_v3_crypto_ok", 20, "x86_64_v3_crypto", true),
        ("adox_baseline_ud", 21, "baseline", false),
        ("adox_v3_ud", 21, "x86_64_v3", false),
        ("adox_v3_crypto_ok", 21, "x86_64_v3_crypto", true),
        // MOVBE: #UD on baseline & v2; Ok on v3 & v3_crypto!
        ("movbe_load_baseline_ud", 22, "baseline", false),
        ("movbe_load_v2_ud", 22, "x86_64_v2", false),
        ("movbe_load_v3_ok", 22, "x86_64_v3", true),
        ("movbe_load_v3_crypto_ok", 22, "x86_64_v3_crypto", true),
        ("movbe_store_baseline_ud", 23, "baseline", false),
        ("movbe_store_v3_crypto_ok", 23, "x86_64_v3_crypto", true),
        // CMPXCHG16B: #UD on baseline; Ok on v2 & v3_crypto!
        ("cmpxchg16b_baseline_ud", 24, "baseline", false),
        ("cmpxchg16b_v2_ok", 24, "x86_64_v2", true),
        ("cmpxchg16b_v3_crypto_ok", 24, "x86_64_v3_crypto", true),
        // LAHF / SAHF: #UD on baseline; Ok on v2 & v3_crypto!
        ("lahf_baseline_ud", 25, "baseline", false),
        ("lahf_v2_ok", 25, "x86_64_v2", true),
        ("sahf_baseline_ud", 26, "baseline", false),
        ("sahf_v2_ok", 26, "x86_64_v2", true),
    ];
    for &(name, pidx, profile, expect_ok) in gate_cases {
        if !should_run(name) {
            continue;
        }
        let mut st = clean_state();
        st.set_gpr(reg::RAX, 0x1122_3344_5566_7788);
        st.set_gpr(reg::RBX, 0x0000_0000_0000_0042);
        st.set_gpr(reg::RCX, 0x0000_0000_0000_0804);
        st.set_gpr(reg::RDX, 0x0000_0000_0000_0003);
        st.set_gpr(reg::RSI, X86_DATA_BASE + 0x10); // 16-byte aligned!
        let inp = make_input(
            &probe_bytes[pidx],
            st,
            vec![(X86_DATA_BASE + 0x10, vec![0x11; 16])],
            Some(profile),
        );
        let out = lean.run(&inp);
        let mut diffs = Vec::new();
        if expect_ok {
            if !matches!(out, X86Outcome::Ok(_)) {
                diffs.push(format!("expected Ok, got {}", out.summary()));
            }
        } else if !matches!(out, X86Outcome::Fault(X86FaultKind::Undefined)) {
            diffs.push(format!("expected Fault(Undefined), got {}", out.summary()));
        }
        record_check(name, &probe_bytes[pidx], &out, diffs);
    }

    report.elapsed_secs = start.elapsed().as_secs_f64();
    Ok(report)
}

#[cfg(all(test, target_os = "linux", target_arch = "x86_64"))]
mod tests {
    use super::*;
    use isa_oracle::x86::{X86Policy, diff_x86_with_policy};
    use sail_x86::SailX86Oracle;
    use unicorn_x86::UnicornX86Oracle;
    use x86_native_oracle::NativeX86Oracle;

    use crate::x86_compare::{native_policy, sail_policy, unicorn_policy};
    use crate::x86_lean::ensure_x86_diff_eval_bin;
    use crate::x86_suite::{X86Code, build_test_input};

    /// Verify that every Wave 1 structured test case assembles cleanly via `llvm-mc` and agrees
    /// across physical silicon (`NativeX86Oracle`), `SailX86Oracle`, and `UnicornX86Oracle`.
    #[test]
    fn test_x86_wave1_reference_oracles_agree() {
        let asm = X86Assembler::discover().expect("discover llvm-mc");
        let mut cases = Vec::new();
        add_wave1_cases(&mut cases);
        assert!(cases.len() >= 300, "expected >= 300 Wave 1 cases, got {}", cases.len());

        let snippets: Vec<String> = cases
            .iter()
            .map(|c| match &c.code {
                X86Code::Asm(s) => s.clone(),
                X86Code::Bytes(_) => panic!("expected Asm in Wave 1 cases"),
            })
            .collect();
        let assembled = asm.assemble_batch(&snippets).expect("assemble Wave 1 cases");
        let inputs: Vec<X86TestInput> = cases
            .iter()
            .zip(assembled.iter())
            .map(|(c, b)| build_test_input(c, b.clone()))
            .collect();

        let mut native = NativeX86Oracle::new().expect("init NativeX86Oracle");
        let mut sail = SailX86Oracle::new().expect("init SailX86Oracle");
        let mut unicorn = UnicornX86Oracle::new().expect("init UnicornX86Oracle");

        let n_outs = native.run_batch(&inputs);
        let s_outs = sail.run_batch(&inputs);
        let u_outs = unicorn.run_batch(&inputs);

        // BMI1/BZHI leave AF/PF undefined (and BEXTR also leaves SF undefined).
        let undef_flags_for = |c: &X86TestCase| -> u64 {
            if c.name.starts_with("bextr_") {
                RFLAGS_AF | RFLAGS_PF | RFLAGS_SF
            } else if c.family == "wave1_bmi1" || c.name.starts_with("bzhi_") {
                RFLAGS_AF | RFLAGS_PF
            } else {
                0
            }
        };

        let mut ns_failures = Vec::new();
        let mut nu_quirks = Vec::new();
        for (i, c) in cases.iter().enumerate() {
            let base_policy = X86Policy {
                allow_gp_as_unmapped: c.allow_gp_as_sigsegv,
                extra_undef_flags: c.extra_undef_flags | undef_flags_for(c),
                extra_undef_gpr: c.extra_undef_gpr,
                ..Default::default()
            };
            let n = &n_outs[i];
            let s = &s_outs[i];
            let u = &u_outs[i];
            let single_step_rep =
                c.max_steps == 1 && !c.exit_at_end && crate::x86_compare::is_rep_string_encoding(&assembled[i]);

            let mut ns_policy = sail_policy(&base_policy);
            // Native Linux delivers `#GP` as `SIGSEGV` (`Unmapped`), while Sail reports `#GP` (`Other`).
            ns_policy.allow_gp_as_unmapped = base_policy.allow_gp_as_unmapped;
            let ns_diffs = diff_x86_with_policy(n, s, &ns_policy);
            if !ns_diffs.is_empty() && !single_step_rep {
                ns_failures.push(format!(
                    "[{}] {} (Native vs Sail): native={} sail={} diffs={ns_diffs:?}",
                    c.family,
                    c.name,
                    n.summary(),
                    s.summary()
                ));
            }
            let nu_diffs = diff_x86_with_policy(n, u, &unicorn_policy(&base_policy));
            if !nu_diffs.is_empty() {
                nu_quirks.push(format!(
                    "[{}] {} (Native vs Unicorn): native={} unicorn={} diffs={nu_diffs:?}",
                    c.family,
                    c.name,
                    n.summary(),
                    u.summary()
                ));
            }
            // Sanity check: Native must never return OracleError or Unmodeled.
            if matches!(n, X86Outcome::OracleError(_) | X86Outcome::Unmodeled(_)) {
                ns_failures.push(format!(
                    "[{}] {} unexpected Native outcome: {}",
                    c.family,
                    c.name,
                    n.summary()
                ));
            }
            let _ = native_policy(&base_policy);
        }
        eprintln!(
            "Wave 1 reference check: {} cases | Native vs Sail mismatches={} | Unicorn TCG quirks={}",
            cases.len(),
            ns_failures.len(),
            nu_quirks.len()
        );
        for q in nu_quirks.iter().take(12) {
            eprintln!("  Unicorn quirk: {q}");
        }
        assert!(
            ns_failures.is_empty(),
            "{} Wave 1 Native-vs-Sail mismatches:\n{}",
            ns_failures.len(),
            ns_failures.iter().take(20).cloned().collect::<Vec<_>>().join("\n")
        );
    }

    #[test]
    fn test_x86_cpu_profile_feature_gating() {
        let repo_root = crate::default_repo_root();
        let bin = ensure_x86_diff_eval_bin(&repo_root, None).expect("x86_diff_eval bin");
        let mut lean = LeanX86Oracle::spawn(&bin).expect("spawn LeanX86Oracle");
        let asm = X86Assembler::discover().expect("discover llvm-mc");

        let rep = run_x86_cpu_profile_suite(&mut lean, &asm, None)
            .expect("run x86 CpuProfile feature-gating suite");
        assert!(
            rep.mismatches.is_empty(),
            "CpuProfile feature-gating mismatches:\n{:#?}",
            &rep.mismatches[..rep.mismatches.len().min(20)]
        );
        assert!(
            rep.counts.total_cases >= 80,
            "expected >= 80 CpuProfile cases, got {}",
            rep.counts.total_cases
        );
    }
}
