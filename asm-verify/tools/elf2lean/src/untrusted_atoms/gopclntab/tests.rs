// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Unit tests for `untrusted_atoms::gopclntab` using synthetic byte and ELF64 fixtures.

use std::collections::BTreeMap;
use std::fs;
use std::process::ExitCode;

use object::elf;
use regex::Regex;

use super::cli::{load_hints_dir, run_gopclntab_cli};
use super::emit::{
    EmitLeanOptions, emit_lean_module, render_block_inv, render_summary, render_word_ty,
    sanitize_go_ident,
};
use super::*;

fn push_uleb(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        out.push(b);
        if v == 0 {
            break;
        }
    }
}

fn zigzag(delta: i32) -> u32 {
    ((delta << 1) ^ (delta >> 31)) as u32
}

fn encode_pctab(entries: &[(i32, u32)]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut prev = -1i32;
    for &(val, pcdelta_quanta) in entries {
        let delta = val.wrapping_sub(prev);
        push_uleb(&mut out, zigzag(delta));
        push_uleb(&mut out, pcdelta_quanta);
        prev = val;
    }
    out.push(0);
    out
}

fn encode_bl(from_pc: u64, to_pc: u64) -> u32 {
    let diff = (to_pc as i64 - from_pc as i64) / 4;
    0x9400_0000 | ((diff as u32) & 0x03ff_ffff)
}

fn encode_b(delta_words: i32) -> u32 {
    0x1400_0000 | ((delta_words as u32) & 0x03ff_ffff)
}

fn encode_b_cond(cond: u32, delta_words: i32) -> u32 {
    0x5400_0000 | (((delta_words as u32) & 0x7_ffff) << 5) | (cond & 0xf)
}

fn encode_cbz64(rt: u32, delta_words: i32) -> u32 {
    0xb400_0000 | (((delta_words as u32) & 0x7_ffff) << 5) | (rt & 0x1f)
}

fn encode_tbz(rt: u32, delta_words: i32) -> u32 {
    0x3600_0000 | (((delta_words as u32) & 0x3fff) << 5) | (rt & 0x1f)
}

const NOP: u32 = 0xd503_201f;
const RET: u32 = 0xd65f_03c0;
const BRK0: u32 = 0xd420_0000;
const BR_X9: u32 = 0xd61f_0120;
const BLR_X9: u32 = 0xd63f_0120;
const CMP_SP_X16: u32 = 0xeb30_63ff;

fn put_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn put_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn align_up(buf: &mut Vec<u8>, align: usize) {
    while !buf.len().is_multiple_of(align) {
        buf.push(0);
    }
}

struct SynthSection {
    name: String,
    vaddr: u64,
    flags: u64,
    data: Vec<u8>,
}

/// Build a minimal 64-bit little-endian `EM_AARCH64` ELF with optional `PT_LOAD` headers and
/// optional `.symtab`.
fn build_elf64(sections: &[SynthSection], symbols: &[(&str, u64)], with_phdrs: bool) -> Vec<u8> {
    let ehdr_size = 64usize;
    let phent_size = 56usize;
    let shent_size = 64usize;
    let phnum = if with_phdrs { sections.len() } else { 0 };

    let mut buf = vec![0u8; ehdr_size + phnum * phent_size];
    let mut shstrtab = vec![0u8];
    let add_str = |tab: &mut Vec<u8>, s: &str| -> u32 {
        let off = tab.len() as u32;
        tab.extend_from_slice(s.as_bytes());
        tab.push(0);
        off
    };

    struct Placed {
        name_off: u32,
        sh_type: u32,
        flags: u64,
        vaddr: u64,
        file_off: u64,
        size: u64,
        link: u32,
        info: u32,
        entsize: u64,
    }
    let mut placed = Vec::new();
    for s in sections {
        align_up(&mut buf, 16);
        let file_off = buf.len() as u64;
        buf.extend_from_slice(&s.data);
        placed.push(Placed {
            name_off: add_str(&mut shstrtab, &s.name),
            sh_type: elf::SHT_PROGBITS,
            flags: s.flags,
            vaddr: s.vaddr,
            file_off,
            size: s.data.len() as u64,
            link: 0,
            info: 0,
            entsize: 0,
        });
    }

    if !symbols.is_empty() {
        let mut strtab = vec![0u8];
        let mut symtab = vec![0u8; 24]; // STN_UNDEF
        for &(name, val) in symbols {
            let noff = add_str(&mut strtab, name);
            let mut ent = [0u8; 24];
            ent[0..4].copy_from_slice(&noff.to_le_bytes());
            ent[4] = (elf::STB_GLOBAL << 4) | elf::STT_OBJECT;
            ent[6..8].copy_from_slice(&elf::SHN_ABS.to_le_bytes());
            ent[8..16].copy_from_slice(&val.to_le_bytes());
            symtab.extend_from_slice(&ent);
        }
        align_up(&mut buf, 8);
        let sym_off = buf.len() as u64;
        buf.extend_from_slice(&symtab);
        let str_off = buf.len() as u64;
        buf.extend_from_slice(&strtab);

        let str_shndx = (1 + placed.len() + 1) as u32;
        placed.push(Placed {
            name_off: add_str(&mut shstrtab, ".symtab"),
            sh_type: elf::SHT_SYMTAB,
            flags: 0,
            vaddr: 0,
            file_off: sym_off,
            size: symtab.len() as u64,
            link: str_shndx,
            info: 1,
            entsize: 24,
        });
        placed.push(Placed {
            name_off: add_str(&mut shstrtab, ".strtab"),
            sh_type: elf::SHT_STRTAB,
            flags: 0,
            vaddr: 0,
            file_off: str_off,
            size: strtab.len() as u64,
            link: 0,
            info: 0,
            entsize: 0,
        });
    }

    let shstr_name = add_str(&mut shstrtab, ".shstrtab");
    let shstr_off = buf.len() as u64;
    let shstr_size = shstrtab.len() as u64;
    buf.extend_from_slice(&shstrtab);
    let shstrndx = (1 + placed.len()) as u16;
    placed.push(Placed {
        name_off: shstr_name,
        sh_type: elf::SHT_STRTAB,
        flags: 0,
        vaddr: 0,
        file_off: shstr_off,
        size: shstr_size,
        link: 0,
        info: 0,
        entsize: 0,
    });

    if with_phdrs {
        for (i, p) in placed[..sections.len()].iter().enumerate() {
            let b = ehdr_size + i * phent_size;
            let mut pf = elf::PF_R;
            if p.flags & u64::from(elf::SHF_WRITE) != 0 {
                pf |= elf::PF_W;
            }
            if p.flags & u64::from(elf::SHF_EXECINSTR) != 0 {
                pf |= elf::PF_X;
            }
            put_u32(&mut buf, b, elf::PT_LOAD);
            put_u32(&mut buf, b + 4, pf);
            put_u64(&mut buf, b + 8, p.file_off);
            put_u64(&mut buf, b + 16, p.vaddr);
            put_u64(&mut buf, b + 24, p.vaddr);
            put_u64(&mut buf, b + 32, p.size);
            put_u64(&mut buf, b + 40, p.size);
            put_u64(&mut buf, b + 48, 0x10);
        }
    }

    align_up(&mut buf, 8);
    let shoff = buf.len() as u64;
    let shnum = (1 + placed.len()) as u16;
    buf.extend(std::iter::repeat_n(0u8, shent_size)); // SHN_UNDEF
    for p in &placed {
        let mut sh = vec![0u8; shent_size];
        put_u32(&mut sh, 0, p.name_off);
        put_u32(&mut sh, 4, p.sh_type);
        put_u64(&mut sh, 8, p.flags);
        put_u64(&mut sh, 16, p.vaddr);
        put_u64(&mut sh, 24, p.file_off);
        put_u64(&mut sh, 32, p.size);
        put_u32(&mut sh, 40, p.link);
        put_u32(&mut sh, 44, p.info);
        put_u64(&mut sh, 48, 8);
        put_u64(&mut sh, 56, p.entsize);
        buf.extend_from_slice(&sh);
    }

    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = elf::ELFCLASS64;
    buf[5] = elf::ELFDATA2LSB;
    buf[6] = elf::EV_CURRENT;
    buf[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    buf[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    put_u32(&mut buf, 20, 1);
    put_u64(&mut buf, 32, if with_phdrs { ehdr_size as u64 } else { 0 });
    put_u64(&mut buf, 40, shoff);
    buf[52..54].copy_from_slice(&(ehdr_size as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&(phent_size as u16).to_le_bytes());
    buf[56..58].copy_from_slice(&(phnum as u16).to_le_bytes());
    buf[58..60].copy_from_slice(&(shent_size as u16).to_le_bytes());
    buf[60..62].copy_from_slice(&shnum.to_le_bytes());
    buf[62..64].copy_from_slice(&shstrndx.to_le_bytes());
    buf
}

#[derive(Clone, Copy)]
enum MdMode {
    Symbol,
    GoModuleStripped,
    NoptrdataScan,
    SymbolFallbackNoPhdrs,
    Go120Layout,
    SymbolMismatch,
}

fn build_synthetic_go_elf(mode: MdMode, neg_ptr_bytes: bool) -> Vec<u8> {
    let text_vaddr = 0x10000u64;
    let rodata_vaddr = 0x20000u64;
    let pcln_vaddr = 0x30000u64;
    let md_sec_vaddr = 0x40000u64;

    // 3 functions:
    //   0: runtime.morestack_noctxt @ 0x10000..0x10008 (2 words)
    //   1: main.helper             @ 0x10008..0x10010 (2 words)
    //   2: main.process            @ 0x10010..0x10034 (9 words, last is 0 padding)
    let morestack_addr = text_vaddr;
    let helper_addr = text_vaddr + 0x08;
    let process_addr = text_vaddr + 0x10;
    let text_words: Vec<u32> = vec![
        // runtime.morestack_noctxt
        RET,
        0,
        // main.helper
        RET,
        0,
        // main.process (offsets 0..36)
        CMP_SP_X16,                                   // +0
        encode_b_cond(9, 4),                          // +4: BLS +16 -> +20 (idx 5)
        encode_bl(process_addr + 8, helper_addr),     // +8: BL main.helper
        RET,                                          // +12
        NOP,                                          // +16: unreachable
        NOP,                                          // +20: morestack start
        encode_bl(process_addr + 24, morestack_addr), // +24: BL runtime.morestack_noctxt
        encode_b(-7),                                 // +28: B +0
        0,                                            // +32: trailing padding
    ];
    let mut text = Vec::with_capacity(text_words.len() * 4);
    for w in &text_words {
        text.extend_from_slice(&w.to_le_bytes());
    }
    let etext = text_vaddr + text.len() as u64;

    // .rodata: gcbits [0x02] at offset 0x08, textsectmap[0] at offset 0x10.
    let mut rodata = vec![0u8; 0x10 + 24];
    rodata[0x08] = 0x02;
    put_u64(&mut rodata, 0x10, 0);
    put_u64(&mut rodata, 0x18, text.len() as u64);
    put_u64(&mut rodata, 0x20, text_vaddr);

    // Build .gopclntab (including gofunc data placed inside .gopclntab, matching Go 1.27/1.28).
    let mut pcln = vec![0u8; 72];
    let funcname_off = pcln.len() as u64;
    let mut funcnames = Vec::new();
    let mut add_name = |s: &str| -> i32 {
        let o = funcnames.len() as i32;
        funcnames.extend_from_slice(s.as_bytes());
        funcnames.push(0);
        o
    };
    let n_ms = add_name("runtime.morestack_noctxt");
    let n_helper = add_name("main.helper");
    let n_proc = add_name("main.process");
    let funcnames_len = funcnames.len() as u64;
    pcln.extend_from_slice(&funcnames);
    align_up(&mut pcln, 4);

    let cu_off = pcln.len() as u64;
    let filetab_off = pcln.len() as u64;
    let pctab_off = pcln.len() as u64;
    let mut pctab = vec![0u8]; // offset 0 reserved for absent table
    let pcsp_off = pctab.len() as u32;
    pctab.extend_from_slice(&encode_pctab(&[(0, 2), (80, 2), (0, 4)]));
    let unsafe_off = pctab.len() as u32;
    pctab.extend_from_slice(&encode_pctab(&[
        (-1, 2),
        (-3, 1),
        (-4, 1),
        (-2, 1),
        (-1, 3),
    ]));
    let smidx_off = pctab.len() as u32;
    pctab.extend_from_slice(&encode_pctab(&[(-1, 2), (0, 1), (1, 5)]));
    let pctab_len = pctab.len() as u64;
    pcln.extend_from_slice(&pctab);
    align_up(&mut pcln, 8);

    // Prepare gofunc blob: argsMap (off 0), localsMap (off 12), stackObjects (off 24).
    let mut gofunc = Vec::new();
    let args_off = gofunc.len() as u32;
    gofunc.extend_from_slice(&2i32.to_le_bytes());
    gofunc.extend_from_slice(&1i32.to_le_bytes());
    gofunc.extend_from_slice(&[0x01, 0x00]);
    align_up(&mut gofunc, 4);

    let locals_off = gofunc.len() as u32;
    gofunc.extend_from_slice(&2i32.to_le_bytes());
    gofunc.extend_from_slice(&2i32.to_le_bytes());
    gofunc.extend_from_slice(&[0x00, 0x00]);
    align_up(&mut gofunc, 8);

    let stkobj_off = gofunc.len() as u32;
    gofunc.extend_from_slice(&2u64.to_le_bytes());
    // Record 0: off=-16, size=16, ptrBytes=16 (or -8 when testing rejection), gcdataoff=8
    gofunc.extend_from_slice(&(-16i32).to_le_bytes());
    gofunc.extend_from_slice(&16i32.to_le_bytes());
    gofunc.extend_from_slice(&(if neg_ptr_bytes { -8i32 } else { 16i32 }).to_le_bytes());
    gofunc.extend_from_slice(&8u32.to_le_bytes());
    // Record 1: off=-24, size=8, ptrBytes=0, gcdataoff=0
    gofunc.extend_from_slice(&(-24i32).to_le_bytes());
    gofunc.extend_from_slice(&8i32.to_le_bytes());
    gofunc.extend_from_slice(&0i32.to_le_bytes());
    gofunc.extend_from_slice(&0u32.to_le_bytes());

    let pcln_off = pcln.len() as u64;
    let mut pclntable = vec![0u8; 4 * 8]; // 3 funcs + 1 sentinel
    let push_func = |tbl: &mut Vec<u8>,
                     entry_off: u32,
                     name_off: i32,
                     args: i32,
                     pcsp: u32,
                     pcdata: &[u32],
                     funcdata: &[u32]|
     -> u32 {
        let off = tbl.len() as u32;
        let mut h = vec![0u8; 44];
        put_u32(&mut h, 0, entry_off);
        put_u32(&mut h, 4, name_off as u32);
        put_u32(&mut h, 8, args as u32);
        put_u32(&mut h, 16, pcsp);
        put_u32(&mut h, 28, pcdata.len() as u32);
        h[43] = funcdata.len() as u8;
        tbl.extend_from_slice(&h);
        for &p in pcdata {
            tbl.extend_from_slice(&p.to_le_bytes());
        }
        for &f in funcdata {
            tbl.extend_from_slice(&f.to_le_bytes());
        }
        off
    };
    let f0 = push_func(&mut pclntable, 0x00, n_ms, i32::MIN, 0, &[], &[]);
    let f1 = push_func(&mut pclntable, 0x08, n_helper, 8, 0, &[0], &[FUNCDATA_NIL]);
    let f2 = push_func(
        &mut pclntable,
        0x10,
        n_proc,
        16,
        pcsp_off,
        &[unsafe_off, smidx_off],
        &[args_off, locals_off, stkobj_off],
    );
    for (i, (eo, fo)) in [(0x00, f0), (0x08, f1), (0x10, f2), (text.len() as u32, 0)]
        .into_iter()
        .enumerate()
    {
        put_u32(&mut pclntable, i * 8, eo);
        put_u32(&mut pclntable, i * 8 + 4, fo);
    }
    pcln.extend_from_slice(&pclntable);
    align_up(&mut pcln, 8);
    let gofunc_vaddr = pcln_vaddr + pcln.len() as u64;
    pcln.extend_from_slice(&gofunc);
    let epclntab = pcln_vaddr + pcln.len() as u64;

    // Fill pcHeader.
    put_u32(&mut pcln, 0, GO120_PCLNTAB_MAGIC);
    pcln[6] = 4; // minLC
    pcln[7] = 8; // ptrSize
    put_u64(&mut pcln, 8, 3);
    put_u64(&mut pcln, 16, 1);
    put_u64(&mut pcln, 32, funcname_off);
    put_u64(&mut pcln, 40, cu_off);
    put_u64(&mut pcln, 48, filetab_off);
    put_u64(&mut pcln, 56, pctab_off);
    put_u64(&mut pcln, 64, pcln_off);

    let make_md = |go120: bool| -> Vec<u8> {
        let mut md = vec![0u8; 400];
        put_u64(&mut md, 0, pcln_vaddr);
        put_u64(&mut md, 8, pcln_vaddr + funcname_off);
        put_u64(&mut md, 16, funcnames_len);
        put_u64(&mut md, 24, funcnames_len);
        put_u64(&mut md, 80, pcln_vaddr + pctab_off);
        put_u64(&mut md, 88, pctab_len);
        put_u64(&mut md, 96, pctab_len);
        put_u64(&mut md, 128, pcln_vaddr + pcln_off);
        put_u64(&mut md, 136, 4);
        put_u64(&mut md, 144, 4);
        put_u64(&mut md, 160, text_vaddr);
        put_u64(&mut md, 168, etext);
        put_u64(&mut md, 176, text_vaddr);
        put_u64(&mut md, 184, etext);
        if go120 {
            put_u64(&mut md, 312, rodata_vaddr);
            put_u64(&mut md, 320, gofunc_vaddr);
            put_u64(&mut md, 328, rodata_vaddr + 0x10);
            put_u64(&mut md, 336, 1);
            put_u64(&mut md, 344, 1);
        } else {
            put_u64(&mut md, 336, rodata_vaddr);
            put_u64(&mut md, 344, gofunc_vaddr);
            put_u64(&mut md, 352, epclntab);
            put_u64(&mut md, 360, rodata_vaddr + 0x10);
            put_u64(&mut md, 368, 1);
            put_u64(&mut md, 376, 1);
        }
        md
    };

    let alloc = u64::from(elf::SHF_ALLOC);
    let mut secs = vec![
        SynthSection {
            name: ".text".into(),
            vaddr: text_vaddr,
            flags: alloc | u64::from(elf::SHF_EXECINSTR),
            data: text,
        },
        SynthSection {
            name: ".rodata".into(),
            vaddr: rodata_vaddr,
            flags: alloc,
            data: rodata,
        },
        SynthSection {
            name: ".gopclntab".into(),
            vaddr: pcln_vaddr,
            flags: alloc,
            data: pcln,
        },
    ];
    let mut syms: Vec<(&str, u64)> = Vec::new();
    let mut with_phdrs = true;
    match mode {
        MdMode::Symbol => {
            secs.push(SynthSection {
                name: ".go.module".into(),
                vaddr: md_sec_vaddr,
                flags: alloc | u64::from(elf::SHF_WRITE),
                data: make_md(false),
            });
            syms.extend([
                ("runtime.firstmoduledata", md_sec_vaddr),
                ("runtime.text", text_vaddr),
                ("runtime.etext", etext),
                ("runtime.rodata", rodata_vaddr),
                ("go:func.*", gofunc_vaddr),
                ("runtime.epclntab", epclntab),
            ]);
        }
        MdMode::GoModuleStripped => {
            secs.push(SynthSection {
                name: ".go.module".into(),
                vaddr: md_sec_vaddr,
                flags: alloc | u64::from(elf::SHF_WRITE),
                data: make_md(false),
            });
        }
        MdMode::NoptrdataScan => {
            let mut data = vec![0xaa; 24];
            data.extend_from_slice(&make_md(false));
            secs.push(SynthSection {
                name: ".noptrdata".into(),
                vaddr: md_sec_vaddr,
                flags: alloc | u64::from(elf::SHF_WRITE),
                data,
            });
        }
        MdMode::SymbolFallbackNoPhdrs => {
            with_phdrs = false;
            syms.extend([
                ("runtime.text", text_vaddr),
                ("runtime.rodata", rodata_vaddr),
                ("go:func.*", gofunc_vaddr),
            ]);
        }
        MdMode::Go120Layout => {
            secs.push(SynthSection {
                name: ".noptrdata".into(),
                vaddr: md_sec_vaddr,
                flags: alloc | u64::from(elf::SHF_WRITE),
                data: make_md(true),
            });
        }
        MdMode::SymbolMismatch => {
            secs.push(SynthSection {
                name: ".go.module".into(),
                vaddr: md_sec_vaddr,
                flags: alloc | u64::from(elf::SHF_WRITE),
                data: make_md(false),
            });
            syms.extend([
                ("runtime.firstmoduledata", md_sec_vaddr),
                ("go:func.*", gofunc_vaddr + 0x10),
            ]);
        }
    }
    build_elf64(&secs, &syms, with_phdrs)
}

#[test]
fn pctab_varint_and_zigzag_decoding() {
    assert_eq!(decode_pctab(&[0], 0, 4).unwrap(), (vec![], vec![]));

    let encoded = encode_pctab(&[(-1, 3), (0, 2), (200, 150), (-5, 1)]);
    let mut pctab = vec![0xde];
    pctab.extend_from_slice(&encoded);
    pctab.extend_from_slice(&[0xff, 0xff]); // trailing bytes must not be consumed
    let (ranges, raw) = decode_pctab(&pctab, 1, 4).unwrap();
    assert_eq!(raw, encoded);
    assert_eq!(raw.last(), Some(&0));
    assert_eq!(
        ranges,
        vec![
            PcRange {
                start_off: 0,
                end_off: 12,
                val: -1
            },
            PcRange {
                start_off: 12,
                end_off: 20,
                val: 0
            },
            PcRange {
                start_off: 20,
                end_off: 620,
                val: 200
            },
            PcRange {
                start_off: 620,
                end_off: 624,
                val: -5
            },
        ]
    );

    assert_eq!(
        read_varint_u32(&[0xff, 0xff, 0xff, 0xff, 0x0f]).unwrap(),
        (5, u32::MAX)
    );
    assert!(read_varint_u32(&[0xff, 0xff, 0xff, 0xff, 0x10]).is_err());
    assert!(read_varint_u32(&[0x80, 0x80, 0x80, 0x80, 0x80, 0x00]).is_err());
    assert!(read_varint_u32(&[0x80]).is_err());
    assert!(read_varint_u32(&[]).is_err());
    assert!(decode_pctab(&pctab, 99, 4).is_err());
    assert!(decode_pctab(&pctab, 1, 0).is_err());
    assert!(decode_pctab(&[0, 2, 1], 1, 4).is_err()); // missing terminator

    // Non-canonical `0x80 0x00` matches `runtime.step` (raw `p[0] == 0` check before `readvarint`).
    let (nc_ranges, nc_raw) = decode_pctab(&[0, 2, 1, 0x80, 0x00, 1, 0], 1, 4).unwrap();
    assert_eq!(
        nc_ranges,
        vec![
            PcRange {
                start_off: 0,
                end_off: 4,
                val: 0,
            },
            PcRange {
                start_off: 4,
                end_off: 8,
                val: 0,
            },
        ]
    );
    assert_eq!(nc_raw, vec![2, 1, 0x80, 0x00, 1, 0]);
}

#[test]
fn pc_header_validation() {
    let mut buf = vec![0u8; 80];
    put_u32(&mut buf, 0, GO120_PCLNTAB_MAGIC);
    buf[6] = 4;
    buf[7] = 8;
    put_u64(&mut buf, 64, 72); // nfunc=0 -> 1 sentinel entry (8 bytes)
    assert_eq!(parse_pc_header(&buf).unwrap().magic, GO120_PCLNTAB_MAGIC);

    put_u32(&mut buf, 0, GO118_PCLNTAB_MAGIC);
    assert_eq!(parse_pc_header(&buf).unwrap().magic, GO118_PCLNTAB_MAGIC);

    put_u32(&mut buf, 0, 0xffff_fffb);
    assert!(parse_pc_header(&buf).is_err());

    put_u32(&mut buf, 0, GO120_PCLNTAB_MAGIC);
    buf[4] = 1;
    assert!(parse_pc_header(&buf).is_err());
    buf[4] = 0;

    buf[6] = 0;
    assert!(parse_pc_header(&buf).is_err());
    buf[6] = 4;

    buf[7] = 4;
    assert!(parse_pc_header(&buf).is_err());
    buf[7] = 8;

    put_u64(&mut buf, 8, u64::MAX);
    assert!(parse_pc_header(&buf).is_err());
    put_u64(&mut buf, 8, 1); // needs 16 bytes, only 8 remain
    assert!(parse_pc_header(&buf).is_err());
    put_u64(&mut buf, 8, 0);

    put_u64(&mut buf, 32, 81);
    assert!(parse_pc_header(&buf).is_err());
    assert!(parse_pc_header(&buf[..40]).is_err());
}

#[test]
fn stackmap_parsing_and_edge_cases() {
    let mut b = Vec::new();
    b.extend_from_slice(&2i32.to_le_bytes());
    b.extend_from_slice(&9i32.to_le_bytes());
    b.extend_from_slice(&[0x01, 0x01, 0x00, 0x02, 0xee]);
    let (sm, raw) = parse_stackmap_bytes(&b).unwrap();
    assert_eq!(sm.bytedata, vec![0x01, 0x01, 0x00, 0x02]);
    assert_eq!(raw.len(), 12);

    for (n, nbit) in [(0i32, 0i32), (3, 0), (0, 16)] {
        let mut z = Vec::new();
        z.extend_from_slice(&n.to_le_bytes());
        z.extend_from_slice(&nbit.to_le_bytes());
        let (sm, raw) = parse_stackmap_bytes(&z).unwrap();
        assert!(sm.bytedata.is_empty());
        assert_eq!(raw.len(), 8);
    }

    for (n, nbit) in [(-1, 0), (0, -1), (i32::MAX, i32::MAX), (2, 8)] {
        let mut bad = Vec::new();
        bad.extend_from_slice(&n.to_le_bytes());
        bad.extend_from_slice(&nbit.to_le_bytes());
        assert!(parse_stackmap_bytes(&bad).is_err());
    }
}

#[test]
fn text_addr_multi_section() {
    let bases = ModuleBases {
        source: ModuleDataSource::Symbol,
        layout: "go1.27-1.28".into(),
        moduledata_vaddr: None,
        pclntab_vaddr: 0,
        pclntab_size: 0,
        minpc: 0x1000,
        maxpc: 0x5100,
        text: 0x1000,
        etext: 0x5100,
        rodata: 0,
        gofunc: 0,
        epclntab: 0,
        text_sects: vec![
            TextSect {
                vaddr: 0,
                end: 0x100,
                baseaddr: 0x1000,
            },
            TextSect {
                vaddr: 0x100,
                end: 0x200,
                baseaddr: 0x5000,
            },
        ],
    };
    assert_eq!(bases.text_addr(0x40).unwrap(), 0x1040);
    assert_eq!(bases.text_addr(0x100).unwrap(), 0x5000);
    assert_eq!(bases.text_addr(0x200).unwrap(), 0x5100);
    assert_eq!(bases.func_end_addr(0x40, 0x100).unwrap(), 0x1100);
    assert!(bases.text_addr(0x9000).is_err());
}

#[test]
fn aarch64_body_analysis_branches_and_morestack() {
    let entry = 0x1000u64;
    let mut fmap = BTreeMap::new();
    fmap.insert(0x2000, "runtime.gcWriteBarrier2".to_string());
    fmap.insert(0x3000, "runtime.morestack".to_string());
    let words = vec![
        encode_cbz64(0, 5),            // 0 (+0): -> 5 (+20)
        encode_tbz(1, 6),              // 1 (+4): -> 7 (+28)
        BLR_X9,                        // 2 (+8): fallthrough
        encode_bl(entry + 12, 0x2000), // 3 (+12): noGc
        BR_X9,                         // 4 (+16): stop
        BRK0,                          // 5 (+20): stop
        NOP,                           // 6 (+24): unreachable
        encode_bl(entry + 28, 0x3000), // 7 (+28): morestack (reached via TBZ, no CMP SP, X16)
        encode_b(-8),                  // 8 (+32): -> 0
        0,                             // 9 (+36): trailing pad
    ];
    let (calls, reachable, ms) = analyze_aarch64_body(entry, &words, &fmap);
    assert_eq!(reachable, vec![0, 4, 8, 12, 16, 20, 28, 32]);
    assert_eq!(ms, vec![28]);
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0].kind, CalleeKind::GcWriteBarrier);
    assert_eq!(calls[1].kind, CalleeKind::Morestack);
    assert_eq!(
        classify_callee("runtime.gcWriteBarrier1"),
        CalleeKind::GcWriteBarrier
    );
    assert_eq!(
        classify_callee("runtime.gcWriteBarrier8"),
        CalleeKind::GcWriteBarrier
    );
    assert_eq!(
        classify_callee("runtime.gcWriteBarrier9"),
        CalleeKind::Normal
    );
    assert_eq!(classify_callee("runtime.wbMove"), CalleeKind::NoGc);
    assert_eq!(classify_callee("runtime.wbZero"), CalleeKind::NoGc);
    assert_eq!(classify_callee("runtime.duffzero"), CalleeKind::NoGc);

    // A hint cannot promote a non-gcWriteBarrier1..8 resolved direct call to GcWriteBarrier.
    let wb_move_call = DirectCall {
        pc_off: 16,
        target_addr: 0x4000,
        target_name: Some("runtime.wbMove".to_string()),
        kind: CalleeKind::NoGc,
    };
    let bad_hint = GoVerifyHint {
        func: "main.f".to_string(),
        calls: vec![HintCall {
            pc_off: 16,
            callee: "runtime.wbMove".to_string(),
            kind: Some(CalleeKind::GcWriteBarrier),
            ..HintCall::default()
        }],
        ..GoVerifyHint::default()
    };
    let merged = merge_callees(&[wb_move_call], Some(&bad_hint));
    assert_eq!(merged[0].kind, CalleeKind::NoGc);
}

#[test]
fn synthetic_elf_all_moduledata_modes() {
    let cases = [
        (MdMode::Symbol, ModuleDataSource::Symbol, "go1.27-1.28", 0),
        (
            MdMode::GoModuleStripped,
            ModuleDataSource::GoModuleSection,
            "go1.27-1.28",
            0,
        ),
        (
            MdMode::NoptrdataScan,
            ModuleDataSource::SectionScan,
            "go1.27-1.28",
            0,
        ),
        (
            MdMode::SymbolFallbackNoPhdrs,
            ModuleDataSource::SymbolFallback,
            "symbol-fallback",
            1,
        ),
        (
            MdMode::Go120Layout,
            ModuleDataSource::SectionScan,
            "go1.20-1.26",
            0,
        ),
        (
            MdMode::SymbolMismatch,
            ModuleDataSource::Symbol,
            "go1.27-1.28",
            1,
        ),
    ];
    let mut baseline = None;
    for (mode, want_src, want_layout, want_warns) in cases {
        let elf = build_synthetic_go_elf(mode, false);
        let report = parse_gopclntab(
            &elf,
            &ParseOptions {
                func_filter: None,
                emit_raw: true,
            },
        )
        .unwrap();
        assert_eq!(report.module.source, want_src);
        assert_eq!(report.module.layout, want_layout);
        assert_eq!(report.warnings.len(), want_warns, "{:?}", report.warnings);
        if let Some(ref base) = baseline {
            assert_eq!(&report.functions, base);
        } else {
            baseline = Some(report.functions.clone());
        }
    }

    let elf = build_synthetic_go_elf(MdMode::GoModuleStripped, false);
    let re = Regex::new(r"^main\.process$").unwrap();
    let filtered = parse_gopclntab(
        &elf,
        &ParseOptions {
            func_filter: Some(&re),
            emit_raw: true,
        },
    )
    .unwrap();
    assert_eq!(filtered.functions.len(), 1);
    let p = &filtered.functions[0];
    assert_eq!(
        p.meta.args_map,
        Some(StackMap {
            n: 2,
            nbit: 1,
            bytedata: vec![0x01, 0x00]
        })
    );
    assert_eq!(
        p.meta.locals_map,
        Some(StackMap {
            n: 2,
            nbit: 2,
            bytedata: vec![0x00, 0x00]
        })
    );
    assert_eq!(p.meta.stack_objects.len(), 2);
    assert_eq!(p.meta.stack_objects[0].off, -16);
    assert_eq!(p.meta.stack_objects[0].gcbits, vec![0x02]);
    assert!(p.meta.stack_objects[1].gcbits.is_empty());
    assert_eq!(p.reachable, vec![0, 4, 8, 12, 20, 24, 28]);
    assert_eq!(p.morestack_starts, vec![20]);
    assert_eq!(p.calls[0].target_name.as_deref(), Some("main.helper"));
    assert_eq!(
        p.calls[1].target_name.as_deref(),
        Some("runtime.morestack_noctxt")
    );
    assert_eq!(p.calls[1].kind, CalleeKind::Morestack);
    assert_eq!(
        p.raw.as_ref().unwrap().stk_obj_gcbits,
        vec![vec![0x02], vec![]]
    );

    let sum = filtered.summary();
    assert_eq!(sum.module_total_funcs, 3);
    assert_eq!(sum.funcs, 1);
    assert_eq!(sum.restart1_ranges, 1);
    assert_eq!(sum.restart2_ranges, 1);
    assert_eq!(sum.unsafe_ranges, 1);
    assert_eq!(sum.morestack_calls, 1);
    assert!(render_summary(&filtered).contains("restart1=1 restart2=1"));

    let bad = build_synthetic_go_elf(MdMode::Symbol, true);
    assert!(parse_gopclntab(&bad, &ParseOptions::default()).is_err());
}

#[test]
fn hints_json_lean_emission_and_cli() {
    let hint_json = r#"{
      "func": "main.process",
      "frameSize": 80,
      "goVersion": "go1.28rc1",
      "pkg": "main",
      "slots": [{"name": "local"}],
      "blocks": [{"id": 0}],
      "mergeGroups": [],
      "entryRegs": [
        {"reg": 0, "ty": "ptr"},
        {"reg": 1, "ty": "scalar"},
        {"reg": 2, "ty": {"stackPtr": -16}},
        {"reg": 3, "ty": "derivedPtr:0"},
        {"reg": 4, "ty": "stackPtr", "off": -24},
        {"reg": 5, "ty": "derivedPtr", "base": 1}
      ],
      "entrySlots": [{"off": -8, "ty": "uninit"}, {"fpOffset": 8, "ty": "ptr"}],
      "retRegs": [{"reg": 0, "ty": "scalar"}],
      "stkObjs": [{"off": -16, "size": 16, "ptrBytes": 16, "ptrWords": [0, 1]}],
      "wbRegions": [{"loadOff": 4, "unsafeStart": 8, "unsafeEnd": 12}],
      "calls": [
        {"pcOff": 8, "callee": "main.helper", "kind": "normal", "stackMapIdx": 0,
         "inRegs": [{"reg": 0, "ty": "ptr"}], "outRegs": [{"reg": 0, "ty": "scalar"}]},
        {"pcOff": 12, "callee": "indirect", "inRegs": null, "outRegs": []}
      ]
    }"#;
    let parsed = parse_verify_hints_json(hint_json).unwrap();
    assert_eq!(parsed.len(), 1);
    assert!(parsed[0].extra.contains_key("mergeGroups"));
    assert_eq!(parsed[0].stk_objs[0].to_record().gcbits, vec![0x02]);

    let wide = HintStkObj {
        ptr_words: vec![1, 0, 0, 0, 0, 0, 0, 0, 1],
        ..HintStkObj::default()
    };
    assert_eq!(wide.to_record().gcbits, vec![0x01, 0x01]);
    assert_eq!(render_word_ty(GoWordTy::StackPtr(-16)), ".stackPtr (-16)");
    assert_eq!(sanitize_go_ident("(*Node).Foo"), "fn___Node__Foo");
    assert_eq!(
        render_block_inv(&BlockInv {
            pc_off: 4,
            state: AbsState::default()
        }),
        "{ pcOff := 4, state := { regs := [], slots := [] } }"
    );

    let wrapped = format!(r#"{{"funcs": [{hint_json}]}}"#);
    assert_eq!(parse_verify_hints_json(&wrapped).unwrap(), parsed);

    let tmp = tempfile::tempdir().unwrap();
    let hints_dir = tmp.path().join("hints");
    fs::create_dir_all(hints_dir.join("sub")).unwrap();
    fs::write(hints_dir.join("a.json"), hint_json).unwrap();
    fs::write(hints_dir.join("sub/dup.json"), hint_json).unwrap(); // identical allowed
    let loaded = load_hints_dir(&hints_dir).unwrap();
    assert_eq!(loaded.len(), 1);

    let elf_bytes = build_synthetic_go_elf(MdMode::Symbol, false);
    let report = parse_gopclntab(
        &elf_bytes,
        &ParseOptions {
            func_filter: None,
            emit_raw: true,
        },
    )
    .unwrap();
    let lean = emit_lean_module(
        &report,
        &loaded,
        &EmitLeanOptions {
            namespace: "Test.Go".into(),
            emit_raw: true,
            source_label: Some("synth.elf".into()),
        },
    )
    .unwrap();
    assert!(lean.starts_with("/-\nCopyright 2026 Google LLC\n"));
    assert!(lean.contains("\nmodule\n\npublic import ProofLib.Arm64.Go.StackMapTV\n"));
    assert!(lean.contains("set_option autoImplicit false"));
    assert!(lean.contains("namespace Test.Go"));
    assert!(lean.contains("public section"));
    assert!(lean.contains("argsSize := (-2147483648)"));
    assert!(lean.contains("off := (-16)"));
    assert!(lean.contains("val := (-3)"));
    assert!(lean.contains("main_process_raw : RawGoFuncBytes"));
    assert!(lean.contains(
        "argsMapBytes := some [0x02, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x01, 0x00]"
    ));
    assert!(lean.contains("argsMapBytes := none"));
    assert!(lean.contains("stackObjectsBytes := none"));
    assert!(lean.contains("main_process_entryState : AbsState"));
    assert!(lean.contains("(2, .stackPtr (-16))"));
    assert!(lean.contains("(4, .stackPtr (-24))"));
    assert!(lean.contains("(5, .derivedPtr 1)"));
    assert!(lean.contains("((-8), .uninit), (8, .ptr)"));
    assert!(lean.contains("main_process_retRegs : List (Nat × GoWordTy)"));
    assert!(lean.contains("main_process_hintStkObjs : List StackObjectRecord"));
    assert!(lean.contains("target := some 0x10008"));
    assert!(lean.contains("target := none"));
    assert!(lean.contains("-- indirect"));

    // CLI round-trip.
    let elf_path = tmp.path().join("synth.elf");
    let out_lean = tmp.path().join("out/Meta.lean");
    fs::write(&elf_path, &elf_bytes).unwrap();
    let code = run_gopclntab_cli(&[
        elf_path.to_string_lossy().into_owned(),
        "--format".into(),
        "lean".into(),
        "--emit-raw".into(),
        "--func".into(),
        "^main\\.".into(),
        "--namespace".into(),
        "Test.Go".into(),
        "--hints-dir".into(),
        hints_dir.to_string_lossy().into_owned(),
        "--out".into(),
        out_lean.to_string_lossy().into_owned(),
    ]);
    assert_eq!(code, ExitCode::SUCCESS);
    assert!(
        fs::read_to_string(&out_lean)
            .unwrap()
            .contains("main_process_meta")
    );

    // `gcdataOff` is backfilled from the matching `pcln` record when omitted from the hint.
    assert!(lean.contains(
        "main_process_hintStkObjs : List StackObjectRecord := [\n  { off := (-16), size := 16, ptrBytes := 16, gcdataOff := 0x8, gcbits := [0x02] }\n]"
    ));

    // A non-matching ABI wrapper candidate (frameSize=96 vs max_pcsp=80) is retained and
    // disambiguated away when selecting `main.process`.
    fs::write(
        hints_dir.join("abi0.json"),
        r#"{"func":"main.process","frameSize":96,"retRegs":[{"reg":0,"ty":"ptr"}]}"#,
    )
    .unwrap();
    let multi = load_hints_dir(&hints_dir).unwrap();
    assert_eq!(multi["main.process"].len(), 2);
    let mut warns = Vec::new();
    let resolved = resolve_report_hints(&report, &multi, &mut warns).unwrap();
    assert!(warns.is_empty());
    assert_eq!(resolved[2].unwrap().frame_size, Some(80));
}

#[test]
fn hint_dedup_disambiguation_and_ambiguity() {
    let elf_bytes = build_synthetic_go_elf(MdMode::Symbol, false);
    let report = parse_gopclntab(&elf_bytes, &ParseOptions::default()).unwrap();
    let proc_fn = &report.functions[2]; // main.process: max_pcsp=80, args=16, calls @8 helper, @24 morestack_noctxt
    let helper_fn = &report.functions[1]; // main.helper: max_pcsp=0, args=8, no calls

    // (b) DUPOK: identical body hints differing only in `pkg` collapse to one candidate.
    let tmp = tempfile::tempdir().unwrap();
    let dup_dir = tmp.path().join("dupok");
    fs::create_dir_all(&dup_dir).unwrap();
    fs::write(
        dup_dir.join("a.json"),
        r#"{"func":"type:.eq.Foo","pkg":"pkgA","frameSize":16,"argsSize":16,"blocks":[{"id":1}]}"#,
    )
    .unwrap();
    fs::write(
        dup_dir.join("b.json"),
        r#"{"func":"type:.eq.Foo","pkg":"pkgB","frameSize":16,"argsSize":16,"blocks":[{"id":1}]}"#,
    )
    .unwrap();
    let loaded = load_hints_dir(&dup_dir).unwrap();
    assert_eq!(loaded["type:.eq.Foo"].len(), 1);

    // (a) ABI0 vs ABIInternal disambiguation by frameSize, then argsSize, then calls.
    let by_frame = parse_verify_hints_json(
        r#"[
          {"func":"main.process","frameSize":48,"argsSize":32,"retRegs":[{"reg":0,"ty":"ptr"}]},
          {"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"scalar"}]}
        ]"#,
    )
    .unwrap();
    let mut warns = Vec::new();
    assert_eq!(
        select_hint(proc_fn, &by_frame, &mut warns)
            .unwrap()
            .unwrap()
            .ret_regs[0]
            .ty,
        GoWordTy::Scalar
    );
    assert!(warns.is_empty());

    let by_args = parse_verify_hints_json(
        r#"[
          {"func":"main.process","frameSize":80,"argsSize":32,"retRegs":[{"reg":0,"ty":"ptr"}]},
          {"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"scalar"}]}
        ]"#,
    )
    .unwrap();
    assert_eq!(
        select_hint(proc_fn, &by_args, &mut warns)
            .unwrap()
            .unwrap()
            .ret_regs[0]
            .ty,
        GoWordTy::Scalar
    );

    let by_calls = parse_verify_hints_json(
        r#"[
          {"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"ptr"}],
           "calls":[{"pcOff":8,"callee":"main.process"}]},
          {"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"scalar"}],
           "calls":[{"pcOff":8,"callee":"main.helper"},{"pcOff":24,"callee":"runtime.morestack_noctxt.abi0"}]}
        ]"#,
    )
    .unwrap();
    assert_eq!(
        select_hint(proc_fn, &by_calls, &mut warns)
            .unwrap()
            .unwrap()
            .ret_regs[0]
            .ty,
        GoWordTy::Scalar
    );

    // Extra-only tie warns and picks the first candidate deterministically.
    let extra_only = parse_verify_hints_json(
        r#"[
          {"func":"main.helper","frameSize":0,"argsSize":8,"blocks":[{"id":1,"endOff":4}]},
          {"func":"main.helper","frameSize":0,"argsSize":8,"blocks":[{"id":2,"endOff":28}]}
        ]"#,
    )
    .unwrap();
    let picked = select_hint(helper_fn, &extra_only, &mut warns)
        .unwrap()
        .unwrap();
    assert_eq!(picked.extra["blocks"][0]["id"], 1);
    assert_eq!(warns.len(), 1);

    // (c) Truly ambiguous conflicting hints fail when selected, succeed when filtered out.
    let amb_dir = tmp.path().join("amb");
    fs::create_dir_all(&amb_dir).unwrap();
    fs::write(
        amb_dir.join("1.json"),
        r#"{"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"ptr"}]}"#,
    )
    .unwrap();
    fs::write(
        amb_dir.join("2.json"),
        r#"{"func":"main.process","frameSize":80,"argsSize":16,"retRegs":[{"reg":0,"ty":"scalar"}]}"#,
    )
    .unwrap();
    let amb = load_hints_dir(&amb_dir).unwrap();
    assert!(select_hint(proc_fn, &amb["main.process"], &mut warns).is_err());

    let elf_path = tmp.path().join("synth.elf");
    let out_path = tmp.path().join("out.lean");
    fs::write(&elf_path, &elf_bytes).unwrap();
    let fail_code = run_gopclntab_cli(&[
        elf_path.to_string_lossy().into_owned(),
        "--format".into(),
        "lean".into(),
        "--func".into(),
        "^main\\.process$".into(),
        "--hints-dir".into(),
        amb_dir.to_string_lossy().into_owned(),
        "--out".into(),
        out_path.to_string_lossy().into_owned(),
    ]);
    assert_eq!(fail_code, ExitCode::FAILURE);
    let ok_code = run_gopclntab_cli(&[
        elf_path.to_string_lossy().into_owned(),
        "--format".into(),
        "lean".into(),
        "--func".into(),
        "^main\\.helper$".into(),
        "--hints-dir".into(),
        amb_dir.to_string_lossy().into_owned(),
        "--out".into(),
        out_path.to_string_lossy().into_owned(),
    ]);
    assert_eq!(ok_code, ExitCode::SUCCESS);
}

#[test]
fn wb_unsafe_ranges_expansion_and_stkobj_trimming() {
    let elf_bytes = build_synthetic_go_elf(MdMode::Symbol, false);
    let re = Regex::new(r"^main\.process$").unwrap();
    let report = parse_gopclntab(
        &elf_bytes,
        &ParseOptions {
            func_filter: Some(&re),
            emit_raw: false,
        },
    )
    .unwrap();
    let hints_vec = parse_verify_hints_json(
        r#"{
          "func": "main.process",
          "wbRegions": [
            {"loadOff": 656, "unsafeStart": 664, "unsafeEnd": 684, "unsafeRanges": [[588, 592], [664, 684]]},
            {"loadOff": 80, "unsafeStart": 88, "unsafeEnd": 108, "unsafeRanges": null}
          ]
        }"#,
    )
    .unwrap();
    let mut hints = HintMap::new();
    hints.insert("main.process".into(), hints_vec.clone());
    let lean = emit_lean_module(&report, &hints, &EmitLeanOptions::default()).unwrap();
    assert!(lean.contains(
        "main_process_wbRegions : List WbRegion := [\n  { loadOff := 656, unsafeStart := 588, unsafeEnd := 592 },\n  { loadOff := 656, unsafeStart := 664, unsafeEnd := 684 },\n  { loadOff := 80, unsafeStart := 88, unsafeEnd := 108 }\n]"
    ));
    let ser = serde_json::to_string(&hints_vec[0].wb_regions[1]).unwrap();
    assert!(!ser.contains("unsafeRanges"));

    // Trailing zero words beyond `ptrBytes / 8` are trimmed; non-zero trailing words are preserved.
    let padded = HintStkObj {
        off: -72,
        size: 72,
        ptr_bytes: 64,
        ptr_words: vec![1, 0, 0, 0, 0, 0, 0, 1, 0],
        ..HintStkObj::default()
    };
    assert_eq!(padded.to_record().gcbits, vec![0x81]);
    let bad_tail = HintStkObj {
        off: -72,
        size: 72,
        ptr_bytes: 64,
        ptr_words: vec![1, 0, 0, 0, 0, 0, 0, 0, 1],
        ..HintStkObj::default()
    };
    assert_eq!(bad_tail.to_record().gcbits, vec![0x01, 0x01]);
}

#[test]
fn aarch64_deferreturn_seeded_and_unreachable_literal_pool_ignored() {
    let entry = 0x1000u64;
    let mut fmap = BTreeMap::new();
    fmap.insert(0x2000, "runtime.deferreturn".to_string());
    fmap.insert(0x3000, "main.bogus".to_string());
    let words = vec![
        NOP,                                   // 0 (+0)
        RET,                                   // 1 (+4): normal return
        encode_bl(entry + 8, 0x3000),          // 2 (+8): unreachable inline literal-pool word resembling BL
        encode_bl(entry + 12, 0x2000),         // 3 (+12): deferreturn landing pad!
        RET,                                   // 4 (+16)
    ];
    let (calls, reachable, _) = analyze_aarch64_body_with_defer(entry, &words, 12, &fmap);
    assert_eq!(reachable, vec![0, 4, 12, 16]);
    assert_eq!(calls.len(), 1, "unreachable literal pool word must not be decoded as BL");
    assert_eq!(calls[0].pc_off, 12);
    assert_eq!(calls[0].target_name.as_deref(), Some("runtime.deferreturn"));
}

#[test]
fn pie_rela_dyn_relative_overlay_resolves_moduledata() {
    // Take a working synthetic AArch64 Go ELF, zero out `moduledata`'s pointer fields in-file
    // (as `ld.lld` does for PIE `ET_DYN` binaries), and append a `.rela.dyn` (`SHT_RELA`) section
    // with `R_AARCH64_RELATIVE` entries restoring those pointer fields.
    let base_elf = build_synthetic_go_elf(MdMode::Symbol, false);
    let base_report = parse_gopclntab(&base_elf, &ParseOptions::default()).unwrap();
    let md_vaddr = base_report.module.moduledata_vaddr.unwrap();

    // Locate the file offset of `moduledata` in `base_elf` via its section header.
    let hdr = elf::FileHeader64::<Endianness>::parse(base_elf.as_slice()).unwrap();
    let endian = hdr.endian().unwrap();
    let sh_table = hdr.sections(endian, base_elf.as_slice()).unwrap();
    let mut md_file_off = None;
    for sh in sh_table.iter() {
        let addr = sh.sh_addr(endian);
        let size = sh.sh_size(endian);
        if sh.sh_type(endian) == elf::SHT_PROGBITS && addr <= md_vaddr && md_vaddr < addr + size {
            md_file_off = Some((sh.sh_offset(endian) + (md_vaddr - addr)) as usize);
            break;
        }
    }
    let md_file_off = md_file_off.unwrap();

    // Collect `R_AARCH64_RELATIVE` relocations for all non-zero pointer fields in `moduledata`
    // (pcHeader@0, funcnametab.ptr@8, ftab.ptr@128, minpc@160, maxpc@168, text@176, etext@184,
    // rodata@336, gofunc@344, epclntab@352, textsectmap.ptr@360) and zero them in-file.
    let mut pie_elf = base_elf.clone();
    let mut rela_bytes = Vec::new();
    for field_off in [0usize, 8, 128, 160, 168, 176, 184, 336, 344, 352, 360] {
        let val = u64::from_le_bytes(
            pie_elf[md_file_off + field_off..md_file_off + field_off + 8]
                .try_into()
                .unwrap(),
        );
        pie_elf[md_file_off + field_off..md_file_off + field_off + 8].fill(0);
        // Elf64_Rela: r_offset (8), r_info (8 = R_AARCH64_RELATIVE), r_addend (8)
        rela_bytes.extend_from_slice(&(md_vaddr + field_off as u64).to_le_bytes());
        rela_bytes.extend_from_slice(&u64::from(elf::R_AARCH64_RELATIVE).to_le_bytes());
        rela_bytes.extend_from_slice(&(val as i64).to_le_bytes());
    }
    // Without `.rela.dyn`, parsing must fail because `moduledata` pointers are zeroed.
    assert!(parse_gopclntab(&pie_elf, &ParseOptions::default()).is_err());

    // Append `.rela.dyn` bytes + a new `SHT_RELA` section header (updating `e_shoff`/`e_shnum`).
    let old_shoff = hdr.e_shoff.get(endian) as usize;
    let old_shnum = hdr.e_shnum.get(endian);
    let old_shentsz = hdr.e_shentsize.get(endian) as usize;
    let old_sh_bytes = pie_elf[old_shoff..old_shoff + (old_shnum as usize) * old_shentsz].to_vec();
    align_up(&mut pie_elf, 8);
    let rela_off = pie_elf.len() as u64;
    pie_elf.extend_from_slice(&rela_bytes);
    align_up(&mut pie_elf, 8);
    let new_shoff = pie_elf.len() as u64;
    pie_elf.extend_from_slice(&old_sh_bytes);
    let mut sh_rela = vec![0u8; 64];
    put_u32(&mut sh_rela, 4, elf::SHT_RELA);
    put_u64(&mut sh_rela, 24, rela_off);
    put_u64(&mut sh_rela, 32, rela_bytes.len() as u64);
    put_u64(&mut sh_rela, 48, 8);
    put_u64(&mut sh_rela, 56, 24);
    pie_elf.extend_from_slice(&sh_rela);
    put_u64(&mut pie_elf, 40, new_shoff);
    pie_elf[60..62].copy_from_slice(&(old_shnum + 1).to_le_bytes());

    let pie_report = parse_gopclntab(&pie_elf, &ParseOptions::default())
        .expect("ld.lld PIE ELF with R_AARCH64_RELATIVE .rela.dyn should parse cleanly");
    assert_eq!(pie_report.functions.len(), base_report.functions.len());
    assert_eq!(pie_report.module.rodata, base_report.module.rodata);
    assert_eq!(pie_report.module.gofunc, base_report.module.gofunc);
}

#[test]
fn go118_magic_uses_go118_func_and_moduledata_offsets() {
    let text_vaddr = 0x10000u64;
    let rodata_vaddr = 0x20000u64;
    let pcln_vaddr = 0x30000u64;
    let md_vaddr = 0x40000u64;

    let text: Vec<u8> = [RET, 0u32]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    let rodata = vec![0u8; 32];

    // Minimal Go 1.18 `.gopclntab` with `GO118_PCLNTAB_MAGIC` and 40-byte `_func` header.
    let mut pcln = vec![0u8; 72];
    let funcname_off = pcln.len() as u64;
    pcln.extend_from_slice(b"main.go118\0");
    align_up(&mut pcln, 4);
    let cu_off = pcln.len() as u64;
    let filetab_off = pcln.len() as u64;
    let pctab_off = pcln.len() as u64;
    let pcsp_off = 1u32;
    pcln.push(0); // sentinel 0
    pcln.extend_from_slice(&encode_pctab(&[(0, 2)]));
    align_up(&mut pcln, 4);
    let pcln_off = pcln.len() as u64;
    // ftab: 1 func + sentinel = 16 bytes
    let func_off = 16u32;
    pcln.extend_from_slice(&0u32.to_le_bytes());
    pcln.extend_from_slice(&func_off.to_le_bytes());
    pcln.extend_from_slice(&(text.len() as u32).to_le_bytes());
    pcln.extend_from_slice(&0u32.to_le_bytes());
    // 40-byte Go 1.18 `_func` header: funcID@36=0, flags@37=1, nfuncdata@39=0
    let mut fhdr = vec![0u8; 40];
    put_u32(&mut fhdr, 0, 0); // entryOff
    put_u32(&mut fhdr, 4, 0); // nameOff
    put_u32(&mut fhdr, 16, pcsp_off); // pcsp
    fhdr[36] = 7; // funcID
    fhdr[37] = 1; // flags
    fhdr[39] = 0; // nfuncdata
    pcln.extend_from_slice(&fhdr);

    // Patch pcHeader (72 bytes)
    put_u32(&mut pcln, 0, GO118_PCLNTAB_MAGIC);
    pcln[6] = 4; // minLC
    pcln[7] = 8; // ptrSize
    put_u64(&mut pcln, 8, 1); // nfunc
    put_u64(&mut pcln, 24, text_vaddr);
    put_u64(&mut pcln, 32, funcname_off);
    put_u64(&mut pcln, 40, cu_off);
    put_u64(&mut pcln, 48, filetab_off);
    put_u64(&mut pcln, 56, pctab_off);
    put_u64(&mut pcln, 64, pcln_off);

    // Go 1.18 `moduledata`: rodata@296, gofunc@304, textsectmap@312 (empty slice)
    let mut md = vec![0u8; 336];
    put_u64(&mut md, 0, pcln_vaddr);
    put_u64(&mut md, 8, pcln_vaddr + funcname_off);
    put_u64(&mut md, 16, 11);
    put_u64(&mut md, 128, pcln_vaddr + pcln_off);
    put_u64(&mut md, 136, 2);
    put_u64(&mut md, 160, text_vaddr);
    put_u64(&mut md, 168, text_vaddr + text.len() as u64);
    put_u64(&mut md, 176, text_vaddr);
    put_u64(&mut md, 184, text_vaddr + text.len() as u64);
    put_u64(&mut md, 296, rodata_vaddr);
    put_u64(&mut md, 304, pcln_vaddr);

    let elf_bytes = build_elf64(
        &[
            SynthSection {
                name: ".text".into(),
                vaddr: text_vaddr,
                flags: u64::from(elf::SHF_ALLOC | elf::SHF_EXECINSTR),
                data: text,
            },
            SynthSection {
                name: ".rodata".into(),
                vaddr: rodata_vaddr,
                flags: u64::from(elf::SHF_ALLOC),
                data: rodata,
            },
            SynthSection {
                name: ".gopclntab".into(),
                vaddr: pcln_vaddr,
                flags: u64::from(elf::SHF_ALLOC),
                data: pcln,
            },
            SynthSection {
                name: ".noptrdata".into(),
                vaddr: md_vaddr,
                flags: u64::from(elf::SHF_ALLOC | elf::SHF_WRITE),
                data: md,
            },
        ],
        &[("runtime.firstmoduledata", md_vaddr)],
        true,
    );
    let rep = parse_gopclntab(&elf_bytes, &ParseOptions::default())
        .expect("Go 1.18 magic should parse with Go 1.18 _func and moduledata offsets");
    assert_eq!(rep.module.layout, "go1.18-1.19");
    assert_eq!(rep.module.rodata, rodata_vaddr);
    assert_eq!(rep.module.gofunc, pcln_vaddr);
    assert_eq!(rep.functions.len(), 1);
    assert_eq!(rep.functions[0].meta.name, "main.go118");
    assert_eq!(rep.functions[0].meta.func_id, 7);
    assert_eq!(rep.functions[0].meta.flags, 1);
}
