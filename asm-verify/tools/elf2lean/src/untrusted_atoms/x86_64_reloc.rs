// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Pure x86-64 little-endian relocation patchers, range predicates, GOT relaxation checkers, and
//! ELF slice-matching verifiers (`[OUTSIDE TCB]`).
//!
//! Mirrors the 4-byte / 8-byte little-endian relocation encoding, range checks, and patching
//! definitions in `X86/Trusted/Object/Reloc.lean`.

use std::collections::{BTreeMap, BTreeSet};

use crate::trusted_common::RelocKind;
use crate::untrusted_atoms::{AtomIdIr, CodeAtomIr, RelocSiteIr, TargetRefIr};

/// Signed 32-bit integer range `[-2^31, 2^31)` (`X86.Obj.inSigned32Range`).
pub fn in_signed32_range(v: i128) -> bool {
    -(1i128 << 31) <= v && v < (1i128 << 31)
}

/// Unsigned 32-bit integer range `[0, 2^32)` (`X86.Obj.inUnsigned32Range`).
pub fn in_unsigned32_range(v: i128) -> bool {
    0 <= v && v < (1i128 << 32)
}

/// Read a 4-byte little-endian `u32` from `bytes` at `off` (0-padded when truncated).
pub fn word32_of_bytes_le(bytes: &[u8], off: usize) -> u32 {
    let mut b = [0u8; 4];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = bytes.get(off + i).copied().unwrap_or(0);
    }
    u32::from_le_bytes(b)
}

/// Read an 8-byte little-endian `u64` from `bytes` at `off` (0-padded when truncated).
pub fn word64_of_bytes_le(bytes: &[u8], off: usize) -> u64 {
    let mut b = [0u8; 8];
    for (i, slot) in b.iter_mut().enumerate() {
        *slot = bytes.get(off + i).copied().unwrap_or(0);
    }
    u64::from_le_bytes(b)
}

/// Range predicate matching `X86.Obj.relocInRange`.
///
/// For `Tpoff32` / `Dtpoff32` / `Dtpoff64` / `Tlsgd`, `target` is the signed TLS offset relative
/// to the thread pointer (`S - tp_offset` in two's complement).
pub fn reloc_in_range(kind: RelocKind, place: u64, target: u64, addend: i64) -> bool {
    let s_plus_a: i128 = (target as i128) + (addend as i128);
    let pc_rel_val: i128 = ((target.wrapping_sub(place) as i64) as i128) + (addend as i128);
    let signed_target_plus_a: i128 = ((target as i64) as i128) + (addend as i128);
    match kind {
        RelocKind::Abs64 | RelocKind::Dtpoff64 | RelocKind::Tlsld => true,
        RelocKind::Pc32
        | RelocKind::Plt32
        | RelocKind::Gotpcrel
        | RelocKind::Gotpcrelx
        | RelocKind::RexGotpcrelx => in_signed32_range(pc_rel_val),
        RelocKind::Abs32 => in_unsigned32_range(s_plus_a),
        RelocKind::Abs32s | RelocKind::Tpoff32 | RelocKind::Dtpoff32 | RelocKind::Got32 => {
            in_signed32_range(signed_target_plus_a)
        }
        RelocKind::Tlsgd => in_signed32_range(signed_target_plus_a + 4),
        _ => false,
    }
}

/// Compute the 32-bit little-endian relocation word matching `X86.Obj.relocWord32`.
pub fn reloc_word32(kind: RelocKind, place: u64, target: u64, addend: i64) -> u32 {
    let add64 = addend as u64;
    match kind {
        RelocKind::Pc32
        | RelocKind::Plt32
        | RelocKind::Gotpcrel
        | RelocKind::Gotpcrelx
        | RelocKind::RexGotpcrelx => target.wrapping_add(add64).wrapping_sub(place) as u32,
        RelocKind::Abs32
        | RelocKind::Abs32s
        | RelocKind::Tpoff32
        | RelocKind::Dtpoff32
        | RelocKind::Got32
        | RelocKind::Abs64
        | RelocKind::Dtpoff64 => target.wrapping_add(add64) as u32,
        RelocKind::Tlsgd => target.wrapping_add(addend.wrapping_add(4) as u64) as u32,
        RelocKind::Tlsld => 0,
        _ => 0,
    }
}

/// Compute the 64-bit little-endian relocation word matching `X86.Obj.relocWord64`.
pub fn reloc_word64(target: u64, addend: i64) -> u64 {
    target.wrapping_add(addend as u64)
}

/// Compute the 4-byte or 8-byte little-endian relocation patch bytes matching
/// `X86.Obj.relocPatchBytes`, returning `None` for non-x86-64 relocation kinds.
pub fn reloc_patch_bytes(kind: RelocKind, place: u64, target: u64, addend: i64) -> Option<Vec<u8>> {
    match kind {
        RelocKind::Abs64 | RelocKind::Dtpoff64 => {
            Some(reloc_word64(target, addend).to_le_bytes().to_vec())
        }
        RelocKind::Pc32
        | RelocKind::Plt32
        | RelocKind::Got32
        | RelocKind::Gotpcrel
        | RelocKind::Abs32
        | RelocKind::Abs32s
        | RelocKind::Tpoff32
        | RelocKind::Tlsgd
        | RelocKind::Tlsld
        | RelocKind::Dtpoff32
        | RelocKind::Gotpcrelx
        | RelocKind::RexGotpcrelx => {
            Some(reloc_word32(kind, place, target, addend).to_le_bytes().to_vec())
        }
        _ => None,
    }
}

/// Apply an x86-64 relocation at byte offset `off` inside `bytes` (`X86.Obj.applyReloc`).
/// Returns `None` if `kind` is unsupported or `off + width > bytes.len()`.
pub fn apply_reloc(
    bytes: &[u8],
    off: usize,
    kind: RelocKind,
    place: u64,
    target: u64,
    addend: i64,
) -> Option<Vec<u8>> {
    let patch = reloc_patch_bytes(kind, place, target, addend)?;
    if off.checked_add(patch.len())? > bytes.len() {
        return None;
    }
    let mut out = bytes.to_vec();
    out[off..off + patch.len()].copy_from_slice(&patch);
    Some(out)
}

/// Compute the 4-byte little-endian `R_X86_64_TPOFF32` patch `S + A - tp_offset` with signed
/// 32-bit range validation.
pub fn tpoff32_patch(sym_tls_off: u64, tp_offset: u64, addend: i64) -> Option<[u8; 4]> {
    let val = (sym_tls_off as i128) + (addend as i128) - (tp_offset as i128);
    in_signed32_range(val).then(|| (val as i32 as u32).to_le_bytes())
}

/// Linker relaxation performed on a `GOTPCREL` / `GOTPCRELX` / `REX_GOTPCRELX` site.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GotRelaxKind {
    /// `mov sym@GOTPCREL(%rip), %reg` (`48 8b` / `4c 8b` / `8b`) → `lea sym(%rip), %reg` (`48 8d` / `4c 8d` / `8d`).
    MovToLea,
    /// `mov sym@GOTPCREL(%rip), %reg` → `mov $sym, %reg` (`48 c7` / `49 c7` / `c7`) in non-PIC static links.
    MovToImm32 { has_rex: bool },
    /// `call *sym@GOTPCREL(%rip)` (`ff 15 disp32`) → `addr32 call rel32` (`67 e8 rel32`).
    CallAddr32,
    /// `call *sym@GOTPCREL(%rip)` (`ff 15 disp32`) → `call rel32; nop` (`e8 rel32 90`).
    CallNop,
    /// `jmp *sym@GOTPCREL(%rip)` (`ff 25 disp32`) → `addr32 jmp rel32` (`67 e9 rel32`).
    JmpAddr32,
    /// `jmp *sym@GOTPCREL(%rip)` (`ff 25 disp32`) → `jmp rel32; nop` (`e9 rel32 90` / `66`).
    JmpNop,
}

/// Detect whether the linker relaxed a GOT-relative relocation site at `off` in `orig` into
/// `elf_slice`.
pub fn detect_got_relaxation(
    orig: &[u8],
    elf_slice: &[u8],
    off: usize,
    kind: RelocKind,
) -> Option<GotRelaxKind> {
    if !kind.is_x86_got_pcrel()
        || off < 2
        || off.checked_add(4)? > orig.len()
        || orig.len() != elf_slice.len()
    {
        return None;
    }
    let op_orig = orig[off - 2];
    let modrm_orig = orig[off - 1];
    let op_elf = elf_slice[off - 2];
    let modrm_elf = elf_slice[off - 1];

    // `MOV r, [rip + disp32]` (`8b` with ModRM mod=00, rm=101).
    if op_orig == 0x8b && (modrm_orig & 0xc7) == 0x05 {
        if op_elf == 0x8d && modrm_elf == modrm_orig {
            return Some(GotRelaxKind::MovToLea);
        }
        if op_elf == 0xc7 {
            let reg = (modrm_orig >> 3) & 0x7;
            if modrm_elf == (0xc0 | reg) {
                let has_rex = off >= 3 && (orig[off - 3] & 0xf0) == 0x40;
                if !has_rex {
                    return Some(GotRelaxKind::MovToImm32 { has_rex: false });
                }
                let rex_orig = orig[off - 3];
                let expected_rex = (rex_orig & !0x04) | ((rex_orig >> 2) & 0x01);
                if elf_slice[off - 3] == expected_rex {
                    return Some(GotRelaxKind::MovToImm32 { has_rex: true });
                }
            }
        }
    }

    // `CALL *sym@GOTPCREL(%rip)` (`ff 15 disp32`).
    if op_orig == 0xff && modrm_orig == 0x15 {
        if op_elf == 0x67 && modrm_elf == 0xe8 {
            return Some(GotRelaxKind::CallAddr32);
        }
        if op_elf == 0xe8 && elf_slice[off + 3] == 0x90 {
            return Some(GotRelaxKind::CallNop);
        }
    }

    // `JMP *sym@GOTPCREL(%rip)` (`ff 25 disp32`).
    if op_orig == 0xff && modrm_orig == 0x25 {
        if op_elf == 0x67 && modrm_elf == 0xe9 {
            return Some(GotRelaxKind::JmpAddr32);
        }
        if op_elf == 0xe9 && matches!(elf_slice[off + 3], 0x90 | 0x66) {
            return Some(GotRelaxKind::JmpNop);
        }
    }

    None
}

/// Whether the linker relaxed the GOT-relative site at `off` (so no `.got` slot is referenced).
pub fn is_got_relaxed(orig: &[u8], elf_slice: &[u8], off: usize, kind: RelocKind) -> bool {
    detect_got_relaxation(orig, elf_slice, off, kind).is_some()
}

/// 12-byte prefix of the 16-byte static Local-Exec `TLSGD -> LE` relaxation:
/// `movq %fs:0x0, %rax; leaq <tpoff32>(%rax), %rax`.
pub const TLSGD_LE16_PREFIX: [u8; 12] = [
    0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x80,
];

/// 12-byte static Local-Exec `TLSLD -> LE` relaxation (PLT call):
/// `data16 data16 data16 movq %fs:0x0, %rax`.
pub const TLSLD_LE12_BYTES: [u8; 12] = [
    0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00,
];

/// 13-byte static Local-Exec `TLSLD -> LE` relaxation (`-fno-plt` GOT call or `addr32 call`):
/// `data16 data16 data16 data16 movq %fs:0x0, %rax`.
pub const TLSLD_LE13_BYTES: [u8; 13] = [
    0x66, 0x66, 0x66, 0x66, 0x64, 0x48, 0x8b, 0x04, 0x25, 0x00, 0x00, 0x00, 0x00,
];

/// Compute the 16-byte static Local-Exec instruction sequence for `R_X86_64_TLSGD` (`X86.Obj.tlsGdLe16Bytes`).
pub fn tlsgd_le16_bytes(tpoff32: u32) -> [u8; 16] {
    let mut out = [0u8; 16];
    out[..12].copy_from_slice(&TLSGD_LE16_PREFIX);
    out[12..16].copy_from_slice(&tpoff32.to_le_bytes());
    out
}

/// Static Local-Exec (LE) linker relaxation performed on a `TLSGD` or `TLSLD` sequence paired
/// with a `__tls_get_addr` call (`X86.ObjLink.TlsRelaxKind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlsRelaxKind {
    /// 16-byte `TLSGD` + `66 66 48 e8` (`call __tls_get_addr@PLT`) → `mov %fs:0, %rax; lea tpoff32(%rax), %rax`.
    GdToLePlt,
    /// 16-byte `TLSGD` + `66 48 ff 15` (`call *__tls_get_addr@GOTPCREL(%rip)`) → `mov %fs:0, %rax; lea tpoff32(%rax), %rax`.
    GdToLeGot,
    /// 12-byte `TLSLD` + `e8` (`call __tls_get_addr@PLT`) → `66 66 66 mov %fs:0, %rax`.
    LdToLe12Plt,
    /// 13-byte `TLSLD` + `ff 15` (`call *__tls_get_addr@GOTPCREL(%rip)`) → `66 66 66 66 mov %fs:0, %rax`.
    LdToLe13Got,
    /// 13-byte `TLSLD` + `67 e8` (`addr32 call __tls_get_addr@PLT`) → `66 66 66 66 mov %fs:0, %rax`.
    LdToLe13Addr32,
}

/// Whether `r` is the `__tls_get_addr` call relocation (`PLT32` or `GOTPCREL*`, addend `-4`)
/// paired with a preceding `R_X86_64_TLSGD` or `R_X86_64_TLSLD` relocation.
pub fn is_tls_get_addr_call_reloc(r: &RelocSiteIr) -> bool {
    matches!(&r.target, TargetRefIr::Sym { name, .. } if name == "__tls_get_addr")
        && r.addend == -4
        && (r.kind == RelocKind::Plt32 || r.kind.is_x86_got_pcrel())
}

/// Check whether `(r1, r2)` in `orig` forms a valid `TLSGD` + `__tls_get_addr` call template
/// spanning `[r1.offset - 4, r1.offset + 12)`.
pub fn is_tls_gd_pair_template(orig: &[u8], r1: &RelocSiteIr, r2: &RelocSiteIr) -> Option<TlsRelaxKind> {
    if r1.kind != RelocKind::Tlsgd || !is_tls_get_addr_call_reloc(r2) {
        return None;
    }
    let off = r1.offset as usize;
    if r2.offset != r1.offset.checked_add(8)? || off < 4 || off.checked_add(12)? > orig.len() {
        return None;
    }
    if orig[off - 4..off] != [0x66, 0x48, 0x8d, 0x3d] {
        return None;
    }
    let call_op = &orig[off + 4..off + 8];
    if call_op == [0x66, 0x66, 0x48, 0xe8] && r2.kind == RelocKind::Plt32 {
        Some(TlsRelaxKind::GdToLePlt)
    } else if call_op == [0x66, 0x48, 0xff, 0x15] && r2.kind.is_x86_got_pcrel() {
        Some(TlsRelaxKind::GdToLeGot)
    } else {
        None
    }
}

/// Check whether `(r1, r2)` in `orig` forms a valid `TLSLD` + `__tls_get_addr` call template
/// spanning `[r1.offset - 3, r1.offset + 9)` (12-byte PLT) or `[r1.offset - 3, r1.offset + 10)`
/// (13-byte GOT / `addr32 call`).
pub fn is_tls_ld_pair_template(orig: &[u8], r1: &RelocSiteIr, r2: &RelocSiteIr) -> Option<TlsRelaxKind> {
    if r1.kind != RelocKind::Tlsld || !is_tls_get_addr_call_reloc(r2) {
        return None;
    }
    let off = r1.offset as usize;
    if off < 3 || off.checked_add(9)? > orig.len() {
        return None;
    }
    if orig[off - 3..off] != [0x48, 0x8d, 0x3d] {
        return None;
    }
    if r2.offset == r1.offset.checked_add(5)?
        && r2.kind == RelocKind::Plt32
        && orig[off + 4] == 0xe8
    {
        return Some(TlsRelaxKind::LdToLe12Plt);
    }
    if r2.offset == r1.offset.checked_add(6)? && off.checked_add(10)? <= orig.len() {
        let call_op = &orig[off + 4..off + 6];
        if call_op == [0xff, 0x15] && r2.kind.is_x86_got_pcrel() {
            return Some(TlsRelaxKind::LdToLe13Got);
        }
        if call_op == [0x67, 0xe8] && r2.kind == RelocKind::Plt32 {
            return Some(TlsRelaxKind::LdToLe13Addr32);
        }
    }
    None
}

/// Detect whether `(r1, r2)` was relaxed by `ld.lld` from `R_X86_64_TLSGD` to 16-byte Local-Exec
/// in `elf_slice`.
pub fn detect_tls_gd_relax(
    orig: &[u8],
    elf_slice: &[u8],
    r1: &RelocSiteIr,
    r2: &RelocSiteIr,
) -> Option<TlsRelaxKind> {
    if orig.len() != elf_slice.len() {
        return None;
    }
    let kind = is_tls_gd_pair_template(orig, r1, r2)?;
    let off = r1.offset as usize;
    if elf_slice[off - 4..off + 8] == TLSGD_LE16_PREFIX {
        Some(kind)
    } else {
        None
    }
}

/// Detect whether `(r1, r2)` was relaxed by `ld.lld` from `R_X86_64_TLSLD` to 12-byte or 13-byte
/// Local-Exec in `elf_slice`.
pub fn detect_tls_ld_relax(
    orig: &[u8],
    elf_slice: &[u8],
    r1: &RelocSiteIr,
    r2: &RelocSiteIr,
) -> Option<TlsRelaxKind> {
    if orig.len() != elf_slice.len() {
        return None;
    }
    let kind = is_tls_ld_pair_template(orig, r1, r2)?;
    let off = r1.offset as usize;
    match kind {
        TlsRelaxKind::LdToLe12Plt => {
            (elf_slice[off - 3..off + 9] == TLSLD_LE12_BYTES).then_some(kind)
        }
        TlsRelaxKind::LdToLe13Got | TlsRelaxKind::LdToLe13Addr32 => {
            (elf_slice[off - 3..off + 10] == TLSLD_LE13_BYTES).then_some(kind)
        }
        TlsRelaxKind::GdToLePlt | TlsRelaxKind::GdToLeGot => None,
    }
}

/// Return the offsets of all `__tls_get_addr` call relocations in `c` that are paired with a
/// preceding `R_X86_64_TLSGD` or `R_X86_64_TLSLD` relocation (and thus absorbed by static LE
/// relaxation without requiring `__tls_get_addr` in the linked binary's `.symtab` or `.got`).
pub fn paired_tls_call_reloc_offsets(c: &CodeAtomIr) -> BTreeSet<u64> {
    let mut sorted: Vec<&RelocSiteIr> = c.relocs.iter().collect();
    sorted.sort_by_key(|r| r.offset);
    let mut out = BTreeSet::new();
    let mut i = 0;
    while i + 1 < sorted.len() {
        let r1 = sorted[i];
        let r2 = sorted[i + 1];
        if is_tls_gd_pair_template(&c.bytes, r1, r2).is_some()
            || is_tls_ld_pair_template(&c.bytes, r1, r2).is_some()
        {
            out.insert(r2.offset);
            i += 2;
        } else {
            i += 1;
        }
    }
    out
}

/// Check that every non-relocation byte of an x86-64 [`CodeAtomIr`] matches `elf_slice`,
/// permitting linker-rewritten prefix/opcode bytes around `GOTPCREL*`, `TLSGD`, and `TLSLD` sites.
pub fn code_template_matches(c: &CodeAtomIr, elf_slice: &[u8]) -> bool {
    if elf_slice.len() != c.bytes.len() {
        return false;
    }
    let mut covered = vec![false; c.bytes.len()];
    for r in &c.relocs {
        let Some(width) = r.kind.x86_patch_bytes() else {
            return false;
        };
        let off = r.offset as usize;
        if off.checked_add(width).is_none_or(|end| end > c.bytes.len()) {
            return false;
        }
        for slot in &mut covered[off..off + width] {
            *slot = true;
        }
        if r.kind.is_x86_got_pcrel() {
            let lead = if off >= 3 && (c.bytes[off - 3] & 0xf0) == 0x40 {
                3
            } else {
                off.min(2)
            };
            for slot in &mut covered[off - lead..off] {
                *slot = true;
            }
        } else if r.kind == RelocKind::Tlsgd {
            if off >= 4 && off + 12 <= c.bytes.len() {
                for slot in &mut covered[off - 4..off + 12] {
                    *slot = true;
                }
            }
        } else if r.kind == RelocKind::Tlsld && off >= 3 {
            let end = if off + 10 <= c.bytes.len()
                && matches!(&c.bytes[off + 4..off + 6], [0xff, 0x15] | [0x67, 0xe8])
            {
                off + 10
            } else if off + 9 <= c.bytes.len() && c.bytes[off + 4] == 0xe8 {
                off + 9
            } else {
                off + width
            };
            for slot in &mut covered[off - 3..end] {
                *slot = true;
            }
        }
    }
    for i in 0..c.bytes.len() {
        if !covered[i] && elf_slice[i] != c.bytes[i] {
            return false;
        }
    }
    true
}

/// Decode the target virtual address implied by an x86-64 code relocation in `elf_slice`.
///
/// Returns `(decoded_addr, include_addend)` matching `decode_code_implied_atom_targets`:
/// when `include_addend` is `true`, callers subtract `r.addend` to recover the symbol address;
/// when `false`, `decoded_addr` is already the symbol base address.
pub fn decode_implied_code_target<F>(
    orig: &[u8],
    elf_slice: &[u8],
    pc: u64,
    r: &RelocSiteIr,
    read_got_u64: F,
) -> Option<(u64, bool)>
where
    F: Fn(u64) -> Option<u64>,
{
    let off = r.offset as usize;
    match r.kind {
        RelocKind::Pc32 | RelocKind::Plt32 => {
            if off + 4 > elf_slice.len() {
                return None;
            }
            let disp = (word32_of_bytes_le(elf_slice, off) as i32) as i64;
            Some((pc.wrapping_add(disp as u64), true))
        }
        RelocKind::Abs32 => {
            if off + 4 > elf_slice.len() {
                return None;
            }
            Some((word32_of_bytes_le(elf_slice, off) as u64, true))
        }
        RelocKind::Abs32s => {
            if off + 4 > elf_slice.len() {
                return None;
            }
            let val = (word32_of_bytes_le(elf_slice, off) as i32) as i64;
            Some((val as u64, true))
        }
        RelocKind::Abs64 => {
            if off + 8 > elf_slice.len() {
                return None;
            }
            Some((word64_of_bytes_le(elf_slice, off), true))
        }
        RelocKind::Gotpcrel | RelocKind::Gotpcrelx | RelocKind::RexGotpcrelx => {
            if off + 4 > elf_slice.len() {
                return None;
            }
            match detect_got_relaxation(orig, elf_slice, off, r.kind) {
                Some(GotRelaxKind::MovToLea | GotRelaxKind::CallAddr32 | GotRelaxKind::JmpAddr32) => {
                    let disp = (word32_of_bytes_le(elf_slice, off) as i32) as i64;
                    Some((pc.wrapping_add(disp as u64), true))
                }
                Some(GotRelaxKind::CallNop | GotRelaxKind::JmpNop) => {
                    let disp = (word32_of_bytes_le(elf_slice, off - 1) as i32) as i64;
                    let addr = pc
                        .wrapping_add(disp as u64)
                        .wrapping_sub(r.addend.wrapping_add(1) as u64);
                    Some((addr, false))
                }
                Some(GotRelaxKind::MovToImm32 { .. }) => {
                    let val = (word32_of_bytes_le(elf_slice, off) as i32) as i64;
                    let eff_add = r.addend.wrapping_add(4);
                    Some(((val as u64).wrapping_sub(eff_add as u64), false))
                }
                None => {
                    let disp = (word32_of_bytes_le(elf_slice, off) as i32) as i64;
                    let g_addr = pc
                        .wrapping_add(disp as u64)
                        .wrapping_sub(r.addend as u64);
                    read_got_u64(g_addr).map(|s| (s, false))
                }
            }
        }
        _ => None,
    }
}

fn target_base(
    target: &TargetRefIr,
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
) -> u64 {
    match target {
        TargetRefIr::Atom { id, sec_off } => atom_addr
            .get(id)
            .copied()
            .unwrap_or(0)
            .wrapping_add(*sec_off),
        TargetRefIr::Sym { name, .. } => sym_addr.get(name).copied().unwrap_or(0),
    }
}

/// Verify that an x86-64 [`CodeAtomIr`] at virtual address `base` realizes `elf_slice` under
/// `(atom_addr, sym_addr, undef_weak, got_slot)`.
#[allow(clippy::too_many_arguments)]
pub fn code_atom_realizes_slice(
    c: &CodeAtomIr,
    base: u64,
    elf_slice: &[u8],
    atom_addr: &BTreeMap<AtomIdIr, u64>,
    sym_addr: &BTreeMap<String, u64>,
    undef_weak: &BTreeSet<String>,
    got_slot: &BTreeMap<TargetRefIr, u64>,
) -> bool {
    let align = c.align.max(1);
    if elf_slice.len() != c.bytes.len()
        || base % align != 0
        || (base as u128) + (c.bytes.len() as u128) > (1u128 << 48)
    {
        return false;
    }

    let mut verified = vec![false; c.bytes.len()];
    let mut sorted_relocs: Vec<&RelocSiteIr> = c.relocs.iter().collect();
    sorted_relocs.sort_by_key(|r| r.offset);
    let mut idx = 0usize;
    while idx < sorted_relocs.len() {
        let r = sorted_relocs[idx];
        let Some(width) = r.kind.x86_patch_bytes() else {
            return false;
        };
        let off = r.offset as usize;
        if off.checked_add(width).is_none_or(|end| end > c.bytes.len()) {
            return false;
        }
        let pc = base.wrapping_add(r.offset);
        let is_undef_weak =
            matches!(&r.target, TargetRefIr::Sym { name, weak: true } if undef_weak.contains(name));
        let s_base = if is_undef_weak {
            0
        } else {
            target_base(&r.target, atom_addr, sym_addr)
        };

        let (verified_range, step): ((usize, usize), usize) = match r.kind {
            RelocKind::Tlsgd => {
                let Some(&r2) = sorted_relocs.get(idx + 1) else {
                    return false;
                };
                if detect_tls_gd_relax(&c.bytes, elf_slice, r, r2).is_none() {
                    return false;
                }
                if !reloc_in_range(RelocKind::Tlsgd, pc, s_base, r.addend) {
                    return false;
                }
                let tpoff = reloc_word32(RelocKind::Tlsgd, pc, s_base, r.addend);
                let want = tlsgd_le16_bytes(tpoff);
                if elf_slice[off - 4..off + 12] != want {
                    return false;
                }
                ((off - 4, off + 12), 2)
            }
            RelocKind::Tlsld => {
                let Some(&r2) = sorted_relocs.get(idx + 1) else {
                    return false;
                };
                match detect_tls_ld_relax(&c.bytes, elf_slice, r, r2) {
                    Some(TlsRelaxKind::LdToLe12Plt) => ((off - 3, off + 9), 2),
                    Some(TlsRelaxKind::LdToLe13Got | TlsRelaxKind::LdToLe13Addr32) => {
                        ((off - 3, off + 10), 2)
                    }
                    _ => return false,
                }
            }
            RelocKind::Gotpcrel | RelocKind::Gotpcrelx | RelocKind::RexGotpcrelx => {
                let range = match detect_got_relaxation(&c.bytes, elf_slice, off, r.kind) {
                    Some(GotRelaxKind::MovToLea) => {
                        if !reloc_in_range(RelocKind::Pc32, pc, s_base, r.addend) {
                            return false;
                        }
                        let want = reloc_word32(RelocKind::Pc32, pc, s_base, r.addend).to_le_bytes();
                        if elf_slice[off..off + 4] != want {
                            return false;
                        }
                        (off - 2, off + 4)
                    }
                    Some(GotRelaxKind::MovToImm32 { has_rex }) => {
                        let eff_add = r.addend.wrapping_add(4);
                        if !reloc_in_range(RelocKind::Abs32s, pc, s_base, eff_add) {
                            return false;
                        }
                        let want =
                            reloc_word32(RelocKind::Abs32s, pc, s_base, eff_add).to_le_bytes();
                        if elf_slice[off..off + 4] != want {
                            return false;
                        }
                        let start = if has_rex { off - 3 } else { off - 2 };
                        (start, off + 4)
                    }
                    Some(GotRelaxKind::CallAddr32 | GotRelaxKind::JmpAddr32) => {
                        if !reloc_in_range(RelocKind::Pc32, pc, s_base, r.addend) {
                            return false;
                        }
                        let want = reloc_word32(RelocKind::Pc32, pc, s_base, r.addend).to_le_bytes();
                        if elf_slice[off..off + 4] != want {
                            return false;
                        }
                        (off - 2, off + 4)
                    }
                    Some(GotRelaxKind::CallNop | GotRelaxKind::JmpNop) => {
                        let adj_addend = r.addend.wrapping_add(1);
                        if !reloc_in_range(RelocKind::Pc32, pc, s_base, adj_addend) {
                            return false;
                        }
                        let want =
                            reloc_word32(RelocKind::Pc32, pc, s_base, adj_addend).to_le_bytes();
                        if elf_slice[off - 1..off + 3] != want {
                            return false;
                        }
                        (off - 2, off + 4)
                    }
                    None => {
                        let Some(&g_addr) = got_slot.get(&r.target) else {
                            return false;
                        };
                        if !reloc_in_range(r.kind, pc, g_addr, r.addend) {
                            return false;
                        }
                        let want = reloc_word32(r.kind, pc, g_addr, r.addend).to_le_bytes();
                        if elf_slice[off..off + 4] != want {
                            return false;
                        }
                        (off, off + 4)
                    }
                };
                (range, 1)
            }
            RelocKind::Abs64 | RelocKind::Dtpoff64 => {
                let want = reloc_word64(s_base, r.addend).to_le_bytes();
                if elf_slice[off..off + 8] != want {
                    return false;
                }
                ((off, off + 8), 1)
            }
            RelocKind::Pc32
            | RelocKind::Plt32
            | RelocKind::Abs32
            | RelocKind::Abs32s
            | RelocKind::Tpoff32
            | RelocKind::Dtpoff32
            | RelocKind::Got32 => {
                if !reloc_in_range(r.kind, pc, s_base, r.addend) {
                    return false;
                }
                let want = reloc_word32(r.kind, pc, s_base, r.addend).to_le_bytes();
                if elf_slice[off..off + 4] != want {
                    return false;
                }
                ((off, off + 4), 1)
            }
            _ => return false,
        };

        for slot in &mut verified[verified_range.0..verified_range.1] {
            if *slot {
                return false;
            }
            *slot = true;
        }
        idx += step;
    }

    for i in 0..c.bytes.len() {
        if !verified[i] && elf_slice[i] != c.bytes[i] {
            return false;
        }
    }
    true
}

/// Verify one x86-64 data relocation at `off` in `elf_slice`, returning its patched width (`4` or `8`).
///
/// Matches the data relocation classes supported by Lean's `x86RelocArch.dataRelocClass`.
pub fn data_reloc_matches(
    kind: RelocKind,
    pc: u64,
    target_base_addr: u64,
    addend: i64,
    elf_slice: &[u8],
    off: usize,
) -> Option<usize> {
    let width = match kind {
        RelocKind::Abs64 | RelocKind::Dtpoff64 => 8,
        RelocKind::Abs32
        | RelocKind::Abs32s
        | RelocKind::Tpoff32
        | RelocKind::Dtpoff32
        | RelocKind::Pc32
        | RelocKind::Plt32 => 4,
        _ => return None,
    };
    if off.checked_add(width)? > elf_slice.len() {
        return None;
    }
    if !reloc_in_range(kind, pc, target_base_addr, addend) {
        return None;
    }
    let want = reloc_patch_bytes(kind, pc, target_base_addr, addend)?;
    (elf_slice[off..off + width] == want[..]).then_some(width)
}
