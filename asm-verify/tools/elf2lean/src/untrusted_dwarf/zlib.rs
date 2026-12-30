// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Pure-Rust RFC 1950 (zlib) + RFC 1951 (DEFLATE) ELF section decompressor (`[OUTSIDE TCB]`).
//!
//! # Purpose & Trust Role
//! - **Trust Role:** `[OUTSIDE TCB]` (used only by [`super::read_elf_dwarf`] to decompress
//!   `SHF_COMPRESSED` and legacy `.zdebug_*` DWARF sections in ELF binaries when the `object`
//!   crate is built without external compression dependencies).
//! - Supports ELF64 `SHF_COMPRESSED` (`Elf64_Chdr` with `ELFCOMPRESS_ZLIB = 1`), legacy GNU
//!   `.zdebug_*` (`"ZLIB"` + 8-byte big-endian uncompressed size), and all three RFC 1951 DEFLATE
//!   block types (uncompressed, fixed Huffman, and dynamic Huffman), enforcing a maximum output
//!   size cap, exact expected size check, and RFC 1950 Adler-32 checksum verification.

use std::borrow::Cow;

use anyhow::{Context, Result, bail};
use object::{CompressionFormat, ObjectSection};

/// Maximum decompressed section size permitted (256 MiB) to guard against malformed inputs.
pub const MAX_DECOMPRESSED_SIZE: usize = 256 * 1024 * 1024;

/// ELF `ch_type` constant for zlib compression (`ELFCOMPRESS_ZLIB`).
pub const ELFCOMPRESS_ZLIB: u32 = 1;

/// Size in bytes of `Elf64_Chdr` (`ch_type: u32, ch_reserved: u32, ch_size: u64, ch_addralign: u64`).
const ELF64_CHDR_SIZE: usize = 24;

/// Size in bytes of legacy GNU `.zdebug_*` header (`"ZLIB"` + 8-byte big-endian size).
const ZDEBUG_GNU_HDR_SIZE: usize = 12;

/// Maximum Huffman code bit length in RFC 1951.
const MAX_BITS: usize = 15;

/// Fast lookup table width in bits for canonical Huffman decoding.
const FAST_BITS: usize = 9;
const FAST_SIZE: usize = 1 << FAST_BITS;
const FAST_MASK: u64 = (FAST_SIZE as u64) - 1;

/// RFC 1951 Section 3.2.7 code-length alphabet permutation order.
const CODE_LEN_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

/// RFC 1951 Section 3.2.5 length base values for symbols 257..=285.
const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131,
    163, 195, 227, 258,
];

/// RFC 1951 Section 3.2.5 extra bits for length symbols 257..=285.
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];

/// RFC 1951 Section 3.2.5 distance base values for symbols 0..=29.
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];

/// RFC 1951 Section 3.2.5 extra bits for distance symbols 0..=29.
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];

/// Decompress an ELF section if compressed (`SHF_COMPRESSED` or legacy `.zdebug_*`), or return
/// its borrowed raw bytes when uncompressed.
pub fn decompress_elf_section<'a>(sec: &object::Section<'a, '_>) -> Result<Cow<'a, [u8]>> {
    let sec_name = sec.name().unwrap_or("<unnamed>");
    let is_shf_compressed = matches!(
        sec.flags(),
        object::SectionFlags::Elf { sh_flags, .. }
            if (sh_flags.0 & object::elf::SHF_COMPRESSED.0) != 0
    );

    if let Ok(cd) = sec.compressed_data() {
        match cd.format {
            CompressionFormat::None => {
                if is_shf_compressed {
                    let raw = sec
                        .data()
                        .with_context(|| format!("failed to read `{sec_name}`"))?;
                    return decompress_elf64_chdr(raw, true)
                        .with_context(|| format!("failed to decompress `{sec_name}`"))
                        .map(Cow::Owned);
                }
                if sec_name.starts_with(".zdebug_") && cd.data.starts_with(b"ZLIB") {
                    return decompress_zdebug_gnu(cd.data)
                        .with_context(|| format!("failed to decompress `{sec_name}`"))
                        .map(Cow::Owned);
                }
                return Ok(Cow::Borrowed(cd.data));
            }
            CompressionFormat::Zlib => {
                let expected = usize::try_from(cd.uncompressed_size).with_context(|| {
                    format!(
                        "`{sec_name}` uncompressed size {} overflows usize",
                        cd.uncompressed_size
                    )
                })?;
                let out = decompress_zlib(cd.data, Some(expected))
                    .with_context(|| format!("failed to zlib-decompress `{sec_name}`"))?;
                return Ok(Cow::Owned(out));
            }
            CompressionFormat::Unknown | _ => {
                bail!(
                    "unsupported compression format {:?} in section `{sec_name}`",
                    cd.format
                );
            }
        }
    }

    let raw = sec
        .data()
        .with_context(|| format!("failed to read section `{sec_name}`"))?;
    if is_shf_compressed {
        return decompress_elf64_chdr(raw, true)
            .with_context(|| format!("failed to decompress `{sec_name}`"))
            .map(Cow::Owned);
    }
    if sec_name.starts_with(".zdebug_") && raw.starts_with(b"ZLIB") {
        return decompress_zdebug_gnu(raw)
            .with_context(|| format!("failed to decompress `{sec_name}`"))
            .map(Cow::Owned);
    }
    Ok(Cow::Borrowed(raw))
}

/// Decompress raw section bytes starting with an `Elf64_Chdr` (`SHF_COMPRESSED`) header.
pub fn decompress_elf64_chdr(raw: &[u8], little_endian: bool) -> Result<Vec<u8>> {
    if raw.len() < ELF64_CHDR_SIZE {
        bail!(
            "truncated Elf64_Chdr: need {ELF64_CHDR_SIZE} bytes, got {}",
            raw.len()
        );
    }
    let ch_type = if little_endian {
        u32::from_le_bytes(raw[0..4].try_into().unwrap())
    } else {
        u32::from_be_bytes(raw[0..4].try_into().unwrap())
    };
    let ch_size = if little_endian {
        u64::from_le_bytes(raw[8..16].try_into().unwrap())
    } else {
        u64::from_be_bytes(raw[8..16].try_into().unwrap())
    };
    if ch_type != ELFCOMPRESS_ZLIB {
        bail!("unsupported ELF compression type {ch_type} (only ELFCOMPRESS_ZLIB=1 is supported)");
    }
    let expected = usize::try_from(ch_size)
        .with_context(|| format!("Elf64_Chdr ch_size {ch_size} overflows usize"))?;
    decompress_zlib(&raw[ELF64_CHDR_SIZE..], Some(expected))
}

/// Decompress raw section bytes in legacy GNU `.zdebug_*` format (`"ZLIB"` + 8-byte BE size).
pub fn decompress_zdebug_gnu(raw: &[u8]) -> Result<Vec<u8>> {
    if raw.len() < ZDEBUG_GNU_HDR_SIZE || &raw[0..4] != b"ZLIB" {
        bail!("invalid legacy .zdebug_* header (expected \"ZLIB\" + 8-byte big-endian size)");
    }
    let ch_size = u64::from_be_bytes(raw[4..12].try_into().unwrap());
    let expected = usize::try_from(ch_size)
        .with_context(|| format!(".zdebug_* size {ch_size} overflows usize"))?;
    decompress_zlib(&raw[ZDEBUG_GNU_HDR_SIZE..], Some(expected))
}

/// Compute RFC 1950 Adler-32 checksum of `data`.
pub fn adler32(data: &[u8]) -> u32 {
    const MOD_ADLER: u32 = 65521;
    // Largest batch size before `s2` could overflow `u32`.
    const NMAX: usize = 5552;
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for chunk in data.chunks(NMAX) {
        for &b in chunk {
            s1 += u32::from(b);
            s2 += s1;
        }
        s1 %= MOD_ADLER;
        s2 %= MOD_ADLER;
    }
    (s2 << 16) | s1
}

/// Decompress an RFC 1950 zlib stream, verifying Adler-32 and optional `expected_size`.
pub fn decompress_zlib(input: &[u8], expected_size: Option<usize>) -> Result<Vec<u8>> {
    if input.len() < 6 {
        bail!("truncated zlib stream ({} bytes)", input.len());
    }
    if let Some(exp) = expected_size
        && exp > MAX_DECOMPRESSED_SIZE
    {
        bail!(
            "declared decompressed size {exp} exceeds limit {MAX_DECOMPRESSED_SIZE}"
        );
    }

    let cmf = input[0];
    let flg = input[1];
    let cm = cmf & 0x0f;
    let cinfo = cmf >> 4;
    if cm != 8 {
        bail!("unsupported zlib compression method {cm} (expected 8 = DEFLATE)");
    }
    if cinfo > 7 {
        bail!("invalid zlib window size CINFO={cinfo}");
    }
    let header_check = (u16::from(cmf) << 8) | u16::from(flg);
    if header_check % 31 != 0 {
        bail!("invalid zlib header checksum (CMF={cmf:#04x}, FLG={flg:#04x})");
    }
    if (flg & 0x20) != 0 {
        bail!("zlib preset dictionary (FDICT) is not supported");
    }

    let prealloc = expected_size.unwrap_or(0).min(16 * 1024 * 1024);
    let mut out = Vec::with_capacity(prealloc);
    let mut br = BitReader::new(&input[2..]);
    inflate_deflate(&mut br, &mut out)?;

    br.align_to_byte();
    let trailer = br.read_exact_bytes(4).context("truncated zlib Adler-32 trailer")?;
    let expected_adler = u32::from_be_bytes([trailer[0], trailer[1], trailer[2], trailer[3]]);
    let actual_adler = adler32(&out);
    if actual_adler != expected_adler {
        bail!(
            "zlib Adler-32 mismatch: expected {expected_adler:#010x}, got {actual_adler:#010x}"
        );
    }
    if let Some(exp) = expected_size
        && out.len() != exp
    {
        bail!(
            "decompressed size mismatch: expected {exp} bytes, got {} bytes",
            out.len()
        );
    }
    Ok(out)
}

/// LSB-first bit reader over a DEFLATE byte slice.
struct BitReader<'a> {
    data: &'a [u8],
    pos: usize,
    buf: u64,
    bits: u32,
}

impl<'a> BitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            pos: 0,
            buf: 0,
            bits: 0,
        }
    }

    #[inline]
    fn fill(&mut self) {
        while self.bits <= 56 && self.pos < self.data.len() {
            self.buf |= u64::from(self.data[self.pos]) << self.bits;
            self.pos += 1;
            self.bits += 8;
        }
    }

    #[inline]
    fn ensure(&mut self, n: u32) -> Result<()> {
        if self.bits < n {
            self.fill();
            if self.bits < n {
                bail!("unexpected end of DEFLATE stream");
            }
        }
        Ok(())
    }

    #[inline]
    fn read_bits(&mut self, n: u32) -> Result<u32> {
        if n == 0 {
            return Ok(0);
        }
        self.ensure(n)?;
        let val = (self.buf & ((1u64 << n) - 1)) as u32;
        self.buf >>= n;
        self.bits -= n;
        Ok(val)
    }

    /// Discard remaining bits in the current partial byte, rewinding any whole buffered bytes.
    fn align_to_byte(&mut self) {
        let discard = self.bits & 7;
        self.buf >>= discard;
        self.bits -= discard;
        let whole_bytes = (self.bits / 8) as usize;
        self.pos -= whole_bytes;
        self.buf = 0;
        self.bits = 0;
    }

    fn read_exact_bytes(&mut self, n: usize) -> Result<&'a [u8]> {
        debug_assert_eq!(self.bits, 0);
        if self.pos + n > self.data.len() {
            bail!("unexpected end of DEFLATE stream");
        }
        let slice = &self.data[self.pos..self.pos + n];
        self.pos += n;
        Ok(slice)
    }
}

/// Canonical Huffman table with a 9-bit reversed lookup table + slow path for lengths 10..=15.
struct HuffmanTable {
    /// Entry format: `0` = invalid/slow, otherwise `(len << 12) | symbol`.
    fast: [u16; FAST_SIZE],
    /// Canonical first code for each bit length `1..=MAX_BITS` (MSB-first).
    first_code: [u32; MAX_BITS + 1],
    /// Count of codes for each bit length `1..=MAX_BITS`.
    counts: [u16; MAX_BITS + 1],
    /// Offset into `symbols` for each bit length `1..=MAX_BITS`.
    offsets: [u16; MAX_BITS + 1],
    /// Symbols sorted by `(bit_length, symbol)`.
    symbols: Vec<u16>,
    /// Maximum non-zero code length in the table.
    max_len: usize,
}

fn reverse_bits(mut code: u32, len: usize) -> usize {
    let mut rev = 0usize;
    for _ in 0..len {
        rev = (rev << 1) | ((code & 1) as usize);
        code >>= 1;
    }
    rev
}

impl HuffmanTable {
    fn from_lengths(lengths: &[u8], allow_empty: bool) -> Result<Self> {
        let mut counts = [0u16; MAX_BITS + 1];
        let mut max_len = 0usize;
        let mut total = 0usize;
        for &l in lengths {
            let l = l as usize;
            if l > MAX_BITS {
                bail!("Huffman code length {l} exceeds maximum {MAX_BITS}");
            }
            if l > 0 {
                counts[l] += 1;
                max_len = max_len.max(l);
                total += 1;
            }
        }
        if total == 0 {
            if allow_empty {
                return Ok(Self {
                    fast: [0; FAST_SIZE],
                    first_code: [0; MAX_BITS + 1],
                    counts,
                    offsets: [0; MAX_BITS + 1],
                    symbols: Vec::new(),
                    max_len: 0,
                });
            }
            bail!("empty Huffman code table");
        }

        // Check for oversubscribed tree (sum of 2^(max_len - l) <= 2^max_len).
        let mut left: i32 = 1;
        for bits in 1..=MAX_BITS {
            left <<= 1;
            left -= i32::from(counts[bits]);
            if left < 0 {
                bail!("oversubscribed Huffman table");
            }
        }

        let mut first_code = [0u32; MAX_BITS + 1];
        let mut offsets = [0u16; MAX_BITS + 1];
        let mut code = 0u32;
        let mut off = 0u16;
        for bits in 1..=MAX_BITS {
            code = (code + u32::from(counts[bits - 1])) << 1;
            first_code[bits] = code;
            offsets[bits] = off;
            off += counts[bits];
        }

        let mut symbols = vec![0u16; total];
        let mut next_off = offsets;
        let mut next_code = first_code;
        let mut fast = [0u16; FAST_SIZE];

        for (sym, &len) in lengths.iter().enumerate() {
            let l = len as usize;
            if l == 0 {
                continue;
            }
            let idx = next_off[l] as usize;
            next_off[l] += 1;
            symbols[idx] = sym as u16;
            let c = next_code[l];
            next_code[l] += 1;
            if l <= FAST_BITS {
                let rev = reverse_bits(c, l);
                let entry = ((l as u16) << 12) | (sym as u16);
                let step = 1usize << l;
                let mut i = rev;
                while i < FAST_SIZE {
                    fast[i] = entry;
                    i += step;
                }
            }
        }

        Ok(Self {
            fast,
            first_code,
            counts,
            offsets,
            symbols,
            max_len,
        })
    }

    #[inline]
    fn decode(&self, br: &mut BitReader<'_>) -> Result<u16> {
        if self.max_len == 0 {
            bail!("attempted to decode from an empty Huffman table");
        }
        if br.bits < MAX_BITS as u32 {
            br.fill();
        }
        let peek = (br.buf & FAST_MASK) as usize;
        let entry = self.fast[peek];
        if entry != 0 {
            let len = (entry >> 12) as u32;
            if br.bits >= len {
                br.buf >>= len;
                br.bits -= len;
                return Ok(entry & 0x0fff);
            }
        }

        // Slow bit-by-bit canonical decode (also handles EOF tail where fewer than FAST_BITS remain).
        let mut code = 0u32;
        for len in 1..=self.max_len {
            let bit = br.read_bits(1)?;
            code = (code << 1) | bit;
            let count = u32::from(self.counts[len]);
            let first = self.first_code[len];
            if count > 0 && code >= first && code - first < count {
                let idx = (self.offsets[len] as usize) + ((code - first) as usize);
                return Ok(self.symbols[idx]);
            }
        }
        bail!("invalid Huffman code in DEFLATE stream");
    }
}

fn fixed_tables() -> Result<(HuffmanTable, HuffmanTable)> {
    let mut litlen = [0u8; 288];
    litlen[..=143].fill(8);
    litlen[144..=255].fill(9);
    litlen[256..=279].fill(7);
    litlen[280..=287].fill(8);
    let dist = [5u8; 32];
    Ok((
        HuffmanTable::from_lengths(&litlen, false)?,
        HuffmanTable::from_lengths(&dist, false)?,
    ))
}

fn read_dynamic_tables(br: &mut BitReader<'_>) -> Result<(HuffmanTable, HuffmanTable)> {
    let hlit = (br.read_bits(5)? as usize) + 257;
    let hdist = (br.read_bits(5)? as usize) + 1;
    let hclen = (br.read_bits(4)? as usize) + 4;
    if hlit > 286 || hdist > 32 {
        bail!("invalid dynamic Huffman header (HLIT={hlit}, HDIST={hdist})");
    }

    let mut cl_lengths = [0u8; 19];
    for &slot in &CODE_LEN_ORDER[..hclen] {
        cl_lengths[slot] = br.read_bits(3)? as u8;
    }
    let cl_table = HuffmanTable::from_lengths(&cl_lengths, false)?;

    let total = hlit + hdist;
    let mut lengths = Vec::with_capacity(total);
    while lengths.len() < total {
        let sym = cl_table.decode(br)?;
        match sym {
            0..=15 => lengths.push(sym as u8),
            16 => {
                let Some(&prev) = lengths.last() else {
                    bail!("DEFLATE repeat code 16 with no preceding length");
                };
                let rep = (br.read_bits(2)? as usize) + 3;
                if lengths.len() + rep > total {
                    bail!("DEFLATE code length repeat overflows table");
                }
                lengths.resize(lengths.len() + rep, prev);
            }
            17 => {
                let rep = (br.read_bits(3)? as usize) + 3;
                if lengths.len() + rep > total {
                    bail!("DEFLATE zero-repeat code 17 overflows table");
                }
                lengths.resize(lengths.len() + rep, 0);
            }
            18 => {
                let rep = (br.read_bits(7)? as usize) + 11;
                if lengths.len() + rep > total {
                    bail!("DEFLATE zero-repeat code 18 overflows table");
                }
                lengths.resize(lengths.len() + rep, 0);
            }
            _ => bail!("invalid code-length Huffman symbol {sym}"),
        }
    }

    let litlen = HuffmanTable::from_lengths(&lengths[..hlit], false)?;
    // RFC 1951 permits an all-zero distance table when the block contains only literals.
    let dist = HuffmanTable::from_lengths(&lengths[hlit..], true)?;
    Ok((litlen, dist))
}

fn inflate_huffman_block(
    br: &mut BitReader<'_>,
    litlen: &HuffmanTable,
    dist: &HuffmanTable,
    out: &mut Vec<u8>,
) -> Result<()> {
    loop {
        let sym = litlen.decode(br)?;
        match sym {
            0..=255 => {
                if out.len() >= MAX_DECOMPRESSED_SIZE {
                    bail!("decompressed output exceeds limit {MAX_DECOMPRESSED_SIZE}");
                }
                out.push(sym as u8);
            }
            256 => return Ok(()),
            257..=285 => {
                let lidx = (sym - 257) as usize;
                let length =
                    (LEN_BASE[lidx] as usize) + (br.read_bits(u32::from(LEN_EXTRA[lidx]))? as usize);
                let dsym = dist.decode(br)? as usize;
                if dsym >= DIST_BASE.len() {
                    bail!("invalid DEFLATE distance symbol {dsym}");
                }
                let distance = (DIST_BASE[dsym] as usize)
                    + (br.read_bits(u32::from(DIST_EXTRA[dsym]))? as usize);
                if distance == 0 || distance > out.len() {
                    bail!(
                        "DEFLATE back-reference distance {distance} exceeds output length {}",
                        out.len()
                    );
                }
                if out.len() + length > MAX_DECOMPRESSED_SIZE {
                    bail!("decompressed output exceeds limit {MAX_DECOMPRESSED_SIZE}");
                }
                let start = out.len() - distance;
                if distance >= length {
                    out.extend_from_within(start..start + length);
                } else {
                    out.reserve(length);
                    for i in 0..length {
                        let b = out[start + i];
                        out.push(b);
                    }
                }
            }
            _ => bail!("invalid DEFLATE literal/length symbol {sym}"),
        }
    }
}

fn inflate_deflate(br: &mut BitReader<'_>, out: &mut Vec<u8>) -> Result<()> {
    loop {
        let bfinal = br.read_bits(1)?;
        let btype = br.read_bits(2)?;
        match btype {
            0 => {
                br.align_to_byte();
                let hdr = br.read_exact_bytes(4)?;
                let len = u16::from_le_bytes([hdr[0], hdr[1]]);
                let nlen = u16::from_le_bytes([hdr[2], hdr[3]]);
                if len != !nlen {
                    bail!("invalid uncompressed DEFLATE block length ({len:#x} vs !{nlen:#x})");
                }
                let n = len as usize;
                if out.len() + n > MAX_DECOMPRESSED_SIZE {
                    bail!("decompressed output exceeds limit {MAX_DECOMPRESSED_SIZE}");
                }
                let raw = br.read_exact_bytes(n)?;
                out.extend_from_slice(raw);
            }
            1 => {
                let (litlen, dist) = fixed_tables()?;
                inflate_huffman_block(br, &litlen, &dist, out)?;
            }
            2 => {
                let (litlen, dist) = read_dynamic_tables(br)?;
                inflate_huffman_block(br, &litlen, &dist, out)?;
            }
            _ => bail!("invalid DEFLATE block type {btype}"),
        }
        if bfinal != 0 {
            return Ok(());
        }
    }
}
