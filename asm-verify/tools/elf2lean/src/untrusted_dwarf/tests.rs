// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

//! Tests for the DWARF reader and `layout` CLI (`Role::Test`, `[OUTSIDE TCB]`).
//!
//! Compiles small C and C++ translation units (structs, bitfields, nested structs/classes,
//! anonymous unions, inlined helpers, polymorphic inheritance, virtual inheritance, and Itanium
//! linkage names) with `clang` / `clang++` (falling back to `zig cc` / `zig c++`) and checks the
//! extracted signatures, layouts, line rows with inline chains, and variable locations.
//! Tests that need a native compiler are skipped (with a message) when neither is installed.

use std::path::Path;

use super::cli::{
    compile_native_with_dwarf, debug_prefix_map_flags, render_layout_lean, render_layout_table,
    resolve_dwarf_compiler, select_layouts,
};
use super::*;
use crate::untrusted_driver::NativeObjectConfig;

const SAMPLE_C: &str = r#"#include <stdint.h>
struct inner { uint16_t a; uint16_t b; };
struct flags { unsigned x : 3; unsigned y : 5; unsigned z : 1; };
typedef struct node {
  struct node *next;
  struct inner in;
  struct flags f;
  uint32_t buf[3];
  union { int i; float fl; } u;
} node_t;
static inline int helper(const node_t *n) { return n->in.b + n->buf[1]; }
int sum_list(node_t *p, int unused, uint32_t k) {
  int s = 0;
  while (p) { s += helper(p) * (int)k; p = p->next; }
  return s;
}
int set_flags(struct flags *f, unsigned v) { f->y = v; return f->x; }
"#;

/// Compile [`SAMPLE_C`] with `extra` flags into ELF bytes (`None` if no C compiler is found).
fn compile_sample(extra: &[&str]) -> Option<(tempfile::TempDir, Vec<u8>)> {
    let Ok(compiler) = resolve_dwarf_compiler(None, None, false, "dwarf tests") else {
        eprintln!("skipping DWARF test: neither clang nor zig found");
        return None;
    };
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("sample.c"), SAMPLE_C).unwrap();
    let obj = NativeObjectConfig {
        name: "sample".into(),
        source: "sample.c".into(),
        include_dirs: Vec::new(),
        defines: Vec::new(),
        c_flags: extra.iter().map(|s| s.to_string()).collect(),
        cxx_flags: Vec::new(),
        is_cxx: Some(false),
    };
    let maps = debug_prefix_map_flags(&[(dir.path(), "/src")]);
    let elf = compile_native_with_dwarf(&compiler, dir.path(), &obj, &[], &[], &maps).unwrap();
    Some((dir, elf))
}

fn func<'a>(dw: &'a DwarfObject, name: &str) -> &'a FoundFunction {
    dw.functions
        .iter()
        .find(|f| f.info.name == name)
        .unwrap_or_else(|| panic!("no DWARF function {name}"))
}

#[test]
fn signature_and_params() {
    let Some((_d, elf)) = compile_sample(&[]) else {
        return;
    };
    let dw = read_elf_dwarf(&elf).unwrap();
    let f = func(&dw, "sum_list");
    assert_eq!(f.section, ".text.sum_list");
    assert_eq!(f.section_offset, 0);
    assert_eq!(f.symbol.as_deref(), Some("sum_list"));
    assert_eq!(
        f.info.signature(),
        "int sum_list(node_t * p, int unused, uint32_t k)"
    );
    assert_eq!(f.info.decl_file, "/src/sample.c");
    assert_eq!(f.info.decl_line, 12);
    assert!(f.info.external);
    assert_eq!(f.info.params[0].byte_size, Some(8));
    assert_eq!(f.info.params[0].pointee.as_deref(), Some("struct node"));
    assert_eq!(f.info.params[0].entry_location.as_deref(), Some("x0"));
    // Unused but never clobbered: still described as live in its ABI register at entry.
    assert_eq!(f.info.params[1].entry_location.as_deref(), Some("x1"));
    assert!(!f.info.params[1].optimized_out);
    assert_eq!(f.info.params[2].entry_location.as_deref(), Some("x2"));
}

#[test]
fn struct_union_bitfield_layouts() {
    let Some((_d, elf)) = compile_sample(&[]) else {
        return;
    };
    let dw = read_elf_dwarf(&elf).unwrap();
    let node = &dw.layouts["struct node"];
    assert_eq!(node.byte_size, 32);
    assert!(
        node.typedefs.contains(&"node_t".to_string()),
        "{:?}",
        node.typedefs
    );
    let m = |n: &str| node.members.iter().find(|m| m.name == n).unwrap();
    assert_eq!(
        (m("next").byte_offset, m("next").pointee.as_deref()),
        (0, Some("struct node"))
    );
    assert_eq!(
        (m("in").byte_offset, m("in").aggregate.as_deref()),
        (8, Some("struct inner"))
    );
    assert_eq!(
        (m("buf").byte_offset, m("buf").array_elem_size),
        (16, Some(4))
    );
    assert_eq!(m("u").byte_offset, 28);
    let u = &dw.layouts[m("u").aggregate.as_deref().unwrap()];
    assert_eq!((u.kind.as_str(), u.byte_size), ("union", 4));
    let flags = &dw.layouts["struct flags"];
    let y = flags.members.iter().find(|m| m.name == "y").unwrap();
    assert_eq!((y.bit_offset, y.bit_size), (Some(3), Some(5)));
    // Reachable from `sum_list`: node, its nested inner/flags/union.
    let reach = reachable_layouts([&func(&dw, "sum_list").info], &dw.layouts, 1);
    let names: Vec<&str> = reach.iter().map(|l| l.name.as_str()).collect();
    for n in ["struct node", "struct inner", "struct flags"] {
        assert!(names.contains(&n), "{names:?}");
    }
}

#[test]
fn lines_inlines_and_variables() {
    let Some((_d, elf)) = compile_sample(&[]) else {
        return;
    };
    let dw = read_elf_dwarf(&elf).unwrap();
    let f = &func(&dw, "sum_list").info;
    assert!(
        f.lines.iter().all(|l| l.file == "/src/sample.c"),
        "{:?}",
        f.lines
    );
    assert!(f.lines.iter().any(|l| l.line == 14), "{:?}", f.lines);
    assert!(
        f.lines
            .iter()
            .any(|l| l.line == 11 && l.inlined.iter().any(|s| s.contains("helper"))),
        "{:#?}",
        f.lines
    );
    let p = f.variables.iter().find(|v| v.name == "p").unwrap();
    assert_eq!(p.kind, "param");
    assert!(
        p.locations
            .iter()
            .any(|l| l.start == 0 && l.location == "x0"),
        "{p:?}"
    );
    assert!(
        f.variables
            .iter()
            .any(|v| v.name == "s" && v.kind == "local"),
        "{:?}",
        f.variables
    );
}

#[test]
fn debug_prefix_map_hides_host_paths() {
    let Some((d, elf)) = compile_sample(&[]) else {
        return;
    };
    let host = d.path().to_string_lossy().into_owned();
    let hay = String::from_utf8_lossy(&elf);
    assert!(!hay.contains(&host), "host path {host} leaked into DWARF");
    let flags = debug_prefix_map_flags(&[(Path::new("/a/b"), "/x"), (Path::new("/a"), "/y")]);
    assert_eq!(
        flags,
        ["-fdebug-prefix-map=/a=/y", "-fdebug-prefix-map=/a/b=/x"]
    );
}

#[test]
fn non_alloc_debug_sections_only() {
    // `-g` adds only non-`SHF_ALLOC` sections (+ their relocations) for this TU, and no DWARF is
    // present without it: the companion object is the trusted one plus debug sections.
    let Some((_d, g0)) = compile_sample(&["-g0"]) else {
        return;
    };
    assert!(read_elf_dwarf(&g0).unwrap().functions.is_empty());
}

#[test]
fn layout_table_and_lean_offsets() {
    let Some((_d, elf)) = compile_sample(&[]) else {
        return;
    };
    let dw = read_elf_dwarf(&elf).unwrap();
    // Exact typedef match wins over substring matches (`struct node` vs nothing else here).
    let sel = select_layouts(&dw.layouts, Some("node_t"));
    assert_eq!(sel.len(), 1);
    let table = render_layout_table(sel[0]);
    assert!(
        table.contains("struct node (typedef node_t): size 0x20"),
        "{table}"
    );
    assert!(
        table.contains("+0x0010    4  buf : uint32_t[3]") || table.contains("buf : uint32_t"),
        "{table}"
    );
    let lean = render_layout_lean(&dw.layouts, sel[0]);
    assert!(lean.contains("namespace Node_tLayout"), "{lean}");
    assert!(lean.contains("abbrev size : Nat := 0x20"), "{lean}");
    assert!(lean.contains("abbrev offNext : Nat := 0x0"), "{lean}");
    assert!(lean.contains("abbrev offIn_B : Nat := 0xa"), "{lean}");
    assert!(lean.contains("abbrev offF_Y : Nat := 0xc"), "{lean}");
    assert!(lean.contains("bits 3..8"), "{lean}");
    assert!(lean.contains("abbrev offBuf : Nat := 0x10"), "{lean}");
    assert!(lean.contains("abbrev offU_Fl : Nat := 0x1c"), "{lean}");
    let flags = select_layouts(&dw.layouts, Some("flag"));
    assert_eq!(flags.len(), 1);
}

const SAMPLE_CPP: &str = r#"class Base {
public:
  virtual int get() const;
  int a;
};
int Base::get() const { return a; }

class Derived : public Base {
public:
  struct Nested { int x; };
  int b;
  int get() const override;
};
int Derived::get() const { return a + b; }

struct VBase { int v; };
struct VDerived : virtual VBase { int d; };

int use_derived(const Derived *d, Derived::Nested n) {
  return d->get() + n.x;
}
VDerived make_vderived() {
  VDerived x;
  x.v = 1;
  x.d = 2;
  return x;
}
"#;

/// Compile [`SAMPLE_CPP`] with `clang++` (or `zig c++` fallback) into ELF bytes.
fn compile_cpp_sample(extra: &[&str]) -> Option<(tempfile::TempDir, Vec<u8>)> {
    let Ok(compiler) = resolve_dwarf_compiler(None, None, true, "cpp dwarf tests") else {
        eprintln!("skipping C++ DWARF test: neither clang++ nor zig found");
        return None;
    };
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("sample.cpp"), SAMPLE_CPP).unwrap();
    let obj = NativeObjectConfig {
        name: "sample_cpp".into(),
        source: "sample.cpp".into(),
        include_dirs: Vec::new(),
        defines: Vec::new(),
        c_flags: Vec::new(),
        cxx_flags: extra.iter().map(|s| s.to_string()).collect(),
        is_cxx: None,
    };
    let maps = debug_prefix_map_flags(&[(dir.path(), "/src")]);
    let elf = compile_native_with_dwarf(&compiler, dir.path(), &obj, &[], &[], &maps).unwrap();
    Some((dir, elf))
}

#[test]
fn cpp_class_inheritance_scope_and_linkage_name() {
    let Some((_d, elf)) = compile_cpp_sample(&[]) else {
        return;
    };
    let dw = read_elf_dwarf(&elf).unwrap();

    // `Derived` has `DW_TAG_inheritance` for `Base` at offset 0 and `b` packed into tail padding.
    let derived = dw
        .layouts
        .get("Derived")
        .unwrap_or_else(|| panic!("missing Derived layout; got {:?}", dw.layouts.keys()));
    assert_eq!(derived.kind, "class");
    assert_eq!(derived.byte_size, 16);
    assert_eq!(derived.alignment, 8);
    let base_sub = derived
        .members
        .iter()
        .find(|m| m.name == "base::Base")
        .unwrap_or_else(|| panic!("missing base::Base member in {:?}", derived.members));
    assert_eq!(base_sub.byte_offset, 0);
    assert_eq!(base_sub.byte_size, 16);
    assert_eq!(base_sub.aggregate.as_deref(), Some("Base"));
    let field_b = derived
        .members
        .iter()
        .find(|m| m.name == "b")
        .unwrap_or_else(|| panic!("missing `b` member in {:?}", derived.members));
    assert_eq!((field_b.byte_offset, field_b.byte_size), (12, 4));

    let base = dw
        .layouts
        .get("Base")
        .unwrap_or_else(|| panic!("missing Base layout; got {:?}", dw.layouts.keys()));
    assert_eq!(base.kind, "class");
    assert_eq!(base.byte_size, 16);
    let field_a = base.members.iter().find(|m| m.name == "a").unwrap();
    assert_eq!(field_a.byte_offset, 8);

    // `Derived::Nested` is qualified through the enclosing `DW_TAG_class_type` scope.
    let nested = dw.layouts.get("Derived::Nested").unwrap_or_else(|| {
        panic!(
            "missing Derived::Nested layout; got {:?}",
            dw.layouts.keys()
        )
    });
    assert_eq!(nested.kind, "struct");
    assert_eq!(nested.byte_size, 4);
    assert_eq!(nested.members[0].name, "x");
    assert_eq!(nested.members[0].byte_offset, 0);

    // `Derived::get` is qualified via `DW_AT_specification` + enclosing `DW_TAG_class_type` and
    // carries its Itanium mangled `DW_AT_linkage_name`.
    let get_fn = dw
        .find_function("Derived::get")
        .unwrap_or_else(|| panic!("missing Derived::get; functions: {:?}", dw.functions));
    assert_eq!(get_fn.info.name, "Derived::get");
    assert_eq!(get_fn.symbol.as_deref(), Some("_ZNK7Derived3getEv"));
    assert_eq!(get_fn.info.return_type, "int");
    assert!(
        get_fn.info.language.starts_with("C_plus_plus"),
        "{}",
        get_fn.info.language
    );
    assert_eq!(get_fn.info.params[0].pointee.as_deref(), Some("Derived"));
    let by_mangled = dw
        .find_function("_ZNK7Derived3getEv")
        .expect("lookup by Itanium linkage name should find Derived::get");
    assert_eq!(by_mangled.info.name, "Derived::get");

    // Virtual inheritance is handled without panicking or fabricating a static base offset.
    let vderived = dw
        .layouts
        .get("VDerived")
        .unwrap_or_else(|| panic!("missing VDerived layout; got {:?}", dw.layouts.keys()));
    assert!(
        vderived
            .members
            .iter()
            .any(|m| m.name == "d" && m.byte_offset == 8),
        "{:?}",
        vderived.members
    );
    assert!(
        !vderived.members.iter().any(|m| m.name == "base::VBase"),
        "virtual base should not get a static offset: {:?}",
        vderived.members
    );

    // Reachable layouts follow `DW_TAG_inheritance` from `Derived` to `Base`, and `layout`
    // renders both the table and Lean offsets cleanly.
    let reach = reachable_layouts([&get_fn.info], &dw.layouts, 1);
    let names: Vec<&str> = reach.iter().map(|l| l.name.as_str()).collect();
    assert!(names.contains(&"Derived"), "{names:?}");
    assert!(names.contains(&"Base"), "{names:?}");
    let sel = select_layouts(&dw.layouts, Some("Derived"));
    assert_eq!(sel.len(), 1);
    let table = render_layout_table(sel[0]);
    assert!(table.contains("base::Base : Base"), "{table}");
    assert!(table.contains("b : int"), "{table}");
    let lean = render_layout_lean(&dw.layouts, sel[0]);
    assert!(lean.contains("namespace DerivedLayout"), "{lean}");
    assert!(lean.contains("abbrev offBase__Base : Nat := 0x0"), "{lean}");
    assert!(
        lean.contains("abbrev offBase__Base_A : Nat := 0x8"),
        "{lean}"
    );
    assert!(lean.contains("abbrev offB : Nat := 0xc"), "{lean}");
}

// ---------------------------------------------------------------------------
// Zlib / DEFLATE decompression tests
// ---------------------------------------------------------------------------

/// Build an RFC 1950 zlib stream containing a single BTYPE=00 (uncompressed) block.
fn encode_zlib_stored(payload: &[u8]) -> Vec<u8> {
    assert!(payload.len() <= u16::MAX as usize);
    let mut out = Vec::with_capacity(2 + 5 + payload.len() + 4);
    out.extend_from_slice(&[0x78, 0x01]); // CMF=8/32KiB, FLG=FCHECK valid
    out.push(0x01); // BFINAL=1, BTYPE=00
    let len = payload.len() as u16;
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(&(!len).to_le_bytes());
    out.extend_from_slice(payload);
    out.extend_from_slice(&zlib::adler32(payload).to_be_bytes());
    out
}

#[test]
fn zlib_uncompressed_and_container_headers() {
    let payload = b"hello uncompressed DWARF section payload 0123456789";
    let stream = encode_zlib_stored(payload);
    assert_eq!(
        zlib::decompress_zlib(&stream, Some(payload.len())).unwrap(),
        payload
    );

    // Empty uncompressed payload also round-trips cleanly.
    let empty = encode_zlib_stored(b"");
    assert_eq!(zlib::decompress_zlib(&empty, Some(0)).unwrap(), b"");

    // Elf64_Chdr (little-endian and big-endian).
    let mut chdr_le = Vec::new();
    chdr_le.extend_from_slice(&zlib::ELFCOMPRESS_ZLIB.to_le_bytes());
    chdr_le.extend_from_slice(&0u32.to_le_bytes());
    chdr_le.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    chdr_le.extend_from_slice(&1u64.to_le_bytes());
    chdr_le.extend_from_slice(&stream);
    assert_eq!(zlib::decompress_elf64_chdr(&chdr_le, true).unwrap(), payload);

    let mut chdr_be = Vec::new();
    chdr_be.extend_from_slice(&zlib::ELFCOMPRESS_ZLIB.to_be_bytes());
    chdr_be.extend_from_slice(&0u32.to_be_bytes());
    chdr_be.extend_from_slice(&(payload.len() as u64).to_be_bytes());
    chdr_be.extend_from_slice(&1u64.to_be_bytes());
    chdr_be.extend_from_slice(&stream);
    assert_eq!(
        zlib::decompress_elf64_chdr(&chdr_be, false).unwrap(),
        payload
    );

    // Legacy GNU `.zdebug_*` header ("ZLIB" + 8-byte BE size).
    let mut zdebug = Vec::new();
    zdebug.extend_from_slice(b"ZLIB");
    zdebug.extend_from_slice(&(payload.len() as u64).to_be_bytes());
    zdebug.extend_from_slice(&stream);
    assert_eq!(zlib::decompress_zdebug_gnu(&zdebug).unwrap(), payload);
}

#[test]
fn zlib_fixed_and_dynamic_huffman() {
    // BTYPE=01 (fixed Huffman) with overlapping RLE back-reference (distance 3, len 57).
    let fixed_expected: Vec<u8> = b"abc".repeat(20).into_iter().chain(*b"xyz").collect();
    let fixed_bytes = hex::decode("789c4b4c4a4e24175554560100048c1864").unwrap();
    assert_eq!((fixed_bytes[2] >> 1) & 3, 1);
    assert_eq!(
        zlib::decompress_zlib(&fixed_bytes, Some(fixed_expected.len())).unwrap(),
        fixed_expected
    );

    // BTYPE=10 (dynamic Huffman) exercising code-length RLE and LZ77 matches.
    let dyn_expected: Vec<u8> = (0..60)
        .flat_map(|i| {
            format!("field_{i:02}:runtime.g.stack.gobuf.mcache.mspan.hchan={:#x}\n", i * 8)
                .into_bytes()
        })
        .collect();
    let dyn_bytes = hex::decode(concat!(
        "78da95d55d4ac3401846e17b17133299f99a44702d92e6a72d9a2ab6852e5f41",
        "e6dc9f05bc9c9b07deedb27e2eef6dfbfaf3b8de2ffbda9c9adb7d9a3f9ad3d7",
        "f1b135fb3ccde7b5d96fdfd3b539cfe7e9fad63edb97ed7f95cc6aa8abceac12",
        "b1ac66d48a9975d442cda81dcc2c53ebd58cda606685daa866b5969491a8b5a4",
        "900435a5e4404d293950534a7a6a4a494f4d2919a829250335a564a4a6948cb5",
        "d6292553ad754ac9444d293952534a8ed49492999a523253534a166a4ac9424d",
        "2959a929256bad65a564abb5ac946cd4e4e3907397d3d2534e121797c3ede829",
        "298993cbbddbd1535612379747b7abbda2b4248eae24b7a3e7bc7075c579e1eb",
        "8af3c2d915e785b72bce0b77579c17feae382f1c5e715e78bc705eb8bc705ef8",
        "bc705e38bd705e78bd705eb8bd705ef8bd705e38be705e78be705eb8be705efe",
        "beef17968d9c27",
    ))
    .unwrap();
    assert_eq!((dyn_bytes[2] >> 1) & 3, 2);
    assert_eq!(
        zlib::decompress_zlib(&dyn_bytes, Some(dyn_expected.len())).unwrap(),
        dyn_expected
    );
}

#[test]
fn zlib_rejects_bad_adler_truncated_and_oversized() {
    let payload = b"adler check payload";
    let mut bad_adler = encode_zlib_stored(payload);
    *bad_adler.last_mut().unwrap() ^= 0x01;
    let err = zlib::decompress_zlib(&bad_adler, Some(payload.len()))
        .unwrap_err()
        .to_string();
    assert!(err.contains("Adler-32"), "{err}");

    // Truncated header, mid-block, and mid-trailer.
    let valid = encode_zlib_stored(payload);
    for cut in [0, 1, 5, 10, valid.len() - 1] {
        assert!(
            zlib::decompress_zlib(&valid[..cut], None).is_err(),
            "cut={cut} should fail"
        );
    }

    // Declared size mismatch and >MAX_DECOMPRESSED_SIZE rejected.
    assert!(zlib::decompress_zlib(&valid, Some(payload.len() + 1)).is_err());
    assert!(zlib::decompress_zlib(&valid, Some(zlib::MAX_DECOMPRESSED_SIZE + 1)).is_err());
}

#[test]
fn zlib_decompress_elf_section_shf_compressed_and_zdebug() {
    use object::write::{Object as WriteObject, SectionId};
    use object::{Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind};

    let payload_a = b"compressed SHF_COMPRESSED .debug_str payload";
    let payload_b = b"compressed legacy .zdebug_str payload";
    let stream_a = encode_zlib_stored(payload_a);
    let stream_b = encode_zlib_stored(payload_b);

    let mut chdr_a = Vec::new();
    chdr_a.extend_from_slice(&zlib::ELFCOMPRESS_ZLIB.to_le_bytes());
    chdr_a.extend_from_slice(&0u32.to_le_bytes());
    chdr_a.extend_from_slice(&(payload_a.len() as u64).to_le_bytes());
    chdr_a.extend_from_slice(&1u64.to_le_bytes());
    chdr_a.extend_from_slice(&stream_a);

    let mut zdebug_b = Vec::new();
    zdebug_b.extend_from_slice(b"ZLIB");
    zdebug_b.extend_from_slice(&(payload_b.len() as u64).to_be_bytes());
    zdebug_b.extend_from_slice(&stream_b);

    let mut obj = WriteObject::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let sec_a: SectionId = obj.add_section(vec![], b".debug_info".to_vec(), SectionKind::Debug);
    obj.section_mut(sec_a).flags = SectionFlags::Elf {
        sh_type: object::elf::SHT_PROGBITS,
        sh_flags: object::elf::SHF_COMPRESSED,
    };
    obj.append_section_data(sec_a, &chdr_a, 1);

    let sec_b: SectionId = obj.add_section(vec![], b".zdebug_str".to_vec(), SectionKind::Debug);
    obj.append_section_data(sec_b, &zdebug_b, 1);

    let elf_bytes = obj.write().unwrap();
    let parsed = object::File::parse(&*elf_bytes).unwrap();
    let a = parsed.section_by_name(".debug_info").unwrap();
    let b = parsed.section_by_name(".zdebug_str").unwrap();
    assert_eq!(zlib::decompress_elf_section(&a).unwrap().as_ref(), payload_a);
    assert_eq!(zlib::decompress_elf_section(&b).unwrap().as_ref(), payload_b);
}

// ---------------------------------------------------------------------------
// Cross-CU DW_FORM_ref_addr + Go DWARF attributes + .go.type cross-check tests
// ---------------------------------------------------------------------------

fn push_uleb(buf: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
        }
        buf.push(b);
        if v == 0 {
            break;
        }
    }
}

fn push_cstr(buf: &mut Vec<u8>, s: &str) {
    buf.extend_from_slice(s.as_bytes());
    buf.push(0);
}

/// Build a synthetic ELF64 containing a 2-CU DWARF4 (Go) `.debug_info` (zlib `SHF_COMPRESSED`)
/// where CU 1's `runtime.g` members reference types defined in CU 0 via `DW_FORM_ref_addr`, plus
/// a `.go.type` section with matching `abi.Type` / `abi.StructType` descriptors.
fn build_synthetic_go_elf() -> Vec<u8> {
    use object::write::Object as WriteObject;
    use object::{Architecture, BinaryFormat, Endianness, SectionFlags, SectionKind};

    // Abbrev table (DWARF 4, 64-bit address size):
    // 1: DW_TAG_compile_unit [children] (DW_AT_language data1)
    // 2: DW_TAG_base_type [no children] (DW_AT_name string, DW_AT_byte_size data1)
    // 3: DW_TAG_structure_type [children] (DW_AT_name string, DW_AT_byte_size udata,
    //                                      DW_AT_go_kind data1, DW_AT_go_runtime_type addr)
    // 4: DW_TAG_member [no children] (DW_AT_name string, DW_AT_data_member_location udata,
    //                                 DW_AT_type ref_addr)
    // 5: DW_TAG_structure_type (slice) [children] (DW_AT_name string, DW_AT_byte_size udata,
    //                                              DW_AT_go_kind data1, DW_AT_go_elem ref_addr)
    // 6: DW_TAG_typedef (chan) [no children] (DW_AT_name string, DW_AT_go_kind data1,
    //                                         DW_AT_go_elem ref_addr)
    // 7: DW_TAG_typedef (map) [no children] (DW_AT_name string, DW_AT_go_kind data1,
    //                                        DW_AT_go_key ref_addr, DW_AT_go_elem ref_addr)
    // 8: DW_TAG_typedef (iface) [no children] (DW_AT_name string, DW_AT_type ref_addr,
    //                                          DW_AT_go_kind data1)
    let mut abbrev = Vec::new();
    let add_ab = |buf: &mut Vec<u8>, code: u64, tag: DwTag, children: bool, attrs: &[(DwAt, dw::DwForm)]| {
        push_uleb(buf, code);
        push_uleb(buf, u64::from(tag.0));
        buf.push(u8::from(children));
        for &(at, form) in attrs {
            push_uleb(buf, u64::from(at.0));
            push_uleb(buf, u64::from(form.0));
        }
        buf.extend_from_slice(&[0, 0]);
    };
    add_ab(
        &mut abbrev,
        1,
        dw::DW_TAG_compile_unit,
        true,
        &[(dw::DW_AT_language, dw::DW_FORM_data1)],
    );
    add_ab(
        &mut abbrev,
        2,
        dw::DW_TAG_base_type,
        false,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (dw::DW_AT_byte_size, dw::DW_FORM_data1),
        ],
    );
    add_ab(
        &mut abbrev,
        3,
        dw::DW_TAG_structure_type,
        true,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (dw::DW_AT_byte_size, dw::DW_FORM_udata),
            (DW_AT_GO_KIND, dw::DW_FORM_data1),
            (DW_AT_GO_RUNTIME_TYPE, dw::DW_FORM_addr),
        ],
    );
    add_ab(
        &mut abbrev,
        4,
        dw::DW_TAG_member,
        false,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (dw::DW_AT_data_member_location, dw::DW_FORM_udata),
            (dw::DW_AT_type, dw::DW_FORM_ref_addr),
        ],
    );
    add_ab(
        &mut abbrev,
        5,
        dw::DW_TAG_structure_type,
        true,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (dw::DW_AT_byte_size, dw::DW_FORM_udata),
            (DW_AT_GO_KIND, dw::DW_FORM_data1),
            (DW_AT_GO_ELEM, dw::DW_FORM_ref_addr),
        ],
    );
    add_ab(
        &mut abbrev,
        6,
        dw::DW_TAG_typedef,
        false,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (DW_AT_GO_KIND, dw::DW_FORM_data1),
            (DW_AT_GO_ELEM, dw::DW_FORM_ref_addr),
        ],
    );
    add_ab(
        &mut abbrev,
        7,
        dw::DW_TAG_typedef,
        false,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (DW_AT_GO_KIND, dw::DW_FORM_data1),
            (DW_AT_GO_KEY, dw::DW_FORM_ref_addr),
            (DW_AT_GO_ELEM, dw::DW_FORM_ref_addr),
        ],
    );
    add_ab(
        &mut abbrev,
        8,
        dw::DW_TAG_typedef,
        false,
        &[
            (dw::DW_AT_name, dw::DW_FORM_string),
            (dw::DW_AT_type, dw::DW_FORM_ref_addr),
            (DW_AT_GO_KIND, dw::DW_FORM_data1),
        ],
    );
    abbrev.push(0); // end of abbrev table

    // Build `.go.type` section (placed at vaddr 0x200000 in the ELF):
    // Layout inside `.go.type`:
    // - 0x000..0x010: padding (so valid offsets are non-zero)
    // - runtime.stack abi.Type + abi.StructType + fields + names
    // - runtime.g abi.Type + abi.StructType + fields + names
    let gotype_vaddr: u64 = 0x200000;
    let mut gotype = vec![0u8; 16];
    let push_abi_name = |buf: &mut Vec<u8>, s: &str| -> u64 {
        let off = buf.len() as u64;
        buf.push(0); // flags
        push_uleb(buf, s.len() as u64);
        buf.extend_from_slice(s.as_bytes());
        off
    };
    let push_struct_type = |buf: &mut Vec<u8>,
                            name: &str,
                            byte_size: u64,
                            fields: &[(&str, u64)]|
     -> u64 {
        // Align to 8 bytes.
        while buf.len() % 8 != 0 {
            buf.push(0);
        }
        let str_off = push_abi_name(buf, &format!("*{name}")) as i32;
        let field_name_vaddrs: Vec<u64> = fields
            .iter()
            .map(|(fname, _)| gotype_vaddr + push_abi_name(buf, fname))
            .collect();
        while buf.len() % 8 != 0 {
            buf.push(0);
        }
        let fields_vaddr = gotype_vaddr + buf.len() as u64;
        for (&nv, &(_, foff)) in field_name_vaddrs.iter().zip(fields.iter()) {
            buf.extend_from_slice(&nv.to_le_bytes()); // Name *byte
            buf.extend_from_slice(&0u64.to_le_bytes()); // Typ *abi.Type
            buf.extend_from_slice(&foff.to_le_bytes()); // Offset uintptr
        }
        while buf.len() % 8 != 0 {
            buf.push(0);
        }
        let type_off = buf.len() as u64;
        // abi.Type (48 bytes)
        buf.extend_from_slice(&byte_size.to_le_bytes()); // Size_
        buf.extend_from_slice(&byte_size.to_le_bytes()); // PtrBytes
        buf.extend_from_slice(&0x1234_5678u32.to_le_bytes()); // Hash
        buf.push(0x02); // TFlagExtraStar
        buf.push(8); // Align_
        buf.push(8); // FieldAlign_
        buf.push(GO_KIND_STRUCT as u8); // Kind_
        buf.extend_from_slice(&0u64.to_le_bytes()); // Equal
        buf.extend_from_slice(&0u64.to_le_bytes()); // GCData
        buf.extend_from_slice(&str_off.to_le_bytes()); // Str
        buf.extend_from_slice(&0i32.to_le_bytes()); // PtrToThis
        // abi.StructType tail (32 bytes: PkgPath + Fields slice header)
        buf.extend_from_slice(&0u64.to_le_bytes()); // PkgPath
        buf.extend_from_slice(&fields_vaddr.to_le_bytes()); // Fields.ptr
        buf.extend_from_slice(&(fields.len() as u64).to_le_bytes()); // Fields.len
        buf.extend_from_slice(&(fields.len() as u64).to_le_bytes()); // Fields.cap
        type_off
    };

    let stack_rt_off = push_struct_type(&mut gotype, "runtime.stack", 16, &[("lo", 0), ("hi", 8)]);
    let g_rt_off = push_struct_type(
        &mut gotype,
        "runtime.g",
        96,
        &[
            ("stack", 0),
            ("stackguard0", 16),
            ("buf", 24),
            ("name", 48),
            ("ch", 64),
            ("mp", 72),
            ("err", 80),
        ],
    );

    // Build `.debug_info` with 2 CUs.
    let mut info = Vec::new();
    // --- CU 0: base types, runtime.stack, []uint8, string, chan int, map[string]int, runtime.iface, error ---
    let cu0_len_pos = info.len();
    info.extend_from_slice(&0u32.to_le_bytes()); // unit_length placeholder
    info.extend_from_slice(&4u16.to_le_bytes()); // version 4
    info.extend_from_slice(&0u32.to_le_bytes()); // debug_abbrev_offset
    info.push(8); // address_size

    info.push(1); // abbrev 1: compile_unit
    info.push(dw::DW_LANG_Go.0 as u8);

    let off_uintptr = info.len() as u32;
    info.push(2);
    push_cstr(&mut info, "uintptr");
    info.push(8);

    let off_uint8 = info.len() as u32;
    info.push(2);
    push_cstr(&mut info, "uint8");
    info.push(1);

    let off_int = info.len() as u32;
    info.push(2);
    push_cstr(&mut info, "int");
    info.push(8);

    let off_stack = info.len() as u32;
    info.push(3);
    push_cstr(&mut info, "runtime.stack");
    push_uleb(&mut info, 16);
    info.push(GO_KIND_STRUCT as u8);
    info.extend_from_slice(&stack_rt_off.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "lo");
    push_uleb(&mut info, 0);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "hi");
    push_uleb(&mut info, 8);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(0); // end runtime.stack children

    let off_slice = info.len() as u32;
    info.push(5);
    push_cstr(&mut info, "[]uint8");
    push_uleb(&mut info, 24);
    info.push(GO_KIND_SLICE as u8);
    info.extend_from_slice(&off_uint8.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "array");
    push_uleb(&mut info, 0);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "len");
    push_uleb(&mut info, 8);
    info.extend_from_slice(&off_int.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "cap");
    push_uleb(&mut info, 16);
    info.extend_from_slice(&off_int.to_le_bytes());
    info.push(0); // end []uint8 children

    let off_string = info.len() as u32;
    info.push(3);
    push_cstr(&mut info, "string");
    push_uleb(&mut info, 16);
    info.push(GO_KIND_STRING as u8);
    info.extend_from_slice(&0u64.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "str");
    push_uleb(&mut info, 0);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "len");
    push_uleb(&mut info, 8);
    info.extend_from_slice(&off_int.to_le_bytes());
    info.push(0); // end string children

    let off_chan = info.len() as u32;
    info.push(6);
    push_cstr(&mut info, "chan int");
    info.push(GO_KIND_CHAN as u8);
    info.extend_from_slice(&off_int.to_le_bytes());

    let off_map = info.len() as u32;
    info.push(7);
    push_cstr(&mut info, "map[string]int");
    info.push(GO_KIND_MAP as u8);
    info.extend_from_slice(&off_string.to_le_bytes());
    info.extend_from_slice(&off_int.to_le_bytes());

    let off_iface = info.len() as u32;
    info.push(3);
    push_cstr(&mut info, "runtime.iface");
    push_uleb(&mut info, 16);
    info.push(GO_KIND_STRUCT as u8);
    info.extend_from_slice(&0u64.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "tab");
    push_uleb(&mut info, 0);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(4);
    push_cstr(&mut info, "data");
    push_uleb(&mut info, 8);
    info.extend_from_slice(&off_uintptr.to_le_bytes());
    info.push(0); // end runtime.iface children

    let off_error = info.len() as u32;
    info.push(8);
    push_cstr(&mut info, "error");
    info.extend_from_slice(&off_iface.to_le_bytes());
    info.push(GO_KIND_INTERFACE as u8);

    info.push(0); // end CU 0 children
    let cu0_len = (info.len() - cu0_len_pos - 4) as u32;
    info[cu0_len_pos..cu0_len_pos + 4].copy_from_slice(&cu0_len.to_le_bytes());

    // --- CU 1: `runtime.g` referencing CU 0 types via `DW_FORM_ref_addr` ---
    let cu1_len_pos = info.len();
    info.extend_from_slice(&0u32.to_le_bytes());
    info.extend_from_slice(&4u16.to_le_bytes());
    info.extend_from_slice(&0u32.to_le_bytes());
    info.push(8);

    info.push(1); // compile_unit
    info.push(dw::DW_LANG_Go.0 as u8);

    info.push(3); // structure_type runtime.g
    push_cstr(&mut info, "runtime.g");
    push_uleb(&mut info, 96);
    info.push(GO_KIND_STRUCT as u8);
    info.extend_from_slice(&g_rt_off.to_le_bytes());
    for (fname, foff, ftype) in [
        ("stack", 0u64, off_stack),
        ("stackguard0", 16, off_uintptr),
        ("buf", 24, off_slice),
        ("name", 48, off_string),
        ("ch", 64, off_chan),
        ("mp", 72, off_map),
        ("err", 80, off_error),
    ] {
        info.push(4);
        push_cstr(&mut info, fname);
        push_uleb(&mut info, foff);
        info.extend_from_slice(&ftype.to_le_bytes());
    }
    info.push(0); // end runtime.g children
    info.push(0); // end CU 1 children
    let cu1_len = (info.len() - cu1_len_pos - 4) as u32;
    info[cu1_len_pos..cu1_len_pos + 4].copy_from_slice(&cu1_len.to_le_bytes());

    // Wrap `.debug_info` in `SHF_COMPRESSED` (`Elf64_Chdr` + zlib stored stream).
    let info_zlib = encode_zlib_stored(&info);
    let mut info_chdr = Vec::new();
    info_chdr.extend_from_slice(&zlib::ELFCOMPRESS_ZLIB.to_le_bytes());
    info_chdr.extend_from_slice(&0u32.to_le_bytes());
    info_chdr.extend_from_slice(&(info.len() as u64).to_le_bytes());
    info_chdr.extend_from_slice(&1u64.to_le_bytes());
    info_chdr.extend_from_slice(&info_zlib);

    let mut obj = WriteObject::new(BinaryFormat::Elf, Architecture::Aarch64, Endianness::Little);
    let sec_abbrev = obj.add_section(vec![], b".debug_abbrev".to_vec(), SectionKind::Debug);
    obj.append_section_data(sec_abbrev, &abbrev, 1);

    let sec_info = obj.add_section(vec![], b".debug_info".to_vec(), SectionKind::Debug);
    obj.section_mut(sec_info).flags = SectionFlags::Elf {
        sh_type: object::elf::SHT_PROGBITS,
        sh_flags: object::elf::SHF_COMPRESSED,
    };
    obj.append_section_data(sec_info, &info_chdr, 1);

    let sec_gotype = obj.add_section(vec![], b".go.type".to_vec(), SectionKind::ReadOnlyData);
    obj.append_section_data(sec_gotype, &gotype, 8);
    // Patch `.go.type` sh_addr in the emitted ELF to `gotype_vaddr` so `Fields.ptr` pointers resolve.
    let mut elf = obj.write().unwrap();
    patch_elf64_section_vaddr(&mut elf, ".go.type", gotype_vaddr);
    elf
}

/// Patch `sh_addr` of a named ELF64 section header in-place (for synthetic `.go.type` tests).
fn patch_elf64_section_vaddr(elf: &mut [u8], target: &str, vaddr: u64) {
    let e_shoff = u64::from_le_bytes(elf[40..48].try_into().unwrap()) as usize;
    let e_shentsize = u16::from_le_bytes(elf[58..60].try_into().unwrap()) as usize;
    let e_shnum = u16::from_le_bytes(elf[60..62].try_into().unwrap()) as usize;
    let e_shstrndx = u16::from_le_bytes(elf[62..64].try_into().unwrap()) as usize;
    let shstr_hdr = e_shoff + e_shstrndx * e_shentsize;
    let shstr_off = u64::from_le_bytes(elf[shstr_hdr + 24..shstr_hdr + 32].try_into().unwrap()) as usize;
    let shstr_sz = u64::from_le_bytes(elf[shstr_hdr + 32..shstr_hdr + 40].try_into().unwrap()) as usize;
    let shstr = elf[shstr_off..shstr_off + shstr_sz].to_vec();

    for i in 0..e_shnum {
        let off = e_shoff + i * e_shentsize;
        let name_off = u32::from_le_bytes(elf[off..off + 4].try_into().unwrap()) as usize;
        let end = shstr[name_off..].iter().position(|&b| b == 0).unwrap();
        let name = std::str::from_utf8(&shstr[name_off..name_off + end]).unwrap();
        if name == target {
            elf[off + 16..off + 24].copy_from_slice(&vaddr.to_le_bytes());
            return;
        }
    }
    panic!("section `{target}` not found");
}

#[test]
fn cross_cu_debug_info_ref_and_go_types() {
    let elf = build_synthetic_go_elf();
    assert!(go_layout::is_go_elf(&elf));
    let dw = read_elf_dwarf(&elf).unwrap();

    let g = dw
        .layouts
        .get("runtime.g")
        .unwrap_or_else(|| panic!("missing runtime.g; keys={:?}", dw.layouts.keys()));
    assert_eq!(g.byte_size, 96);
    assert!(dw.go_runtime_types.contains_key("runtime.g"));
    assert!(dw.go_runtime_types.contains_key("runtime.stack"));

    let member = |n: &str| {
        g.members
            .iter()
            .find(|m| m.name == n)
            .unwrap_or_else(|| panic!("missing member `{n}` in {:?}", g.members))
    };
    assert_eq!((member("stack").byte_offset, member("stack").byte_size), (0, 16));
    assert_eq!(member("stack").c_type, "runtime.stack");
    assert_eq!(member("stack").aggregate.as_deref(), Some("runtime.stack"));
    assert_eq!(
        (member("stackguard0").byte_offset, member("stackguard0").byte_size),
        (16, 8)
    );
    assert_eq!(member("stackguard0").c_type, "uintptr");
    assert_eq!((member("buf").byte_offset, member("buf").byte_size), (24, 24));
    assert_eq!(member("buf").c_type, "[]uint8");
    assert_eq!(member("buf").array_elem_size, Some(1));
    assert_eq!((member("name").byte_offset, member("name").byte_size), (48, 16));
    assert_eq!(member("name").c_type, "string");
    assert_eq!((member("ch").byte_offset, member("ch").byte_size), (64, 8));
    assert_eq!(member("ch").c_type, "chan int");
    assert_eq!((member("mp").byte_offset, member("mp").byte_size), (72, 8));
    assert_eq!(member("mp").c_type, "map[string]int");
    assert_eq!((member("err").byte_offset, member("err").byte_size), (80, 16));
    assert_eq!(member("err").c_type, "error");
    assert_eq!(member("err").aggregate.as_deref(), Some("runtime.iface"));

    // `.go.type` cross-checking passes when DWARF matches `.go.type`.
    let sel: Vec<&DwarfTypeLayout> = dw.layouts.values().collect();
    let report = go_layout::check_go_types(&elf, &dw, &sel).unwrap();
    report.ensure_ok().unwrap();
    assert_eq!(report.structs_checked, 2);
    assert_eq!(report.fields_checked, 9); // 2 in runtime.stack + 7 in runtime.g

    // Mutated DWARF struct size is caught.
    let mut bad_size_g = g.clone();
    bad_size_g.byte_size = 104;
    let bad_report = go_layout::check_go_types(&elf, &dw, &[&bad_size_g]).unwrap();
    assert!(bad_report.ensure_ok().is_err());
    assert!(
        bad_report.mismatches[0].contains("size mismatch"),
        "{:?}",
        bad_report.mismatches
    );

    // Mutated DWARF field offset is caught.
    let mut bad_off_g = g.clone();
    bad_off_g
        .members
        .iter_mut()
        .find(|m| m.name == "stackguard0")
        .unwrap()
        .byte_offset = 20;
    let bad_off_report = go_layout::check_go_types(&elf, &dw, &[&bad_off_g]).unwrap();
    assert!(bad_off_report.ensure_ok().is_err());
    assert!(
        bad_off_report.mismatches[0].contains("offset mismatch"),
        "{:?}",
        bad_off_report.mismatches
    );
}

#[test]
fn go_layout_lean_emission_nat_bitvec_module_and_headers() {
    let elf = build_synthetic_go_elf();

    // Nat mode without module wrapper.
    let lean_nat = go_layout::emit_go_layouts_lean(
        &elf,
        &go_layout::GoLayoutEmitOptions {
            namespace: None,
            bitvec: false,
            runtime_core: true,
            filters: Vec::new(),
            check_go_types: true,
            include_abi_headers: true,
        },
    )
    .unwrap();
    assert!(lean_nat.contains("namespace Runtime_gLayout"), "{lean_nat}");
    assert!(lean_nat.contains("abbrev size : Nat := 0x60"), "{lean_nat}");
    assert!(lean_nat.contains("abbrev offStack : Nat := 0x0"), "{lean_nat}");
    assert!(lean_nat.contains("abbrev offStack_Hi : Nat := 0x8"), "{lean_nat}");
    assert!(
        lean_nat.contains("abbrev offStackguard0 : Nat := 0x10"),
        "{lean_nat}"
    );
    assert!(lean_nat.contains("namespace GoSliceHeader"), "{lean_nat}");
    assert!(lean_nat.contains("abbrev offCap : Nat := 0x10"), "{lean_nat}");
    assert!(lean_nat.contains("namespace GoStringHeader"), "{lean_nat}");
    assert!(lean_nat.contains("namespace GoIfaceHeader"), "{lean_nat}");
    assert!(lean_nat.contains("namespace GoEfaceHeader"), "{lean_nat}");
    assert!(lean_nat.contains("abbrev offType : Nat := 0x0"), "{lean_nat}");

    // BitVec 64 + module + namespace wrapper mode.
    let lean_bv = go_layout::emit_go_layouts_lean(
        &elf,
        &go_layout::GoLayoutEmitOptions {
            namespace: Some("MyApp.GoLayouts".to_string()),
            bitvec: true,
            runtime_core: true,
            filters: Vec::new(),
            check_go_types: true,
            include_abi_headers: true,
        },
    )
    .unwrap();
    assert!(lean_bv.contains("Copyright 2026 Google LLC"), "{lean_bv}");
    assert!(lean_bv.contains("\nmodule\n"), "{lean_bv}");
    assert!(lean_bv.contains("namespace MyApp.GoLayouts"), "{lean_bv}");
    assert!(lean_bv.contains("end MyApp.GoLayouts"), "{lean_bv}");
    assert!(
        lean_bv.contains("@[expose] def offStackguard0 : BitVec 64 := 0x10#64"),
        "{lean_bv}"
    );
    assert!(
        lean_bv.contains("@[expose] def offStackguard0Nat : Nat := 0x10"),
        "{lean_bv}"
    );
    assert!(
        lean_bv.contains("@[expose] def sizeBV : BitVec 64 := 0x18#64"),
        "{lean_bv}"
    );
    assert!(
        lean_bv.contains("@[expose] def offData : BitVec 64 := 0x0#64"),
        "{lean_bv}"
    );
    assert!(
        lean_bv.contains("@[expose] def offTab : BitVec 64 := 0x0#64"),
        "{lean_bv}"
    );
}
