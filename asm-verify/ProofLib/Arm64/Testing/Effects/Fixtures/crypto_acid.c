// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/*
 * Portable freestanding C cryptographic acid-test suite for constant-time
 * machine-code verification across AArch64 (`Specs.Dsl.Ct`) and x86-64
 * (`SpecsX86.Ct`):
 *
 *  1. `chacha20_quarter_round`: RFC 8439 Section 2.1 ChaCha20 quarter round.
 *  2. `chacha20_xor_stream`:    Arbitrary-length constant-time stream XOR.
 *  3. `aead_open`:              Constant-time 16-byte AEAD tag comparison with
 *                               a compiler value barrier and a single verdict
 *                               branch (decrypt on valid tag, zeroize on fail).
 *  4. `ct_shl_public_count`:    Dynamic public-count bit shift (`.cl` on x86-64).
 *  5. `ct_zeroize`:             Constant-time buffer zeroization (`rep stosb`
 *                               on x86-64 with `-mstringop-strategy=rep_byte`).
 *  6. `chacha20_qr_self_dit`:   (AArch64) `MSR DIT, #1` + ChaCha20 quarter round.
 *  7. `chacha20_qr_alloc_scratch`: (AArch64) Non-fixed `SYS_mmap` scratch page,
 *                               ChaCha20 quarter round, scratch zeroization, and
 *                               `SYS_munmap`.
 */

typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef unsigned long uint64_t;
typedef unsigned long size_t;

static inline uint32_t rotl32(uint32_t x, unsigned int n) {
    return (x << n) | (x >> (32u - n));
}

/* Standard compiler value barrier preventing optimizing compilers from
 * converting branchless bitwise tag accumulation into short-circuiting
 * per-byte branches. */
static inline uint32_t ct_value_barrier_u32(uint32_t a) {
    __asm__ volatile("" : "+r"(a));
    return a;
}

/* 1. RFC 8439 Section 2.1 ChaCha20 Quarter Round on 4 x uint32_t words. */
void chacha20_quarter_round(uint32_t st[4]) {
    uint32_t a = st[0], b = st[1], c = st[2], d = st[3];
    a += b; d ^= a; d = rotl32(d, 16);
    c += d; b ^= c; b = rotl32(b, 12);
    a += b; d ^= a; d = rotl32(d, 8);
    c += d; b ^= c; b = rotl32(b, 7);
    st[0] = a; st[1] = b; st[2] = c; st[3] = d;
}

/* 2. Constant-time arbitrary-length stream XOR (ChaCha20 keystream apply). */
void chacha20_xor_stream(uint8_t *out, const uint8_t *in, const uint8_t *ks, size_t len) {
    for (size_t i = 0; i < len; i++) {
        out[i] = in[i] ^ ks[i];
    }
}

/* 3. Constant-time 16-byte AEAD tag comparison + open with a single verdict
 *    branch. Compares all 16 tag bytes branchlessly, declassifies ONLY the
 *    boolean verdict (`diff == 0`), and either decrypts `out[0..len)` (return 1)
 *    or zeroizes `out[0..len)` (return 0). */
uint64_t aead_open(uint8_t *out, const uint8_t *ct, const uint8_t *ks, size_t len,
                   const uint8_t tag[16], const uint8_t expected_tag[16]) {
    uint32_t diff = 0;
    for (size_t i = 0; i < 16; i++) {
        diff = ct_value_barrier_u32(diff | (uint32_t)(tag[i] ^ expected_tag[i]));
    }
    if (diff != 0) {
        for (size_t i = 0; i < len; i++) {
            out[i] = 0;
        }
        return 0;
    }
    for (size_t i = 0; i < len; i++) {
        out[i] = ct[i] ^ ks[i];
    }
    return 1;
}

/* 4. Dynamic public-count 64-bit left shift (compiles to `shl rax, cl` on x86-64). */
uint64_t ct_shl_public_count(uint64_t secret, uint32_t pub_shift) {
    return secret << (pub_shift & 63u);
}

/* 5. Constant-time buffer zeroization (compiles to `rep stosb` on x86-64 with
 *    `-mstringop-strategy=rep_byte`). */
void ct_zeroize(uint8_t *buf, size_t len) {
    for (size_t i = 0; i < len; i++) {
        buf[i] = 0;
    }
}

#ifdef __aarch64__
static inline long sys_mmap(void *addr, size_t len, long prot, long flags, long fd, long off) {
    register long x0 __asm__("x0") = (long)addr;
    register long x1 __asm__("x1") = (long)len;
    register long x2 __asm__("x2") = prot;
    register long x3 __asm__("x3") = flags;
    register long x4 __asm__("x4") = fd;
    register long x5 __asm__("x5") = off;
    register long x8 __asm__("x8") = 222; /* __NR_mmap */
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5), "r"(x8)
                     : "memory");
    return x0;
}

static inline long sys_munmap(void *addr, size_t len) {
    register long x0 __asm__("x0") = (long)addr;
    register long x1 __asm__("x1") = (long)len;
    register long x8 __asm__("x8") = 215; /* __NR_munmap */
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x8)
                     : "memory");
    return x0;
}

/* 6. Self-enabled Armv8.4-A FEAT_DIT wrapper (`MSR DIT, #1` + quarter round). */
void chacha20_qr_self_dit(uint32_t st[4]) {
    __asm__ volatile(".inst 0xd503415f" : : : "memory");
    chacha20_quarter_round(st);
}

/* 7. Allocating crypto wrapper: allocates a 4 KiB anonymous scratch page via
 *    non-fixed `SYS_mmap`, runs the ChaCha20 quarter round through scratch,
 *    writes `out[0..4)`, zeroizes scratch, and releases it via `SYS_munmap`. */
long chacha20_qr_alloc_scratch(uint32_t out[4], const uint32_t in[4]) {
    long p = sys_mmap((void *)0, 4096, 3 /* PROT_READ|PROT_WRITE */,
                      0x22 /* MAP_PRIVATE|MAP_ANONYMOUS */, -1, 0);
    if (p < 0) {
        return p;
    }
    uint32_t *scratch = (uint32_t *)p;
    scratch[0] = in[0];
    scratch[1] = in[1];
    scratch[2] = in[2];
    scratch[3] = in[3];
    uint32_t a = scratch[0], b = scratch[1], c = scratch[2], d = scratch[3];
    a += b; d ^= a; d = rotl32(d, 16);
    c += d; b ^= c; b = rotl32(b, 12);
    a += b; d ^= a; d = rotl32(d, 8);
    c += d; b ^= c; b = rotl32(b, 7);
    out[0] = a; out[1] = b; out[2] = c; out[3] = d;
    scratch[0] = 0; scratch[1] = 0; scratch[2] = 0; scratch[3] = 0;
    sys_munmap(scratch, 4096);
    return 0;
}
#endif
