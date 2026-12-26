// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

// Streaming binary-framed CLI driver for `ryu` v1.0.23 (`ryu_cli.elf`).
//
// Reads a stream of tagged little-endian IEEE-754 float records from stdin (fd 0):
//   - `'d'` (`0x64`) followed by 8 little-endian bytes (`f64`): formats via `ryu_format_f64`
//     and writes the resulting decimal string followed by `'\n'` to stdout (fd 1).
//   - `'f'` (`0x66`) followed by 4 little-endian bytes (`f32`): formats via `ryu_format_f32`
//     and writes the resulting decimal string followed by `'\n'` to stdout (fd 1).
//
// Exits 0 on clean EOF at a record boundary, or 1 on an unknown tag, truncated record, or I/O
// error. Uses constant stack space and zero heap allocations.

#include <stddef.h>
#include <stdint.h>
#include <unistd.h>

typedef struct {
    const unsigned char *ptr;
    size_t len;
} RyuStr;

typedef struct {
    unsigned char bytes[24];
} RyuBuffer;

RyuStr ryu_format_f64(RyuBuffer *buf, double x);
RyuStr ryu_format_f32(RyuBuffer *buf, float x);

static int write_all(const unsigned char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t w = write(1, buf + off, len - off);
        if (w <= 0) return -1;
        off += (size_t)w;
    }
    return 0;
}

static int read_exact(unsigned char *buf, size_t len) {
    size_t off = 0;
    while (off < len) {
        ssize_t r = read(0, buf + off, len - off);
        if (r <= 0) return -1;
        off += (size_t)r;
    }
    return 0;
}

int main(void) {
    unsigned char tag;
    unsigned char raw[8];
    unsigned char nl = '\n';
    RyuBuffer buf;
    for (;;) {
        ssize_t r = read(0, &tag, 1);
        if (r == 0) return 0;
        if (r < 0) return 1;
        RyuStr s;
        if (tag == 'd') {
            if (read_exact(raw, 8) != 0) return 1;
            double x;
            __builtin_memcpy(&x, raw, 8);
            s = ryu_format_f64(&buf, x);
        } else if (tag == 'f') {
            if (read_exact(raw, 4) != 0) return 1;
            float x;
            __builtin_memcpy(&x, raw, 4);
            s = ryu_format_f32(&buf, x);
        } else {
            return 1;
        }
        if (write_all(s.ptr, s.len) != 0) return 1;
        if (write(1, &nl, 1) != 1) return 1;
    }
}
