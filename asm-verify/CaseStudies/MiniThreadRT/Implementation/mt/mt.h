// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/*
 * Minimal freestanding Linux AArch64 concurrency runtime (`MiniThreadRT`, `mt_*`).
 *
 * Uses only 5 Linux AArch64 syscalls on normal runs (`SYS_read`, `SYS_clone`
 * with `0x50f00`, `SYS_futex` private wait/wake, `SYS_exit`, `SYS_exit_group`;
 * plus `SYS_write` on the unreachable `mt_panic` failure path):
 *   - `mt_mutex_t`: LSE `SWPA`/`STLR` spinlock.
 *   - `mt_atomic_i64_t`: LSE `LDADDAL`/`LDAR` 64-bit atomic integer.
 *   - `mt_atomic_u64_t`: LSE `CASAL`/`LDAR` 64-bit compare-and-swap atomic.
 *   - `mt_wg_t`: atomic counter + futex waitgroup (`add`/`done`/`wait`).
 *   - `mt_chan_t`: bounded MPMC channel (`send`/`recv`/`close`).
 *   - `mt_cond_t`: blocking futex condition variable (`wait`/`signal`/`broadcast`).
 *   - `mt_barrier_t`: reusable N-thread generation futex barrier (`init`/`wait`).
 *   - `mt_once_t`: blocking 3-state lazy `OnceCell` (`init`/`call`).
 *   - `mt_spawn`: OS thread creation via `SYS_clone(0x50f00)` with `-EAGAIN`
 *     retry and clean `SYS_exit(0)` on thread return.
 *   - Shared pure helpers: `mt_memeq`, `mt_crc32_update`, `mt_merge_u64`,
 *     `mt_sort_u64`.
 */

#ifndef MT_RUNTIME_H
#define MT_RUNTIME_H

#include <stdint.h>

#define MT_MAX_STDIN 65536u
#define MT_STACK_SIZE 8192u

/* Entry point implemented by each program. */
void c_main(void);

/* --- Freestanding I/O & lifecycle --- */

uint64_t mt_read_stdin_limit(uint8_t *buf, uint64_t limit);
__attribute__((noreturn)) void mt_panic(const char *msg);
__attribute__((noreturn)) void mt_exit_group(uint64_t code);

/* --- Shared pure helpers --- */

int mt_memeq(const uint8_t *a, const uint8_t *b, uint64_t n);
uint32_t mt_crc32_update(uint32_t crc, const uint8_t *buf, uint64_t len);
void mt_merge_u64(uint64_t *dst, const uint64_t *left, uint64_t nleft,
                  const uint64_t *right, uint64_t nright);
void mt_sort_u64(uint64_t *a, uint64_t *tmp, uint64_t n);

/* --- Concurrency primitives --- */

typedef struct {
    uint32_t state;
} mt_mutex_t;

void mt_mutex_init(mt_mutex_t *m);
void mt_mutex_lock(mt_mutex_t *m);
void mt_mutex_unlock(mt_mutex_t *m);

typedef struct {
    int64_t val;
} mt_atomic_i64_t;

void mt_atomic_i64_init(mt_atomic_i64_t *a, int64_t v);
int64_t mt_atomic_i64_add(mt_atomic_i64_t *a, int64_t delta);
int64_t mt_atomic_i64_load(mt_atomic_i64_t *a);

typedef struct {
    uint64_t val;
} mt_atomic_u64_t;

void mt_atomic_u64_init(mt_atomic_u64_t *a, uint64_t v);
uint64_t mt_atomic_u64_load(mt_atomic_u64_t *a);
int mt_atomic_u64_cas(mt_atomic_u64_t *a, uint64_t expected, uint64_t desired);

typedef struct {
    uint32_t count;
} mt_wg_t;

void mt_wg_init(mt_wg_t *wg);
void mt_wg_add(mt_wg_t *wg, uint32_t delta);
void mt_wg_done(mt_wg_t *wg);
void mt_wg_wait(mt_wg_t *wg);

typedef struct {
    uint64_t a;
    uint64_t b;
    uint64_t c;
} mt_msg_t;

typedef struct {
    mt_mutex_t mu;
    uint32_t head;
    uint32_t tail;
    uint32_t count;
    uint32_t cap;
    uint32_t closed;
    uint32_t seq;
    mt_msg_t *buf;
} mt_chan_t;

void mt_chan_init(mt_chan_t *ch, mt_msg_t *buf, uint32_t cap);
void mt_chan_send(mt_chan_t *ch, uint64_t a, uint64_t b, uint64_t c);
int mt_chan_recv(mt_chan_t *ch, mt_msg_t *out);
void mt_chan_close(mt_chan_t *ch);

typedef struct {
    uint32_t seq;
} mt_cond_t;

void mt_cond_init(mt_cond_t *c);
void mt_cond_wait(mt_cond_t *c, mt_mutex_t *m);
void mt_cond_signal(mt_cond_t *c);
void mt_cond_broadcast(mt_cond_t *c);

typedef struct {
    uint32_t count;
    uint32_t arrived;
    uint32_t generation;
    mt_mutex_t mu;
} mt_barrier_t;

void mt_barrier_init(mt_barrier_t *b, uint32_t n);
void mt_barrier_wait(mt_barrier_t *b);

typedef struct {
    uint32_t state; /* 0 = uninit, 1 = initializing, 2 = initialized */
} mt_once_t;

void mt_once_init(mt_once_t *o);
void mt_once_call(mt_once_t *o, void (*init_fn)(void));

/*
 * Spawn a new OS thread running `fn(arg)` on `stack_top` (must be 16-byte
 * aligned top of a caller-owned stack buffer of at least 64 bytes).
 * Retries `SYS_clone` on transient `-EAGAIN`/`-ENOMEM`.
 */
void mt_spawn(void (*fn)(void *), void *arg, void *stack_top);

#endif /* MT_RUNTIME_H */
