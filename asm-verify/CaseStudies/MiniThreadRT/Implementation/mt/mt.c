// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "mt.h"

#define SYS_READ 63u
#define SYS_WRITE 64u
#define SYS_EXIT 93u
#define SYS_EXIT_GROUP 94u
#define SYS_FUTEX 98u
#define FUTEX_WAIT_PRIVATE 128u
#define FUTEX_WAKE_PRIVATE 129u

static inline int64_t sys_read(uint64_t fd, uint8_t *buf, uint64_t count) {
    register uint64_t x0 __asm__("x0") = fd;
    register uint64_t x1 __asm__("x1") = (uint64_t)buf;
    register uint64_t x2 __asm__("x2") = count;
    register uint64_t x8 __asm__("x8") = SYS_READ;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x8)
                     : "memory");
    return (int64_t)x0;
}

static inline int64_t sys_write(uint64_t fd, const uint8_t *buf, uint64_t count) {
    register uint64_t x0 __asm__("x0") = fd;
    register uint64_t x1 __asm__("x1") = (uint64_t)buf;
    register uint64_t x2 __asm__("x2") = count;
    register uint64_t x8 __asm__("x8") = SYS_WRITE;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x8)
                     : "memory");
    return (int64_t)x0;
}

static inline void sys_futex_wait(uint32_t *uaddr, uint32_t expected) {
    register uint64_t x0 __asm__("x0") = (uint64_t)uaddr;
    register uint64_t x1 __asm__("x1") = FUTEX_WAIT_PRIVATE;
    register uint64_t x2 __asm__("x2") = (uint64_t)expected;
    register uint64_t x3 __asm__("x3") = 0u;
    register uint64_t x8 __asm__("x8") = SYS_FUTEX;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x3), "r"(x8)
                     : "memory");
}

static inline void sys_futex_wake(uint32_t *uaddr, uint32_t count) {
    register uint64_t x0 __asm__("x0") = (uint64_t)uaddr;
    register uint64_t x1 __asm__("x1") = FUTEX_WAKE_PRIVATE;
    register uint64_t x2 __asm__("x2") = (uint64_t)count;
    register uint64_t x8 __asm__("x8") = SYS_FUTEX;
    __asm__ volatile("svc #0"
                     : "+r"(x0)
                     : "r"(x1), "r"(x2), "r"(x8)
                     : "memory");
}

__attribute__((noinline, noreturn))
void mt_exit_group(uint64_t code) {
    register uint64_t x0 __asm__("x0") = code;
    register uint64_t x8 __asm__("x8") = SYS_EXIT_GROUP;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}

__attribute__((noinline, noreturn))
void mt_panic(const char *msg) {
    uint64_t len = 0u;
    while (msg[len] != '\0') {
        len++;
    }
    if (len > 0u) {
        (void)sys_write(2u, (const uint8_t *)msg, len);
    }
    uint8_t nl = '\n';
    (void)sys_write(2u, &nl, 1u);
    mt_exit_group(2u);
}

__attribute__((noinline))
uint64_t mt_read_stdin_limit(uint8_t *buf, uint64_t limit) {
    uint64_t total = 0u;
    while (total < limit) {
        int64_t r = sys_read(0u, buf + total, limit - total);
        if (r <= 0) {
            break;
        }
        total += (uint64_t)r;
    }
    return total;
}

__attribute__((naked, noreturn))
void _start(void) {
    __asm__ volatile(
        "bl c_main\n"
        "mov x0, #0\n"
        "mov x8, #94\n"
        "svc #0\n"
    );
}

/* --- Shared pure helpers --- */

__attribute__((noinline))
int mt_memeq(const uint8_t *a, const uint8_t *b, uint64_t n) {
    for (uint64_t i = 0u; i < n; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

__attribute__((noinline))
uint32_t mt_crc32_update(uint32_t crc, const uint8_t *buf, uint64_t len) {
    uint32_t c = ~crc;
    for (uint64_t i = 0u; i < len; i++) {
        c ^= (uint32_t)buf[i];
        for (uint32_t bit = 0u; bit < 8u; bit++) {
            uint32_t mask = -(c & 1u);
            c = (c >> 1u) ^ (0xedb88320u & mask);
        }
    }
    return ~c;
}

__attribute__((noinline))
void mt_merge_u64(uint64_t *dst, const uint64_t *left, uint64_t nleft,
                  const uint64_t *right, uint64_t nright) {
    uint64_t i = 0u;
    uint64_t j = 0u;
    uint64_t k = 0u;
    while (i < nleft && j < nright) {
        if (left[i] <= right[j]) {
            dst[k++] = left[i++];
        } else {
            dst[k++] = right[j++];
        }
    }
    while (i < nleft) {
        dst[k++] = left[i++];
    }
    while (j < nright) {
        dst[k++] = right[j++];
    }
}

__attribute__((noinline))
void mt_sort_u64(uint64_t *a, uint64_t *tmp, uint64_t n) {
    if (n <= 1u) {
        return;
    }
    uint64_t mid = n / 2u;
    mt_sort_u64(a, tmp, mid);
    mt_sort_u64(a + mid, tmp + mid, n - mid);
    mt_merge_u64(tmp, a, mid, a + mid, n - mid);
    for (uint64_t i = 0u; i < n; i++) {
        a[i] = tmp[i];
    }
}

/* --- Concurrency primitives --- */

__attribute__((noinline))
void mt_mutex_init(mt_mutex_t *m) {
    m->state = 0u;
}

__attribute__((noinline))
void mt_mutex_lock(mt_mutex_t *m) {
    while (__atomic_exchange_n(&m->state, 1u, __ATOMIC_ACQUIRE) != 0u) {
    }
}

__attribute__((noinline))
void mt_mutex_unlock(mt_mutex_t *m) {
    __atomic_store_n(&m->state, 0u, __ATOMIC_RELEASE);
}

__attribute__((noinline))
void mt_atomic_i64_init(mt_atomic_i64_t *a, int64_t v) {
    a->val = v;
}

__attribute__((noinline))
int64_t mt_atomic_i64_add(mt_atomic_i64_t *a, int64_t delta) {
    return __atomic_fetch_add(&a->val, delta, __ATOMIC_SEQ_CST);
}

__attribute__((noinline))
int64_t mt_atomic_i64_load(mt_atomic_i64_t *a) {
    return __atomic_load_n(&a->val, __ATOMIC_SEQ_CST);
}

__attribute__((noinline))
void mt_atomic_u64_init(mt_atomic_u64_t *a, uint64_t v) {
    a->val = v;
}

__attribute__((noinline))
uint64_t mt_atomic_u64_load(mt_atomic_u64_t *a) {
    return __atomic_load_n(&a->val, __ATOMIC_ACQUIRE);
}

__attribute__((noinline))
int mt_atomic_u64_cas(mt_atomic_u64_t *a, uint64_t expected, uint64_t desired) {
    uint64_t exp = expected;
    return __atomic_compare_exchange_n(&a->val, &exp, desired, 0,
                                       __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE) ? 1 : 0;
}

__attribute__((noinline))
void mt_wg_init(mt_wg_t *wg) {
    wg->count = 0u;
}

__attribute__((noinline))
void mt_wg_add(mt_wg_t *wg, uint32_t delta) {
    __atomic_fetch_add(&wg->count, delta, __ATOMIC_ACQ_REL);
}

__attribute__((noinline))
void mt_wg_done(mt_wg_t *wg) {
    if (__atomic_fetch_sub(&wg->count, 1u, __ATOMIC_ACQ_REL) == 1u) {
        sys_futex_wake(&wg->count, 0x7fffffffu);
    }
}

__attribute__((noinline))
void mt_wg_wait(mt_wg_t *wg) {
    for (;;) {
        uint32_t c = __atomic_load_n(&wg->count, __ATOMIC_ACQUIRE);
        if (c == 0u) {
            return;
        }
        sys_futex_wait(&wg->count, c);
    }
}

__attribute__((noinline))
void mt_chan_init(mt_chan_t *ch, mt_msg_t *buf, uint32_t cap) {
    ch->mu.state = 0u;
    ch->head = 0u;
    ch->tail = 0u;
    ch->count = 0u;
    ch->cap = cap;
    ch->closed = 0u;
    ch->seq = 0u;
    ch->buf = buf;
}

__attribute__((noinline))
void mt_chan_send(mt_chan_t *ch, uint64_t a, uint64_t b, uint64_t c) {
    for (;;) {
        mt_mutex_lock(&ch->mu);
        if (ch->count < ch->cap) {
            uint32_t tail = ch->tail;
            mt_msg_t *slot = &ch->buf[tail];
            slot->a = a;
            slot->b = b;
            slot->c = c;
            tail++;
            if (tail == ch->cap) {
                tail = 0u;
            }
            ch->tail = tail;
            ch->count++;
            (void)__atomic_fetch_add(&ch->seq, 1u, __ATOMIC_RELEASE);
            mt_mutex_unlock(&ch->mu);
            sys_futex_wake(&ch->seq, 0x7fffffffu);
            return;
        }
        uint32_t s = __atomic_load_n(&ch->seq, __ATOMIC_ACQUIRE);
        mt_mutex_unlock(&ch->mu);
        sys_futex_wait(&ch->seq, s);
    }
}

__attribute__((noinline))
int mt_chan_recv(mt_chan_t *ch, mt_msg_t *out) {
    for (;;) {
        mt_mutex_lock(&ch->mu);
        if (ch->count > 0u) {
            uint32_t head = ch->head;
            const mt_msg_t *slot = &ch->buf[head];
            out->a = slot->a;
            out->b = slot->b;
            out->c = slot->c;
            head++;
            if (head == ch->cap) {
                head = 0u;
            }
            ch->head = head;
            ch->count--;
            (void)__atomic_fetch_add(&ch->seq, 1u, __ATOMIC_RELEASE);
            mt_mutex_unlock(&ch->mu);
            sys_futex_wake(&ch->seq, 0x7fffffffu);
            return 1;
        }
        if (ch->closed != 0u) {
            mt_mutex_unlock(&ch->mu);
            return 0;
        }
        uint32_t s = __atomic_load_n(&ch->seq, __ATOMIC_ACQUIRE);
        mt_mutex_unlock(&ch->mu);
        sys_futex_wait(&ch->seq, s);
    }
}

__attribute__((noinline))
void mt_chan_close(mt_chan_t *ch) {
    mt_mutex_lock(&ch->mu);
    ch->closed = 1u;
    (void)__atomic_fetch_add(&ch->seq, 1u, __ATOMIC_RELEASE);
    mt_mutex_unlock(&ch->mu);
    sys_futex_wake(&ch->seq, 0x7fffffffu);
}

__attribute__((noinline))
void mt_cond_init(mt_cond_t *c) {
    c->seq = 0u;
}

__attribute__((noinline))
void mt_cond_wait(mt_cond_t *c, mt_mutex_t *m) {
    uint32_t s = __atomic_load_n(&c->seq, __ATOMIC_ACQUIRE);
    mt_mutex_unlock(m);
    sys_futex_wait(&c->seq, s);
    mt_mutex_lock(m);
}

__attribute__((noinline))
void mt_cond_signal(mt_cond_t *c) {
    (void)__atomic_fetch_add(&c->seq, 1u, __ATOMIC_RELEASE);
    sys_futex_wake(&c->seq, 1u);
}

__attribute__((noinline))
void mt_cond_broadcast(mt_cond_t *c) {
    (void)__atomic_fetch_add(&c->seq, 1u, __ATOMIC_RELEASE);
    sys_futex_wake(&c->seq, 0x7fffffffu);
}

__attribute__((noinline))
void mt_barrier_init(mt_barrier_t *b, uint32_t n) {
    b->count = n;
    b->arrived = 0u;
    b->generation = 0u;
    b->mu.state = 0u;
}

__attribute__((noinline))
void mt_barrier_wait(mt_barrier_t *b) {
    mt_mutex_lock(&b->mu);
    uint32_t gen = __atomic_load_n(&b->generation, __ATOMIC_ACQUIRE);
    uint32_t a = b->arrived + 1u;
    if (a == b->count) {
        b->arrived = 0u;
        __atomic_store_n(&b->generation, gen + 1u, __ATOMIC_RELEASE);
        mt_mutex_unlock(&b->mu);
        sys_futex_wake(&b->generation, 0x7fffffffu);
        return;
    }
    b->arrived = a;
    mt_mutex_unlock(&b->mu);
    while (__atomic_load_n(&b->generation, __ATOMIC_ACQUIRE) == gen) {
        sys_futex_wait(&b->generation, gen);
    }
}

__attribute__((noinline))
void mt_once_init(mt_once_t *o) {
    o->state = 0u;
}

__attribute__((noinline))
void mt_once_call(mt_once_t *o, void (*init_fn)(void)) {
    if (__atomic_load_n(&o->state, __ATOMIC_ACQUIRE) == 2u) {
        return;
    }
    uint32_t expected = 0u;
    if (__atomic_compare_exchange_n(&o->state, &expected, 1u, 0,
                                    __ATOMIC_ACQ_REL, __ATOMIC_ACQUIRE)) {
        init_fn();
        __atomic_store_n(&o->state, 2u, __ATOMIC_RELEASE);
        sys_futex_wake(&o->state, 0x7fffffffu);
        return;
    }
    while (__atomic_load_n(&o->state, __ATOMIC_ACQUIRE) != 2u) {
        sys_futex_wait(&o->state, 1u);
    }
}

__attribute__((noinline, naked))
void mt_spawn(void (*fn)(void *), void *arg, void *stack_top) {
    __asm__ volatile(
        "sub x9, x2, #16\n"
        "stp x0, x1, [x9]\n"
        "mov x1, x9\n"
        "mov x2, #0\n"
        "mov x3, #0\n"
        "mov x4, #0\n"
        "mov x8, #220\n"
        "1:\n"
        "mov x0, #0x0f00\n"
        "movk x0, #0x5, lsl #16\n"
        "svc #0\n"
        "cbz x0, 2f\n"
        "tbnz x0, #63, 1b\n"
        "ret\n"
        "2:\n"
        "ldp x9, x0, [sp], #16\n"
        "blr x9\n"
        "mov x0, #0\n"
        "mov x8, #93\n"
        "svc #0\n"
    );
}
