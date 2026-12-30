// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

/*
 * Freestanding two-thread AArch64 ELF demo exercising every `MtWpUnified`
 * concurrency tier in a single minimal static binary:
 *   - `SeqLift`:        `upper_buf` (pure sequential ASCII uppercaser)
 *   - `AtomicProtocol`: `spin_lock`, `spin_unlock` (LSE `swpa` + `stlr`)
 *   - `SyscallThread`:  `latch_signal`, `latch_wait` (`ldar`/`stlr` + `SYS_futex`),
 *                       `child_main` (`SYS_exit`), `parent_main` (`SYS_exit_group`),
 *                       `_start` (`SYS_clone`)
 *
 * Expected exit status: `'H' + 'W' = 72 + 87 = 159` (or `1` if `SYS_clone` fails).
 */

#include <stdint.h>

#define SYS_EXIT 93u
#define SYS_EXIT_GROUP 94u
#define SYS_FUTEX 98u
#define FUTEX_WAIT_PRIVATE 128u
#define FUTEX_WAKE_PRIVATE 129u

uint32_t g_lock = 0;
uint32_t g_done = 0;
uint64_t g_total = 0;
uint8_t g_buf_parent[8] = {'h', 'e', 'l', 'l', 'o', '!', '1', '2'};
uint8_t g_buf_child[8] = {'w', 'o', 'r', 'l', 'd', '?', '3', '4'};
uint8_t g_worker_stack[4096] __attribute__((aligned(16)));

static inline void sys_futex_wait(uint32_t *uaddr, uint32_t expected) {
    register uint64_t x0 __asm__("x0") = (uint64_t)uaddr;
    register uint64_t x1 __asm__("x1") = FUTEX_WAIT_PRIVATE;
    register uint64_t x2 __asm__("x2") = (uint64_t)expected;
    register uint64_t x3 __asm__("x3") = 0u; /* timeout = NULL */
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

__attribute__((noreturn))
static inline void sys_exit(uint64_t code) {
    register uint64_t x0 __asm__("x0") = code;
    register uint64_t x8 __asm__("x8") = SYS_EXIT;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}

__attribute__((noreturn))
static inline void sys_exit_group(uint64_t code) {
    register uint64_t x0 __asm__("x0") = code;
    register uint64_t x8 __asm__("x8") = SYS_EXIT_GROUP;
    __asm__ volatile("svc #0" : : "r"(x0), "r"(x8) : "memory");
    __builtin_unreachable();
}

__attribute__((noinline))
void upper_buf(uint8_t *buf, uint64_t len) {
    for (uint64_t i = 0; i < len; i++) {
        uint8_t c = buf[i];
        if (c >= 'a' && c <= 'z') {
            buf[i] = (uint8_t)(c - 32u);
        }
    }
}

__attribute__((noinline))
void spin_lock(uint32_t *lock) {
    while (__atomic_exchange_n(lock, 1u, __ATOMIC_ACQUIRE) != 0u) {
    }
}

__attribute__((noinline))
void spin_unlock(uint32_t *lock) {
    __atomic_store_n(lock, 0u, __ATOMIC_RELEASE);
}

__attribute__((noinline))
void latch_signal(uint32_t *flag) {
    __atomic_store_n(flag, 1u, __ATOMIC_RELEASE);
    sys_futex_wake(flag, 1u);
}

__attribute__((noinline))
void latch_wait(uint32_t *flag) {
    while (__atomic_load_n(flag, __ATOMIC_ACQUIRE) == 0u) {
        sys_futex_wait(flag, 0u);
    }
}

__attribute__((noinline, noreturn))
void child_main(void) {
    upper_buf(g_buf_child, 8u);
    spin_lock(&g_lock);
    g_total += (uint64_t)g_buf_child[0];
    spin_unlock(&g_lock);
    latch_signal(&g_done);
    sys_exit(0u);
}

__attribute__((noinline, noreturn))
void parent_main(void) {
    upper_buf(g_buf_parent, 8u);
    spin_lock(&g_lock);
    g_total += (uint64_t)g_buf_parent[0];
    spin_unlock(&g_lock);
    latch_wait(&g_done);
    uint64_t total = g_total;
    sys_exit_group(total);
}

__attribute__((naked, noreturn))
void _start(void) {
    __asm__ volatile(
        "mov x0, #0x0f00\n"
        "movk x0, #0x5, lsl #16\n"       /* CLONE_THREAD_REQUIRED | CLONE_SYSVSEM = 0x50f00 */
        "adrp x1, g_worker_stack\n"
        "add x1, x1, :lo12:g_worker_stack\n"
        "add x1, x1, #4096\n"            /* 16-byte aligned top of worker stack */
        "mov x2, #0\n"                   /* ptid = NULL */
        "mov x3, #0\n"                   /* tls = 0 */
        "mov x4, #0\n"                   /* ctid = NULL */
        "mov x8, #220\n"                 /* SYS_clone */
        "svc #0\n"
        "cbnz x0, 1f\n"
        "b child_main\n"
        "1:\n"
        "tbnz x0, #63, 2f\n"
        "b parent_main\n"
        "2:\n"
        "mov x0, #1\n"
        "mov x8, #94\n"                  /* SYS_exit_group(1) on clone error */
        "svc #0\n"
    );
}
