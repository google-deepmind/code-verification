// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_U64 (MT_MAX_STDIN / 8u)
#define MAX_SLOTS 15u

typedef struct {
    uint64_t *a;
    uint64_t *tmp;
    uint64_t n;
    uint32_t depth;
    uint32_t slot;
    mt_wg_t *wg;
} par_sort_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static uint64_t g_par[MAX_U64];
static uint64_t g_ref[MAX_U64];
static uint64_t g_tmp[MAX_U64];
static uint64_t g_ref_tmp[MAX_U64];
static mt_wg_t g_wgs[MAX_SLOTS];
static par_sort_arg_t g_args[MAX_SLOTS];
static uint8_t g_stacks[MAX_SLOTS][MT_STACK_SIZE] __attribute__((aligned(16)));

static inline uint64_t load_le64(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8u) |
           ((uint64_t)p[2] << 16u) |
           ((uint64_t)p[3] << 24u) |
           ((uint64_t)p[4] << 32u) |
           ((uint64_t)p[5] << 40u) |
           ((uint64_t)p[6] << 48u) |
           ((uint64_t)p[7] << 56u);
}

__attribute__((noinline))
void par_mergesort(uint64_t *a, uint64_t *tmp, uint64_t n, uint32_t depth, uint32_t slot);

__attribute__((noinline))
void par_sort_worker(void *raw) {
    par_sort_arg_t *arg = (par_sort_arg_t *)raw;
    par_mergesort(arg->a, arg->tmp, arg->n, arg->depth, arg->slot);
    mt_wg_done(arg->wg);
}

__attribute__((noinline))
void par_mergesort(uint64_t *a, uint64_t *tmp, uint64_t n, uint32_t depth, uint32_t slot) {
    if (n <= 1u) {
        return;
    }
    uint64_t mid = n >> 1u;
    if (n >= 64u && depth < 4u) {
        uint32_t half = (1u << (3u - depth)) - 1u;
        mt_wg_t *wg = &g_wgs[slot];
        mt_wg_init(wg);
        mt_wg_add(wg, 1u);
        par_sort_arg_t *arg = &g_args[slot];
        arg->a = a;
        arg->tmp = tmp;
        arg->n = mid;
        arg->depth = depth + 1u;
        arg->slot = slot + 1u;
        arg->wg = wg;
        mt_spawn(par_sort_worker, arg, g_stacks[slot] + MT_STACK_SIZE);
        par_mergesort(a + mid, tmp + mid, n - mid, depth + 1u, slot + 1u + half);
        mt_wg_wait(wg);
    } else {
        mt_sort_u64(a, tmp, mid);
        mt_sort_u64(a + mid, tmp + mid, n - mid);
    }
    mt_merge_u64(tmp, a, mid, a + mid, n - mid);
    for (uint64_t i = 0u; i < n; i++) {
        a[i] = tmp[i];
    }
}

__attribute__((noinline))
int is_sorted_u64(const uint64_t *a, uint64_t n) {
    for (uint64_t i = 1u; i < n; i++) {
        if (a[i - 1u] > a[i]) {
            return 0;
        }
    }
    return 1;
}

__attribute__((noinline))
int eq_u64(const uint64_t *a, const uint64_t *b, uint64_t n) {
    for (uint64_t i = 0u; i < n; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t n = len >> 3u;
    if (n == 0u) {
        return;
    }
    for (uint64_t i = 0u; i < n; i++) {
        uint64_t v = load_le64(g_data + i * 8u);
        g_par[i] = v;
        g_ref[i] = v;
    }
    par_mergesort(g_par, g_tmp, n, 0u, 0u);
    mt_sort_u64(g_ref, g_ref_tmp, n);
    if (!is_sorted_u64(g_par, n) || !eq_u64(g_par, g_ref, n)) {
        mt_panic("par_mergesort: sort mismatch");
    }
}
