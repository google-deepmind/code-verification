// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_NODES (MT_MAX_STDIN / 8u)
#define MAX_WORKERS 4u
#define TS_EMPTY 0xffffffffu

typedef struct {
    uint64_t val;
    uint32_t next;
    uint32_t pad;
} ts_node_t;

typedef struct {
    uint64_t id;
    uint64_t start;
    uint64_t end;
} ts_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static ts_node_t g_nodes[MAX_NODES];
static mt_atomic_u64_t g_head;
static mt_wg_t g_wg_push;
static mt_wg_t g_wg_pop;
static uint64_t g_pop_cnt[MAX_WORKERS];
static uint64_t g_pop_sum[MAX_WORKERS];
static uint64_t g_pop_xor[MAX_WORKERS];
static ts_arg_t g_args[MAX_WORKERS];
static uint8_t g_push_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));
static uint8_t g_pop_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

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
void treiber_push(uint32_t idx) {
    for (;;) {
        uint64_t old = mt_atomic_u64_load(&g_head);
        uint32_t old_idx = (uint32_t)(old & 0xffffffffull);
        uint64_t next_tag = (old >> 32u) + 1ull;
        g_nodes[idx].next = old_idx;
        uint64_t desired = (next_tag << 32u) | (uint64_t)idx;
        if (mt_atomic_u64_cas(&g_head, old, desired) != 0) {
            return;
        }
    }
}

__attribute__((noinline))
uint32_t treiber_pop(void) {
    for (;;) {
        uint64_t old = mt_atomic_u64_load(&g_head);
        uint32_t old_idx = (uint32_t)(old & 0xffffffffull);
        if (old_idx == TS_EMPTY) {
            return TS_EMPTY;
        }
        uint32_t nxt = g_nodes[old_idx].next;
        uint64_t next_tag = (old >> 32u) + 1ull;
        uint64_t desired = (next_tag << 32u) | (uint64_t)nxt;
        if (mt_atomic_u64_cas(&g_head, old, desired) != 0) {
            return old_idx;
        }
    }
}

__attribute__((noinline))
void push_worker(void *raw) {
    const ts_arg_t *arg = (const ts_arg_t *)raw;
    for (uint64_t i = arg->start; i < arg->end; i++) {
        treiber_push((uint32_t)i);
    }
    mt_wg_done(&g_wg_push);
}

__attribute__((noinline))
void pop_worker(void *raw) {
    const ts_arg_t *arg = (const ts_arg_t *)raw;
    uint64_t id = arg->id;
    uint64_t cnt = 0u;
    uint64_t sum = 0u;
    uint64_t xr = 0u;
    for (;;) {
        uint32_t idx = treiber_pop();
        if (idx == TS_EMPTY) {
            break;
        }
        uint64_t v = g_nodes[idx].val;
        cnt++;
        sum += v;
        xr ^= v;
    }
    g_pop_cnt[id] = cnt;
    g_pop_sum[id] = sum;
    g_pop_xor[id] = xr;
    mt_wg_done(&g_wg_pop);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t n = len >> 3u;
    if (n == 0u) {
        return;
    }

    uint64_t seq_sum = 0u;
    uint64_t seq_xor = 0u;
    for (uint64_t i = 0u; i < n; i++) {
        uint64_t v = load_le64(g_data + i * 8u);
        g_nodes[i].val = v;
        g_nodes[i].next = TS_EMPTY;
        seq_sum += v;
        seq_xor ^= v;
    }

    mt_atomic_u64_init(&g_head, (uint64_t)TS_EMPTY);
    mt_wg_init(&g_wg_push);
    mt_wg_init(&g_wg_pop);

    uint64_t workers = MAX_WORKERS;
    if (n < workers) {
        workers = n;
    }
    for (uint64_t w = 0u; w < workers; w++) {
        g_args[w].id = w;
        g_args[w].start = (w * n) / workers;
        g_args[w].end = ((w + 1u) * n) / workers;
        mt_wg_add(&g_wg_push, 1u);
        mt_spawn(push_worker, &g_args[w], g_push_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg_push);

    for (uint64_t w = 0u; w < workers; w++) {
        mt_wg_add(&g_wg_pop, 1u);
        mt_spawn(pop_worker, &g_args[w], g_pop_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg_pop);

    uint64_t tot_cnt = 0u;
    uint64_t tot_sum = 0u;
    uint64_t tot_xor = 0u;
    for (uint64_t w = 0u; w < workers; w++) {
        tot_cnt += g_pop_cnt[w];
        tot_sum += g_pop_sum[w];
        tot_xor ^= g_pop_xor[w];
    }
    uint32_t rem_idx = (uint32_t)(mt_atomic_u64_load(&g_head) & 0xffffffffull);
    if (rem_idx != TS_EMPTY || tot_cnt != n || tot_sum != seq_sum || tot_xor != seq_xor) {
        mt_panic("cas_treiber_stack: aggregate mismatch");
    }
}
