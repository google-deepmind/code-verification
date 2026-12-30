// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_KEYS (MT_MAX_STDIN / 4u)
#define KV_CAP 32768u
#define KV_MASK (KV_CAP - 1u)
#define MAX_WORKERS 4u

typedef struct {
    uint64_t key;
    uint64_t val;
    uint64_t used;
} kv_slot_t;

typedef struct {
    uint64_t start;
    uint64_t end;
} kv_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static uint64_t g_keys[MAX_KEYS];
static kv_slot_t g_kv[KV_CAP];
static mt_mutex_t g_kv_mu;
static mt_wg_t g_wg;
static kv_arg_t g_args[MAX_WORKERS];
static uint8_t g_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

static inline uint64_t load_le32(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8u) |
           ((uint64_t)p[2] << 16u) |
           ((uint64_t)p[3] << 24u);
}

static inline uint64_t hash_key(uint64_t k) {
    return (k * 2654435761ull) & (uint64_t)KV_MASK;
}

__attribute__((noinline))
void kv_inc_locked(uint64_t k) {
    uint64_t idx = hash_key(k);
    for (uint64_t probe = 0u; probe < KV_CAP; probe++) {
        kv_slot_t *s = &g_kv[idx];
        if (s->used == 0u) {
            s->key = k;
            s->val = 1u;
            s->used = 1u;
            return;
        }
        if (s->key == k) {
            s->val++;
            return;
        }
        idx = (idx + 1u) & (uint64_t)KV_MASK;
    }
    mt_panic("mutex_kv: table full");
}

__attribute__((noinline))
uint64_t kv_get_locked(uint64_t k) {
    uint64_t idx = hash_key(k);
    for (uint64_t probe = 0u; probe < KV_CAP; probe++) {
        const kv_slot_t *s = &g_kv[idx];
        if (s->used == 0u) {
            return 0u;
        }
        if (s->key == k) {
            return s->val;
        }
        idx = (idx + 1u) & (uint64_t)KV_MASK;
    }
    return 0u;
}

__attribute__((noinline))
void kv_worker(void *raw) {
    const kv_arg_t *arg = (const kv_arg_t *)raw;
    for (uint64_t i = arg->start; i < arg->end; i++) {
        uint64_t k = g_keys[i];
        mt_mutex_lock(&g_kv_mu);
        kv_inc_locked(k);
        uint64_t v = kv_get_locked(k);
        mt_mutex_unlock(&g_kv_mu);
        if (v == 0u) {
            mt_panic("mutex_kv: immediate lookup failed");
        }
    }
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t n = len >> 2u;
    if (n == 0u) {
        return;
    }

    uint64_t seq_key_sum = 0u;
    for (uint64_t i = 0u; i < n; i++) {
        uint64_t k = load_le32(g_data + i * 4u);
        g_keys[i] = k;
        seq_key_sum += k;
    }

    mt_mutex_init(&g_kv_mu);
    mt_wg_init(&g_wg);

    uint64_t workers = MAX_WORKERS;
    if (n < workers) {
        workers = n;
    }
    for (uint64_t w = 0u; w < workers; w++) {
        g_args[w].start = (w * n) / workers;
        g_args[w].end = ((w + 1u) * n) / workers;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(kv_worker, &g_args[w], g_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg);

    uint64_t total_vals = 0u;
    uint64_t distinct = 0u;
    uint64_t weighted_sum = 0u;
    for (uint64_t i = 0u; i < KV_CAP; i++) {
        if (g_kv[i].used != 0u) {
            uint64_t v = g_kv[i].val;
            if (v == 0u) {
                mt_panic("mutex_kv: non-positive count");
            }
            total_vals += v;
            distinct++;
            weighted_sum += g_kv[i].key * v;
        }
    }
    if (total_vals != n || distinct > n || weighted_sum != seq_key_sum) {
        mt_panic("mutex_kv: tally mismatch");
    }
    for (uint64_t i = 0u; i < n; i++) {
        if (kv_get_locked(g_keys[i]) == 0u) {
            mt_panic("mutex_kv: missing key");
        }
    }
}
