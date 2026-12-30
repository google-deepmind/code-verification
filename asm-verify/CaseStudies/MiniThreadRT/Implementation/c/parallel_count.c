// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_WORKERS 4u

typedef struct {
    const uint8_t *ptr;
    uint64_t len;
} count_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static mt_wg_t g_wg;
static mt_mutex_t g_mu;
static uint64_t g_par_lines;
static uint64_t g_par_sum;
static mt_atomic_i64_t g_par_bytes;
static count_arg_t g_args[MAX_WORKERS];
static uint8_t g_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void count_chunk(const uint8_t *ptr, uint64_t len, uint64_t *out_lines, uint64_t *out_sum) {
    uint64_t lines = 0u;
    uint64_t sum = 0u;
    for (uint64_t i = 0u; i < len; i++) {
        uint8_t b = ptr[i];
        if (b == '\n') {
            lines++;
        }
        sum += (uint64_t)b;
    }
    *out_lines = lines;
    *out_sum = sum;
}

__attribute__((noinline))
void worker_fn(void *arg) {
    const count_arg_t *a = (const count_arg_t *)arg;
    uint64_t lines = 0u;
    uint64_t sum = 0u;
    count_chunk(a->ptr, a->len, &lines, &sum);
    (void)mt_atomic_i64_add(&g_par_bytes, (int64_t)a->len);
    mt_mutex_lock(&g_mu);
    g_par_lines += lines;
    g_par_sum += sum;
    mt_mutex_unlock(&g_mu);
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t workers = MAX_WORKERS;
    if (len < workers) {
        workers = len;
    }

    mt_wg_init(&g_wg);
    mt_mutex_init(&g_mu);
    g_par_lines = 0u;
    g_par_sum = 0u;
    mt_atomic_i64_init(&g_par_bytes, 0);

    for (uint64_t w = 0u; w < workers; w++) {
        uint64_t start = (w * len) / workers;
        uint64_t end = ((w + 1u) * len) / workers;
        g_args[w].ptr = g_data + start;
        g_args[w].len = end - start;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(worker_fn, &g_args[w], g_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg);

    uint64_t seq_lines = 0u;
    uint64_t seq_sum = 0u;
    count_chunk(g_data, len, &seq_lines, &seq_sum);

    if (g_par_lines != seq_lines || g_par_sum != seq_sum ||
        mt_atomic_i64_load(&g_par_bytes) != (int64_t)len) {
        mt_panic("parallel_count: aggregate mismatch");
    }
}
