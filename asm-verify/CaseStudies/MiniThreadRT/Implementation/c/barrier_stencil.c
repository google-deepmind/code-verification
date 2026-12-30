// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_WORKERS 4u
#define NUM_ROUNDS 4u

typedef struct {
    uint64_t start;
    uint64_t end;
    uint64_t len;
} stencil_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static uint8_t g_buf_a[MT_MAX_STDIN];
static uint8_t g_buf_b[MT_MAX_STDIN];
static uint8_t g_ref_a[MT_MAX_STDIN];
static uint8_t g_ref_b[MT_MAX_STDIN];
static mt_barrier_t g_bar;
static mt_wg_t g_wg;
static stencil_arg_t g_args[MAX_WORKERS];
static uint8_t g_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void stencil_step_range(const uint8_t *src, uint8_t *dst,
                        uint64_t start, uint64_t end, uint64_t len) {
    for (uint64_t i = start; i < end; i++) {
        uint64_t l = (i == 0u) ? 0u : (i - 1u);
        uint64_t r = (i + 1u == len) ? (len - 1u) : (i + 1u);
        dst[i] = (uint8_t)(src[l] ^ src[i] ^ src[r]);
    }
}

__attribute__((noinline))
void stencil_worker(void *raw) {
    const stencil_arg_t *arg = (const stencil_arg_t *)raw;
    uint64_t start = arg->start;
    uint64_t end = arg->end;
    uint64_t len = arg->len;

    for (uint64_t r = 0u; r < NUM_ROUNDS; r++) {
        if ((r & 1u) == 0u) {
            stencil_step_range(g_buf_a, g_buf_b, start, end, len);
        } else {
            stencil_step_range(g_buf_b, g_buf_a, start, end, len);
        }
        mt_barrier_wait(&g_bar);
    }
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    if (len == 0u) {
        return;
    }

    for (uint64_t i = 0u; i < len; i++) {
        uint8_t b = g_data[i];
        g_buf_a[i] = b;
        g_ref_a[i] = b;
    }

    uint64_t workers = MAX_WORKERS;
    if (len < workers) {
        workers = len;
    }
    mt_barrier_init(&g_bar, (uint32_t)workers);
    mt_wg_init(&g_wg);

    for (uint64_t w = 0u; w < workers; w++) {
        g_args[w].start = (w * len) / workers;
        g_args[w].end = ((w + 1u) * len) / workers;
        g_args[w].len = len;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(stencil_worker, &g_args[w], g_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg);

    for (uint64_t r = 0u; r < NUM_ROUNDS; r++) {
        if ((r & 1u) == 0u) {
            stencil_step_range(g_ref_a, g_ref_b, 0u, len, len);
        } else {
            stencil_step_range(g_ref_b, g_ref_a, 0u, len, len);
        }
    }

    if (!mt_memeq(g_buf_a, g_ref_a, len)) {
        mt_panic("barrier_stencil: stencil mismatch");
    }
}
