// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define MAX_WORKERS 4u

typedef struct {
    uint64_t idx;
    const uint8_t *ptr;
    uint64_t len;
} once_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static mt_once_t g_once;
static uint32_t g_crc_tbl[256];
static uint32_t g_part_crc[MAX_WORKERS];
static mt_wg_t g_wg;
static once_arg_t g_args[MAX_WORKERS];
static uint8_t g_stacks[MAX_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void init_crc_table(void) {
    for (uint32_t i = 0u; i < 256u; i++) {
        uint32_t c = i;
        for (uint32_t bit = 0u; bit < 8u; bit++) {
            uint32_t mask = -(c & 1u);
            c = (c >> 1u) ^ (0xedb88320u & mask);
        }
        g_crc_tbl[i] = c;
    }
}

__attribute__((noinline))
uint32_t crc32_table_update(uint32_t crc, const uint8_t *buf, uint64_t len) {
    uint32_t c = ~crc;
    for (uint64_t i = 0u; i < len; i++) {
        uint32_t idx = (c ^ (uint32_t)buf[i]) & 0xffu;
        c = (c >> 8u) ^ g_crc_tbl[idx];
    }
    return ~c;
}

__attribute__((noinline))
void crc_worker(void *raw) {
    const once_arg_t *arg = (const once_arg_t *)raw;
    mt_once_call(&g_once, init_crc_table);
    g_part_crc[arg->idx] = crc32_table_update(0u, arg->ptr, arg->len);
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    if (len == 0u) {
        return;
    }

    mt_once_init(&g_once);
    mt_wg_init(&g_wg);

    uint64_t workers = MAX_WORKERS;
    if (len < workers) {
        workers = len;
    }
    for (uint64_t w = 0u; w < workers; w++) {
        uint64_t start = (w * len) / workers;
        uint64_t end = ((w + 1u) * len) / workers;
        g_args[w].idx = w;
        g_args[w].ptr = g_data + start;
        g_args[w].len = end - start;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(crc_worker, &g_args[w], g_stacks[w] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg);

    for (uint64_t w = 0u; w < workers; w++) {
        uint32_t ref = mt_crc32_update(0u, g_args[w].ptr, g_args[w].len);
        if (g_part_crc[w] != ref) {
            mt_panic("lazy_once_crc: checksum mismatch");
        }
    }
}
