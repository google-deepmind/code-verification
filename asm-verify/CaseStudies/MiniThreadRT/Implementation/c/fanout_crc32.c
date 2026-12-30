// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define CHUNK_SIZE 1024u
#define MAX_CHUNKS (MT_MAX_STDIN / CHUNK_SIZE)
#define NUM_WORKERS 4u

static uint8_t g_data[MT_MAX_STDIN];
static mt_msg_t g_jobs_buf[MAX_CHUNKS];
static mt_msg_t g_res_buf[MAX_CHUNKS];
static mt_chan_t g_jobs;
static mt_chan_t g_results;
static mt_wg_t g_wg;
static uint32_t g_got[MAX_CHUNKS];
static uint8_t g_seen[MAX_CHUNKS];
static uint8_t g_stacks[NUM_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void worker_fn(void *arg) {
    (void)arg;
    mt_msg_t job;
    while (mt_chan_recv(&g_jobs, &job)) {
        uint32_t crc = mt_crc32_update(0u, (const uint8_t *)job.b, job.c);
        mt_chan_send(&g_results, job.a, (uint64_t)crc, 0u);
    }
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t nchunks = (len + CHUNK_SIZE - 1u) / CHUNK_SIZE;

    mt_chan_init(&g_jobs, g_jobs_buf, MAX_CHUNKS);
    mt_chan_init(&g_results, g_res_buf, MAX_CHUNKS);
    mt_wg_init(&g_wg);

    for (uint64_t w = 0u; w < NUM_WORKERS; w++) {
        mt_wg_add(&g_wg, 1u);
        mt_spawn(worker_fn, (void *)0, g_stacks[w] + MT_STACK_SIZE);
    }

    for (uint64_t i = 0u; i < nchunks; i++) {
        uint64_t off = i * CHUNK_SIZE;
        uint64_t end = off + CHUNK_SIZE;
        if (end > len) {
            end = len;
        }
        mt_chan_send(&g_jobs, i, (uint64_t)(g_data + off), end - off);
    }
    mt_chan_close(&g_jobs);
    mt_wg_wait(&g_wg);
    mt_chan_close(&g_results);

    uint64_t count = 0u;
    mt_msg_t res;
    while (mt_chan_recv(&g_results, &res)) {
        uint64_t idx = res.a;
        if (idx >= nchunks || g_seen[idx] != 0u) {
            mt_panic("fanout_crc32: invalid result index");
        }
        g_seen[idx] = 1u;
        g_got[idx] = (uint32_t)res.b;
        count++;
    }
    if (count != nchunks) {
        mt_panic("fanout_crc32: result count mismatch");
    }
    for (uint64_t i = 0u; i < nchunks; i++) {
        uint64_t off = i * CHUNK_SIZE;
        uint64_t end = off + CHUNK_SIZE;
        if (end > len) {
            end = len;
        }
        if (g_got[i] != mt_crc32_update(0u, g_data + off, end - off)) {
            mt_panic("fanout_crc32: checksum mismatch");
        }
    }
}
