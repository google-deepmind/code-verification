// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define CHUNK_SIZE 256u
#define Q_CAP 8u
#define NUM_PRODUCERS 2u
#define NUM_CONSUMERS 2u
#define TOTAL_WORKERS (NUM_PRODUCERS + NUM_CONSUMERS)

typedef struct {
    const uint8_t *ptr;
    uint64_t len;
} chunk_item_t;

typedef struct {
    uint64_t id;
    uint64_t len;
    uint64_t nchunks;
} worker_arg_t;

static uint8_t g_data[MT_MAX_STDIN];
static chunk_item_t g_q[Q_CAP];
static mt_mutex_t g_q_mu;
static mt_cond_t g_not_full;
static mt_cond_t g_not_empty;
static uint32_t g_q_head;
static uint32_t g_q_tail;
static uint32_t g_q_count;
static uint32_t g_prod_done;

static mt_mutex_t g_res_mu;
static uint64_t g_tot_chunks;
static uint64_t g_tot_bytes;
static uint64_t g_tot_sum;
static uint64_t g_tot_xor;

static mt_wg_t g_wg;
static worker_arg_t g_args[TOTAL_WORKERS];
static uint8_t g_stacks[TOTAL_WORKERS][MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void summarize_bytes(const uint8_t *p, uint64_t n, uint64_t *out_sum, uint64_t *out_xor) {
    uint64_t s = 0u;
    uint64_t x = 0u;
    for (uint64_t i = 0u; i < n; i++) {
        uint64_t v = (uint64_t)p[i];
        s += v;
        x ^= v;
    }
    *out_sum = s;
    *out_xor = x;
}

__attribute__((noinline))
void producer_worker(void *raw) {
    const worker_arg_t *arg = (const worker_arg_t *)raw;
    uint64_t pid = arg->id;
    uint64_t len = arg->len;
    uint64_t nchunks = arg->nchunks;

    for (uint64_t idx = pid; idx < nchunks; idx += NUM_PRODUCERS) {
        uint64_t off = idx * CHUNK_SIZE;
        uint64_t end = off + CHUNK_SIZE;
        if (end > len) {
            end = len;
        }
        mt_mutex_lock(&g_q_mu);
        while (g_q_count == Q_CAP) {
            mt_cond_wait(&g_not_full, &g_q_mu);
        }
        uint32_t tail = g_q_tail;
        g_q[tail].ptr = g_data + off;
        g_q[tail].len = end - off;
        tail++;
        if (tail == Q_CAP) {
            tail = 0u;
        }
        g_q_tail = tail;
        g_q_count++;
        mt_mutex_unlock(&g_q_mu);
        mt_cond_signal(&g_not_empty);
    }

    mt_mutex_lock(&g_q_mu);
    g_prod_done++;
    mt_mutex_unlock(&g_q_mu);
    mt_cond_broadcast(&g_not_empty);
    mt_wg_done(&g_wg);
}

__attribute__((noinline))
void consumer_worker(void *raw) {
    (void)raw;
    for (;;) {
        mt_mutex_lock(&g_q_mu);
        while (g_q_count == 0u && g_prod_done < NUM_PRODUCERS) {
            mt_cond_wait(&g_not_empty, &g_q_mu);
        }
        if (g_q_count == 0u) {
            mt_mutex_unlock(&g_q_mu);
            break;
        }
        uint32_t head = g_q_head;
        const uint8_t *ptr = g_q[head].ptr;
        uint64_t clen = g_q[head].len;
        head++;
        if (head == Q_CAP) {
            head = 0u;
        }
        g_q_head = head;
        g_q_count--;
        mt_mutex_unlock(&g_q_mu);
        mt_cond_signal(&g_not_full);

        uint64_t s = 0u;
        uint64_t x = 0u;
        summarize_bytes(ptr, clen, &s, &x);
        mt_mutex_lock(&g_res_mu);
        g_tot_chunks++;
        g_tot_bytes += clen;
        g_tot_sum += s;
        g_tot_xor ^= x;
        mt_mutex_unlock(&g_res_mu);
    }
    mt_wg_done(&g_wg);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    uint64_t nchunks = (len + CHUNK_SIZE - 1u) / CHUNK_SIZE;

    mt_mutex_init(&g_q_mu);
    mt_cond_init(&g_not_full);
    mt_cond_init(&g_not_empty);
    g_q_head = 0u;
    g_q_tail = 0u;
    g_q_count = 0u;
    g_prod_done = 0u;

    mt_mutex_init(&g_res_mu);
    g_tot_chunks = 0u;
    g_tot_bytes = 0u;
    g_tot_sum = 0u;
    g_tot_xor = 0u;
    mt_wg_init(&g_wg);

    for (uint64_t p = 0u; p < NUM_PRODUCERS; p++) {
        g_args[p].id = p;
        g_args[p].len = len;
        g_args[p].nchunks = nchunks;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(producer_worker, &g_args[p], g_stacks[p] + MT_STACK_SIZE);
    }
    for (uint64_t c = 0u; c < NUM_CONSUMERS; c++) {
        uint64_t slot = NUM_PRODUCERS + c;
        mt_wg_add(&g_wg, 1u);
        mt_spawn(consumer_worker, (void *)0, g_stacks[slot] + MT_STACK_SIZE);
    }
    mt_wg_wait(&g_wg);

    uint64_t seq_sum = 0u;
    uint64_t seq_xor = 0u;
    summarize_bytes(g_data, len, &seq_sum, &seq_xor);

    if (g_tot_chunks != nchunks || g_tot_bytes != len ||
        g_tot_sum != seq_sum || g_tot_xor != seq_xor) {
        mt_panic("prodcons_queue: aggregate mismatch");
    }
}
