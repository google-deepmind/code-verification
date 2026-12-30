// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#include "../mt/mt.h"

#define CHUNK_SIZE 256u
#define CHAN_CAP 4u

typedef struct {
    const uint8_t *data;
    uint8_t *work;
    uint64_t len;
} stage1_ctx_t;

static uint8_t g_data[MT_MAX_STDIN];
static uint8_t g_work[MT_MAX_STDIN];
static uint8_t g_out[MT_MAX_STDIN];
static mt_msg_t g_ch1_buf[CHAN_CAP];
static mt_msg_t g_ch2_buf[CHAN_CAP];
static mt_chan_t g_ch1;
static mt_chan_t g_ch2;
static stage1_ctx_t g_ctx;
static uint8_t g_stack1[MT_STACK_SIZE] __attribute__((aligned(16)));
static uint8_t g_stack2[MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void reverse_bytes(uint8_t *p, uint64_t n) {
    uint64_t lo = 0u;
    uint64_t hi = n;
    while (lo + 1u < hi) {
        hi--;
        uint8_t tmp = p[lo];
        p[lo] = p[hi];
        p[hi] = tmp;
        lo++;
    }
}

__attribute__((noinline))
void stage1_fn(void *arg) {
    const stage1_ctx_t *ctx = (const stage1_ctx_t *)arg;
    const uint8_t *data = ctx->data;
    uint8_t *work = ctx->work;
    uint64_t len = ctx->len;
    for (uint64_t i = 0u; i < len; i += CHUNK_SIZE) {
        uint64_t end = i + CHUNK_SIZE;
        if (end > len) {
            end = len;
        }
        uint64_t clen = end - i;
        uint8_t *dst = work + i;
        for (uint64_t k = 0u; k < clen; k++) {
            dst[k] = data[i + k];
        }
        reverse_bytes(dst, clen);
        mt_chan_send(&g_ch1, (uint64_t)dst, clen, 0u);
    }
    mt_chan_close(&g_ch1);
}

__attribute__((noinline))
void stage2_fn(void *arg) {
    (void)arg;
    mt_msg_t msg;
    while (mt_chan_recv(&g_ch1, &msg)) {
        uint8_t *chunk = (uint8_t *)msg.a;
        uint64_t clen = msg.b;
        reverse_bytes(chunk, clen);
        mt_chan_send(&g_ch2, (uint64_t)chunk, clen, 0u);
    }
    mt_chan_close(&g_ch2);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    mt_chan_init(&g_ch1, g_ch1_buf, CHAN_CAP);
    mt_chan_init(&g_ch2, g_ch2_buf, CHAN_CAP);
    g_ctx.data = g_data;
    g_ctx.work = g_work;
    g_ctx.len = len;
    mt_spawn(stage1_fn, &g_ctx, g_stack1 + MT_STACK_SIZE);
    mt_spawn(stage2_fn, (void *)0, g_stack2 + MT_STACK_SIZE);

    uint64_t out_len = 0u;
    mt_msg_t msg;
    while (mt_chan_recv(&g_ch2, &msg)) {
        const uint8_t *chunk = (const uint8_t *)msg.a;
        uint64_t clen = msg.b;
        if (clen > MT_MAX_STDIN - out_len) {
            mt_panic("pipeline_reverse: overflow");
        }
        for (uint64_t i = 0u; i < clen; i++) {
            g_out[out_len + i] = chunk[i];
        }
        out_len += clen;
    }
    if (out_len != len || !mt_memeq(g_out, g_data, len)) {
        mt_panic("pipeline_reverse: roundtrip mismatch");
    }
}
