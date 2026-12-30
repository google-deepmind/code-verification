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
    uint64_t len;
} pipe_ctx_t;

static uint8_t g_data[MT_MAX_STDIN];
static uint8_t g_out[MT_MAX_STDIN];
static mt_msg_t g_ch_buf[CHAN_CAP];
static mt_chan_t g_ch;
static pipe_ctx_t g_ctx;
static uint8_t g_stack[MT_STACK_SIZE] __attribute__((aligned(16)));

__attribute__((noinline))
void producer_fn(void *arg) {
    const pipe_ctx_t *ctx = (const pipe_ctx_t *)arg;
    const uint8_t *data = ctx->data;
    uint64_t len = ctx->len;
    for (uint64_t i = 0u; i < len; i += CHUNK_SIZE) {
        uint64_t end = i + CHUNK_SIZE;
        if (end > len) {
            end = len;
        }
        mt_chan_send(&g_ch, (uint64_t)(data + i), end - i, 0u);
    }
    mt_chan_close(&g_ch);
}

void c_main(void) {
    uint64_t len = mt_read_stdin_limit(g_data, MT_MAX_STDIN);
    mt_chan_init(&g_ch, g_ch_buf, CHAN_CAP);
    g_ctx.data = g_data;
    g_ctx.len = len;
    mt_spawn(producer_fn, &g_ctx, g_stack + MT_STACK_SIZE);

    uint64_t out_len = 0u;
    mt_msg_t msg;
    while (mt_chan_recv(&g_ch, &msg)) {
        const uint8_t *chunk = (const uint8_t *)msg.a;
        uint64_t clen = msg.b;
        if (clen > MT_MAX_STDIN - out_len) {
            mt_panic("goroutine_pipe: overflow");
        }
        for (uint64_t i = 0u; i < clen; i++) {
            g_out[out_len + i] = chunk[i];
        }
        out_len += clen;
    }
    if (out_len != len || !mt_memeq(g_out, g_data, len)) {
        mt_panic("goroutine_pipe: reassembly mismatch");
    }
}
