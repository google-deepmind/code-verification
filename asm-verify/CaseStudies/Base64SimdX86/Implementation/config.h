// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#ifndef BASE64_SIMD_X86_CONFIG_H
#define BASE64_SIMD_X86_CONFIG_H

/* Enable x86-64 AVX2, SSSE3, and plain scalar codecs with runtime CPUID/XGETBV dispatch. */
#define HAVE_AVX2 1
#define HAVE_SSSE3 1
#define HAVE_AVX512 0
#define HAVE_AVX 0
#define HAVE_SSE41 0
#define HAVE_SSE42 0
#define HAVE_NEON32 0
#define HAVE_NEON64 0

#endif /* BASE64_SIMD_X86_CONFIG_H */
