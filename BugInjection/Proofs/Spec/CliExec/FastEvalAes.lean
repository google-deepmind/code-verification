/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64

/-!
# Closure-Free, Kernel-Reducible AES Round Evaluator (`FastEvalAes`)

Replaces `Arm64.evalAesOp`'s `Std.Legacy.Range.forIn` loops and 256-element `Array` indexing
(which do not reduce under Lean 4 `module` mode) with unrolled 16-byte `Nat` bit operations,
8-level `Nat.blt` binary decision trees for the FIPS-197 S-Box / Inverse S-Box, and closed-form
GF(2^8) multiplications, together with a machine-checked proof `fastEvalAesOp_eq` against
`Arm64.evalAesOp`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.FastEvalAes

open Arm64

/-- Depth-8 `Nat.blt` binary decision tree for the FIPS-197 AES Forward S-Box. -/
def fastAesSBoxByte (n : Nat) : Nat :=
  if Nat.blt n 128 then
    if Nat.blt n 64 then
      if Nat.blt n 32 then
        if Nat.blt n 16 then
          if Nat.blt n 8 then
            if Nat.blt n 4 then
              (if Nat.blt n 2 then (if Nat.blt n 1 then 0x63 else 0x7c) else (if Nat.blt n 3 then 0x77 else 0x7b))
            else
              (if Nat.blt n 6 then (if Nat.blt n 5 then 0xf2 else 0x6b) else (if Nat.blt n 7 then 0x6f else 0xc5))
          else
            if Nat.blt n 12 then
              (if Nat.blt n 10 then (if Nat.blt n 9 then 0x30 else 0x01) else (if Nat.blt n 11 then 0x67 else 0x2b))
            else
              (if Nat.blt n 14 then (if Nat.blt n 13 then 0xfe else 0xd7) else (if Nat.blt n 15 then 0xab else 0x76))
        else
          if Nat.blt n 24 then
            if Nat.blt n 20 then
              (if Nat.blt n 18 then (if Nat.blt n 17 then 0xca else 0x82) else (if Nat.blt n 19 then 0xc9 else 0x7d))
            else
              (if Nat.blt n 22 then (if Nat.blt n 21 then 0xfa else 0x59) else (if Nat.blt n 23 then 0x47 else 0xf0))
          else
            if Nat.blt n 28 then
              (if Nat.blt n 26 then (if Nat.blt n 25 then 0xad else 0xd4) else (if Nat.blt n 27 then 0xa2 else 0xaf))
            else
              (if Nat.blt n 30 then (if Nat.blt n 29 then 0x9c else 0xa4) else (if Nat.blt n 31 then 0x72 else 0xc0))
      else
        if Nat.blt n 48 then
          if Nat.blt n 40 then
            if Nat.blt n 36 then
              (if Nat.blt n 34 then (if Nat.blt n 33 then 0xb7 else 0xfd) else (if Nat.blt n 35 then 0x93 else 0x26))
            else
              (if Nat.blt n 38 then (if Nat.blt n 37 then 0x36 else 0x3f) else (if Nat.blt n 39 then 0xf7 else 0xcc))
          else
            if Nat.blt n 44 then
              (if Nat.blt n 42 then (if Nat.blt n 41 then 0x34 else 0xa5) else (if Nat.blt n 43 then 0xe5 else 0xf1))
            else
              (if Nat.blt n 46 then (if Nat.blt n 45 then 0x71 else 0xd8) else (if Nat.blt n 47 then 0x31 else 0x15))
        else
          if Nat.blt n 56 then
            if Nat.blt n 52 then
              (if Nat.blt n 50 then (if Nat.blt n 49 then 0x04 else 0xc7) else (if Nat.blt n 51 then 0x23 else 0xc3))
            else
              (if Nat.blt n 54 then (if Nat.blt n 53 then 0x18 else 0x96) else (if Nat.blt n 55 then 0x05 else 0x9a))
          else
            if Nat.blt n 60 then
              (if Nat.blt n 58 then (if Nat.blt n 57 then 0x07 else 0x12) else (if Nat.blt n 59 then 0x80 else 0xe2))
            else
              (if Nat.blt n 62 then (if Nat.blt n 61 then 0xeb else 0x27) else (if Nat.blt n 63 then 0xb2 else 0x75))
    else
      if Nat.blt n 96 then
        if Nat.blt n 80 then
          if Nat.blt n 72 then
            if Nat.blt n 68 then
              (if Nat.blt n 66 then (if Nat.blt n 65 then 0x09 else 0x83) else (if Nat.blt n 67 then 0x2c else 0x1a))
            else
              (if Nat.blt n 70 then (if Nat.blt n 69 then 0x1b else 0x6e) else (if Nat.blt n 71 then 0x5a else 0xa0))
          else
            if Nat.blt n 76 then
              (if Nat.blt n 74 then (if Nat.blt n 73 then 0x52 else 0x3b) else (if Nat.blt n 75 then 0xd6 else 0xb3))
            else
              (if Nat.blt n 78 then (if Nat.blt n 77 then 0x29 else 0xe3) else (if Nat.blt n 79 then 0x2f else 0x84))
        else
          if Nat.blt n 88 then
            if Nat.blt n 84 then
              (if Nat.blt n 82 then (if Nat.blt n 81 then 0x53 else 0xd1) else (if Nat.blt n 83 then 0x00 else 0xed))
            else
              (if Nat.blt n 86 then (if Nat.blt n 85 then 0x20 else 0xfc) else (if Nat.blt n 87 then 0xb1 else 0x5b))
          else
            if Nat.blt n 92 then
              (if Nat.blt n 90 then (if Nat.blt n 89 then 0x6a else 0xcb) else (if Nat.blt n 91 then 0xbe else 0x39))
            else
              (if Nat.blt n 94 then (if Nat.blt n 93 then 0x4a else 0x4c) else (if Nat.blt n 95 then 0x58 else 0xcf))
      else
        if Nat.blt n 112 then
          if Nat.blt n 104 then
            if Nat.blt n 100 then
              (if Nat.blt n 98 then (if Nat.blt n 97 then 0xd0 else 0xef) else (if Nat.blt n 99 then 0xaa else 0xfb))
            else
              (if Nat.blt n 102 then (if Nat.blt n 101 then 0x43 else 0x4d) else (if Nat.blt n 103 then 0x33 else 0x85))
          else
            if Nat.blt n 108 then
              (if Nat.blt n 106 then (if Nat.blt n 105 then 0x45 else 0xf9) else (if Nat.blt n 107 then 0x02 else 0x7f))
            else
              (if Nat.blt n 110 then (if Nat.blt n 109 then 0x50 else 0x3c) else (if Nat.blt n 111 then 0x9f else 0xa8))
        else
          if Nat.blt n 120 then
            if Nat.blt n 116 then
              (if Nat.blt n 114 then (if Nat.blt n 113 then 0x51 else 0xa3) else (if Nat.blt n 115 then 0x40 else 0x8f))
            else
              (if Nat.blt n 118 then (if Nat.blt n 117 then 0x92 else 0x9d) else (if Nat.blt n 119 then 0x38 else 0xf5))
          else
            if Nat.blt n 124 then
              (if Nat.blt n 122 then (if Nat.blt n 121 then 0xbc else 0xb6) else (if Nat.blt n 123 then 0xda else 0x21))
            else
              (if Nat.blt n 126 then (if Nat.blt n 125 then 0x10 else 0xff) else (if Nat.blt n 127 then 0xf3 else 0xd2))
  else
    if Nat.blt n 192 then
      if Nat.blt n 160 then
        if Nat.blt n 144 then
          if Nat.blt n 136 then
            if Nat.blt n 132 then
              (if Nat.blt n 130 then (if Nat.blt n 129 then 0xcd else 0x0c) else (if Nat.blt n 131 then 0x13 else 0xec))
            else
              (if Nat.blt n 134 then (if Nat.blt n 133 then 0x5f else 0x97) else (if Nat.blt n 135 then 0x44 else 0x17))
          else
            if Nat.blt n 140 then
              (if Nat.blt n 138 then (if Nat.blt n 137 then 0xc4 else 0xa7) else (if Nat.blt n 139 then 0x7e else 0x3d))
            else
              (if Nat.blt n 142 then (if Nat.blt n 141 then 0x64 else 0x5d) else (if Nat.blt n 143 then 0x19 else 0x73))
        else
          if Nat.blt n 152 then
            if Nat.blt n 148 then
              (if Nat.blt n 146 then (if Nat.blt n 145 then 0x60 else 0x81) else (if Nat.blt n 147 then 0x4f else 0xdc))
            else
              (if Nat.blt n 150 then (if Nat.blt n 149 then 0x22 else 0x2a) else (if Nat.blt n 151 then 0x90 else 0x88))
          else
            if Nat.blt n 156 then
              (if Nat.blt n 154 then (if Nat.blt n 153 then 0x46 else 0xee) else (if Nat.blt n 155 then 0xb8 else 0x14))
            else
              (if Nat.blt n 158 then (if Nat.blt n 157 then 0xde else 0x5e) else (if Nat.blt n 159 then 0x0b else 0xdb))
      else
        if Nat.blt n 176 then
          if Nat.blt n 168 then
            if Nat.blt n 164 then
              (if Nat.blt n 162 then (if Nat.blt n 161 then 0xe0 else 0x32) else (if Nat.blt n 163 then 0x3a else 0x0a))
            else
              (if Nat.blt n 166 then (if Nat.blt n 165 then 0x49 else 0x06) else (if Nat.blt n 167 then 0x24 else 0x5c))
          else
            if Nat.blt n 172 then
              (if Nat.blt n 170 then (if Nat.blt n 169 then 0xc2 else 0xd3) else (if Nat.blt n 171 then 0xac else 0x62))
            else
              (if Nat.blt n 174 then (if Nat.blt n 173 then 0x91 else 0x95) else (if Nat.blt n 175 then 0xe4 else 0x79))
        else
          if Nat.blt n 184 then
            if Nat.blt n 180 then
              (if Nat.blt n 178 then (if Nat.blt n 177 then 0xe7 else 0xc8) else (if Nat.blt n 179 then 0x37 else 0x6d))
            else
              (if Nat.blt n 182 then (if Nat.blt n 181 then 0x8d else 0xd5) else (if Nat.blt n 183 then 0x4e else 0xa9))
          else
            if Nat.blt n 188 then
              (if Nat.blt n 186 then (if Nat.blt n 185 then 0x6c else 0x56) else (if Nat.blt n 187 then 0xf4 else 0xea))
            else
              (if Nat.blt n 190 then (if Nat.blt n 189 then 0x65 else 0x7a) else (if Nat.blt n 191 then 0xae else 0x08))
    else
      if Nat.blt n 224 then
        if Nat.blt n 208 then
          if Nat.blt n 200 then
            if Nat.blt n 196 then
              (if Nat.blt n 194 then (if Nat.blt n 193 then 0xba else 0x78) else (if Nat.blt n 195 then 0x25 else 0x2e))
            else
              (if Nat.blt n 198 then (if Nat.blt n 197 then 0x1c else 0xa6) else (if Nat.blt n 199 then 0xb4 else 0xc6))
          else
            if Nat.blt n 204 then
              (if Nat.blt n 202 then (if Nat.blt n 201 then 0xe8 else 0xdd) else (if Nat.blt n 203 then 0x74 else 0x1f))
            else
              (if Nat.blt n 206 then (if Nat.blt n 205 then 0x4b else 0xbd) else (if Nat.blt n 207 then 0x8b else 0x8a))
        else
          if Nat.blt n 216 then
            if Nat.blt n 212 then
              (if Nat.blt n 210 then (if Nat.blt n 209 then 0x70 else 0x3e) else (if Nat.blt n 211 then 0xb5 else 0x66))
            else
              (if Nat.blt n 214 then (if Nat.blt n 213 then 0x48 else 0x03) else (if Nat.blt n 215 then 0xf6 else 0x0e))
          else
            if Nat.blt n 220 then
              (if Nat.blt n 218 then (if Nat.blt n 217 then 0x61 else 0x35) else (if Nat.blt n 219 then 0x57 else 0xb9))
            else
              (if Nat.blt n 222 then (if Nat.blt n 221 then 0x86 else 0xc1) else (if Nat.blt n 223 then 0x1d else 0x9e))
      else
        if Nat.blt n 240 then
          if Nat.blt n 232 then
            if Nat.blt n 228 then
              (if Nat.blt n 226 then (if Nat.blt n 225 then 0xe1 else 0xf8) else (if Nat.blt n 227 then 0x98 else 0x11))
            else
              (if Nat.blt n 230 then (if Nat.blt n 229 then 0x69 else 0xd9) else (if Nat.blt n 231 then 0x8e else 0x94))
          else
            if Nat.blt n 236 then
              (if Nat.blt n 234 then (if Nat.blt n 233 then 0x9b else 0x1e) else (if Nat.blt n 235 then 0x87 else 0xe9))
            else
              (if Nat.blt n 238 then (if Nat.blt n 237 then 0xce else 0x55) else (if Nat.blt n 239 then 0x28 else 0xdf))
        else
          if Nat.blt n 248 then
            if Nat.blt n 244 then
              (if Nat.blt n 242 then (if Nat.blt n 241 then 0x8c else 0xa1) else (if Nat.blt n 243 then 0x89 else 0x0d))
            else
              (if Nat.blt n 246 then (if Nat.blt n 245 then 0xbf else 0xe6) else (if Nat.blt n 247 then 0x42 else 0x68))
          else
            if Nat.blt n 252 then
              (if Nat.blt n 250 then (if Nat.blt n 249 then 0x41 else 0x99) else (if Nat.blt n 251 then 0x2d else 0x0f))
            else
              (if Nat.blt n 254 then (if Nat.blt n 253 then 0xb0 else 0x54) else (if Nat.blt n 255 then 0xbb else 0x16))

/-- Depth-8 `Nat.blt` binary decision tree for the FIPS-197 AES Inverse S-Box. -/
def fastAesInvSBoxByte (n : Nat) : Nat :=
  if Nat.blt n 128 then
    if Nat.blt n 64 then
      if Nat.blt n 32 then
        if Nat.blt n 16 then
          if Nat.blt n 8 then
            if Nat.blt n 4 then
              (if Nat.blt n 2 then (if Nat.blt n 1 then 0x52 else 0x09) else (if Nat.blt n 3 then 0x6a else 0xd5))
            else
              (if Nat.blt n 6 then (if Nat.blt n 5 then 0x30 else 0x36) else (if Nat.blt n 7 then 0xa5 else 0x38))
          else
            if Nat.blt n 12 then
              (if Nat.blt n 10 then (if Nat.blt n 9 then 0xbf else 0x40) else (if Nat.blt n 11 then 0xa3 else 0x9e))
            else
              (if Nat.blt n 14 then (if Nat.blt n 13 then 0x81 else 0xf3) else (if Nat.blt n 15 then 0xd7 else 0xfb))
        else
          if Nat.blt n 24 then
            if Nat.blt n 20 then
              (if Nat.blt n 18 then (if Nat.blt n 17 then 0x7c else 0xe3) else (if Nat.blt n 19 then 0x39 else 0x82))
            else
              (if Nat.blt n 22 then (if Nat.blt n 21 then 0x9b else 0x2f) else (if Nat.blt n 23 then 0xff else 0x87))
          else
            if Nat.blt n 28 then
              (if Nat.blt n 26 then (if Nat.blt n 25 then 0x34 else 0x8e) else (if Nat.blt n 27 then 0x43 else 0x44))
            else
              (if Nat.blt n 30 then (if Nat.blt n 29 then 0xc4 else 0xde) else (if Nat.blt n 31 then 0xe9 else 0xcb))
      else
        if Nat.blt n 48 then
          if Nat.blt n 40 then
            if Nat.blt n 36 then
              (if Nat.blt n 34 then (if Nat.blt n 33 then 0x54 else 0x7b) else (if Nat.blt n 35 then 0x94 else 0x32))
            else
              (if Nat.blt n 38 then (if Nat.blt n 37 then 0xa6 else 0xc2) else (if Nat.blt n 39 then 0x23 else 0x3d))
          else
            if Nat.blt n 44 then
              (if Nat.blt n 42 then (if Nat.blt n 41 then 0xee else 0x4c) else (if Nat.blt n 43 then 0x95 else 0x0b))
            else
              (if Nat.blt n 46 then (if Nat.blt n 45 then 0x42 else 0xfa) else (if Nat.blt n 47 then 0xc3 else 0x4e))
        else
          if Nat.blt n 56 then
            if Nat.blt n 52 then
              (if Nat.blt n 50 then (if Nat.blt n 49 then 0x08 else 0x2e) else (if Nat.blt n 51 then 0xa1 else 0x66))
            else
              (if Nat.blt n 54 then (if Nat.blt n 53 then 0x28 else 0xd9) else (if Nat.blt n 55 then 0x24 else 0xb2))
          else
            if Nat.blt n 60 then
              (if Nat.blt n 58 then (if Nat.blt n 57 then 0x76 else 0x5b) else (if Nat.blt n 59 then 0xa2 else 0x49))
            else
              (if Nat.blt n 62 then (if Nat.blt n 61 then 0x6d else 0x8b) else (if Nat.blt n 63 then 0xd1 else 0x25))
    else
      if Nat.blt n 96 then
        if Nat.blt n 80 then
          if Nat.blt n 72 then
            if Nat.blt n 68 then
              (if Nat.blt n 66 then (if Nat.blt n 65 then 0x72 else 0xf8) else (if Nat.blt n 67 then 0xf6 else 0x64))
            else
              (if Nat.blt n 70 then (if Nat.blt n 69 then 0x86 else 0x68) else (if Nat.blt n 71 then 0x98 else 0x16))
          else
            if Nat.blt n 76 then
              (if Nat.blt n 74 then (if Nat.blt n 73 then 0xd4 else 0xa4) else (if Nat.blt n 75 then 0x5c else 0xcc))
            else
              (if Nat.blt n 78 then (if Nat.blt n 77 then 0x5d else 0x65) else (if Nat.blt n 79 then 0xb6 else 0x92))
        else
          if Nat.blt n 88 then
            if Nat.blt n 84 then
              (if Nat.blt n 82 then (if Nat.blt n 81 then 0x6c else 0x70) else (if Nat.blt n 83 then 0x48 else 0x50))
            else
              (if Nat.blt n 86 then (if Nat.blt n 85 then 0xfd else 0xed) else (if Nat.blt n 87 then 0xb9 else 0xda))
          else
            if Nat.blt n 92 then
              (if Nat.blt n 90 then (if Nat.blt n 89 then 0x5e else 0x15) else (if Nat.blt n 91 then 0x46 else 0x57))
            else
              (if Nat.blt n 94 then (if Nat.blt n 93 then 0xa7 else 0x8d) else (if Nat.blt n 95 then 0x9d else 0x84))
      else
        if Nat.blt n 112 then
          if Nat.blt n 104 then
            if Nat.blt n 100 then
              (if Nat.blt n 98 then (if Nat.blt n 97 then 0x90 else 0xd8) else (if Nat.blt n 99 then 0xab else 0x00))
            else
              (if Nat.blt n 102 then (if Nat.blt n 101 then 0x8c else 0xbc) else (if Nat.blt n 103 then 0xd3 else 0x0a))
          else
            if Nat.blt n 108 then
              (if Nat.blt n 106 then (if Nat.blt n 105 then 0xf7 else 0xe4) else (if Nat.blt n 107 then 0x58 else 0x05))
            else
              (if Nat.blt n 110 then (if Nat.blt n 109 then 0xb8 else 0xb3) else (if Nat.blt n 111 then 0x45 else 0x06))
        else
          if Nat.blt n 120 then
            if Nat.blt n 116 then
              (if Nat.blt n 114 then (if Nat.blt n 113 then 0xd0 else 0x2c) else (if Nat.blt n 115 then 0x1e else 0x8f))
            else
              (if Nat.blt n 118 then (if Nat.blt n 117 then 0xca else 0x3f) else (if Nat.blt n 119 then 0x0f else 0x02))
          else
            if Nat.blt n 124 then
              (if Nat.blt n 122 then (if Nat.blt n 121 then 0xc1 else 0xaf) else (if Nat.blt n 123 then 0xbd else 0x03))
            else
              (if Nat.blt n 126 then (if Nat.blt n 125 then 0x01 else 0x13) else (if Nat.blt n 127 then 0x8a else 0x6b))
  else
    if Nat.blt n 192 then
      if Nat.blt n 160 then
        if Nat.blt n 144 then
          if Nat.blt n 136 then
            if Nat.blt n 132 then
              (if Nat.blt n 130 then (if Nat.blt n 129 then 0x3a else 0x91) else (if Nat.blt n 131 then 0x11 else 0x41))
            else
              (if Nat.blt n 134 then (if Nat.blt n 133 then 0x4f else 0x67) else (if Nat.blt n 135 then 0xdc else 0xea))
          else
            if Nat.blt n 140 then
              (if Nat.blt n 138 then (if Nat.blt n 137 then 0x97 else 0xf2) else (if Nat.blt n 139 then 0xcf else 0xce))
            else
              (if Nat.blt n 142 then (if Nat.blt n 141 then 0xf0 else 0xb4) else (if Nat.blt n 143 then 0xe6 else 0x73))
        else
          if Nat.blt n 152 then
            if Nat.blt n 148 then
              (if Nat.blt n 146 then (if Nat.blt n 145 then 0x96 else 0xac) else (if Nat.blt n 147 then 0x74 else 0x22))
            else
              (if Nat.blt n 150 then (if Nat.blt n 149 then 0xe7 else 0xad) else (if Nat.blt n 151 then 0x35 else 0x85))
          else
            if Nat.blt n 156 then
              (if Nat.blt n 154 then (if Nat.blt n 153 then 0xe2 else 0xf9) else (if Nat.blt n 155 then 0x37 else 0xe8))
            else
              (if Nat.blt n 158 then (if Nat.blt n 157 then 0x1c else 0x75) else (if Nat.blt n 159 then 0xdf else 0x6e))
      else
        if Nat.blt n 176 then
          if Nat.blt n 168 then
            if Nat.blt n 164 then
              (if Nat.blt n 162 then (if Nat.blt n 161 then 0x47 else 0xf1) else (if Nat.blt n 163 then 0x1a else 0x71))
            else
              (if Nat.blt n 166 then (if Nat.blt n 165 then 0x1d else 0x29) else (if Nat.blt n 167 then 0xc5 else 0x89))
          else
            if Nat.blt n 172 then
              (if Nat.blt n 170 then (if Nat.blt n 169 then 0x6f else 0xb7) else (if Nat.blt n 171 then 0x62 else 0x0e))
            else
              (if Nat.blt n 174 then (if Nat.blt n 173 then 0xaa else 0x18) else (if Nat.blt n 175 then 0xbe else 0x1b))
        else
          if Nat.blt n 184 then
            if Nat.blt n 180 then
              (if Nat.blt n 178 then (if Nat.blt n 177 then 0xfc else 0x56) else (if Nat.blt n 179 then 0x3e else 0x4b))
            else
              (if Nat.blt n 182 then (if Nat.blt n 181 then 0xc6 else 0xd2) else (if Nat.blt n 183 then 0x79 else 0x20))
          else
            if Nat.blt n 188 then
              (if Nat.blt n 186 then (if Nat.blt n 185 then 0x9a else 0xdb) else (if Nat.blt n 187 then 0xc0 else 0xfe))
            else
              (if Nat.blt n 190 then (if Nat.blt n 189 then 0x78 else 0xcd) else (if Nat.blt n 191 then 0x5a else 0xf4))
    else
      if Nat.blt n 224 then
        if Nat.blt n 208 then
          if Nat.blt n 200 then
            if Nat.blt n 196 then
              (if Nat.blt n 194 then (if Nat.blt n 193 then 0x1f else 0xdd) else (if Nat.blt n 195 then 0xa8 else 0x33))
            else
              (if Nat.blt n 198 then (if Nat.blt n 197 then 0x88 else 0x07) else (if Nat.blt n 199 then 0xc7 else 0x31))
          else
            if Nat.blt n 204 then
              (if Nat.blt n 202 then (if Nat.blt n 201 then 0xb1 else 0x12) else (if Nat.blt n 203 then 0x10 else 0x59))
            else
              (if Nat.blt n 206 then (if Nat.blt n 205 then 0x27 else 0x80) else (if Nat.blt n 207 then 0xec else 0x5f))
        else
          if Nat.blt n 216 then
            if Nat.blt n 212 then
              (if Nat.blt n 210 then (if Nat.blt n 209 then 0x60 else 0x51) else (if Nat.blt n 211 then 0x7f else 0xa9))
            else
              (if Nat.blt n 214 then (if Nat.blt n 213 then 0x19 else 0xb5) else (if Nat.blt n 215 then 0x4a else 0x0d))
          else
            if Nat.blt n 220 then
              (if Nat.blt n 218 then (if Nat.blt n 217 then 0x2d else 0xe5) else (if Nat.blt n 219 then 0x7a else 0x9f))
            else
              (if Nat.blt n 222 then (if Nat.blt n 221 then 0x93 else 0xc9) else (if Nat.blt n 223 then 0x9c else 0xef))
      else
        if Nat.blt n 240 then
          if Nat.blt n 232 then
            if Nat.blt n 228 then
              (if Nat.blt n 226 then (if Nat.blt n 225 then 0xa0 else 0xe0) else (if Nat.blt n 227 then 0x3b else 0x4d))
            else
              (if Nat.blt n 230 then (if Nat.blt n 229 then 0xae else 0x2a) else (if Nat.blt n 231 then 0xf5 else 0xb0))
          else
            if Nat.blt n 236 then
              (if Nat.blt n 234 then (if Nat.blt n 233 then 0xc8 else 0xeb) else (if Nat.blt n 235 then 0xbb else 0x3c))
            else
              (if Nat.blt n 238 then (if Nat.blt n 237 then 0x83 else 0x53) else (if Nat.blt n 239 then 0x99 else 0x61))
        else
          if Nat.blt n 248 then
            if Nat.blt n 244 then
              (if Nat.blt n 242 then (if Nat.blt n 241 then 0x17 else 0x2b) else (if Nat.blt n 243 then 0x04 else 0x7e))
            else
              (if Nat.blt n 246 then (if Nat.blt n 245 then 0xba else 0x77) else (if Nat.blt n 247 then 0xd6 else 0x26))
          else
            if Nat.blt n 252 then
              (if Nat.blt n 250 then (if Nat.blt n 249 then 0xe1 else 0x69) else (if Nat.blt n 251 then 0x14 else 0x63))
            else
              (if Nat.blt n 254 then (if Nat.blt n 253 then 0x55 else 0x21) else (if Nat.blt n 255 then 0x0c else 0x7d))

/-- Multiply a byte (`< 256`) by `x` (`0x02`) in `GF(2^8)` modulo `x^8 + x^4 + x^3 + x + 1`. -/
@[inline] def fastAesXtime (x : Nat) : Nat :=
  let s := (x <<< 1) &&& 0xff
  if Nat.blt 127 x then s ^^^ 0x1b else s

@[inline] def fastAesMul2 (x : Nat) : Nat := fastAesXtime x
@[inline] def fastAesMul3 (x : Nat) : Nat := fastAesXtime x ^^^ x

@[inline] def fastAesMul9 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x

@[inline] def fastAesMul11 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x2 ^^^ x

@[inline] def fastAesMul13 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x4 ^^^ x

@[inline] def fastAesMul14 (x : Nat) : Nat :=
  let x2 := fastAesXtime x
  let x4 := fastAesXtime x2
  let x8 := fastAesXtime x4
  x8 ^^^ x4 ^^^ x2

@[inline] def fastAesPack16 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : Nat) :
    BitVec 128 :=
  BitVec.ofNat 128
    (b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
     (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56) |||
     (b8 <<< 64) ||| (b9 <<< 72) ||| (b10 <<< 80) ||| (b11 <<< 88) |||
     (b12 <<< 96) ||| (b13 <<< 104) ||| (b14 <<< 112) ||| (b15 <<< 120))

/-- Closure-free, `Array`-free evaluator for `AESE`, `AESD`, `AESMC`, `AESIMC`. -/
def fastEvalAesOp (op : AesOp) (vd vn : BitVec 128) : BitVec 128 :=
  match op with
  | .AESE =>
    let x := (vd ^^^ vn).toNat
    fastAesPack16
      (fastAesSBoxByte (x &&& 0xff))
      (fastAesSBoxByte ((x >>> 40) &&& 0xff))
      (fastAesSBoxByte ((x >>> 80) &&& 0xff))
      (fastAesSBoxByte ((x >>> 120) &&& 0xff))
      (fastAesSBoxByte ((x >>> 32) &&& 0xff))
      (fastAesSBoxByte ((x >>> 72) &&& 0xff))
      (fastAesSBoxByte ((x >>> 112) &&& 0xff))
      (fastAesSBoxByte ((x >>> 24) &&& 0xff))
      (fastAesSBoxByte ((x >>> 64) &&& 0xff))
      (fastAesSBoxByte ((x >>> 104) &&& 0xff))
      (fastAesSBoxByte ((x >>> 16) &&& 0xff))
      (fastAesSBoxByte ((x >>> 56) &&& 0xff))
      (fastAesSBoxByte ((x >>> 96) &&& 0xff))
      (fastAesSBoxByte ((x >>> 8) &&& 0xff))
      (fastAesSBoxByte ((x >>> 48) &&& 0xff))
      (fastAesSBoxByte ((x >>> 88) &&& 0xff))
  | .AESD =>
    let x := (vd ^^^ vn).toNat
    fastAesPack16
      (fastAesInvSBoxByte (x &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 104) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 80) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 56) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 32) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 8) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 112) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 88) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 64) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 40) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 16) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 120) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 96) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 72) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 48) &&& 0xff))
      (fastAesInvSBoxByte ((x >>> 24) &&& 0xff))
  | .AESMC =>
    let n := vn.toNat
    let c0_0 := n &&& 0xff
    let c0_1 := (n >>> 8) &&& 0xff
    let c0_2 := (n >>> 16) &&& 0xff
    let c0_3 := (n >>> 24) &&& 0xff
    let c1_0 := (n >>> 32) &&& 0xff
    let c1_1 := (n >>> 40) &&& 0xff
    let c1_2 := (n >>> 48) &&& 0xff
    let c1_3 := (n >>> 56) &&& 0xff
    let c2_0 := (n >>> 64) &&& 0xff
    let c2_1 := (n >>> 72) &&& 0xff
    let c2_2 := (n >>> 80) &&& 0xff
    let c2_3 := (n >>> 88) &&& 0xff
    let c3_0 := (n >>> 96) &&& 0xff
    let c3_1 := (n >>> 104) &&& 0xff
    let c3_2 := (n >>> 112) &&& 0xff
    let c3_3 := (n >>> 120) &&& 0xff
    fastAesPack16
      (fastAesMul2 c0_0 ^^^ fastAesMul3 c0_1 ^^^ c0_2 ^^^ c0_3)
      (c0_0 ^^^ fastAesMul2 c0_1 ^^^ fastAesMul3 c0_2 ^^^ c0_3)
      (c0_0 ^^^ c0_1 ^^^ fastAesMul2 c0_2 ^^^ fastAesMul3 c0_3)
      (fastAesMul3 c0_0 ^^^ c0_1 ^^^ c0_2 ^^^ fastAesMul2 c0_3)
      (fastAesMul2 c1_0 ^^^ fastAesMul3 c1_1 ^^^ c1_2 ^^^ c1_3)
      (c1_0 ^^^ fastAesMul2 c1_1 ^^^ fastAesMul3 c1_2 ^^^ c1_3)
      (c1_0 ^^^ c1_1 ^^^ fastAesMul2 c1_2 ^^^ fastAesMul3 c1_3)
      (fastAesMul3 c1_0 ^^^ c1_1 ^^^ c1_2 ^^^ fastAesMul2 c1_3)
      (fastAesMul2 c2_0 ^^^ fastAesMul3 c2_1 ^^^ c2_2 ^^^ c2_3)
      (c2_0 ^^^ fastAesMul2 c2_1 ^^^ fastAesMul3 c2_2 ^^^ c2_3)
      (c2_0 ^^^ c2_1 ^^^ fastAesMul2 c2_2 ^^^ fastAesMul3 c2_3)
      (fastAesMul3 c2_0 ^^^ c2_1 ^^^ c2_2 ^^^ fastAesMul2 c2_3)
      (fastAesMul2 c3_0 ^^^ fastAesMul3 c3_1 ^^^ c3_2 ^^^ c3_3)
      (c3_0 ^^^ fastAesMul2 c3_1 ^^^ fastAesMul3 c3_2 ^^^ c3_3)
      (c3_0 ^^^ c3_1 ^^^ fastAesMul2 c3_2 ^^^ fastAesMul3 c3_3)
      (fastAesMul3 c3_0 ^^^ c3_1 ^^^ c3_2 ^^^ fastAesMul2 c3_3)
  | .AESIMC =>
    let n := vn.toNat
    let c0_0 := n &&& 0xff
    let c0_1 := (n >>> 8) &&& 0xff
    let c0_2 := (n >>> 16) &&& 0xff
    let c0_3 := (n >>> 24) &&& 0xff
    let c1_0 := (n >>> 32) &&& 0xff
    let c1_1 := (n >>> 40) &&& 0xff
    let c1_2 := (n >>> 48) &&& 0xff
    let c1_3 := (n >>> 56) &&& 0xff
    let c2_0 := (n >>> 64) &&& 0xff
    let c2_1 := (n >>> 72) &&& 0xff
    let c2_2 := (n >>> 80) &&& 0xff
    let c2_3 := (n >>> 88) &&& 0xff
    let c3_0 := (n >>> 96) &&& 0xff
    let c3_1 := (n >>> 104) &&& 0xff
    let c3_2 := (n >>> 112) &&& 0xff
    let c3_3 := (n >>> 120) &&& 0xff
    fastAesPack16
      (fastAesMul14 c0_0 ^^^ fastAesMul11 c0_1 ^^^ fastAesMul13 c0_2 ^^^ fastAesMul9 c0_3)
      (fastAesMul9 c0_0 ^^^ fastAesMul14 c0_1 ^^^ fastAesMul11 c0_2 ^^^ fastAesMul13 c0_3)
      (fastAesMul13 c0_0 ^^^ fastAesMul9 c0_1 ^^^ fastAesMul14 c0_2 ^^^ fastAesMul11 c0_3)
      (fastAesMul11 c0_0 ^^^ fastAesMul13 c0_1 ^^^ fastAesMul9 c0_2 ^^^ fastAesMul14 c0_3)
      (fastAesMul14 c1_0 ^^^ fastAesMul11 c1_1 ^^^ fastAesMul13 c1_2 ^^^ fastAesMul9 c1_3)
      (fastAesMul9 c1_0 ^^^ fastAesMul14 c1_1 ^^^ fastAesMul11 c1_2 ^^^ fastAesMul13 c1_3)
      (fastAesMul13 c1_0 ^^^ fastAesMul9 c1_1 ^^^ fastAesMul14 c1_2 ^^^ fastAesMul11 c1_3)
      (fastAesMul11 c1_0 ^^^ fastAesMul13 c1_1 ^^^ fastAesMul9 c1_2 ^^^ fastAesMul14 c1_3)
      (fastAesMul14 c2_0 ^^^ fastAesMul11 c2_1 ^^^ fastAesMul13 c2_2 ^^^ fastAesMul9 c2_3)
      (fastAesMul9 c2_0 ^^^ fastAesMul14 c2_1 ^^^ fastAesMul11 c2_2 ^^^ fastAesMul13 c2_3)
      (fastAesMul13 c2_0 ^^^ fastAesMul9 c2_1 ^^^ fastAesMul14 c2_2 ^^^ fastAesMul11 c2_3)
      (fastAesMul11 c2_0 ^^^ fastAesMul13 c2_1 ^^^ fastAesMul9 c2_2 ^^^ fastAesMul14 c2_3)
      (fastAesMul14 c3_0 ^^^ fastAesMul11 c3_1 ^^^ fastAesMul13 c3_2 ^^^ fastAesMul9 c3_3)
      (fastAesMul9 c3_0 ^^^ fastAesMul14 c3_1 ^^^ fastAesMul11 c3_2 ^^^ fastAesMul13 c3_3)
      (fastAesMul13 c3_0 ^^^ fastAesMul9 c3_1 ^^^ fastAesMul14 c3_2 ^^^ fastAesMul11 c3_3)
      (fastAesMul11 c3_0 ^^^ fastAesMul13 c3_1 ^^^ fastAesMul9 c3_2 ^^^ fastAesMul14 c3_3)

/-! ## Equivalence Proof Against `Arm64.evalAesOp` -/

private theorem forIn_list_yield {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      (forIn (m := Id) xs init (fun i acc => pure (ForInStep.yield (step i acc)))).run =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, Id.run, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, pure, List.foldl_cons]
    exact forIn_list_yield step xs (step x init)

private def gfMulStep (st : UInt8 × UInt8 × UInt8) : UInt8 × UInt8 × UInt8 :=
  if (st.2.2 &&& 1 != 0) then
    if (st.2.1 &&& 128 != 0) then (st.1 ^^^ st.2.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1 ^^^ st.2.1, st.2.1 <<< 1, st.2.2 >>> 1)
  else
    if (st.2.1 &&& 128 != 0) then (st.1, st.2.1 <<< 1 ^^^ 27, st.2.2 >>> 1)
    else (st.1, st.2.1 <<< 1, st.2.2 >>> 1)

private def gfMulPure (a b : UInt8) : UInt8 :=
  ((List.range' 0 8 1).foldl (fun st _ => gfMulStep st) (0, a, b)).1

private theorem gfMul_eq_pure (a b : UInt8) : gfMul a b = gfMulPure a b := by
  unfold gfMul gfMulPure
  dsimp only [bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [← forIn_list_yield (fun _ st => gfMulStep st) (List.range' 0 8 1) (0, a, b)]
  apply congrArg Prod.fst
  apply congrArg (fun f => Id.run (forIn (m := Id) (List.range' 0 8 1) (0, a, b) f))
  funext _ st
  dsimp only [gfMulStep, pure]
  split <;> split <;> rfl

private theorem gfMul2_toNat (b : UInt8) : (gfMul 2 b).toNat = fastAesMul2 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 2 (UInt8.ofBitVec x)).toNat = fastAesMul2 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul3_toNat (b : UInt8) : (gfMul 3 b).toNat = fastAesMul3 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 3 (UInt8.ofBitVec x)).toNat = fastAesMul3 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul9_toNat (b : UInt8) : (gfMul 9 b).toNat = fastAesMul9 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 9 (UInt8.ofBitVec x)).toNat = fastAesMul9 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul11_toNat (b : UInt8) : (gfMul 11 b).toNat = fastAesMul11 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 11 (UInt8.ofBitVec x)).toNat = fastAesMul11 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul13_toNat (b : UInt8) : (gfMul 13 b).toNat = fastAesMul13 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 13 (UInt8.ofBitVec x)).toNat = fastAesMul13 x.toNat := by decide
  exact h b.toBitVec

private theorem gfMul14_toNat (b : UInt8) : (gfMul 14 b).toNat = fastAesMul14 b.toNat := by
  rw [gfMul_eq_pure]
  have h : ∀ (x : BitVec 8), (gfMulPure 14 (UInt8.ofBitVec x)).toNat = fastAesMul14 x.toNat := by decide
  exact h b.toBitVec

set_option maxRecDepth 4096 in
private theorem sbox_size : aesSBoxTable.size = 256 := by decide

set_option maxRecDepth 4096 in
private theorem invSbox_size : aesInvSBoxTable.size = 256 := by decide

set_option maxRecDepth 4096 in
private theorem sbox_lookup_toNat (b : UInt8) :
    (aesSBoxTable[b.toNat]!).toNat = fastAesSBoxByte b.toNat := by
  rw [getElem!_pos (h := by rw [sbox_size]; exact b.toBitVec.isLt)]
  have h : ∀ (x : BitVec 8), (aesSBoxTable[x.toNat]'(by rw [sbox_size]; exact x.isLt)).toNat =
      fastAesSBoxByte x.toNat := by decide
  exact h b.toBitVec

set_option maxRecDepth 4096 in
private theorem invSbox_lookup_toNat (b : UInt8) :
    (aesInvSBoxTable[b.toNat]!).toNat = fastAesInvSBoxByte b.toNat := by
  rw [getElem!_pos (h := by rw [invSbox_size]; exact b.toBitVec.isLt)]
  have h : ∀ (x : BitVec 8), (aesInvSBoxTable[x.toNat]'(by rw [invSbox_size]; exact x.isLt)).toNat =
      fastAesInvSBoxByte x.toNat := by decide
  exact h b.toBitVec

private theorem forIn_list_yield_id {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (init : β),
      forIn (m := Id) xs init (fun i acc => ForInStep.yield (step i acc)) =
        xs.foldl (fun acc i => step i acc) init
  | [], init => by simp only [List.forIn_nil, pure, List.foldl_nil]
  | x :: xs, init => by
    simp only [List.forIn_cons, bind, List.foldl_cons]
    exact forIn_list_yield_id step xs (step x init)

private theorem getByte_toNat (v : BitVec 128) (k : Nat) :
    (UInt8.ofNat ((v >>> (k * 8)).truncate 8).toNat).toNat = (v.toNat >>> (k * 8)) &&& 0xff := by
  have h256 : (0xff : Nat) = 2 ^ 8 - 1 := rfl
  rw [UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.mod_mod,
    h256, Nat.and_two_pow_sub_one_eq_mod]

private theorem bv128_or_shl_toNat (acc : BitVec 128) (b : UInt8) (k : Nat) (hk : k < 16) :
    (acc ||| (BitVec.ofNat 128 b.toNat <<< (k * 8))).toNat = acc.toNat ||| (b.toNat <<< (k * 8)) := by
  have hlt : b.toNat <<< (k * 8) < 2 ^ 128 := by
    have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
    rw [Nat.shiftLeft_eq]
    have hpow : 2 ^ 8 * 2 ^ (k * 8) ≤ 2 ^ 128 := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos _)) hpow
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hb128 : b.toNat < 2 ^ 128 := Nat.lt_trans b.toBitVec.isLt (by decide)
  rw [Nat.mod_eq_of_lt hb128, Nat.mod_eq_of_lt hlt]

private theorem pack16_array_eq (a : Array UInt8) :
    Id.run (forIn (m := Id) (List.range' 0 16 1) 0#128 (fun i acc =>
      ForInStep.yield (acc ||| (BitVec.ofNat 128 (a[i]!).toNat <<< (i * 8))))).run =
    fastAesPack16
      (a[0]!).toNat (a[1]!).toNat (a[2]!).toNat (a[3]!).toNat
      (a[4]!).toNat (a[5]!).toNat (a[6]!).toNat (a[7]!).toNat
      (a[8]!).toNat (a[9]!).toNat (a[10]!).toNat (a[11]!).toNat
      (a[12]!).toNat (a[13]!).toNat (a[14]!).toNat (a[15]!).toNat := by
  dsimp only [Id.run]
  rw [forIn_list_yield_id]
  dsimp only [List.range', List.foldl, fastAesPack16]
  apply BitVec.eq_of_toNat_eq
  rw [bv128_or_shl_toNat _ _ 15 (by omega), bv128_or_shl_toNat _ _ 14 (by omega),
      bv128_or_shl_toNat _ _ 13 (by omega), bv128_or_shl_toNat _ _ 12 (by omega),
      bv128_or_shl_toNat _ _ 11 (by omega), bv128_or_shl_toNat _ _ 10 (by omega),
      bv128_or_shl_toNat _ _ 9 (by omega),  bv128_or_shl_toNat _ _ 8 (by omega),
      bv128_or_shl_toNat _ _ 7 (by omega),  bv128_or_shl_toNat _ _ 6 (by omega),
      bv128_or_shl_toNat _ _ 5 (by omega),  bv128_or_shl_toNat _ _ 4 (by omega),
      bv128_or_shl_toNat _ _ 3 (by omega),  bv128_or_shl_toNat _ _ 2 (by omega),
      bv128_or_shl_toNat _ _ 1 (by omega),  bv128_or_shl_toNat _ _ 0 (by omega)]
  simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_or, Nat.zero_mul, Nat.shiftLeft_zero]
  have hbound : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8),
      (x0.toNat ||| (x1.toNat <<< 8) ||| (x2.toNat <<< 16) ||| (x3.toNat <<< 24) |||
       (x4.toNat <<< 32) ||| (x5.toNat <<< 40) ||| (x6.toNat <<< 48) ||| (x7.toNat <<< 56) |||
       (x8.toNat <<< 64) ||| (x9.toNat <<< 72) ||| (x10.toNat <<< 80) ||| (x11.toNat <<< 88) |||
       (x12.toNat <<< 96) ||| (x13.toNat <<< 104) ||| (x14.toNat <<< 112) ||| (x15.toNat <<< 120)) < 2 ^ 128 := by
    intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15
    have hlt : ∀ (x : UInt8) (k : Nat), k < 16 → x.toNat <<< (k * 8) < 2 ^ 128 := by
      intro x k hk
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ 8 * 2 ^ (k * 8) ≤ 2 ^ 128 := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right x.toBitVec.isLt (Nat.two_pow_pos _)) hpow
    have hor : ∀ {a b : Nat}, a < 2 ^ 128 → b < 2 ^ 128 → a ||| b < 2 ^ 128 :=
      fun ha hb => Nat.or_lt_two_pow ha hb
    refine hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor (hor ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · exact Nat.lt_trans x0.toBitVec.isLt (by decide)
    · exact hlt x1 1 (by omega)
    · exact hlt x2 2 (by omega)
    · exact hlt x3 3 (by omega)
    · exact hlt x4 4 (by omega)
    · exact hlt x5 5 (by omega)
    · exact hlt x6 6 (by omega)
    · exact hlt x7 7 (by omega)
    · exact hlt x8 8 (by omega)
    · exact hlt x9 9 (by omega)
    · exact hlt x10 10 (by omega)
    · exact hlt x11 11 (by omega)
    · exact hlt x12 12 (by omega)
    · exact hlt x13 13 (by omega)
    · exact hlt x14 14 (by omega)
    · exact hlt x15 15 (by omega)
  rw [Nat.mod_eq_of_lt (hbound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)]

private theorem pack16_literal (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : UInt8) :
    let a : Array UInt8 := #[x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15]
    fastAesPack16
      (a[0]!).toNat (a[1]!).toNat (a[2]!).toNat (a[3]!).toNat
      (a[4]!).toNat (a[5]!).toNat (a[6]!).toNat (a[7]!).toNat
      (a[8]!).toNat (a[9]!).toNat (a[10]!).toNat (a[11]!).toNat
      (a[12]!).toNat (a[13]!).toNat (a[14]!).toNat (a[15]!).toNat =
    fastAesPack16
      x0.toNat x1.toNat x2.toNat x3.toNat
      x4.toNat x5.toNat x6.toNat x7.toNat
      x8.toNat x9.toNat x10.toNat x11.toNat
      x12.toNat x13.toNat x14.toNat x15.toNat := rfl

theorem fastEvalAesOp_eq (op : AesOp) (vd vn : BitVec 128) :
    fastEvalAesOp op vd vn = evalAesOp op vd vn := by
  cases op with
  | AESE =>
    unfold fastEvalAesOp evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [sbox_lookup_toNat]
    simp only [getByte_toNat]
    rfl
  | AESD =>
    unfold fastEvalAesOp evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [invSbox_lookup_toNat]
    simp only [getByte_toNat]
    rfl
  | AESMC =>
    unfold fastEvalAesOp evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [UInt8.toNat_xor, gfMul2_toNat, gfMul3_toNat, getByte_toNat]
    rfl
  | AESIMC =>
    unfold fastEvalAesOp evalAesOp
    dsimp only [bind, pure]
    rw [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    rw [pack16_array_eq, forIn_list_yield_id]
    simp only [List.range', List.foldl, Array.mkEmpty_eq, List.push_toArray,
      List.nil_append, List.cons_append]
    rw [pack16_literal]
    simp only [UInt8.toNat_xor, gfMul9_toNat, gfMul11_toNat, gfMul13_toNat,
      gfMul14_toNat, getByte_toNat]
    rfl

end Symbolic.BugInjection.Proofs.CliExec.FastEvalAes
