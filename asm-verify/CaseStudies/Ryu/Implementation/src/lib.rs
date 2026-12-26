// Copyright 2026 Google LLC
//
// All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
// limitations under the License.

#![no_std]

pub use ryu::Buffer;

#[repr(C)]
pub struct RyuStr {
    pub ptr: *const u8,
    pub len: usize,
}

#[no_mangle]
pub unsafe extern "C" fn ryu_format_f64(buf: *mut Buffer, x: f64) -> RyuStr {
    let s = unsafe { (*buf).format(x) };
    RyuStr {
        ptr: s.as_ptr(),
        len: s.len(),
    }
}

#[no_mangle]
pub unsafe extern "C" fn ryu_format_f32(buf: *mut Buffer, x: f32) -> RyuStr {
    let s = unsafe { (*buf).format(x) };
    RyuStr {
        ptr: s.as_ptr(),
        len: s.len(),
    }
}

#[no_mangle]
pub unsafe extern "C" fn memmove(dst: *mut u8, src: *const u8, count: usize) -> *mut u8 {
    if (dst as usize) <= (src as usize) {
        let mut i = 0;
        while i < count {
            unsafe { *dst.add(i) = *src.add(i) };
            i += 1;
        }
    } else {
        let mut i = count;
        while i > 0 {
            i -= 1;
            unsafe { *dst.add(i) = *src.add(i) };
        }
    }
    dst
}
