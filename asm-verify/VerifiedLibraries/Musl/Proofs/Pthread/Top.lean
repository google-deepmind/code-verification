/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Pthread.Atoms
public import VerifiedLibraries.Musl.Proofs.Pthread.Defs
public import VerifiedLibraries.Musl.Proofs.Pthread.Once
public import VerifiedLibraries.Musl.Proofs.Pthread.Mutex
public import VerifiedLibraries.Musl.Proofs.Pthread.Rwlock
public import VerifiedLibraries.Musl.Proofs.Pthread.Tsd

set_option autoImplicit false

/-!
# Single-Threaded Musl `pthread` Primitives (Umbrella)

Re-exports canonical Zig 0.17.1 / musl 1.2.5 AArch64 `CodeAtom` templates (`Atoms`),
reusable separation-logic state predicates and `AbiSpec` contracts (`Defs`), and
placement-generic machine-code correctness theorems for:

- `pthread_once`, `__pthread_once_full`, `_pthread_cleanup_{push,pop}`, and
  `__do_cleanup_{push,pop}` (both weak stubs and real `CancelBufAt` hooks) (`Once`);
- `pthread_mutex_{init,destroy,lock,unlock}` (`Mutex`);
- `pthread_rwlock_{init,destroy,tryrdlock,timedrdlock,rdlock,trywrlock,timedwrlock,wrlock,unlock}`,
  `__acquire_ptc`, `__release_ptc`, and `pthread_attr_{init,setstacksize,destroy}` (`Rwlock`);
- `pthread_{getspecific,setspecific,key_create}` and `nodtor` (`Tsd`).
-/
