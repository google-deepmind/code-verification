/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Phase  -- proof-setup: allow-public-import

/-!
# Phase glue code size

Untrusted. The fixed glue blocks of `Phase` (`stStoreCode`, `pairLoadCode`, `serPreCode`,
`serPostCode`, `finLoadCode`, the heap-base prefix) are `SmallP N` once `N` covers the layout
constants, so they cost no wide bits. `phaseBlocks_length` / `phaseBlocks_wideSum` sum the length
and the wide bits of a phase laid out as in `phaseOK_init` / `phaseOK_handle`:
`des ++ stStoreCode FB ++ body ++ pairLoadCode dst ++ serPreCode ++ ser ++ serPostCode w ++ tail`.
The glue adds 17 instructions and nothing else.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizePhase

open _root_.MainSecurity (RAMInstr RAMProgram ramProgramBits)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum wideSum_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.Phase (stStoreCode pairLoadCode serPreCode serPostCode
  finLoadCode)

theorem sp_stStore {N FB : Nat} (h : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (stStoreCode FB) := by
  simp only [stStoreCode]; sp_tac
theorem sp_pairLoad {N dst : Nat} (h : dst ≤ N) (h1 : 1 ≤ N) : SmallP N (pairLoadCode dst) := by
  simp only [pairLoadCode]; sp_tac
theorem sp_serPre {N : Nat} : SmallP N serPreCode := by
  simp only [serPreCode]; sp_tac
theorem sp_serPost {N w : Nat} (h : w ≤ N) : SmallP N (serPostCode w) := by
  simp only [serPostCode]; sp_tac
theorem sp_finLoad {N dst : Nat} (h : dst ≤ N) : SmallP N (finLoadCode dst) := by
  simp only [finLoadCode]; sp_tac
theorem sp_heapBase {N HB : Nat} (h : HB ≤ N) :
    SmallP N [(RAMInstr.const regHp HB : RAMInstr numRegs)] := by
  sp_tac

theorem phaseBlocks_length (FB dst w : Nat) (des body ser tail : List (RAMInstr numRegs)) :
    (des ++ stStoreCode FB ++ body ++ pairLoadCode dst ++ serPreCode ++ ser ++ serPostCode w ++
      tail).length = des.length + body.length + ser.length + tail.length + 17 := by
  simp only [List.length_append, stStoreCode, pairLoadCode, serPreCode, serPostCode,
    List.length_cons, List.length_nil]
  omega

theorem phaseBlocks_wideSum {N : Nat} (hN : 15 ≤ N) {FB dst w : Nat} (hFB : FB ≤ N)
    (hdst : dst ≤ N) (hw : w ≤ N) (des body ser tail : List (RAMInstr numRegs)) :
    wideSum N (des ++ stStoreCode FB ++ body ++ pairLoadCode dst ++ serPreCode ++ ser ++
      serPostCode w ++ tail) = wideSum N des + wideSum N body + wideSum N ser + wideSum N tail := by
  simp only [wideSum_append, wideSum_of_smallP hN (sp_stStore hFB (by omega)),
    wideSum_of_smallP hN (sp_pairLoad hdst (by omega)), wideSum_of_smallP hN sp_serPre,
    wideSum_of_smallP hN (sp_serPost hw)]
  omega

end Computational.Proofs.WordRAM.Compile.CodeSizePhase
