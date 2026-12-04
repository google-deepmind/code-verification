/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import

/-!
# Length-first equality extension code (`PqMinEq`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqMinEq

open _root_.ReductionDsl (AtomicPureOp pqAtomicOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (withBlobEqE extOK_withBlobEqE
  withBlobEqE_opX_none atomicPureBlobEq? blobEqExtra_nine_len_le
  encode_listUInt8_length encode_listBitVec8_length)
open Computational.Proofs.WordRAM.Compile.PqSingleStage (pqE pqM pq_extOK)

@[expose] def pqEMin (w : Nat) (hw : 64 ≤ w) : ExtCode pqAtomicOps :=
  withBlobEqE w sEnc (pqE w hw) (atomicPureBlobEq? 0 Empty)

theorem pqEMin_extOK (w : Nat) (hw : 64 ≤ w) : ExtOK w (pqM w) sEnc 35 (pqEMin w hw) :=
  extOK_withBlobEqE _ _ (pq_extOK w hw)

theorem pqEMin_opX_pbytesEq (w : Nat) (hw : 64 ≤ w) (m n : ℕ+) (x y : List UInt8) :
    (pqEMin w hw).opX (AtomicPureOp.pbytesEq m n) (x, y) =
      Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
        (9 * x.length + 1) (9 * y.length + 1) := by
  rw [← encode_listUInt8_length x, ← encode_listUInt8_length y]; rfl

theorem pqEMin_opX_bytesEq (w : Nat) (hw : 64 ≤ w) (m n : ℕ+) (x y : List (BitVec 8)) :
    (pqEMin w hw).opX (AtomicPureOp.bytesEq m n) (x, y) =
      Computational.Proofs.WordRAM.Compile.Templates.BlobEqW.blobEqExtra w
        (9 * x.length + 1) (9 * y.length + 1) := by
  rw [← encode_listBitVec8_length x, ← encode_listBitVec8_length y]; rfl

theorem pqEMin_pbytesEq_le (w : Nat) (hw : 64 ≤ w) (m n : ℕ+) (x y : List UInt8) :
    (pqEMin w hw).opX (AtomicPureOp.pbytesEq m n) (x, y) ≤ 139 * (min x.length y.length / w + 1) := by
  rw [pqEMin_opX_pbytesEq]; exact blobEqExtra_nine_len_le w x.length y.length

theorem pqEMin_bytesEq_le (w : Nat) (hw : 64 ≤ w) (m n : ℕ+) (x y : List (BitVec 8)) :
    (pqEMin w hw).opX (AtomicPureOp.bytesEq m n) (x, y) ≤ 139 * (min x.length y.length / w + 1) := by
  rw [pqEMin_opX_bytesEq]; exact blobEqExtra_nine_len_le w x.length y.length

theorem pqEMin_opX_other (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp)
    (ho : atomicPureBlobEq? 0 Empty o = none) (v : (pqAtomicOps.dom o).denote) :
    (pqEMin w hw).opX o v = (pqE w hw).opX o v :=
  withBlobEqE_opX_none _ _ _ _ ho v

end Computational.Proofs.WordRAM.Compile.PqMinEq
