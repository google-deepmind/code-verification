/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported general-X sessSpqrExtCode bound theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported ExtWOp theorems
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported concrete instances
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Session.FsExtCode

/-!
# Cost-light `ExtWOp` for the split-table `sessSpqrExtCode` (`Session/SessSpqrSplitExtCapsK`)

**Not trusted.** `SessSpqrSplitExtCaps.sessSpqrSplit_extWOp` charges `compOpW = 88 + 770·cost` per
`.op` node, which is too coarse for the `2 ^ 55` static program-bits cap of the coin reductions
(`#22`). This module gives the cost-light variant with charge `6922 + 2·cost` (`sessSpqrOpWK`, the
same shape as `OuterDFBankedCodeCaps.sessPureOpWK`), built from `compMFTbl_bnd_K` and the
zero-wide-bit `atomicSpqrStateSplitTbl_bnd0`.
-/

public section

namespace Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (atomicPureOps atomicSessionOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd_K compSz)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)

/-- Cost-light `.op` wide-bit charge (`6922 + 2 * cost`) lifted along `.inl` to
`atomicSessionOps` (definitionally the shape of `OuterDFBankedCodeCaps.sessPureOpWK`). -/
@[expose] def sessSpqrOpWK (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt} :
    (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op → ℕ :=
  Sum.elim (Sum.elim (Sum.elim (Sum.elim
    (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (fun _ => 0))
    (fun _ => 0)) (fun _ => 0)) (fun _ => 0)

/-- `compMFTbl.orElse atomicSpqrStateSplitTbl` at the cost-light wide-bit charge. -/
theorem compMFTbl_orElse_split_bnd_K {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd ((compMFTbl ℓ Pt w).orElse (atomicSpqrStateSplitTbl ℓ Pt w))
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4225 N (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    ((compMFTbl_bnd_K ℓ Pt w hw64 hN hwN).mono
      (fun _ _ => by omega) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
    ((atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
      (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => Nat.zero_le _))

/-- **Concrete cost-light `ExtWOp N (sessSpqrOpWK ℓ Pt)`** (`64 ≤ w ≤ N`, `15 ≤ N`) for the
production split-table `sessSpqrExtCode`. -/
theorem sessSpqrSplit_extWOp_K {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (hw64 : 64 ≤ w) (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (sessSpqrOpWK ℓ Pt)
      (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sumInl_extWOp (sumInl_extWOp (sumInl_extWOp (sumInl_extWOp
    (withInlineE_extWOp _ _ (loopBase_extWOp (atomicPureOps ℓ Pt) hN _)
      (compMFTbl_orElse_split_bnd_K hw64 hN hwN) (fun _ => le_rfl)))))

end Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCapsK
