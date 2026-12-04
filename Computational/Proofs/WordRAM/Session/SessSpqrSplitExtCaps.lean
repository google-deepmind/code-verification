/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import TblBnd appears in exported general-X sessSpqrExtCode bound theorems
public import Computational.Proofs.WordRAM.Session.OuterDFSimRedOps  -- proof-setup: allow-public-import sessSpqrExtCode appears in exported ExtL/ExtR/ExtWOp theorems
public import Computational.Proofs.WordRAM.Session.Fig8ExtCode  -- proof-setup: allow-public-import sessPureOpW appears in exported ExtWOp theorems
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit  -- proof-setup: allow-public-import atomicSpqrStateSplitTbl appears in exported concrete instances
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.LoopBaseW
import Computational.Proofs.WordRAM.Session.FsExtCode

/-!
# General-`X` `ExtL` / `ExtR` / `ExtWOp` for `sessSpqrExtCode` (`Session/SessSpqrSplitExtCaps`)

**Not trusted.** `OuterDFPhaseCap.sessSpqrExtCode_{extL,extR,extWOp}` require
`TblBnd extraTbl (fun _ _ => 0) 7 4225 N (compOpW ℓ Pt)`, whose `X = 0` component is
unsatisfiable for the production table `atomicSpqrStateSplitTbl` (its `bnd0` has
`X = 1600·cost + 1600·s`). The `X` component is irrelevant for `ExtL` / `ExtR` / `ExtWOp`, so this
module restates them for **any** `X`, and gives the unconditional concrete instances at
`extraTbl := atomicSpqrStateSplitTbl ℓ Pt w` (`64 ≤ w`, resp. `64 ≤ w ≤ N` for `ExtWOp`).
-/

public section

namespace Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (atomicPureOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateSplit (atomicSpqrStateSplitTbl
  atomicSpqrStateSplitTbl_bnd0)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd withInlineE_extL withInlineE_extR
  withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compMFTbl compMFTbl_bnd compOpW compSz
  loopBase_extR')
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (sessPureOpW)
open Computational.Proofs.WordRAM.Session.FsExtCode (sumInl_extL sumInl_extR sumInl_extWOp)
open Computational.Proofs.WordRAM.Session.OuterDFSimRedOps (sessSpqrExtCode)

/-- `compMFTbl.orElse extraTbl` bound for **any** `X` on `extraTbl` (common `X` is the sum). -/
theorem compMFTbl_orElse_bnd {ℓ w N : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hwN : w ≤ N) (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    {X : (o : (atomicPureOps ℓ Pt).Op) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ}
    (hBnd : TblBnd extraTbl X 7 4225 N (compOpW ℓ Pt)) :
    TblBnd ((compMFTbl ℓ Pt w).orElse extraTbl)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v + X o v)
      7 4225 N (compOpW ℓ Pt) :=
  TblBnd.orElse
    ((compMFTbl_bnd ℓ Pt w hw64 (N := N) (by omega) hwN).mono
      (fun _ _ => Nat.le_add_right _ _) le_rfl (by decide : 4221 ≤ 4225) (fun _ => le_rfl))
    (hBnd.mono (fun _ _ => Nat.le_add_left _ _) le_rfl le_rfl (fun _ => le_rfl))

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **General-`X` `ExtR 7`** for `sessSpqrExtCode` (`64 ≤ w ≤ N`). -/
theorem sessSpqrExtCode_extR_gen {N : ℕ} (hw64 : 64 ≤ w) (hwN : w ≤ N)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    {X : (o : (atomicPureOps ℓ Pt).Op) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ}
    (hBnd : TblBnd extraTbl X 7 4225 N (compOpW ℓ Pt)) :
    ExtR 7 (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) :=
  sumInl_extR (sumInl_extR (sumInl_extR (sumInl_extR
    (withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
      (compMFTbl_orElse_bnd hw64 hwN extraTbl hBnd) le_rfl))))

/-- **General-`X` `ExtL C_L`** for `sessSpqrExtCode` (`64 ≤ w ≤ N`, `4225 ≤ C_L`). -/
theorem sessSpqrExtCode_extL_gen {N C_L : ℕ} (hw64 : 64 ≤ w) (hwN : w ≤ N) (hC : 4225 ≤ C_L)
    (extraTbl : InlineTbl (atomicPureOps ℓ Pt))
    {X : (o : (atomicPureOps ℓ Pt).Op) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ}
    (hBnd : TblBnd extraTbl X 7 4225 N (compOpW ℓ Pt)) :
    ExtL C_L (sessSpqrExtCode C K Dh encPt encT decT lam w extraTbl) :=
  sumInl_extL (sumInl_extL (sumInl_extL (sumInl_extL
    (withInlineE_extL _ _ (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
      (compMFTbl_orElse_bnd hw64 hwN extraTbl hBnd) hC))))

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] in
/-- `TblBnd` for the production `atomicSpqrStateSplitTbl` at the `7 / 4225 / compOpW` shape. -/
theorem atomicSpqrStateSplitTbl_bnd {N : ℕ} (hw64 : 64 ≤ w) (hwN : w ≤ N) :
    TblBnd (atomicSpqrStateSplitTbl ℓ Pt w)
      (fun o v => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o v)
      7 4225 N (compOpW ℓ Pt) :=
  (atomicSpqrStateSplitTbl_bnd0 ℓ Pt w hw64 hwN (compSz ℓ Pt w) (fun _ => le_rfl)).mono
    (fun _ _ => le_rfl) le_rfl (by decide : 4221 ≤ 4225) (fun _ => Nat.zero_le _)

/-- **Concrete `ExtR 7`** for the production `sessSpqrExtCode … (atomicSpqrStateSplitTbl ℓ Pt w)`. -/
theorem sessSpqrSplit_extR (hw64 : 64 ≤ w) :
    ExtR 7 (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sessSpqrExtCode_extR_gen C K Dh encPt encT decT lam hw64 le_rfl _
    (atomicSpqrStateSplitTbl_bnd hw64 le_rfl)

/-- **Concrete `ExtL C_L`** (`4225 ≤ C_L`) for the production split-table `sessSpqrExtCode`. -/
theorem sessSpqrSplit_extL {C_L : ℕ} (hw64 : 64 ≤ w) (hC : 4225 ≤ C_L) :
    ExtL C_L (sessSpqrExtCode C K Dh encPt encT decT lam w (atomicSpqrStateSplitTbl ℓ Pt w)) :=
  sessSpqrExtCode_extL_gen C K Dh encPt encT decT lam hw64 le_rfl hC _
    (atomicSpqrStateSplitTbl_bnd hw64 le_rfl)

end Computational.Proofs.WordRAM.Session.SessSpqrSplitExtCaps
