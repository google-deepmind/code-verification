/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkLeakUSim  -- proof-setup: allow-public-import spkPureRestQueryCode and spkLeakUCap appear in exported caps
public import Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs  -- proof-setup: allow-public-import PrimW and QueryW/QueryL appear in exported caps
import Computational.Proofs.WordRAM.Native.PqQuerySer
import Computational.Proofs.WordRAM.Compile.PqQueryCodes

/-!
# `QueryW` / `QueryL` caps for `spkPureRestQueryCode` (`spkLeakRedU` `_static`, #22)

**Not trusted.** Proof-side only.

`QueryW N` and `QueryL C_L` (`4225 ≤ C_L`) for
`SpkLeakUSim.spkPureRestQueryCode … w hw0 cap`: the only non-trivial tag is the
`.inl (.inr (.inr ()))` `PtPrfG Pt` challenger tag (a `codeQueryN` with the
`extractPtPrfChalSer … [true]` serializer, `pqLenGuardBlk cap`, and the `BV256` `sLayPtDesCode`);
every other tag has `gQ = []`, `lQ = 0`, `rQ = 1`.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec)
open CryptoVerification.E2E.RAM (PtPrfG)
open ReductionDsl (BV256 PtT extractPtPrfBaseIface)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessIface)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles (PrimW)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryL QueryW)
open Computational.Proofs.WordRAM.Compile.Phase (regX)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (sp_pqLenGuardBlk)
open Computational.Proofs.WordRAM.Native.PqQuerySer (primW_codeQueryN sp_nwSerCode)
open Computational.Proofs.WordRAM.Native.SerI (nwSerCode_length)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf sLayPtDesCode_length)
open Computational.Proofs.WordRAM.Native.SessQuerySer (extractPtPrfChalSer regQ_ge13)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (flatSerLen navLen navStepsLen
  prefixedFlatSer_len_eq sLayPtDesLen_eq sLayPtPlainLen sp_prefixedFlatSer sp_sLayPtDesCode)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withBaseSmp)
open Computational.Proofs.WordRAM.Session.SpkLeakUSim (spkLeakUCap spkPureRestQueryCode)

namespace Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [DecidableEq Pt] [Zero Pt] in
/-- `SmallP N` for the `extractPtPrfChalSer` challenger domain serializer. -/
theorem sp_extractPtPrfChalSer' {N : ℕ} (pre : List Bool) (o : ℕ)
    (ho : o + (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).len ≤ N) :
    SmallP N ((extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 pre).code o) := by
  dsimp only [extractPtPrfChalSer] at ho ⊢
  exact sp_prefixedFlatSer regQ_ge13 pre (PtT (ℓ := ℓ) (Pt := Pt)) rfl o ho

/-- Off the challenger tag, `spkPureRestQueryCode` has the empty generator. -/
theorem spkPureRestQueryCode_gQ_ne (hw0 : 0 < w) (cap : ℕ)
    (g : (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt))).Tag)
    (hg : g ≠ .inl (.inr (.inr ()))) :
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap).gQ g = fun _ _ _ => [] := by
  dsimp only [spkPureRestQueryCode]
  split
  · exact absurd rfl hg
  · rfl

/-- Off the challenger tag, `spkPureRestQueryCode` has `lQ = 0`. -/
theorem spkPureRestQueryCode_lQ_ne (hw0 : 0 < w) (cap : ℕ)
    (g : (sessIface ℓ Pt (PtPrfG Pt) C K Dh encPt encT decT lam
      (withBaseSmp (extractPtPrfBaseIface ℓ Pt))).Tag)
    (hg : g ≠ .inl (.inr (.inr ()))) :
    (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap).lQ g = 0 := by
  dsimp only [spkPureRestQueryCode]
  split
  · exact absurd rfl hg
  · rfl

/-- **`QueryW N`** for `spkPureRestQueryCode … cap` (`cap ≤ N`). -/
theorem spkPureRestQueryCode_queryW_of_le {N cap : ℕ} (hw0 : 0 < w) (hwN : w ≤ N)
    (h512 : 512 ≤ N) (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : cap ≤ N) :
    QueryW N (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) where
  primW g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      exact primW_codeQueryN
        (fun o ho => ⟨nwSerCode_length _ regX o,
          sp_nwSerCode _ regX o (by omega) hwN ho
            (sp_extractPtPrfChalSer' [true] (o + 5) (by omega))⟩)
        (fun _ ho => sp_pqLenGuardBlk hcap ho)
        (fun o ho => ⟨sLayPtDesCode_length w hw0 (BV256 (ℓ := ℓ) (Pt := Pt)) trivial o,
          sp_sLayPtDesCode hw0 hwN h512 hPtN hℓN (BV256 (ℓ := ℓ) (Pt := Pt)) trivial o ho⟩)
    · rw [spkPureRestQueryCode_gQ_ne hw0 cap g hg, spkPureRestQueryCode_lQ_ne hw0 cap g hg]
      exact fun _ _ _ _ _ _ => ⟨rfl, trivial⟩

/-- **`QueryW N`** for `spkPureRestQueryCode … spkLeakUCap`. -/
theorem spkPureRestQueryCode_queryW {N : ℕ} (hw0 : 0 < w) (hwN : w ≤ N) (h512 : 512 ≤ N)
    (hPtN : ptBitsOf Pt ≤ N) (hℓN : 8 * ℓ ≤ N) (hcap : spkLeakUCap ≤ N) :
    QueryW N (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap) :=
  spkPureRestQueryCode_queryW_of_le hw0 hwN h512 hPtN hℓN hcap

/-- **`QueryL C_L`** (`4225 ≤ C_L`) for `spkPureRestQueryCode … cap` (any `cap`). -/
theorem spkPureRestQueryCode_queryL_of {C_L cap : ℕ} (hC : 4225 ≤ C_L) (hw0 : 0 < w) :
    QueryL C_L (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 cap) where
  len_le g := by
    by_cases hg : g = .inl (.inr (.inr ()))
    · subst hg
      have hdom : (extractPtPrfChalSer (ℓ := ℓ) (Pt := Pt) w regQ_ge13 [true]).len =
          12 * ([true] : List Bool).length + flatSerLen (PtT (ℓ := ℓ) (Pt := Pt)) [] :=
        prefixedFlatSer_len_eq regQ_ge13 [true] (PtT (ℓ := ℓ) (Pt := Pt)) rfl
      dsimp only [spkPureRestQueryCode]
      erw [sLayPtDesLen_eq, hdom]
      exact le_trans (Nat.le_of_ble_eq_true rfl) hC
    · rw [spkPureRestQueryCode_lQ_ne hw0 cap g hg]
      omega

/-- **`QueryL C_L`** (`4225 ≤ C_L`) for `spkPureRestQueryCode … spkLeakUCap`. -/
theorem spkPureRestQueryCode_queryL {C_L : ℕ} (hC : 4225 ≤ C_L) (hw0 : 0 < w) :
    QueryL C_L (spkPureRestQueryCode ℓ Pt C K Dh encPt encT decT lam w hw0 spkLeakUCap) :=
  spkPureRestQueryCode_queryL_of hC hw0

end Computational.Proofs.WordRAM.Session.SpkLeakUQueryCaps
