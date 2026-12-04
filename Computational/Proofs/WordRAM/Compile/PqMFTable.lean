/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordOps2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineScalarOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineCheckShortCt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBvXor  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineLitBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqDynSites  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineFinVal  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBeConvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeySerOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesAppend  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesLt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineDeconvOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineFixedLitOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBv512Lit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineVarintOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWordConvExtra  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePlainOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWrapWhisper  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMFTable  -- proof-setup: allow-public-import

/-!
# The PQXDH macro-free op table (`PqMFTable`)

Untrusted, proofs-only. The assembled inline table for the PQXDH ops (`ℓ = 0`, `Pt = Empty`) and
the macro-free expression code `pqEMF w := inlineE (pqMFTbl w)` (loop templates plus table
entries, no `.macro` instruction at all). Current entries: blob equality (`atomicBlobEqTbl`), the
L1b word table (`atomicL1bTbl`: copy family, byte-string length, scalar `OfNat`/conversions,
scalar equalities). The literal, `finVal` and bit-stream tables are appended with
`InlineTbl.orElse` as they land; each comes with its `TblBnd`, and the facts below extend by
`TblBnd.orElse`.

* `pqEMF_extOKOn`: `ExtOKOn (pqMFTbl w).Covers w M sEnc B (pqEMF w)` for **every** macro table
  `M` (in particular `RAMMacros.none`);
* `pqMFTbl_bnd`: time `≤ 1377·cost + 1377·pqSz` (the existing PQ size-cost charge, so `PqDynSites`
  and the dynX budgets carry over verbatim), window `+7`, length `+48`, `≤ 16` wide bits;
* `pqEMF_opTableOKSize`, `pqEMF_extR` (`ExtR 7`, as `pqEMin_extR`).
-/

public section

namespace Computational.Proofs.WordRAM.Compile.PqMFTable

open _root_.MainSecurity (RAMMacros)
open _root_.ReductionDsl (Sig Ops AtomicPureOp pqAtomicSig pqAtomicOps atomicPureOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl withInlineE)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (atomicBlobEqTbl atomicBlobEqTbl_OK
  blobEqTbl blobEqTbl_OK blobEqOp inlineE inlineE_extOKOn)
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicL1bTbl atomicL1bTbl_OK
  atomicL1bTbl_cases atomicL1bTbl_x_le atomicL1bTbl_req_le atomicL1bTbl_len_le
  atomicScalarTbl_genW atomicScalarEqTbl_genW)
open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl_genW)
open Computational.Proofs.WordRAM.Compile.InlineScalarOps (atomicScalarWordTbl
  atomicScalarWordTbl_OK atomicScalarWordTbl_bnd atomicScalarWordTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineCheckShortCt (atomicCheckShortCtTbl
  atomicCheckShortCtTbl_OK atomicCheckShortCtTbl_bnd16 atomicCheckShortCtTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineBvXor (atomicBvXorTbl atomicBvXorTbl_OK
  atomicBvXorTbl_bnd16 atomicBvXorTbl_covers_bv128Xor)
open Computational.Proofs.WordRAM.Compile.InlineTblBnd (TblBnd orElse_some
  withInlineE_opTableOKSize_covers withInlineE_extR withInlineE_extL withInlineE_extWOp)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (genW_mono_L)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz pqEMin_opTableOKSize)
open Computational.Proofs.WordRAM.Compile.PqMinEq (pqEMin)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (withBlobEqE withBlobEqE_opX_some
  genW_blobEq atomicPureBlobEq?)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_OK
  atomicLitTbl_tblBnd litL atomicLitTbl_tblBnd_K litWK)
open Computational.Proofs.WordRAM.Compile.InlineFinVal (atomicFinValTbl atomicFinValTbl_OK
  atomicFinValTbl_bnd atomicFinValTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl atomicConvTbl_OK
  atomicConvTbl_bnd)
open Computational.Proofs.WordRAM.Compile.InlineBeConvOps (atomicBeConvTbl atomicBeConvTbl_OK
  atomicBeConvTbl_bnd16 atomicBeConvTbl_covers_u32BeBytes)
open Computational.Proofs.WordRAM.Compile.InlineKeySerOps (atomicKeySerTbl atomicKeySerTbl_OK
  atomicKeySerTbl_bnd atomicKeySerTbl_covers_idKeySerialize atomicKeySerTbl_covers_pkSerialize)
open Computational.Proofs.WordRAM.Compile.InlineKeyDeserOps (atomicKeyDeserTbl
  atomicKeyDeserTbl_OK atomicKeyDeserTbl_bnd84 atomicKeyDeserTbl_covers_pkDeserialize)
open Computational.Proofs.WordRAM.Compile.InlineBytesOps (atomicBytesTbl atomicBytesTbl_OK
  atomicBytesTbl_bnd capK genW_cons genW_drop genW_cat genW_takeN genW_take)
open Computational.Proofs.WordRAM.Compile.InlineBytesAppend (atomicBytesAppendTbl
  atomicBytesAppendTbl_OK atomicBytesAppendTbl_bnd
  atomicBytesAppendTbl_covers_bytesAppend8 atomicBytesAppendTbl_covers_bytesAppend16)
open Computational.Proofs.WordRAM.Compile.InlineBytesLt (atomicBytesLtTbl atomicBytesLtTbl_OK
  atomicBytesLtTbl_bnd atomicBytesLtTbl_covers)
open Computational.Proofs.WordRAM.Compile.InlineDeconvOps (atomicDeconvTbl atomicDeconvTbl_OK
  atomicDeconvTbl_bnd atomicDeconvTbl_covers_bytesToBv128 atomicDeconvTbl_covers_bytesToBv256
  atomicDeconvTbl_covers_pbytesToBv256 atomicDeconvTbl_covers_idKeyOfPbytes
  atomicDeconvTbl_covers_pkOfPbytes)
open Computational.Proofs.WordRAM.Compile.InlineFixedLitOps (atomicFixedLitTbl
  atomicFixedLitTbl_OK atomicFixedLitTbl_bnd atomicFixedLitTbl_bnd_cost
  atomicFixedLitTbl_covers_pu32Lit atomicFixedLitTbl_covers_u8Lit atomicFixedLitTbl_covers_u32Lit
  atomicFixedLitTbl_covers_u64Lit atomicFixedLitTbl_covers_bv128Lit
  atomicFixedLitTbl_covers_bv256Lit)
open Computational.Proofs.WordRAM.Compile.InlineBv512Lit (atomicBv512LitTbl atomicBv512LitTbl_OK
  atomicBv512LitTbl_bnd1540 atomicBv512LitTbl_bnd_cost atomicBv512LitTbl_covers_bv512Lit)
open Computational.Proofs.WordRAM.Compile.InlineVarintOps (atomicVarintTbl atomicVarintTbl_OK
  atomicVarintTbl_bnd atomicVarintTbl_covers_pbVarint)
open Computational.Proofs.WordRAM.Compile.InlineWordConvExtra (atomicWordConvExtraTbl
  atomicWordConvExtraTbl_OK atomicWordConvExtraTbl_bnd
  atomicWordConvExtraTbl_covers_u64LeBytes atomicWordConvExtraTbl_covers_bytesToU64Le)
open Computational.Proofs.WordRAM.Compile.InlineSplitWhisperOps (atomicSplitWhisperTbl
  atomicSplitWhisperTbl_OK atomicSplitWhisperTbl_bnd22
  atomicSplitWhisperTbl_covers_splitWhisperWire)
open Computational.Proofs.WordRAM.Compile.InlinePlainOps (atomicPlainTbl atomicPlainTbl_OK
  atomicPlainTbl_bnd77 atomicPlainTbl_covers_plainDefault atomicPlainTbl_covers_plainToBytes
  atomicPlainTbl_covers_fitPlain atomicPlainTbl_covers_bytesToPlain)
open Computational.Proofs.WordRAM.Compile.InlineWrapWhisper (atomicWrapWhisperTbl
  atomicWrapWhisperTbl_OK atomicWrapWhisperTbl_bnd atomicWrapWhisperTbl_covers_wrapWhisperWire)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compBlobEqTbl compBlobEqTbl_bnd
  atomicL1bTbl_tblBnd compSz tblBnd_mono_isSome orElse_covers_iff loopBase_extR'
  BaseCovers baseMFOpB baseMFOpB_covers)

/-- Literal-length cap of the PQXDH literal entries (uniform with the session tables: party-address literals have length 36). -/
abbrev pqLitK : Nat := 36

/-- Blob equality (`pbytesEq`, `bytesEq`, `pkEq`, `idKeyEq`, `finEq`, `plainEq`), then the L1b word
table, then one-word scalars and `checkShortCiphertext`. -/
@[expose] def pqMFTbl0 (w : Nat) : InlineTbl pqAtomicOps :=
  ((compBlobEqTbl 0 Empty w).orElse (atomicL1bTbl 0 Empty w)).orElse
    ((atomicScalarWordTbl 0 Empty w).orElse
      ((atomicCheckShortCtTbl 0 Empty).orElse (atomicBvXorTbl 0 Empty w)))

/-- Byte-string literals (`≤ pqLitK`) and fixed-width scalar/bitvec literals. -/
@[expose] def pqLitAllTbl (w : Nat) : InlineTbl pqAtomicOps :=
  (atomicLitTbl 0 Empty w pqLitK).orElse
    ((atomicFixedLitTbl 0 Empty w).orElse (atomicBv512LitTbl 0 Empty w))

/-- The loop-template entries: `finVal`, the `bv ↔ bytes` conversions, the byte-string
cons/take/drop/cat/append/`<` tables, and `pbVarint`. -/
@[expose] def pqMFTblX (w : Nat) : InlineTbl pqAtomicOps :=
  ((atomicFinValTbl 0 Empty w).orElse
    ((atomicConvTbl 0 Empty w).orElse
      ((atomicBeConvTbl 0 Empty w).orElse
        ((atomicKeySerTbl 0 Empty w).orElse
          ((atomicKeyDeserTbl 0 Empty w).orElse
            ((atomicSplitWhisperTbl 0 Empty w).orElse
              ((atomicPlainTbl 0 Empty w).orElse (atomicWrapWhisperTbl 0 Empty w)))))))).orElse
    ((atomicBytesTbl 0 Empty w).orElse
      ((atomicBytesLtTbl 0 Empty w).orElse
        ((atomicDeconvTbl 0 Empty w).orElse
          ((atomicVarintTbl 0 Empty w).orElse
            ((atomicWordConvExtraTbl 0 Empty w).orElse (atomicBytesAppendTbl 0 Empty w))))))

/-- **PQXDH inline table** (`pqMFTbl0`, then `pqLitAllTbl`, then `pqMFTblX`). -/
@[expose] def pqMFTbl (w : Nat) : InlineTbl pqAtomicOps :=
  ((pqMFTbl0 w).orElse (pqLitAllTbl w)).orElse (pqMFTblX w)

/-- **Macro-free PQXDH expression code.** -/
@[expose] def pqEMF (w : Nat) : ExtCode pqAtomicOps := inlineE (pqMFTbl w)

theorem pqMFTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (pqMFTbl w).OK w (@sEnc pqAtomicSig _) B :=
  InlineTbl.orElse_OK
    (InlineTbl.orElse_OK
      (InlineTbl.orElse_OK
        (InlineTbl.orElse_OK (blobEqTbl_OK w B _) (atomicL1bTbl_OK 0 Empty w B hw))
        (InlineTbl.orElse_OK (atomicScalarWordTbl_OK 0 Empty w B hw)
          (InlineTbl.orElse_OK (atomicCheckShortCtTbl_OK 0 Empty w B hw)
            (atomicBvXorTbl_OK 0 Empty w B hw))))
      (InlineTbl.orElse_OK (atomicLitTbl_OK 0 Empty w pqLitK B (by omega))
        (InlineTbl.orElse_OK (atomicFixedLitTbl_OK 0 Empty w B (by omega))
          (atomicBv512LitTbl_OK 0 Empty w B hw))))
    (InlineTbl.orElse_OK
      (InlineTbl.orElse_OK (atomicFinValTbl_OK 0 Empty w B (by omega))
        (InlineTbl.orElse_OK (atomicConvTbl_OK 0 Empty w B (by omega))
          (InlineTbl.orElse_OK (atomicBeConvTbl_OK 0 Empty w B hw)
            (InlineTbl.orElse_OK (atomicKeySerTbl_OK 0 Empty w B (by omega))
              (InlineTbl.orElse_OK (atomicKeyDeserTbl_OK 0 Empty w B (by omega))
                (InlineTbl.orElse_OK (atomicSplitWhisperTbl_OK 0 Empty w B (by omega))
                  (InlineTbl.orElse_OK (atomicPlainTbl_OK 0 Empty w B (by omega))
                    (atomicWrapWhisperTbl_OK 0 Empty w B (by omega)))))))))
      (InlineTbl.orElse_OK (atomicBytesTbl_OK 0 Empty w B (by omega))
        (InlineTbl.orElse_OK (atomicBytesLtTbl_OK 0 Empty w B (by omega))
          (InlineTbl.orElse_OK (atomicDeconvTbl_OK 0 Empty w B (by omega))
            (InlineTbl.orElse_OK (atomicVarintTbl_OK 0 Empty w B (by omega))
              (InlineTbl.orElse_OK (atomicWordConvExtraTbl_OK 0 Empty w B (by omega))
                (atomicBytesAppendTbl_OK 0 Empty w B (by omega))))))))

/-- **Macro-free correctness** on the covered ops, under any macro table. -/
theorem pqEMF_extOKOn (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (pqMFTbl w).Covers w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  inlineE_extOKOn (pqMFTbl w) hB (pqMFTbl_OK w B hw)

/-- Static bounds of `pqMFTbl0`: the existing PQ size-cost charge, window `+7`, length `+48`,
`≤ 16` wide bits. -/
theorem pqMFTbl0_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl0 w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 48 N
      (fun _ => 16) :=
  TblBnd.orElse
    (TblBnd.orElse
      ((compBlobEqTbl_bnd 0 Empty w hw hN hwN).mono
        (fun o v => by cases o <;> exact Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        (fun _ => Nat.zero_le 16))
      (atomicL1bTbl_tblBnd 0 Empty w hw hN hwN (pqSz w)))
    (TblBnd.orElse
      (atomicScalarWordTbl_bnd 0 Empty w hN (pqSz w))
      (TblBnd.orElse
        (atomicCheckShortCtTbl_bnd16 0 Empty hN (pqSz w))
        ((atomicBvXorTbl_bnd16 0 Empty w hN (pqSz w)).mono
          (fun o _ => by cases o <;> exact Nat.le_refl _) (Nat.le_refl _) (by decide)
          (fun _ => Nat.le_refl _))))

theorem pqSz_bytes_ge (w : Nat) : ∀ o v, (atomicBytesTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicBytesTbl] at h

theorem pqSz_varint_ge (w : Nat) : ∀ o v, (atomicVarintTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicVarintTbl] at h

theorem pqSz_append_ge (w : Nat) : ∀ o v, (atomicBytesAppendTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicBytesAppendTbl] at h

theorem pqSz_plain_ge (w : Nat) : ∀ o v, (atomicPlainTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicPlainTbl] at h

theorem pqSz_wrapWhisper_ge (w : Nat) : ∀ o v, (atomicWrapWhisperTbl 0 Empty w o).isSome = true →
    pqAtomicOps.ioW o v ≤ pqSz w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicWrapWhisperTbl] at h

theorem bits_capK_le_w {w k : Nat} (hw : 1 ≤ w) : _root_.ReductionDsl.bits (capK w k) ≤ w := by
  apply bits_le_of_lt_two_pow hw; unfold capK
  have := Nat.one_le_pow w 2 (by decide); have := Nat.min_le_right k (2 ^ w - 1); omega

theorem atomicBytesTbl_bnd_386 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (atomicBytesTbl 0 Empty w)
      (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 87 N (fun _ => 386) := by
  have hb0 := atomicBytesTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_bytes_ge w)
  refine ⟨hb0.x_le, hb0.req_le, hb0.len_le, fun o io h ga la ra La hA => ?_⟩
  cases o <;> simp only [atomicBytesTbl, reduceCtorEq, Option.some.injEq] at h <;> subst h
  all_goals first
    | exact genW_mono_L (genW_cons hN hwN _ ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_drop hN hwN ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_cat hN hwN ga la ra La hA) (by omega)
    | exact genW_mono_L (genW_takeN hN hwN ga la ra La hA) (by omega)
    | (rename_i n k
       have hbk : _root_.ReductionDsl.bits (capK w (k : Nat)) ≤ 192 := (bits_capK_le_w (by omega)).trans hw192
       exact genW_mono_L (genW_take hN hwN _ ga la ra La hA)
         (by show La + (2 * _root_.ReductionDsl.bits (capK w (k : Nat)) + 2) ≤ 386 + La; omega))

/-- Shared `TblBnd` builder for `pqMFTbl`, unifying `pqMFTbl_bnd`, `pqMFTbl_bnd_K`, and `pqMFTbl_bnd_1954`. -/
theorem pqMFTbl_bnd_gen (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (W : AtomicPureOp → Nat) (h88 : ∀ o, 88 ≤ W o)
    (hLit : TblBnd (pqLitAllTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hPlain : TblBnd (atomicPlainTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hWrap : TblBnd (atomicWrapWhisperTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W)
    (hBytes : TblBnd (atomicBytesTbl 0 Empty w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N W := by
  let m {t : InlineTbl pqAtomicOps} {L0 : Nat} {W0 : AtomicPureOp → Nat}
      (h : TblBnd t (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 L0 N W0)
      (hL : L0 ≤ 94) (hW : ∀ o, W0 o ≤ W o) :=
    h.mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) hL hW
  exact TblBnd.orElse
    (TblBnd.orElse (m (pqMFTbl0_bnd w hw hN hwN) (by decide) (fun o => by have := h88 o; omega)) hLit)
    (TblBnd.orElse
      (TblBnd.orElse (m (atomicFinValTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ _ => Nat.le_refl _)) (by decide) (fun _ => Nat.zero_le _))
      (TblBnd.orElse (m (atomicConvTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicBeConvTbl_bnd16 0 Empty w hN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicKeySerTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicKeyDeserTbl_bnd84 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicSplitWhisperTbl_bnd22 0 Empty w hN hwN (pqSz w) (fun _ => Nat.le_refl _)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse hPlain hWrap)))))))
      (TblBnd.orElse hBytes
      (TblBnd.orElse (m (atomicBytesLtTbl_bnd 0 Empty w hN hwN (pqSz w) (fun _ _ _ => Nat.le_refl _)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicDeconvTbl_bnd 0 Empty w (by omega) hN hwN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicVarintTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_varint_ge w)) (by decide) (fun o => by have := h88 o; omega))
      (TblBnd.orElse (m (atomicWordConvExtraTbl_bnd 0 Empty w hw hN hwN (pqSz w)) (by decide) (fun o => by have := h88 o; omega))
        (m (atomicBytesAppendTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_append_ge w)) (Nat.le_refl _) (fun o => by have := h88 o; omega))))))))

private theorem pqLitAllTbl_bnd_1954 (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) :
    TblBnd (pqLitAllTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N (fun _ => 1954) :=
  TblBnd.orElse
    ((atomicLitTbl_tblBnd_K 0 Empty w pqLitK hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by decide))
    (TblBnd.orElse
      ((atomicFixedLitTbl_bnd 0 Empty w hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by decide))
      ((atomicBv512LitTbl_bnd1540 0 Empty w hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by decide)))

/-- **Static bounds of `pqMFTbl`**: the existing PQ size-cost charge, window `+7`, length `+94`,
`≤ 88 + 770·cost` wide bits. -/
theorem pqMFTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => 88 + 770 * pqAtomicOps.cost o) :=
  pqMFTbl_bnd_gen w hw hN hwN _ (fun _ => by omega)
    (TblBnd.orElse ((atomicLitTbl_tblBnd 0 Empty w pqLitK hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show 62 * pqAtomicOps.cost _ ≤ _; omega))
      (TblBnd.orElse ((atomicFixedLitTbl_bnd_cost 0 Empty w hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_add_left _ _))
        ((atomicBv512LitTbl_bnd_cost 0 Empty w hw hN (pqSz w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_add_left _ _))))
    ((atomicPlainTbl_bnd77 0 Empty w (by omega) hN hwN (pqSz w) (pqSz_plain_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show 88 + 2 * pqAtomicOps.cost _ ≤ _; omega))
    ((atomicWrapWhisperTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_wrapWhisper_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show pqAtomicOps.cost _ ≤ _; omega))
    ((atomicBytesTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_bytes_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show 24 + 2 * pqAtomicOps.cost _ ≤ _; omega))

/-- **Op time of `pqEMF`** on the covered ops: the existing `(1377, 1377, pqSz)` charge. -/
theorem pqEMF_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (pqEMF w).opX (pqMFTbl w).Covers 1377 1377 (pqSz w) :=
  withInlineE_opTableOKSize_covers _ _ (pqMFTbl_bnd w hw (N := w) (by omega) (Nat.le_refl w))

/-- Windows of the loop base: as `pqE`'s loop fields; its `.op` placeholder adds nothing. -/
theorem loopBase_extR : ExtR 7 (loopBase pqAtomicOps) := loopBase_extR' 0 Empty

/-- **Windows of `pqEMF`** (`ExtR 7`, as `pqEMin_extR`). -/
theorem pqEMF_extR (w : Nat) (hw : 64 ≤ w) : ExtR 7 (pqEMF w) :=
  withInlineE_extR _ _ loopBase_extR (pqMFTbl_bnd w hw (N := w) (by omega) (Nat.le_refl w))
    (Nat.le_refl 7)

/-- **Lengths of `pqEMF`** (`ExtL C` for every `98 ≤ C`; the table adds `≤ 94`, fitting `τ ≥ 2` where `C ≤ 117`). -/
theorem pqEMF_extL (w : Nat) (hw : 64 ≤ w) {C : Nat} (hC : 98 ≤ C) : ExtL C (pqEMF w) :=
  withInlineE_extL _ _ (loopBase_extL pqAtomicOps (by omega))
    (pqMFTbl_bnd w hw (N := w) (by omega) (Nat.le_refl w)) (by omega)

/-- Static bounds of `pqMFTbl` with the cost-light wide-bit charge `1954 + 2·cost` (`litWK pqLitK = 1954`). -/
theorem pqMFTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun o => 1954 + 2 * pqAtomicOps.cost o) :=
  pqMFTbl_bnd_gen w hw hN hwN _ (fun _ => by omega)
    ((pqLitAllTbl_bnd_1954 w hw hN).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (fun _ => Nat.le_add_right _ _))
    ((atomicPlainTbl_bnd77 0 Empty w (by omega) hN hwN (pqSz w) (pqSz_plain_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show 88 + 2 * pqAtomicOps.cost _ ≤ _; omega))
    ((atomicWrapWhisperTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_wrapWhisper_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show pqAtomicOps.cost _ ≤ _; omega))
    ((atomicBytesTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_bytes_ge w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by show 24 + 2 * pqAtomicOps.cost _ ≤ _; omega))

/-- Static bounds of `pqMFTbl` with constant `1954` wide bits (`64 ≤ w ≤ 192`). -/
theorem pqMFTbl_bnd_1954 (w : Nat) (hw : 64 ≤ w) (hw192 : w ≤ 192) {N : Nat}
    (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (pqMFTbl w) (fun o v => 1377 * pqAtomicOps.cost o + 1377 * pqSz w o v) 7 94 N
      (fun _ => 1954) :=
  pqMFTbl_bnd_gen w hw hN hwN _ (fun _ => by decide)
    (pqLitAllTbl_bnd_1954 w hw hN)
    (tblBnd_mono_isSome (atomicPlainTbl_bnd77 0 Empty w (by omega) hN hwN (pqSz w) (pqSz_plain_ge w))
      (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide)
      (fun o hs => by cases o <;> first | decide | simp [atomicPlainTbl] at hs))
    (tblBnd_mono_isSome (atomicWrapWhisperTbl_bnd 0 Empty w hN hwN (pqSz w) (pqSz_wrapWhisper_ge w))
      (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide)
      (fun o hs => by cases o <;> first | decide | simp [atomicWrapWhisperTbl] at hs))
    ((atomicBytesTbl_bnd_386 w hw hw192 hN hwN).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by decide))

/-- **Wide bits of `pqEMF`, cost-light form** (`ExtWOp N (fun o => 1954 + 2 * pqAtomicOps.cost o)`; `1954 ≤ 15873`, the
two-stage `Wop` cap). -/
theorem pqEMF_extWOp_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fun o => 1954 + 2 * pqAtomicOps.cost o) (pqEMF w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp pqAtomicOps hN _) (pqMFTbl_bnd_K w hw hN hwN)
    (fun _ => Nat.le_refl _)

/-! ## The covered-op filter -/

/-- **Ops covered by `pqMFTbl`** (decidable, `w`-independent): blob/scalar equalities, the copy
family and byte-string lengths, scalar `OfNat`/conversions, and literals of length `≤ pqLitK`. -/
@[expose] def pqMFOpB : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq => true
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _ => true
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32 => true
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8 => true
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq | .bv128Xor => true
  | .pbytesLit _ v => decide (v.length ≤ pqLitK)
  | .bytesLit _ v => decide (v.length ≤ pqLitK)
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _ => true
  | .finVal _ => true
  | .pbVarint => true
  | .u64LeBytes | .bytesToU64Le | .u32BeBytes => true
  | .pbytesCons _ _ | .bytesCons _ _ | .pbytesTakeK _ _ | .bytesTakeK _ _ | .pbytesTake _
  | .bytesTake _ | .pbytesDrop _ | .bytesDrop _ | .pbytesCat _ _ | .bytesCat _ _ => true
  | .bytesAppend8 | .bytesAppend16 => true
  | .bytesLtOp _ _ => true
  | .bv128ToBytes16 | .bv256ToBytes32 | .bv512ToBytes64 | .bv256ToPbytes32 | .bv512ToPbytes64 => true
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes
  | .idKeySerialize | .pkSerialize | .pkDeserialize | .checkShortCiphertext
  | .splitWhisperWire | .plainDefault | .plainToBytes | .fitPlain | .bytesToPlain
  | .wrapWhisperWire => true
  | _ => false

/-- **`pqMFOpB` is sound for `pqMFTbl`** at every `64 ≤ w`. -/
theorem pqMFOpB_covers (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (h : pqMFOpB o = true) :
    (pqMFTbl w).Covers o := by
  have hb : baseMFOpB pqLitK o = true := by cases o <;> exact h
  have hbc := baseMFOpB_covers 0 Empty w pqLitK hw (by decide) o hb
  simp only [BaseCovers] at hbc
  rcases hbc with h1 | h2 | h3 | h4
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inl h1)))
  · exact InlineTbl.orElse_covers (Or.inl (InlineTbl.orElse_covers (Or.inr h2)))
  · exact InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inl h3)))
  · exact InlineTbl.orElse_covers (Or.inr (InlineTbl.orElse_covers (Or.inr h4)))

/-- **Macro-free correctness on `pqMFOpB`** (the form consumed with `compOpsB pqMFOpB prog`). -/
theorem pqEMF_extOKOn_opB (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => pqMFOpB o = true) w M (@sEnc pqAtomicSig _) B (pqEMF w) :=
  have h := pqEMF_extOKOn w B hw hB M
  { findB_ok := h.findB_ok
    anyB_ok := h.anyB_ok
    mapB_ok := h.mapB_ok
    foldrB_ok := h.foldrB_ok
    op_ok := fun o a ga la ra Xa hP ha => h.op_ok o a ga la ra Xa (pqMFOpB_covers w hw o hP) ha }

end Computational.Proofs.WordRAM.Compile.PqMFTable
