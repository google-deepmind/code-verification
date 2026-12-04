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
public import Computational.Proofs.WordRAM.Compile.InlineWrapPreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineWireInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineParsePreKey  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlinePartneredInner  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslBitCodecProofs  -- proof-setup: allow-public-import

/-!
# The generic macro-free op table (`CompMFTable`)

Untrusted, proofs-only. The `ℓ`/`Pt`-generic counterpart of `PqMFTable`, for the Composition
`atomicFamily` programs (which are quantified over every plaintext length `ℓ` and group carrier
`Pt`). `compEMF ℓ Pt w := inlineE (compMFTbl ℓ Pt w)` contains no `.macro` instruction, so its
correctness (`compEMF_extOKOn`, `compEMF_extOKOn_opB`) holds under **every** macro table `M`, in
particular `RAMMacros.none`.

Entries (`InlineTbl.orElse`, first match wins):
* blob equality: `pbytesEq`, `bytesEq`, and the 32-byte key equalities `pkEq`, `idKeyEq`
  (`compBlobEq?`, length-first `codeBlobEq`);
* the L1b word table (copy family, byte-string lengths, scalar `OfNat`/conversions, scalar
  equalities);
* byte-string literals of length `≤ compLitK = 36`;
* `finVal`, and the `bv → bytes` conversions.

Bounds (`compMFTbl_bnd`): time `≤ 1377·cost + 1377·compSz` (`compSz` is `pqSz` made generic),
window `+7`, length `+87` (so `ExtL C` for `91 ≤ C`), wide bits `88 + 62·cost`
(cost-light form: `1954 + 2·cost`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompMFTable

open _root_.MainSecurity (RAMMacros BitCodec)
open _root_.ReductionDsl (Sig Ops AtomicPureOp atomicSig atomicPureOps)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.InlineOps (InlineOp InlineTbl)
open Computational.Proofs.WordRAM.Compile.InlineBlobEq (blobEqTbl blobEqOp blobEqTbl_OK
  blobEqTbl_covers inlineE inlineE_extOKOn)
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
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (ExtL GenW)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExtWOp genW_mono_L)
open Computational.Proofs.WordRAM.Compile.LoopBaseW (loopBase_extL loopBase_extWOp)
open Computational.Proofs.WordRAM.Compile.DynSites (OpTableOKSize)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (ExtR)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (BlobEqSpec genW_blobEq
  atomicPureBlobEq? encode_eq_iff_of_lawful beq_eq_decide_encode blobEqExtra blobEqExtra_le_min
  blobEqExtra_pbytes_le blobEqExtra_bytes_le)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.LoopBaseExt (loopBase)
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl atomicLitTbl_OK
  atomicLitTbl_tblBnd atomicLitTbl_tblBnd_K)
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
  atomicBytesTbl_bnd)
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
open Computational.Proofs.WordRAM.Compile.InlineWrapPreKey (atomicWrapPreKeyTbl
  atomicWrapPreKeyTbl_OK atomicWrapPreKeyTbl_bnd atomicWrapPreKeyTbl_covers_wrapPreKeyWire)
open Computational.Proofs.WordRAM.Compile.InlineSpqrAssemble (atomicSpqrAssembleTbl
  atomicSpqrAssembleTbl_OK atomicSpqrAssembleTbl_bnd
  atomicSpqrAssembleTbl_covers_spqrAssembleMsg)
open Computational.Proofs.WordRAM.Compile.InlineSpqrPreamble (atomicSpqrPreambleTbl
  atomicSpqrPreambleTbl_OK atomicSpqrPreambleTbl_bnd0
  atomicSpqrPreambleTbl_covers_spqrParsePreamble)
open Computational.Proofs.WordRAM.Compile.InlineGhostStateSplit (atomicGhostStateFullTbl
  atomicGhostStateFullTbl_OK atomicGhostStateFullTbl_bnd0
  atomicGhostStateFullTbl_covers_ghostStateJoin atomicGhostStateFullTbl_covers_ghostStateSplit)
open Computational.Proofs.WordRAM.Compile.InlineWireInner (atomicWireInnerTbl
  atomicWireInnerTbl_OK atomicWireInnerTbl_bnd
  atomicWireInnerTbl_covers_wireInnerBytes)
open Computational.Proofs.WordRAM.Compile.InlineParsePreKey (atomicParsePreKeyTbl
  atomicParsePreKeyTbl_OK atomicParsePreKeyTbl_bnd
  atomicParsePreKeyTbl_covers_parsePreKeyWire)
open Computational.Proofs.WordRAM.Compile.InlinePartneredInner (atomicPartneredInnerTbl
  atomicPartneredInnerTbl_OK atomicPartneredInnerTbl_bnd
  atomicPartneredInnerTbl_covers_partneredInnerBytes)
open Computational.Proofs.WordRAM.Compile.InlineSpqrStateJoin (atomicSpqrStateJoinTbl
  atomicSpqrStateJoinTbl_OK atomicSpqrStateJoinTbl_bnd
  atomicSpqrStateJoinTbl_covers_spqrStateJoin)
open Computational.Proofs.WordRAM.Compile.InlineSignalMsgParse (atomicSignalMsgParseTbl
  atomicSignalMsgParseTbl_OK atomicSignalMsgParseTbl_bnd
  atomicSignalMsgParseTbl_covers_signalMsgParse atomicSignalMsgParseTbl_covers_isValidSignalWire)

theorem tblBnd_mono_some {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X X' : (o : O.Op) → (O.dom o).denote → Nat} {R R' L L' N : Nat} {W W' : O.Op → Nat}
    (h : TblBnd t X R L N W) (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L')
    (hW : ∀ o io, t o = some io → W o ≤ W' o) : TblBnd t X' R' L' N W' where
  x_le o io hio v := (h.x_le o io hio v).trans (hX o v)
  req_le o io hio ra := (h.req_le o io hio ra).trans (by omega)
  len_le o io hio la := (h.len_le o io hio la).trans (by omega)
  genW o io hio ga la ra La hA :=
    genW_mono_L (h.genW o io hio ga la ra La hA) (Nat.add_le_add_right (hW o io hio) La)

theorem tblBnd_mono_isSome {S : Sig} {O : Ops S} {t : InlineTbl O}
    {X X' : (o : O.Op) → (O.dom o).denote → Nat} {R R' L L' N : Nat} {W W' : O.Op → Nat}
    (h : TblBnd t X R L N W) (hX : ∀ o v, X o v ≤ X' o v) (hR : R ≤ R') (hL : L ≤ L')
    (hW : ∀ o, (t o).isSome = true → W o ≤ W' o) : TblBnd t X' R' L' N W' :=
  tblBnd_mono_some h hX hR hL (fun o io hio => hW o (by rw [hio]; rfl))

theorem orElse_covers_iff {S : Sig} {O : Ops S} {t1 t2 : InlineTbl O} {o : O.Op} :
    (t1.orElse t2).Covers o ↔ t1.Covers o ∨ t2.Covers o := by
  simp only [InlineTbl.Covers, InlineTbl.orElse]; cases t1 o <;> simp

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

/-- Literal-length cap (`serializedPartyAddresses` in `atomicFamily` has length `76 ≤ 128`;
`litL 128 = 86 ≤ 87`). -/
abbrev compLitK : Nat := 128

/-- Blob-equality specs: `atomicPureBlobEq?` (`pbytesEq`, `bytesEq`), the 32-byte key
equalities `pkEq` and `idKeyEq`, and `finEq n`. -/
@[expose] def compBlobEq? :
    (o : AtomicPureOp) → Option (BlobEqSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) o)
  | .pkEq => some
      { b₁ := .pk
        b₂ := .pk
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y =>
          beq_eq_decide_encode Computational.Proofs.WordRAM.DslBitCodecProofs.lawfulBitCodec_publicKey
            x y }
  | .idKeyEq => some
      { b₁ := .idKey
        b₂ := .idKey
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y =>
          beq_eq_decide_encode
            Computational.Proofs.WordRAM.DslBitCodecProofs.lawfulBitCodec_identityKey x y }
  | .finEq n => some
      { b₁ := .fin n
        b₂ := .fin n
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y =>
          beq_eq_decide_encode
            (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_fin n) x y }
  | .plainEq => some
      { b₁ := .plain
        b₂ := .plain
        hdom := rfl
        hcod := rfl
        eval_eq := fun x y =>
          decide_eq_decide.mpr
            (encode_eq_iff_of_lawful
              (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_vector ℓ
                (Computational.Proofs.MainSecurity.BitCodecProofs.lawfulBitCodec_bitVec 8))
              x y).symm }
  | o => atomicPureBlobEq? ℓ Pt o

/-- The blob-equality table. -/
@[expose] def compBlobEqTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  blobEqTbl w (compBlobEq? ℓ Pt)

/-- Blob equality, then the L1b word table, then one-word scalars and `checkShortCiphertext`. -/
@[expose] def compMFTbl0 (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  ((compBlobEqTbl ℓ Pt w).orElse (atomicL1bTbl ℓ Pt w)).orElse
    ((atomicScalarWordTbl ℓ Pt w).orElse
      ((atomicCheckShortCtTbl ℓ Pt).orElse (atomicBvXorTbl ℓ Pt w)))

/-- Byte-string literals (`≤ compLitK`) and fixed-width scalar/bitvec literals. -/
@[expose] def compLitAllTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicLitTbl ℓ Pt w compLitK).orElse
    ((atomicFixedLitTbl ℓ Pt w).orElse (atomicBv512LitTbl ℓ Pt w))

/-- PreKey / wire-inner / SPQR / SignalMessage inline entries (`wireInnerBytes`, `parsePreKeyWire`, `partneredInnerBytes`, `spqrStateJoin`, `signalMsgParse`, `isValidSignalWire`). -/
@[expose] def compPreKeyTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  (atomicWireInnerTbl ℓ Pt w).orElse
    ((atomicParsePreKeyTbl ℓ Pt w).orElse
      ((atomicPartneredInnerTbl ℓ Pt w).orElse
        ((atomicSpqrStateJoinTbl ℓ Pt w).orElse (atomicSignalMsgParseTbl ℓ Pt w))))

/-- The loop-template entries: `finVal`, the `bv ↔ bytes` conversions, the byte-string
cons/take/drop/cat/append/`<` tables, and `pbVarint`. -/
@[expose] def compMFTblX (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  ((atomicFinValTbl ℓ Pt w).orElse
    ((atomicConvTbl ℓ Pt w).orElse
      ((atomicBeConvTbl ℓ Pt w).orElse
        ((atomicKeySerTbl ℓ Pt w).orElse
          ((atomicKeyDeserTbl ℓ Pt w).orElse
            ((atomicSplitWhisperTbl ℓ Pt w).orElse
              ((atomicPlainTbl ℓ Pt w).orElse
                ((atomicWrapWhisperTbl ℓ Pt w).orElse
                  ((atomicSpqrAssembleTbl ℓ Pt w).orElse
                    ((atomicSpqrPreambleTbl ℓ Pt w).orElse
                      ((atomicWrapPreKeyTbl ℓ Pt w).orElse
                        ((atomicGhostStateFullTbl ℓ Pt w).orElse
                          (compPreKeyTbl ℓ Pt w))))))))))))).orElse
    ((atomicBytesTbl ℓ Pt w).orElse
      ((atomicBytesLtTbl ℓ Pt w).orElse
        ((atomicDeconvTbl ℓ Pt w).orElse
          ((atomicVarintTbl ℓ Pt w).orElse
            ((atomicWordConvExtraTbl ℓ Pt w).orElse (atomicBytesAppendTbl ℓ Pt w))))))

/-- **Generic inline table** (`compMFTbl0`, then `compLitAllTbl`, then `compMFTblX`). -/
@[expose] def compMFTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt) :=
  ((compMFTbl0 ℓ Pt w).orElse (compLitAllTbl ℓ Pt w)).orElse (compMFTblX ℓ Pt w)

/-- **Macro-free generic expression code.** -/
@[expose] def compEMF (w : Nat) : ExtCode (atomicPureOps ℓ Pt) := inlineE (compMFTbl ℓ Pt w)

theorem compPreKeyTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (compPreKeyTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK (atomicWireInnerTbl_OK ℓ Pt w B hw)
    (InlineTbl.orElse_OK (atomicParsePreKeyTbl_OK ℓ Pt w B hw)
      (InlineTbl.orElse_OK (atomicPartneredInnerTbl_OK ℓ Pt w B hw)
        (InlineTbl.orElse_OK (atomicSpqrStateJoinTbl_OK ℓ Pt w B hw)
          (atomicSignalMsgParseTbl_OK ℓ Pt w B hw))))

theorem compMFTbl_OK (w B : Nat) (hw : 64 ≤ w) :
    (compMFTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  InlineTbl.orElse_OK
    (InlineTbl.orElse_OK
      (InlineTbl.orElse_OK
        (InlineTbl.orElse_OK (blobEqTbl_OK w B _) (atomicL1bTbl_OK ℓ Pt w B hw))
        (InlineTbl.orElse_OK (atomicScalarWordTbl_OK ℓ Pt w B hw)
          (InlineTbl.orElse_OK (atomicCheckShortCtTbl_OK ℓ Pt w B hw)
            (atomicBvXorTbl_OK ℓ Pt w B hw))))
      (InlineTbl.orElse_OK (atomicLitTbl_OK ℓ Pt w compLitK B (by omega))
        (InlineTbl.orElse_OK (atomicFixedLitTbl_OK ℓ Pt w B (by omega))
          (atomicBv512LitTbl_OK ℓ Pt w B hw))))
    (InlineTbl.orElse_OK
      (InlineTbl.orElse_OK (atomicFinValTbl_OK ℓ Pt w B (by omega))
        (InlineTbl.orElse_OK (atomicConvTbl_OK ℓ Pt w B (by omega))
          (InlineTbl.orElse_OK (atomicBeConvTbl_OK ℓ Pt w B hw)
            (InlineTbl.orElse_OK (atomicKeySerTbl_OK ℓ Pt w B (by omega))
              (InlineTbl.orElse_OK (atomicKeyDeserTbl_OK ℓ Pt w B (by omega))
                (InlineTbl.orElse_OK (atomicSplitWhisperTbl_OK ℓ Pt w B (by omega))
                  (InlineTbl.orElse_OK (atomicPlainTbl_OK ℓ Pt w B (by omega))
                    (InlineTbl.orElse_OK (atomicWrapWhisperTbl_OK ℓ Pt w B (by omega))
                      (InlineTbl.orElse_OK (atomicSpqrAssembleTbl_OK ℓ Pt w B hw)
                        (InlineTbl.orElse_OK (atomicSpqrPreambleTbl_OK ℓ Pt w B hw)
                          (InlineTbl.orElse_OK (atomicWrapPreKeyTbl_OK ℓ Pt w B hw)
                            (InlineTbl.orElse_OK (atomicGhostStateFullTbl_OK ℓ Pt w B hw)
                              (compPreKeyTbl_OK ℓ Pt w B hw)))))))))))))
      (InlineTbl.orElse_OK (atomicBytesTbl_OK ℓ Pt w B (by omega))
        (InlineTbl.orElse_OK (atomicBytesLtTbl_OK ℓ Pt w B (by omega))
          (InlineTbl.orElse_OK (atomicDeconvTbl_OK ℓ Pt w B (by omega))
            (InlineTbl.orElse_OK (atomicVarintTbl_OK ℓ Pt w B (by omega))
              (InlineTbl.orElse_OK (atomicWordConvExtraTbl_OK ℓ Pt w B (by omega))
                (atomicBytesAppendTbl_OK ℓ Pt w B (by omega))))))))

/-- **Macro-free correctness** on the covered ops, under any macro table. -/
theorem compEMF_extOKOn (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (compMFTbl ℓ Pt w).Covers w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  inlineE_extOKOn (compMFTbl ℓ Pt w) hB (compMFTbl_OK ℓ Pt w B hw)

/-! ## Static bounds -/

/-- The size charge (`pqSz` made generic): blob equalities pay `min length / w + 1`, every other
op its honest I/O size. -/
@[expose] def compSz (w : Nat) : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat
  | .bytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | .pbytesEq _ _, (x, y) => min (List.length x) (List.length y) / w + 1
  | o, x => (atomicPureOps ℓ Pt).ioW o x

theorem encode_publicKey_length (k : CryptoGames.LibsignalSession.PublicKey) : (BitCodec.encode k).length = 256 := by
  obtain ⟨⟨l, hl⟩⟩ := k
  change (List.flatMap BitCodec.encode l).length = 256
  rw [List.length_flatMap]
  have : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun b => by simp [BitCodec.encode]
  simp only [this, List.map_const', List.sum_replicate, hl, smul_eq_mul]

omit [BitCodec Pt] in
theorem encode_plain_length (x : List.Vector (BitVec 8) ℓ) : (BitCodec.encode x).length = 8 * ℓ := by
  obtain ⟨l, hl⟩ := x
  change (List.flatMap BitCodec.encode l).length = 8 * ℓ
  rw [List.length_flatMap]
  have : ∀ b : BitVec 8, (BitCodec.encode b).length = 8 := fun b => by simp [BitCodec.encode]
  simp only [this, List.map_const', List.sum_replicate, hl, smul_eq_mul]
  omega

omit [BitCodec Pt] in
theorem blobEqExtra_plainEq (w : Nat) (hw : 64 ≤ w) (x y : List.Vector (BitVec 8) ℓ) :
    blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤
      1377 * (atomicPureOps ℓ Pt).cost AtomicPureOp.plainEq +
        1377 * compSz ℓ Pt w AtomicPureOp.plainEq (x, y) := by
  rw [encode_plain_length ℓ, encode_plain_length ℓ]
  have h := blobEqExtra_le_min w (8 * ℓ) (8 * ℓ)
  have hdiv : (8 * ℓ) / w ≤ (8 * ℓ) / 64 := Nat.div_le_div_left hw (by norm_num)
  have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.plainEq = ℓ / 32 + 2 := rfl
  simp only [Nat.min_self] at h
  rw [hc]
  omega

theorem blobEqExtra_256 (w : Nat) (hw : 64 ≤ w) : blobEqExtra w 256 256 ≤ 87 := by
  have h := blobEqExtra_le_min w 256 256
  have : 256 / w ≤ 4 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]; omega
  simp only [Nat.min_self] at h
  omega

omit [BitCodec Pt] in
theorem blobEqExtra_finEq (w n : Nat) (hw : 64 ≤ w) (x y : Fin n) :
    blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤
      1377 * (atomicPureOps ℓ Pt).cost (AtomicPureOp.finEq n) +
        1377 * compSz ℓ Pt w (AtomicPureOp.finEq n) (x, y) := by
  have hmin := blobEqExtra_le_min w (BitCodec.encode x).length (BitCodec.encode y).length
  have h1 : min (BitCodec.encode x).length (BitCodec.encode y).length / w ≤
      (BitCodec.encode x).length / 64 :=
    (Nat.div_le_div_right (Nat.min_le_left _ _)).trans (Nat.div_le_div_left hw (by norm_num))
  have h2 : (BitCodec.encode x).length ≤ 2 * _root_.ReductionDsl.bits x.val + 2 :=
    Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le x.val
  have hc : (atomicPureOps ℓ Pt).cost (AtomicPureOp.finEq n) = 2 := rfl
  have hs : compSz ℓ Pt w (AtomicPureOp.finEq n) (x, y) =
      (1 + (_root_.ReductionDsl.bits x.val / 256 + 1) +
        (_root_.ReductionDsl.bits y.val / 256 + 1)) + 1 := rfl
  rw [hc, hs]
  generalize (BitCodec.encode x).length = L at hmin h1 h2
  generalize _root_.ReductionDsl.bits x.val = B at h2 ⊢
  omega

/-- Static bounds of the blob-equality table (zero wide bits, length `+48`). -/
theorem compBlobEqTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compBlobEqTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 48 N
      (fun _ => 0) where
  x_le o io hio v := by
    simp only [compBlobEqTbl, blobEqTbl] at hio
    cases o <;>
      simp only [compBlobEq?, atomicPureBlobEq?, Option.map_some, Option.map_none,
        Option.some.injEq, reduceCtorEq] at hio <;> subst hio
    · obtain ⟨x, y⟩ := v
      have h := blobEqExtra_pbytes_le w x y
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      simp only [compSz]
      omega
    · obtain ⟨x, y⟩ := v
      have h := blobEqExtra_bytes_le w x y
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      simp only [compSz]
      omega
    · obtain ⟨x, y⟩ := v
      exact blobEqExtra_finEq ℓ Pt w _ hw x y
    · obtain ⟨x, y⟩ := v
      show blobEqExtra w (BitCodec.encode x.publicKey).length
        (BitCodec.encode y.publicKey).length ≤ _
      rw [encode_publicKey_length, encode_publicKey_length]
      have := blobEqExtra_256 w hw
      have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.idKeyEq = 2 := rfl
      omega
    · obtain ⟨x, y⟩ := v
      show blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length ≤ _
      rw [encode_publicKey_length, encode_publicKey_length]
      have := blobEqExtra_256 w hw
      have hc : (atomicPureOps ℓ Pt).cost AtomicPureOp.pkEq = 2 := rfl
      omega
    · obtain ⟨x, y⟩ := v
      exact blobEqExtra_plainEq ℓ Pt w hw x y
  req_le o io hio ra := by
    simp only [compBlobEqTbl, blobEqTbl] at hio
    obtain ⟨sp, -, rfl⟩ := Option.map_eq_some_iff.mp hio
    show Computational.Proofs.WordRAM.Compile.MacroExt.opReq ra ≤ _
    simp only [Computational.Proofs.WordRAM.Compile.MacroExt.opReq]; omega
  len_le o io hio la := by
    simp only [compBlobEqTbl, blobEqTbl] at hio
    obtain ⟨sp, -, rfl⟩ := Option.map_eq_some_iff.mp hio
    exact Nat.le_refl _
  genW o io hio ga la ra La hA := by
    simp only [compBlobEqTbl, blobEqTbl] at hio
    obtain ⟨sp, -, rfl⟩ := Option.map_eq_some_iff.mp hio
    exact genW_mono_L (genW_blobEq hN hwN ga la ra La hA) (by omega)

/-- Static bounds of the L1b word table (`≤ 16` wide bits, length `+48`), any size charge. -/
theorem atomicL1bTbl_tblBnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat) :
    TblBnd (atomicL1bTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 48 N (fun _ => 16) where
  x_le o io h v := atomicL1bTbl_x_le ℓ Pt w hw o io h v (s o v)
  req_le o io h ra := atomicL1bTbl_req_le ℓ Pt w hw o io h ra
  len_le o io h la := atomicL1bTbl_len_le ℓ Pt w hw o io h la
  genW o io h ga la ra La hA := by
    rcases atomicL1bTbl_cases ℓ Pt w o io h with h | h | h
    · exact genW_mono_L (atomicWordTbl_genW ℓ Pt w hN o io h ga la ra La hA) (by omega)
    · exact genW_mono_L (atomicScalarTbl_genW ℓ Pt hN o io h ga la ra La hA) (by omega)
    · exact genW_mono_L (atomicScalarEqTbl_genW ℓ Pt w hN hwN o io h ga la ra La hA) (by omega)

theorem compSz_bytes_ge (w : Nat) : ∀ o v, (atomicBytesTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicBytesTbl] at h

theorem compSz_varint_ge (w : Nat) : ∀ o v, (atomicVarintTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicVarintTbl] at h

theorem compSz_append_ge (w : Nat) : ∀ o v, (atomicBytesAppendTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicBytesAppendTbl] at h

omit [BitCodec Pt] in
theorem compSz_plain_ge (w : Nat) : ∀ o v, (atomicPlainTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicPlainTbl] at h

theorem compSz_wrapWhisper_ge (w : Nat) : ∀ o v, (atomicWrapWhisperTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicWrapWhisperTbl] at h

omit [BitCodec Pt] in
theorem compSz_wrapPreKey_ge (w : Nat) : ∀ o v, (atomicWrapPreKeyTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := fun o _ h => by
  cases o <;> first | exact Nat.le_refl _ | simp [atomicWrapPreKeyTbl] at h

/-- Static bounds of `compMFTbl0` (`≤ 16` wide bits, length `+48`). -/
theorem compMFTbl0_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl0 ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 48 N
      (fun _ => 16) :=
  TblBnd.orElse
    (TblBnd.orElse
      ((compBlobEqTbl_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => Nat.le_refl _)
        (Nat.le_refl _) (Nat.le_refl _) (fun _ => Nat.zero_le 16))
      (atomicL1bTbl_tblBnd ℓ Pt w hw hN hwN (compSz ℓ Pt w)))
    (TblBnd.orElse
      (atomicScalarWordTbl_bnd ℓ Pt w hN (compSz ℓ Pt w))
      (TblBnd.orElse
        (atomicCheckShortCtTbl_bnd16 ℓ Pt hN (compSz ℓ Pt w))
        ((atomicBvXorTbl_bnd16 ℓ Pt w hN (compSz ℓ Pt w)).mono
          (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_refl _))))

omit [BitCodec Pt] in
private theorem cost_pos (o : AtomicPureOp) : 1 ≤ (atomicPureOps ℓ Pt).cost o := by
  cases o <;> simp only [_root_.ReductionDsl.AtomicPureOp.cost] <;>
    first | omega | (have := ‹PNat›.pos; omega)

omit [BitCodec Pt] in
/-- `compSz` dominates `ioW` on `spqrStateJoin`. -/
theorem compSz_spqrJoin_ge (w : Nat) : ∀ o v, (atomicSpqrStateJoinTbl ℓ Pt w o).isSome = true →
    (atomicPureOps ℓ Pt).ioW o v ≤ compSz ℓ Pt w o v := by
  intro o v h
  cases o <;> first | exact Nat.le_refl _ | simp [atomicSpqrStateJoinTbl] at h

omit [BitCodec Pt] in
private theorem compPreKeyTbl_bnd_gen (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (W : AtomicPureOp → Nat)
    (hWI : ∀ o, 800 ≤ W o)
    (hPPK : ∀ o io, atomicParsePreKeyTbl ℓ Pt w o = some io → 1000 ≤ W o)
    (hPIB : ∀ o io, atomicPartneredInnerTbl ℓ Pt w o = some io → 1000 ≤ W o)
    (hSJ : ∀ o, 40 ≤ W o) :
    TblBnd (compPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N W :=
  TblBnd.orElse
    ((atomicWireInnerTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _)).mono
      (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) hWI)
    (TblBnd.orElse
      (tblBnd_mono_some (atomicParsePreKeyTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _))
        (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) hPPK)
      (TblBnd.orElse
        (tblBnd_mono_some (atomicPartneredInnerTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _))
          (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) hPIB)
        (TblBnd.orElse
          ((atomicSpqrStateJoinTbl_bnd ℓ Pt w hw hN hwN (compSz ℓ Pt w) (compSz_spqrJoin_ge ℓ Pt w)).mono
            (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) hSJ)
          ((atomicSignalMsgParseTbl_bnd ℓ Pt w hw hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _)
              (fun _ => Nat.le_refl _)).mono
            (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.zero_le _)))))

omit [BitCodec Pt] in
theorem compPreKeyTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N
      (fun o => 88 + 770 * (atomicPureOps ℓ Pt).cost o) :=
  compPreKeyTbl_bnd_gen ℓ Pt w hw hN hwN _ (fun o => by have := cost_pos ℓ Pt o; omega)
    (fun o _ ho => by cases o <;> simp [atomicParsePreKeyTbl] at ho; have : (atomicPureOps ℓ Pt).cost .parsePreKeyWire = 96 := rfl; omega)
    (fun o _ ho => by cases o <;> simp [atomicPartneredInnerTbl] at ho; have : (atomicPureOps ℓ Pt).cost .partneredInnerBytes = 128 := rfl; omega)
    (fun _ => by omega)

omit [BitCodec Pt] in
theorem compPreKeyTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N
      (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  compPreKeyTbl_bnd_gen ℓ Pt w hw hN hwN _ (fun _ => by omega) (fun _ _ _ => by omega) (fun _ _ _ => by omega) (fun _ => by omega)

private theorem compMFTblX_bnd_gen (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (W : AtomicPureOp → Nat) (h88 : ∀ o, 88 + 2 * (atomicPureOps ℓ Pt).cost o ≤ W o)
    (hPK : TblBnd (compPreKeyTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N W) :
    TblBnd (compMFTblX ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N W := by
  let m {t : InlineTbl (atomicPureOps ℓ Pt)} {L0 : Nat} {W0 : AtomicPureOp → Nat}
      (h : TblBnd t (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 L0 N W0)
      (hL : L0 ≤ 4221) (hW : ∀ o, W0 o ≤ W o) :=
    h.mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) hL hW
  exact TblBnd.orElse
    (TblBnd.orElse (m (atomicFinValTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ _ => Nat.le_refl _)) (by decide) (fun _ => Nat.zero_le _))
    (TblBnd.orElse (m (atomicConvTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicBeConvTbl_bnd16 ℓ Pt w hN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicKeySerTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicKeyDeserTbl_bnd84 ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicSplitWhisperTbl_bnd22 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicPlainTbl_bnd77 ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w) (compSz_plain_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicWrapWhisperTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_wrapWhisper_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicSpqrAssembleTbl_bnd ℓ Pt w hw hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicSpqrPreambleTbl_bnd0 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _)) (by decide) (fun _ => Nat.zero_le _))
    (TblBnd.orElse (m (atomicWrapPreKeyTbl_bnd ℓ Pt w hw hN hwN (compSz ℓ Pt w) (compSz_wrapPreKey_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicGhostStateFullTbl_bnd0 ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ => Nat.le_refl _) (fun _ => Nat.le_refl _)) (by decide) (fun _ => Nat.zero_le _))
      hPK))))))))))))
    (TblBnd.orElse (m (atomicBytesTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_bytes_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicBytesLtTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (fun _ _ _ => Nat.le_refl _)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicDeconvTbl_bnd ℓ Pt w (by omega) hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicVarintTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_varint_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
    (TblBnd.orElse (m (atomicWordConvExtraTbl_bnd ℓ Pt w hw hN hwN (compSz ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega))
      (m (atomicBytesAppendTbl_bnd ℓ Pt w hN hwN (compSz ℓ Pt w) (compSz_append_ge ℓ Pt w)) (by decide) (fun o => by have := h88 o; omega)))))))

/-- **Static bounds of `compMFTbl`**: time `1377·cost + 1377·compSz`, window `+7`, length `+4221`,
wide bits `88 + 770·cost`. -/
theorem compMFTbl_bnd (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N
      (fun o => 88 + 770 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    (TblBnd.orElse
      ((compMFTbl0_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by omega))
      (TblBnd.orElse ((atomicLitTbl_tblBnd ℓ Pt w compLitK hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by omega))
      (TblBnd.orElse ((atomicFixedLitTbl_bnd_cost ℓ Pt w hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_add_left _ _))
        ((atomicBv512LitTbl_bnd_cost ℓ Pt w hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_add_left _ _)))))
    (compMFTblX_bnd_gen ℓ Pt w hw hN hwN _ (fun _ => by omega) (compPreKeyTbl_bnd ℓ Pt w hw hN hwN))

/-- Static bounds of `compMFTbl` with the wide-bit charge `6922 + 2·cost` (`litWK 128 = 6922`). -/
theorem compMFTbl_bnd_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    TblBnd (compMFTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * compSz ℓ Pt w o v) 7 4221 N
      (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) :=
  TblBnd.orElse
    (TblBnd.orElse
      ((compMFTbl0_bnd ℓ Pt w hw hN hwN).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => by omega))
      (TblBnd.orElse ((atomicLitTbl_tblBnd_K ℓ Pt w compLitK hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _)))
      (TblBnd.orElse ((atomicFixedLitTbl_bnd ℓ Pt w hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _)))
        ((atomicBv512LitTbl_bnd1540 ℓ Pt w hw hN (compSz ℓ Pt w)).mono (fun _ _ => Nat.le_refl _) (Nat.le_refl _) (by decide) (fun _ => Nat.le_trans (by decide) (Nat.le_add_right _ _))))))
    (compMFTblX_bnd_gen ℓ Pt w hw hN hwN _ (fun _ => by omega) (compPreKeyTbl_bnd_K ℓ Pt w hw hN hwN))

/-- **Op time of `compEMF`** on the covered ops: the `(1377, 1377, compSz)` charge. -/
theorem compEMF_opTableOKSize (w : Nat) (hw : 64 ≤ w) :
    OpTableOKSize (compEMF ℓ Pt w).opX (compMFTbl ℓ Pt w).Covers 1377 1377 (compSz ℓ Pt w) :=
  withInlineE_opTableOKSize_covers _ _ (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) (Nat.le_refl w))

omit [BitCodec Pt] in
/-- Windows of the loop base (its `.op` placeholder adds nothing). -/
theorem loopBase_extR' : ExtR 7 (loopBase (atomicPureOps ℓ Pt)) where
  findB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  anyB _ ra rb := by show max 5 (max (ra + 1) (rb + 4)) ≤ _; omega
  mapB _ ra rb := by show max 5 (max ra (rb + 4)) ≤ _; omega
  foldrB _ ra rb rc := by show max 5 (max rb (max (ra + 1) (rc + 4))) ≤ _; omega
  op _ ra := by show ra ≤ _; omega

/-- **Windows of `compEMF`** (`ExtR 7`). -/
theorem compEMF_extR (w : Nat) (hw : 64 ≤ w) : ExtR 7 (compEMF ℓ Pt w) :=
  withInlineE_extR _ _ (loopBase_extR' ℓ Pt)
    (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) (Nat.le_refl w)) (Nat.le_refl 7)

/-- **Lengths of `compEMF`** (`ExtL C` for every `4225 ≤ C`; the table adds `≤ 4221`). -/
theorem compEMF_extL (w : Nat) (hw : 64 ≤ w) {C : Nat} (hC : 4225 ≤ C) : ExtL C (compEMF ℓ Pt w) :=
  withInlineE_extL _ _ (loopBase_extL (atomicPureOps ℓ Pt) (by omega))
    (compMFTbl_bnd ℓ Pt w hw (N := w) (by omega) (Nat.le_refl w)) (by omega)

/-- The `.op` wide-bit charge of `compEMF`. -/
@[expose] def compOpW (o : AtomicPureOp) : Nat := 88 + 770 * (atomicPureOps ℓ Pt).cost o

/-- **Wide bits of `compEMF`** (`ExtWOp N compOpW`, `15 ≤ N`, `w ≤ N`). -/
theorem compEMF_extWOp (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (compOpW ℓ Pt) (compEMF ℓ Pt w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp (atomicPureOps ℓ Pt) hN _) (compMFTbl_bnd ℓ Pt w hw hN hwN)
    (fun _ => Nat.le_refl _)

/-- **Wide bits of `compEMF`, cost-light form** (`ExtWOp N (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o)`). -/
theorem compEMF_extWOp_K (w : Nat) (hw : 64 ≤ w) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) :
    ExtWOp N (fun o => 6922 + 2 * (atomicPureOps ℓ Pt).cost o) (compEMF ℓ Pt w) :=
  withInlineE_extWOp _ _ (loopBase_extWOp (atomicPureOps ℓ Pt) hN _)
    (compMFTbl_bnd_K ℓ Pt w hw hN hwN) (fun _ => Nat.le_refl _)

/-! ## The covered-op filter -/

/-- **Ops covered by `compMFTbl`** (decidable, `w`/`ℓ`/`Pt`-independent). -/
@[expose] def compMFOpB : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq => true
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _ => true
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32 => true
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8 => true
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq | .bv128Xor => true
  | .pbytesLit _ v => decide (v.length ≤ compLitK)
  | .bytesLit _ v => decide (v.length ≤ compLitK)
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
  | .wrapWhisperWire | .wrapPreKeyWire | .wireInnerBytes | .parsePreKeyWire | .partneredInnerBytes
  | .signalMsgParse | .isValidSignalWire
  | .spqrAssembleMsg | .spqrParsePreamble | .spqrStateJoin | .ghostStateJoin | .ghostStateSplit => true
  | _ => false

/-- Shared base-table coverage disjunction (identical to `PqMFTable.pqMFTbl` at `ℓ = 0, Pt = Empty, K = 36`
and embedded inside `compMFTbl` at `K = compLitK`). -/
@[expose] def BaseCovers (w K : Nat) (o : AtomicPureOp) : Prop :=
  (compMFTbl0 ℓ Pt w).Covers o ∨
  ((atomicLitTbl ℓ Pt w K).orElse ((atomicFixedLitTbl ℓ Pt w).orElse (atomicBv512LitTbl ℓ Pt w))).Covers o ∨
  ((atomicFinValTbl ℓ Pt w).orElse ((atomicConvTbl ℓ Pt w).orElse ((atomicBeConvTbl ℓ Pt w).orElse
    ((atomicKeySerTbl ℓ Pt w).orElse ((atomicKeyDeserTbl ℓ Pt w).orElse
      ((atomicSplitWhisperTbl ℓ Pt w).orElse ((atomicPlainTbl ℓ Pt w).orElse
        (atomicWrapWhisperTbl ℓ Pt w)))))))).Covers o ∨
  ((atomicBytesTbl ℓ Pt w).orElse ((atomicBytesLtTbl ℓ Pt w).orElse
    ((atomicDeconvTbl ℓ Pt w).orElse ((atomicVarintTbl ℓ Pt w).orElse
      ((atomicWordConvExtraTbl ℓ Pt w).orElse (atomicBytesAppendTbl ℓ Pt w)))))).Covers o

/-- Decidable filter for the ops shared by `compMFTbl` and `PqMFTable.pqMFTbl` with literal cap `K`. -/
@[expose] def baseMFOpB (K : Nat) : AtomicPureOp → Bool
  | .pbytesEq _ _ | .bytesEq _ _ | .pkEq | .idKeyEq | .finEq _ | .plainEq
  | .pbytesWiden _ _ | .bytesWiden _ _ | .pbytesToBytes _ | .bytesToPbytes _
  | .pbytesLen _ | .bytesLen _
  | .pu32OfNat | .u8OfNat | .u32OfNat | .u64OfNat | .pu32ToU32 | .u32ToPu32
  | .pu32ToNat | .u8ToNat | .u8Lt | .u32ToNat | .u32Lt | .u32Add | .u32Sub
  | .u64ToNat | .u64Lt | .u64Add | .u64Sub | .u64Trunc8
  | .pu32Eq | .u8Eq | .u32Eq | .u64Eq | .bv128Eq | .bv256Eq | .bv128Xor
  | .pu32Lit _ | .u8Lit _ | .u32Lit _ | .u64Lit _ | .bv128Lit _ | .bv256Lit _ | .bv512Lit _
  | .finVal _ | .pbVarint | .u64LeBytes | .bytesToU64Le | .u32BeBytes
  | .pbytesCons _ _ | .bytesCons _ _ | .pbytesTakeK _ _ | .bytesTakeK _ _ | .pbytesTake _
  | .bytesTake _ | .pbytesDrop _ | .bytesDrop _ | .pbytesCat _ _ | .bytesCat _ _
  | .bytesAppend8 | .bytesAppend16 | .bytesLtOp _ _
  | .bv128ToBytes16 | .bv256ToBytes32 | .bv512ToBytes64 | .bv256ToPbytes32 | .bv512ToPbytes64
  | .bytesToBv128 | .bytesToBv256 | .pbytesToBv256 | .idKeyOfPbytes | .pkOfPbytes
  | .idKeySerialize | .pkSerialize | .pkDeserialize | .checkShortCiphertext
  | .splitWhisperWire | .plainDefault | .plainToBytes | .fitPlain | .bytesToPlain
  | .wrapWhisperWire => true
  | .pbytesLit _ v | .bytesLit _ v => decide (v.length ≤ K)
  | _ => false

open Computational.Proofs.WordRAM.Compile.InlineWordOps (atomicWordTbl
  atomicWordTbl_covers_pbytesWiden atomicWordTbl_covers_bytesWiden
  atomicWordTbl_covers_pbytesToBytes atomicWordTbl_covers_bytesToPbytes
  atomicWordTbl_covers_pbytesLen atomicWordTbl_covers_bytesLen) in
open Computational.Proofs.WordRAM.Compile.InlineWordOps2 (atomicScalarTbl atomicScalarEqTbl
  atomicScalarTbl_covers atomicScalarEqTbl_covers) in
open Computational.Proofs.WordRAM.Compile.InlineLitOps (atomicLitTbl_covers_bytesLit
  atomicLitTbl_covers_pbytesLit) in
open Computational.Proofs.WordRAM.Compile.InlineConvOps (atomicConvTbl_covers_bv128ToBytes16
  atomicConvTbl_covers_bv256ToBytes32 atomicConvTbl_covers_bv512ToBytes64
  atomicConvTbl_covers_bv256ToPbytes32 atomicConvTbl_covers_bv512ToPbytes64) in
theorem baseMFOpB_covers (w K : Nat) (hw : 64 ≤ w) (hK : K ≤ 128)
    (o : AtomicPureOp) (h : baseMFOpB K o = true) :
    BaseCovers ℓ Pt w K o := by
  simp only [BaseCovers, compMFTbl0, atomicL1bTbl, orElse_covers_iff]
  cases o <;> simp only [baseMFOpB, Bool.false_eq_true, decide_eq_true_eq] at h
  case pbytesEq | bytesEq | pkEq | idKeyEq | finEq | plainEq =>
    exact Or.inl (Or.inl (Or.inl (blobEqTbl_covers w _ rfl)))
  case pu32OfNat | u8OfNat | u32OfNat | u64OfNat | pu32ToU32 | u32ToPu32 =>
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl (atomicScalarTbl_covers ℓ Pt (by simp))))))
  case pu32ToNat | u8ToNat | u8Lt | u32ToNat | u32Lt | u32Add | u32Sub | u64ToNat | u64Lt | u64Add | u64Sub | u64Trunc8 =>
    exact Or.inl (Or.inr (Or.inl (atomicScalarWordTbl_covers ℓ Pt w (by simp))))
  case pu32Eq | u8Eq | u32Eq | u64Eq | bv128Eq | bv256Eq =>
    exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (atomicScalarEqTbl_covers ℓ Pt w (by simp))))))
  case pbytesLit m v =>
    have hc := atomicLitTbl_covers_pbytesLit ℓ Pt w K hw m v (by omega) h; simp only [hc, true_or, or_true]
  case bytesLit m v =>
    have hc := atomicLitTbl_covers_bytesLit ℓ Pt w K hw m v (by omega) h; simp only [hc, true_or, or_true]
  all_goals simp only [
    atomicWordTbl_covers_pbytesWiden ℓ Pt w, atomicWordTbl_covers_bytesWiden ℓ Pt w,
    atomicWordTbl_covers_pbytesToBytes ℓ Pt w, atomicWordTbl_covers_bytesToPbytes ℓ Pt w,
    atomicWordTbl_covers_pbytesLen ℓ Pt w, atomicWordTbl_covers_bytesLen ℓ Pt w,
    atomicBvXorTbl_covers_bv128Xor ℓ Pt w, atomicVarintTbl_covers_pbVarint ℓ Pt w,
    atomicWordConvExtraTbl_covers_u64LeBytes ℓ Pt w, atomicWordConvExtraTbl_covers_bytesToU64Le ℓ Pt w,
    atomicBeConvTbl_covers_u32BeBytes ℓ Pt w, atomicFinValTbl_covers ℓ Pt w,
    atomicConvTbl_covers_bv128ToBytes16 ℓ Pt w, atomicConvTbl_covers_bv256ToBytes32 ℓ Pt w,
    atomicConvTbl_covers_bv512ToBytes64 ℓ Pt w, atomicConvTbl_covers_bv256ToPbytes32 ℓ Pt w,
    atomicConvTbl_covers_bv512ToPbytes64 ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesCons ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesCons ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesTakeK ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesTakeK ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesTake ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesTake ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesDrop ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesDrop ℓ Pt w,
    InlineBytesOps.atomicBytesTbl_covers_pbytesCat ℓ Pt w, InlineBytesOps.atomicBytesTbl_covers_bytesCat ℓ Pt w,
    atomicBytesAppendTbl_covers_bytesAppend8 ℓ Pt w, atomicBytesAppendTbl_covers_bytesAppend16 ℓ Pt w,
    atomicBytesLtTbl_covers ℓ Pt w, atomicDeconvTbl_covers_bytesToBv128 ℓ Pt w,
    atomicDeconvTbl_covers_bytesToBv256 ℓ Pt w, atomicDeconvTbl_covers_pbytesToBv256 ℓ Pt w,
    atomicDeconvTbl_covers_idKeyOfPbytes ℓ Pt w, atomicDeconvTbl_covers_pkOfPbytes ℓ Pt w,
    atomicKeySerTbl_covers_idKeySerialize ℓ Pt w, atomicKeySerTbl_covers_pkSerialize ℓ Pt w,
    atomicKeyDeserTbl_covers_pkDeserialize ℓ Pt w, atomicCheckShortCtTbl_covers ℓ Pt,
    atomicSplitWhisperTbl_covers_splitWhisperWire ℓ Pt w, atomicPlainTbl_covers_plainDefault ℓ Pt w,
    atomicPlainTbl_covers_plainToBytes ℓ Pt w, atomicPlainTbl_covers_fitPlain ℓ Pt w,
    atomicPlainTbl_covers_bytesToPlain ℓ Pt w, atomicWrapWhisperTbl_covers_wrapWhisperWire ℓ Pt w,
    atomicFixedLitTbl_covers_pu32Lit ℓ Pt w hw, atomicFixedLitTbl_covers_u8Lit ℓ Pt w hw,
    atomicFixedLitTbl_covers_u32Lit ℓ Pt w hw, atomicFixedLitTbl_covers_u64Lit ℓ Pt w hw,
    atomicFixedLitTbl_covers_bv128Lit ℓ Pt w hw, atomicFixedLitTbl_covers_bv256Lit ℓ Pt w hw,
    atomicBv512LitTbl_covers_bv512Lit ℓ Pt w hw, true_or, or_true]

/-- **`compMFOpB` is sound for `compMFTbl`** at every `64 ≤ w`, `ℓ`, `Pt`. -/
theorem compMFOpB_covers (w : Nat) (hw : 64 ≤ w) (o : AtomicPureOp) (h : compMFOpB o = true) :
    (compMFTbl ℓ Pt w).Covers o := by
  by_cases hb : baseMFOpB compLitK o = true
  · have hbc := baseMFOpB_covers ℓ Pt w compLitK hw le_rfl o hb
    simp only [BaseCovers, orElse_covers_iff] at hbc
    simp only [compMFTbl, compLitAllTbl, compMFTblX, orElse_covers_iff]
    rcases hbc with h1 | h2 | h3 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · rcases h3 with hc | hc | hc | hc | hc | hc | hc | hc <;> simp only [hc, true_or, or_true]
    · exact Or.inr (Or.inr h4)
  · simp only [compMFTbl, compMFTblX, compPreKeyTbl, orElse_covers_iff]
    cases o <;> simp only [compMFOpB, baseMFOpB, Bool.false_eq_true, not_true_eq_false] at h hb
    all_goals first | exact absurd h hb | simp only [
      atomicWrapPreKeyTbl_covers_wrapPreKeyWire ℓ Pt w, atomicSpqrAssembleTbl_covers_spqrAssembleMsg ℓ Pt w,
      atomicSpqrPreambleTbl_covers_spqrParsePreamble ℓ Pt w, atomicGhostStateFullTbl_covers_ghostStateJoin ℓ Pt w,
      atomicGhostStateFullTbl_covers_ghostStateSplit ℓ Pt w, atomicWireInnerTbl_covers_wireInnerBytes ℓ Pt w,
      atomicParsePreKeyTbl_covers_parsePreKeyWire ℓ Pt w, atomicPartneredInnerTbl_covers_partneredInnerBytes ℓ Pt w,
      atomicSpqrStateJoinTbl_covers_spqrStateJoin ℓ Pt w, atomicSignalMsgParseTbl_covers_signalMsgParse ℓ Pt w,
      atomicSignalMsgParseTbl_covers_isValidSignalWire ℓ Pt w, true_or, or_true]

/-- **Macro-free correctness on `compMFOpB`**, under any macro table (in particular
`RAMMacros.none`), for every `ℓ` and `Pt`. -/
theorem compEMF_extOKOn_opB (w B : Nat) (hw : 64 ≤ w) (hB : 28 ≤ B) (M : RAMMacros) :
    ExtOKOn (fun o => compMFOpB o = true) w M (@sEnc (atomicSig ℓ Pt) _) B (compEMF ℓ Pt w) :=
  have h := compEMF_extOKOn ℓ Pt w B hw hB M
  { findB_ok := h.findB_ok
    anyB_ok := h.anyB_ok
    mapB_ok := h.mapB_ok
    foldrB_ok := h.foldrB_ok
    op_ok := fun o a ga la ra Xa hP ha =>
      h.op_ok o a ga la ra Xa (compMFOpB_covers ℓ Pt w hw o hP) ha }

end Computational.Proofs.WordRAM.Compile.CompMFTable
