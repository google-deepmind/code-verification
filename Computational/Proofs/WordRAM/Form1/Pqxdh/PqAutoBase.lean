/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`BaseAbs`/`OpAbsHooks`/`IfAbsHooks`/`AutoOK` in exported API)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
-- proof-setup: allow-public-import (`AutoOK`/`OpAbsHooks`/`IfAbsHooks` in exported API)
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer
-- proof-setup: allow-public-import (`SampAbsSpec` in exported API)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsSamp
-- proof-setup: allow-public-import (`PqAuthMFTable`/`pqAuthEMF` in exported API)
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
-- proof-setup: allow-public-import (`PqIfaceAnsBridge` in exported API)
public import Computational.Proofs.WordRAM.Native.PqAnsBridge
-- proof-setup: allow-public-import (`pqBaseSampFn` in exported API)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link
-- proof-setup: allow-public-import (`nativeAnsAG` in exported API)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.SignalPqxdh.AtomicLift
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.InlineGhostState
import Computational.Proofs.WordRAM.Compile.InlineOps
import Computational.Proofs.WordRAM.Compile.PqDynSites
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Shared `Compile/Auto` v2 Instantiation for PQXDH (`KeyInd` + `Auth`) (`PqAutoBase`)

Untrusted, proof-side only (`Computational/Proofs/`, `std3` axioms only).

Instantiates `Compile/Auto` v2 **once** for `pqAtomicSig` / `pqAtomicOps` / `sEnc` / `pqAuthEMF` /
`pqBaseSampFn`, serving all PQXDH `KeyInd` and `Auth` reduction arms:
1. **`pqBaseAbs : BaseAbs pqAtomicSig sEnc`**: tracks exact byte-length caps on `.pbytes _`/`.bytes _`,
   bit-length caps on variable-width sorts, and exact constant `encCap` on all fixed-width sorts.
2. **`pqOpHooks : OpAbsHooks pqAtomicOps pqBaseAbs`** + **`pqOpHooks_sound`**: sharp per-op
   `(pqAuthEMF w).opX` bounds (min-based `bytesEq`/`pbytesEq`/`bytesLtOp`, exact `pbytes*` slice
   formulas, and generic `1377 * (cost + io(dom) + io(cod))` fallback via `pqAuthEMF_opTableOKSize_opB`).
3. **`pqBaseSampSpec` (`Auto.AbsSamp`)**: sampler abstract domain for `pqAtomicSamplers` /
   `pqBaseSampFn`.
4. **`pqValBitsCap` & `pqAnsCapAbs`**: layout-driven query bit-length bounds and answer-shape
   extraction for any `PqIfaceAnsBridge`.
5. **Universal `AutoOK` transfers** across `reSampC (pqBaseSampFn w _)`, `compRename`, and
   `mapQueryComp`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAutoBase

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort Comp Env Expr Iface Ops PB Sig
  Ty Var bits pqAtomicOps pqAtomicSamplers pqAtomicSig)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK IfAbsHooks OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.Auto.AbsSamp (SampAbsSpec)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.InlineOps (withInlineE_opX_some)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthEMF_opTableOKSize_opB
  pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqDynSites (pqSz)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqLay (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCanonDomShort (pqBaseSampFn_support_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (nativeAnsAG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_bv256ToPbytes32
  pqEMF_opX_bytesEq_le pqEMF_opX_bytesLtOp_le pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32OfNat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach (compQFit_reSampC_iff
  gsupp_reSampC_eq)

/-! ## §1. `pqBaseAbs : BaseAbs pqAtomicSig sEnc` -/

/-- Base-sort encoding lengths for `sEnc` on `pqAtomicSig`. -/
theorem sEnc_pq_pbytes_len (m : ℕ+) (x : SignalPqxdh.Bytes) :
    (sEnc (S := pqAtomicSig) (.pbytes m) x).length = 9 * x.length + 1 :=
  bytes_encode_length x

theorem sEnc_pq_bytes_len (m : ℕ+) (x : CryptoVerification.E2E.Bytes) :
    (sEnc (S := pqAtomicSig) (.bytes m) x).length = 9 * x.length + 1 :=
  Computational.Proofs.WordRAM.Form1.ByteRange.sEnc_bytes_length m x

theorem sEnc_pq_fin_len_le (n : ℕ) (x : Fin n) :
    (sEnc (S := pqAtomicSig) (.fin n) x).length ≤ 2 * bits n + 2 := by
  have h1 : (BitCodec.encode x.val).length ≤ 2 * bits x.val + 2 := encode_nat_length_le x.val
  have h2 : bits x.val ≤ bits n := ReductionDsl.bits_mono (Nat.le_of_lt x.isLt)
  change (BitCodec.encode x.val).length ≤ 2 * bits n + 2
  omega

theorem sEnc_pq_pk_len (x : CryptoGames.LibsignalSession.PublicKey) :
    (sEnc (S := pqAtomicSig) .pk x).length = 256 :=
  Computational.Proofs.WordRAM.Compile.Templates.EncodeSessionRecordScan.encode_pk_len x

theorem sEnc_pq_idKey_len (x : CryptoGames.LibsignalSession.IdentityKey) :
    (sEnc (S := pqAtomicSig) .idKey x).length = 256 :=
  Computational.Proofs.WordRAM.Compile.InlineGhostState.encode_identityKey_len x

/-- Base-sort abstract domain for `pqAtomicSig` (uniform `Nat` carrier for zero-overhead tactic
dispatch):
* `.pbytes _` / `.bytes _`: byte-length upper bound (`x.length ≤ a`),
* `.plain` / `.ghostSt` / `.binSt`: bit-encoding length cap (`(sEnc b x).length ≤ a`),
* all fixed-width sorts: exact constant `encCap` (`Sat := True`). -/
@[expose, reducible] def pqBaseAbs : BaseAbs pqAtomicSig sEnc where
  Dom := fun _ => Nat
  bot := fun _ => 0
  join := fun _ a b => max a b
  sub := fun _ a b => a - b
  addMul := fun _ a n d => a + n * d
  Le := fun _ a b => a ≤ b
  encCap := fun
    | .pbytes _, a => 9 * a + 1
    | .bytes _, a => 9 * a + 1
    | .plain, a | .ghostSt, a | .binSt, a => a
    | .pu32, _ | .u32, _ => 32
    | .u8, _ => 8
    | .u64, _ => 64
    | .bv128, _ => 128
    | .bv256, _ | .pk, _ | .idKey, _ => 256
    | .bv512, _ => 512
    | .fin n, _ => 2 * bits n + 2
    | .pt, _ => 0
  Sat := fun
    | .pbytes _, a, x => x.length ≤ a
    | .bytes _, a, x => x.length ≤ a
    | .plain, a, x => (sEnc (S := pqAtomicSig) .plain x).length ≤ a
    | .ghostSt, a, x => (sEnc (S := pqAtomicSig) .ghostSt x).length ≤ a
    | .binSt, a, x => (sEnc (S := pqAtomicSig) .binSt x).length ≤ a
    | _, _, _ => True
  le_refl := fun _ x => Nat.le_refl x
  le_trans := fun _ _ _ _ h1 h2 => Nat.le_trans h1 h2
  le_join_left := fun _ x y => Nat.le_max_left x y
  le_join_right := fun _ x y => Nat.le_max_right x y
  addMul_mono := fun _ x d _ _ h => Nat.add_le_add_left (Nat.mul_le_mul_right d h) x
  le_addMul := fun _ x d n => Nat.le_add_right x (n * d)
  sat_mono := fun b _ _ _ h hv => by
    cases b <;> first | exact Nat.le_trans hv h | trivial
  enc_le := fun b x v hv => by
    cases b with
    | pbytes m =>
        dsimp only
        rw [sEnc_pq_pbytes_len]
        have hv' : v.length ≤ x := hv
        omega
    | bytes m =>
        dsimp only
        rw [sEnc_pq_bytes_len]
        have hv' : v.length ≤ x := hv
        omega
    | plain | ghostSt | binSt => exact hv
    | pu32 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v.toBitVec)
    | u8 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | u32 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | u64 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | bv128 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | bv256 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | bv512 =>
        exact le_of_eq (Computational.Proofs.WordRAM.Compile.Templates.ConvFin.encode_bv_length v)
    | fin n => exact sEnc_pq_fin_len_le n v
    | pk => exact le_of_eq (sEnc_pq_pk_len v)
    | idKey => exact le_of_eq (sEnc_pq_idKey_len v)
    | pt => exact nomatch v

/-! ## §2. Sharp Operator Hooks `pqOpHooks` & Soundness against `(pqAuthEMF w).opX` -/

/-- Agreement `(pqAuthEMF w).opX o x = (pqEMF w).opX o x` for every op in `pqMFOpB`. -/
theorem pqAuthEMF_opX_eq_pqEMF {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (hB : pqMFOpB o = true)
    (x : (pqAtomicOps.dom o).denote) :
    (pqAuthEMF w).opX o x = (pqEMF w).opX o x := by
  cases hop : pqMFTbl w o with
  | none => exact absurd hop (pqMFOpB_covers w hw o hB)
  | some op =>
      have h1 : (pqAuthEMF w).opX o x = op.x x := by
        unfold pqAuthEMF Computational.Proofs.WordRAM.Compile.PqAuthMFTable.pqAuthMFTbl
          Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        exact withInlineE_opX_some _ _
          (by simp [Computational.Proofs.WordRAM.Compile.InlineOps.InlineTbl.orElse, hop]) x
      have h2 : (pqEMF w).opX o x = op.x x := by
        unfold pqEMF Computational.Proofs.WordRAM.Compile.InlineBlobEq.inlineE
        exact withInlineE_opX_some _ _ hop x
      rw [h1, h2]

/-- Base-sort `AtomicSort.io` upper bound from `pqBaseAbs.Dom`. -/
@[expose] def pqBaseIoCap : (b : AtomicSort) → Nat → Nat
  | .pbytes _, a | .bytes _, a => (a + 31) / 32 + 1
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ | .plain, _ | .pt, _ => 1
  | .bv512, _ | .pk, _ | .idKey, _ => 2
  | .fin n, _ => bits n / 256 + 1
  | .ghostSt, _ | .binSt, _ => 0

/-- Recursive `Ty.io` upper bound from `AbsVal pqBaseAbs t` (returns `0` on lists/tables, guarded
by `pqOpSupported` below). -/
@[expose] def pqTyIoCap : (t : Ty pqAtomicSig) → AbsVal pqBaseAbs t → Nat
  | .base b, a => pqBaseIoCap b a
  | .unit, _ | .bool, _ => 1
  | .nat, a => a.cap / 256 + 1
  | .opt t, a => pqTyIoCap t a.2 + 1
  | .prod t u, a => 1 + pqTyIoCap t a.1 + pqTyIoCap u a.2
  | .sum t u, a => 1 + max (pqTyIoCap t a.2.1) (pqTyIoCap u a.2.2)
  | .list _, _ | .tbl _, _ => 0

/-- Flat PQXDH pure-op fragment covered by `pqMFOpB` with flat `ioW` bounds (flat 1-level `casesOn`). -/
@[expose] def pqOpSupported (o : AtomicPureOp) : Bool :=
  AtomicPureOp.casesOn (motive := fun _ => Bool) o
    (fun _ v => decide (v.length ≤ Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitK)) -- pbytesLit
    (fun _ _ => true)  -- pbytesCat
    (fun _ _ => true)  -- pbytesCons
    (fun _ _ => true)  -- pbytesWiden
    (fun _ _ => true)  -- pbytesTakeK
    (fun _ => true)    -- pbytesTake
    (fun _ => true)    -- pbytesDrop
    (fun _ => true)    -- pbytesLen
    (fun _ _ => true)  -- pbytesEq
    true               -- pbVarint
    (fun _ v => decide (v.length ≤ Computational.Proofs.WordRAM.Compile.PqMFTable.pqLitK)) -- bytesLit
    (fun _ _ => true)  -- bytesCat
    true               -- bytesAppend8
    true               -- bytesAppend16
    (fun _ _ => true)  -- bytesCons
    (fun _ _ => true)  -- bytesWiden
    (fun _ _ => true)  -- bytesTakeK
    (fun _ => true)    -- bytesTake
    (fun _ => true)    -- bytesDrop
    (fun _ => true)    -- bytesLen
    (fun _ _ => true)  -- bytesEq
    (fun _ _ => true)  -- bytesLtOp
    (fun _ => true)    -- pbytesToBytes
    (fun _ => true)    -- bytesToPbytes
    (fun _ => true)    -- pu32Lit
    true               -- pu32OfNat
    true               -- pu32ToNat
    true               -- pu32Eq
    true               -- pu32ToU32
    true               -- u32ToPu32
    (fun _ => true)    -- u8Lit
    true               -- u8OfNat
    true               -- u8ToNat
    true               -- u8Eq
    true               -- u8Lt
    (fun _ => true)    -- u32Lit
    true               -- u32OfNat
    true               -- u32ToNat
    true               -- u32Eq
    true               -- u32Lt
    true               -- u32Add
    true               -- u32Sub
    true               -- u32BeBytes
    (fun _ => true)    -- u64Lit
    true               -- u64OfNat
    true               -- u64ToNat
    true               -- u64Eq
    true               -- u64Lt
    true               -- u64Add
    true               -- u64Sub
    true               -- u64Trunc8
    true               -- u64LeBytes
    true               -- bytesToU64Le
    (fun _ => true)    -- finVal
    (fun _ => true)    -- finEq
    (fun _ => true)    -- bv128Lit
    true               -- bv128Eq
    true               -- bv128Xor
    true               -- bv128ToBytes16
    true               -- bytesToBv128
    (fun _ => true)    -- bv256Lit
    true               -- bv256Eq
    true               -- bv256ToPbytes32
    true               -- pbytesToBv256
    true               -- bv256ToBytes32
    true               -- bytesToBv256
    (fun _ => true)    -- bv512Lit
    true               -- bv512ToBytes64
    true               -- bv512ToPbytes64
    false              -- idKeyOfPbytes
    false              -- idKeySerialize
    false              -- idKeyEq
    false              -- pkOfPbytes
    false              -- pkDeserialize
    false              -- pkSerialize
    false              -- pkEq
    false              -- plainDefault
    false              -- plainToBytes
    false              -- bytesToPlain
    false              -- fitPlain
    false              -- plainEq
    true               -- checkShortCiphertext
    false              -- parsePreKeyWire
    false              -- partneredInnerBytes
    false              -- wireInnerBytes
    false              -- splitWhisperWire
    false              -- isValidSignalWire
    false              -- signalMsgParse
    false              -- wrapWhisperWire
    false              -- wrapPreKeyWire
    false              -- spqrParsePreamble
    false              -- spqrAssembleMsg
    false              -- spqrStateSplit
    false              -- spqrStateJoin
    false              -- ghostStateSplit
    false              -- ghostStateJoin
    false              -- encodeSessionRecord

theorem pqOpSupported_pqMFOpB (o : AtomicPureOp) (h : pqOpSupported o = true) :
    pqMFOpB o = true := by
  cases o <;> simp_all [pqOpSupported, pqMFOpB]

theorem pqOpSupported_pqAuthMFOpB (o : AtomicPureOp) (h : pqOpSupported o = true) :
    pqAuthMFOpB o = true := by
  have hm := pqOpSupported_pqMFOpB o h
  simp [pqAuthMFOpB, hm]

/-- Output abstract value for every `AtomicPureOp` (flat 1-level `casesOn` for fast kernel checking). -/
@[expose] def pqOpVal : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) →
    AbsVal pqBaseAbs (pqAtomicOps.cod o) := fun o =>
  AtomicPureOp.casesOn (motive := fun o => AbsVal pqBaseAbs (pqAtomicOps.dom o) →
      AbsVal pqBaseAbs (pqAtomicOps.cod o)) o
    (fun _ v _ => v.length)                -- pbytesLit
    (fun _ _ a => a.1 + a.2)               -- pbytesCat
    (fun _ _ a => a + 1)                   -- pbytesCons
    (fun _ _ a => a)                       -- pbytesWiden
    (fun _ k _ => (k : ℕ))                 -- pbytesTakeK
    (fun _ a => min a.1.cap a.2)           -- pbytesTake
    (fun _ a => a.2)                       -- pbytesDrop
    (fun _ a => ⟨a, false⟩)                -- pbytesLen
    (fun _ _ _ => BoolAbs.top)             -- pbytesEq
    (fun a => a.cap + 2)                   -- pbVarint
    (fun _ v _ => v.length)                -- bytesLit
    (fun _ _ a => a.1 + a.2)               -- bytesCat
    (fun a => a.1 + 8)                     -- bytesAppend8
    (fun a => a.1 + 16)                    -- bytesAppend16
    (fun _ _ a => a + 1)                   -- bytesCons
    (fun _ _ a => a)                       -- bytesWiden
    (fun _ k _ => (k : ℕ))                 -- bytesTakeK
    (fun _ a => min a.1.cap a.2)           -- bytesTake
    (fun _ a => a.2)                       -- bytesDrop
    (fun _ a => ⟨a, false⟩)                -- bytesLen
    (fun _ _ _ => BoolAbs.top)             -- bytesEq
    (fun _ _ _ => BoolAbs.top)             -- bytesLtOp
    (fun _ a => a)                         -- pbytesToBytes
    (fun _ a => a)                         -- bytesToPbytes
    (fun _ _ => 0)                         -- pu32Lit
    (fun _ => 0)                           -- pu32OfNat
    (fun _ => ⟨4294967295, false⟩)         -- pu32ToNat
    (fun _ => BoolAbs.top)                 -- pu32Eq
    (fun _ => 0)                           -- pu32ToU32
    (fun _ => 0)                           -- u32ToPu32
    (fun _ _ => 0)                         -- u8Lit
    (fun _ => 0)                           -- u8OfNat
    (fun _ => ⟨255, false⟩)                -- u8ToNat
    (fun _ => BoolAbs.top)                 -- u8Eq
    (fun _ => BoolAbs.top)                 -- u8Lt
    (fun _ _ => 0)                         -- u32Lit
    (fun _ => 0)                           -- u32OfNat
    (fun _ => ⟨4294967295, false⟩)         -- u32ToNat
    (fun _ => BoolAbs.top)                 -- u32Eq
    (fun _ => BoolAbs.top)                 -- u32Lt
    (fun _ => 0)                           -- u32Add
    (fun _ => 0)                           -- u32Sub
    (fun _ => 4)                           -- u32BeBytes
    (fun _ _ => 0)                         -- u64Lit
    (fun _ => 0)                           -- u64OfNat
    (fun _ => ⟨18446744073709551615, false⟩) -- u64ToNat
    (fun _ => BoolAbs.top)                 -- u64Eq
    (fun _ => BoolAbs.top)                 -- u64Lt
    (fun _ => 0)                           -- u64Add
    (fun _ => 0)                           -- u64Sub
    (fun _ => 0)                           -- u64Trunc8
    (fun _ => 8)                           -- u64LeBytes
    (fun _ => 0)                           -- bytesToU64Le
    (fun n _ => ⟨n, false⟩)                -- finVal
    (fun _ _ => BoolAbs.top)               -- finEq
    (fun _ _ => 0)                         -- bv128Lit
    (fun _ => BoolAbs.top)                 -- bv128Eq
    (fun _ => 0)                           -- bv128Xor
    (fun _ => 16)                          -- bv128ToBytes16
    (fun _ => 0)                           -- bytesToBv128
    (fun _ _ => 0)                         -- bv256Lit
    (fun _ => BoolAbs.top)                 -- bv256Eq
    (fun _ => 32)                          -- bv256ToPbytes32
    (fun _ => 0)                           -- pbytesToBv256
    (fun _ => 32)                          -- bv256ToBytes32
    (fun _ => 0)                           -- bytesToBv256
    (fun _ _ => 0)                         -- bv512Lit
    (fun _ => 64)                          -- bv512ToBytes64
    (fun _ => 64)                          -- bv512ToPbytes64
    (fun _ => 0)                           -- idKeyOfPbytes
    (fun _ => 33)                          -- idKeySerialize
    (fun _ => BoolAbs.top)                 -- idKeyEq
    (fun _ => 0)                           -- pkOfPbytes
    (fun _ => AbsVal.bot pqBaseAbs _)      -- pkDeserialize
    (fun _ => 33)                          -- pkSerialize
    (fun _ => BoolAbs.top)                 -- pkEq
    (fun _ => 0)                           -- plainDefault
    (fun _ => 0)                           -- plainToBytes
    (fun _ => AbsVal.bot pqBaseAbs _)      -- bytesToPlain
    (fun _ => 0)                           -- fitPlain
    (fun _ => BoolAbs.top)                 -- plainEq
    (fun _ => BoolAbs.top)                 -- checkShortCiphertext
    (fun _ => AbsVal.bot pqBaseAbs _)      -- parsePreKeyWire
    (fun _ => AbsVal.bot pqBaseAbs _)      -- partneredInnerBytes
    (fun _ => AbsVal.bot pqBaseAbs _)      -- wireInnerBytes
    (fun _ => AbsVal.bot pqBaseAbs _)      -- splitWhisperWire
    (fun _ => BoolAbs.top)                 -- isValidSignalWire
    (fun _ => AbsVal.bot pqBaseAbs _)      -- signalMsgParse
    (fun _ => 0)                           -- wrapWhisperWire
    (fun _ => 0)                           -- wrapPreKeyWire
    (fun _ => AbsVal.bot pqBaseAbs _)      -- spqrParsePreamble
    (fun _ => 0)                           -- spqrAssembleMsg
    (fun _ => AbsVal.bot pqBaseAbs _)      -- spqrStateSplit
    (fun _ => 0)                           -- spqrStateJoin
    (fun _ => AbsVal.bot pqBaseAbs _)      -- ghostStateSplit
    (fun _ => 0)                           -- ghostStateJoin
    (fun _ => 0)                           -- encodeSessionRecord

/-- Sharp `(pqAuthEMF w).opX` work bound (`w ≥ 64`). -/
@[expose] def pqOpWork : (o : AtomicPureOp) → AbsVal pqBaseAbs (pqAtomicOps.dom o) → Nat
  | .bytesEq _ _, a => 139 * (min a.1 a.2 / 64 + 1)
  | .pbytesEq _ _, a => 139 * (min a.1 a.2 / 64 + 1)
  | .bytesLtOp _ _, a => 63 * min a.1 a.2 + 86
  | .pbytesWiden _ _, _ => 6
  | .pbytesToBytes _, _ => 6
  | .pbytesLen _, _ => 13
  | .pu32OfNat, _ => 16
  | .bv256ToPbytes32, _ => 1436
  | .pbytesTakeK _ _, a => 38 * a + 66
  | .pbytesDrop _, a => 38 * a.2 + 66
  | .pbytesCons _ _, a => 38 * a + 66
  | .pbytesCat _ _, a => 38 * (a.1 + a.2) + 66
  | o, a =>
      1377 * pqAtomicOps.cost o +
      1377 * (pqTyIoCap (pqAtomicOps.dom o) a + pqTyIoCap (pqAtomicOps.cod o) (pqOpVal o a))

/-- Unified PQXDH operator hooks (`OpAbsHooks pqAtomicOps pqBaseAbs`). -/
@[expose] def pqOpHooks : OpAbsHooks pqAtomicOps pqBaseAbs where
  opVal := pqOpVal
  opIo := fun o a => pqTyIoCap (pqAtomicOps.dom o) a + pqTyIoCap (pqAtomicOps.cod o) (pqOpVal o a)
  opWork := pqOpWork
  opCond := fun o _ => pqOpSupported o = true

private def baseFlatCheck : AtomicSort → Bool
  | .ghostSt | .binSt => false
  | _ => true

private theorem pqBaseIoCap_sound (b : AtomicSort) (a : Nat)
    (x : pqAtomicSig.den b) (hf : baseFlatCheck b = true) (hx : pqBaseAbs.Sat b a x) :
    pqAtomicSig.io b x ≤ pqBaseIoCap b a := by
  cases b with
  | pbytes m =>
      have hx' : x.length ≤ a := hx
      change (x.length + 31) / 32 + 1 ≤ (a + 31) / 32 + 1
      omega
  | bytes m =>
      have hx' : x.length ≤ a := hx
      change (x.length + 31) / 32 + 1 ≤ (a + 31) / 32 + 1
      omega
  | pu32 | u8 | u32 | u64 | bv128 | bv256 | bv512 | pk | idKey | plain => exact le_rfl
  | fin n =>
      change bits x.val / 256 + 1 ≤ bits n / 256 + 1
      have h1 : bits x.val ≤ bits n := ReductionDsl.bits_mono (Nat.le_of_lt x.isLt)
      omega
  | ghostSt | binSt => nomatch hf
  | pt => exact nomatch x

private theorem bits_le_succ_nat (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits
  by_cases h0 : n = 0
  · subst h0; simp
  · have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 h0
    omega

private def tyFlatCheck : Ty pqAtomicSig → Bool
  | .base b => baseFlatCheck b
  | .unit | .bool | .nat => true
  | .opt t => tyFlatCheck t
  | .prod t u | .sum t u => tyFlatCheck t && tyFlatCheck u
  | .list _ | .tbl _ => false

private theorem pqTyIoCap_sound_flat (w : ℕ) :
    ∀ (t : Ty pqAtomicSig) (a : AbsVal pqBaseAbs t) (x : t.denote),
      tyFlatCheck t = true →
      AbsVal.Sat pqBaseAbs w t a x →
      t.io x ≤ pqTyIoCap t a
  | .base b, a, x, hf, hx => pqBaseIoCap_sound b a x hf hx
  | .unit, _, _, _, _ | .bool, _, _, _, _ => le_rfl
  | .nat, a, x, _, hx => by
      change bits x / 256 + 1 ≤ a.cap / 256 + 1
      by_cases hx0 : x = 0
      · subst hx0; change bits 0 / 256 + 1 ≤ _; simp [bits]
      · have hlt : Nat.log 2 x < x := Nat.log_lt_self 2 hx0
        have hb : bits x ≤ x := by unfold bits; omega
        have hba : bits x ≤ a.cap := hb.trans hx
        omega
  | .opt t, a, x, hf, hx => by
      rcases a with ⟨tg, av⟩
      cases x with
      | none => simp [Ty.io, pqTyIoCap]
      | some v =>
          have hsub := pqTyIoCap_sound_flat w t av v hf (by
            cases tg <;> first | exact False.elim hx | exact hx)
          simp only [Ty.io, pqTyIoCap]; omega
  | .prod t u, a, x, hf, hx => by
      have htf := Bool.and_eq_true_iff.mp hf
      have h1 := pqTyIoCap_sound_flat w t a.1 x.1 htf.1 hx.1
      have h2 := pqTyIoCap_sound_flat w u a.2 x.2 htf.2 hx.2
      simp only [Ty.io, pqTyIoCap]; omega
  | .sum t u, a, x, hf, hx => by
      have htf := Bool.and_eq_true_iff.mp hf
      rcases a with ⟨tg, al, ar⟩
      cases x with
      | inl v =>
          have h1 := pqTyIoCap_sound_flat w t al v htf.1 (by
            cases tg <;> first | exact False.elim hx | exact hx)
          simp only [Ty.io, pqTyIoCap]; omega
      | inr v =>
          have h2 := pqTyIoCap_sound_flat w u ar v htf.2 (by
            cases tg <;> first | exact False.elim hx | exact hx)
          simp only [Ty.io, pqTyIoCap]; omega
  | .list _, _, _, hf, _ | .tbl _, _, _, hf, _ => nomatch hf

private theorem pqOpVal_sound (w : ℕ) (o : AtomicPureOp) (hSup : pqOpSupported o = true)
    (a : AbsVal pqBaseAbs (pqAtomicOps.dom o)) (x : (pqAtomicOps.dom o).denote)
    (hx : AbsVal.Sat pqBaseAbs w (pqAtomicOps.dom o) a x) :
    AbsVal.Sat pqBaseAbs w (pqAtomicOps.cod o) (pqOpVal o a) (pqAtomicOps.eval o x) := by
  cases o
  case pbytesLit => exact le_rfl
  case bytesLit => exact le_rfl
  case pbytesCat =>
    obtain ⟨u, v⟩ := x
    have h1 : u.length ≤ a.1 := hx.1
    have h2 : v.length ≤ a.2 := hx.2
    show (u ++ v).length ≤ a.1 + a.2
    rw [List.length_append]; omega
  case bytesCat =>
    obtain ⟨u, v⟩ := x
    have h1 : u.length ≤ a.1 := hx.1
    have h2 : v.length ≤ a.2 := hx.2
    show (u ++ v).length ≤ a.1 + a.2
    rw [List.length_append]; omega
  case bytesAppend8 =>
    obtain ⟨u, v⟩ := x
    have h1 : u.length ≤ a.1 := hx.1
    have h2 : (v.take 8).length ≤ 8 := List.length_take_le 8 v
    show (u ++ v.take 8).length ≤ a.1 + 8
    rw [List.length_append]; omega
  case bytesAppend16 =>
    obtain ⟨u, v⟩ := x
    have h1 : u.length ≤ a.1 := hx.1
    have h2 : (v.take 16).length ≤ 16 := List.length_take_le 16 v
    show (u ++ v.take 16).length ≤ a.1 + 16
    rw [List.length_append]; omega
  case pbytesCons b _ =>
    have h1 : x.length ≤ a := hx
    show (b :: x).length ≤ a + 1
    rw [List.length_cons]; omega
  case bytesCons b _ =>
    have h1 : x.length ≤ a := hx
    show (b :: x).length ≤ a + 1
    rw [List.length_cons]; omega
  case pbytesWiden => exact hx
  case bytesWiden => exact hx
  case pbytesToBytes =>
    have h1 : x.length ≤ a := hx
    show (CryptoVerification.E2E.ofU8 x).length ≤ a
    simpa [CryptoVerification.E2E.ofU8] using h1
  case bytesToPbytes =>
    have h1 : x.length ≤ a := hx
    show (CryptoVerification.E2E.toU8 x).length ≤ a
    simpa [CryptoVerification.E2E.toU8] using h1
  case pbytesTakeK _ k => exact List.length_take_le (k : ℕ) x
  case bytesTakeK _ k => exact List.length_take_le (k : ℕ) x
  case pbytesTake =>
    obtain ⟨n, bs⟩ := x
    have h1 : n ≤ a.1.cap := hx.1
    have h2 : bs.length ≤ a.2 := hx.2
    show (bs.take n).length ≤ min a.1.cap a.2
    rw [List.length_take]; exact min_le_min h1 h2
  case bytesTake =>
    obtain ⟨n, bs⟩ := x
    have h1 : n ≤ a.1.cap := hx.1
    have h2 : bs.length ≤ a.2 := hx.2
    show (bs.take n).length ≤ min a.1.cap a.2
    rw [List.length_take]; exact min_le_min h1 h2
  case pbytesDrop =>
    obtain ⟨n, bs⟩ := x
    have h2 : bs.length ≤ a.2 := hx.2
    show (bs.drop n).length ≤ a.2
    rw [List.length_drop]; omega
  case bytesDrop =>
    obtain ⟨n, bs⟩ := x
    have h2 : bs.length ≤ a.2 := hx.2
    show (bs.drop n).length ≤ a.2
    rw [List.length_drop]; omega
  case pbytesLen => exact hx
  case bytesLen => exact hx
  case pbVarint =>
    exact (pbVarint_length_le_bits x).trans
      (Nat.add_le_add_right ((bits_le_succ_nat x).trans (Nat.add_le_add_right hx 1)) 1)
  case bv256ToPbytes32 =>
    show (SignalPqxdh.word256ToBytes x).length ≤ 32; simp [SignalPqxdh.word256ToBytes]
  case bv256ToBytes32 =>
    show (CryptoGames.HMAC.keyToBytes32 x).length ≤ 32; simp [CryptoGames.HMAC.keyToBytes32]
  case u32BeBytes =>
    show (CryptoGames.HMAC.toBEBytes 4 x).length ≤ 4; simp [CryptoGames.HMAC.toBEBytes]
  case u64LeBytes =>
    show (_root_.ReductionDsl.toLEBytes 8 x).length ≤ 8; simp [_root_.ReductionDsl.toLEBytes]
  case bv128ToBytes16 =>
    show (_root_.ReductionDsl.toLEBytes 16 x).length ≤ 16; simp [_root_.ReductionDsl.toLEBytes]
  case bv512ToBytes64 =>
    show (CryptoVerification.LibsignalSpqrV1.coinBytes x).length ≤ 64
    simp [CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case bv512ToPbytes64 =>
    show (CryptoVerification.E2E.toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length ≤ 64
    simp [CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case u8ToNat =>
    have : x.toNat < 256 := x.isLt
    show x.toNat ≤ 255; omega
  case pu32ToNat =>
    have : x.toNat < 4294967296 := x.toBitVec.isLt
    show x.toNat ≤ 4294967295; omega
  case u32ToNat =>
    have : x.toNat < 4294967296 := x.isLt
    show x.toNat ≤ 4294967295; omega
  case u64ToNat =>
    have : x.toNat < 18446744073709551616 := x.isLt
    show x.toNat ≤ 18446744073709551615; omega
  case finVal => exact Nat.le_of_lt x.isLt
  all_goals trivial

private theorem pqOpSupported_flat (o : AtomicPureOp) (hSup : pqOpSupported o = true) :
    tyFlatCheck (pqAtomicOps.dom o) = true ∧ tyFlatCheck (pqAtomicOps.cod o) = true := by
  cases o <;> first | exact ⟨rfl, rfl⟩ | cases hSup

/-- **Operator hook soundness** of `pqOpHooks` against `(pqAuthEMF w).opX` for every `64 ≤ w`. -/
theorem pqOpHooks_sound {w : ℕ} (hw : 64 ≤ w) :
    pqOpHooks.Sound w (pqAuthEMF w).opX := by
  intro o a x _ hx hSup
  have hout := pqOpVal_sound w o hSup a x hx
  obtain ⟨hdomFlat, hcodFlat⟩ := pqOpSupported_flat o hSup
  have hioDom := pqTyIoCap_sound_flat w _ a x hdomFlat hx
  have hioCod := pqTyIoCap_sound_flat w _ (pqOpVal o a) (pqAtomicOps.eval o x) hcodFlat hout
  have hio : pqAtomicOps.ioW o x ≤
      pqTyIoCap (pqAtomicOps.dom o) a + pqTyIoCap (pqAtomicOps.cod o) (pqOpVal o a) :=
    Nat.add_le_add hioDom hioCod
  refine ⟨hout, hio, ?_⟩
  have hm := pqOpSupported_pqMFOpB o hSup
  have haB := pqOpSupported_pqAuthMFOpB o hSup
  have hT := pqAuthEMF_opTableOKSize_opB w hw o haB x
  have hEq := pqAuthEMF_opX_eq_pqEMF hw o hm x
  have hGenOf (hsz : pqSz w o x ≤ pqAtomicOps.ioW o x) :
      (pqAuthEMF w).opX o x ≤
        1377 * pqAtomicOps.cost o +
        1377 * (pqTyIoCap (pqAtomicOps.dom o) a + pqTyIoCap (pqAtomicOps.cod o) (pqOpVal o a)) :=
    hT.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1377 (hsz.trans hio)) _)
  cases o with
  | bytesEq m n =>
      rw [hEq]
      have hE := pqEMF_opX_bytesEq_le w m n x.1 x.2
      have h1 : x.1.length ≤ a.1 := hx.1
      have h2 : x.2.length ≤ a.2 := hx.2
      have hmin : min x.1.length x.2.length ≤ min a.1 a.2 := min_le_min h1 h2
      have hdiv1 : min x.1.length x.2.length / w ≤ min x.1.length x.2.length / 64 :=
        Nat.div_le_div_left hw (by omega)
      have hdiv2 : min x.1.length x.2.length / 64 ≤ min a.1 a.2 / 64 :=
        Nat.div_le_div_right hmin
      exact hE.trans (Nat.mul_le_mul_left 139 (Nat.add_le_add_right (hdiv1.trans hdiv2) 1))
  | pbytesEq m n =>
      rw [hEq]
      have hE := pqEMF_opX_pbytesEq_le w m n x.1 x.2
      have h1 : x.1.length ≤ a.1 := hx.1
      have h2 : x.2.length ≤ a.2 := hx.2
      have hmin : min x.1.length x.2.length ≤ min a.1 a.2 := min_le_min h1 h2
      have hdiv1 : min x.1.length x.2.length / w ≤ min x.1.length x.2.length / 64 :=
        Nat.div_le_div_left hw (by omega)
      have hdiv2 : min x.1.length x.2.length / 64 ≤ min a.1 a.2 / 64 :=
        Nat.div_le_div_right hmin
      exact hE.trans (Nat.mul_le_mul_left 139 (Nat.add_le_add_right (hdiv1.trans hdiv2) 1))
  | bytesLtOp m n =>
      rw [hEq]
      have hE := pqEMF_opX_bytesLtOp_le w m n x.1 x.2
      have h1 : x.1.length ≤ a.1 := hx.1
      have h2 : x.2.length ≤ a.2 := hx.2
      have hmin : min x.1.length x.2.length ≤ min a.1 a.2 := min_le_min h1 h2
      exact hE.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 63 hmin) 86)
  | pbytesWiden m n => rw [hEq, pqEMF_opX_pbytesWiden]; exact le_rfl
  | pbytesToBytes m => rw [hEq, pqEMF_opX_pbytesToBytes]; exact le_rfl
  | pbytesLen m => rw [hEq, pqEMF_opX_pbytesLen]; exact le_rfl
  | pu32OfNat => rw [hEq, pqEMF_opX_pu32OfNat]; exact le_rfl
  | bv256ToPbytes32 => rw [hEq, pqEMF_opX_bv256ToPbytes32]; exact le_rfl
  | pbytesTakeK n k =>
      rw [hEq, pqEMF_opX_pbytesTakeK]
      have h1 : x.length ≤ a := hx
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 38 h1) 66
  | pbytesDrop n =>
      rw [hEq, pqEMF_opX_pbytesDrop]
      have h2 : x.2.length ≤ a.2 := hx.2
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 38 h2) 66
  | pbytesCons b n =>
      rw [hEq, pqEMF_opX_pbytesCons]
      have h1 : x.length ≤ a := hx
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 38 h1) 66
  | pbytesCat m n =>
      rw [hEq, pqEMF_opX_pbytesCat]
      have h1 : x.1.length ≤ a.1 := hx.1
      have h2 : x.2.length ≤ a.2 := hx.2
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 38 (Nat.add_le_add h1 h2)) 66
  | idKeyOfPbytes | idKeySerialize | idKeyEq
  | pkOfPbytes | pkDeserialize | pkSerialize | pkEq
  | plainDefault | plainToBytes | bytesToPlain | fitPlain | plainEq
  | parsePreKeyWire | partneredInnerBytes | wireInnerBytes | splitWhisperWire
  | isValidSignalWire | signalMsgParse | wrapWhisperWire | wrapPreKeyWire
  | spqrParsePreamble | spqrAssembleMsg | spqrStateSplit | spqrStateJoin
  | ghostStateSplit | ghostStateJoin | encodeSessionRecord => cases hSup
  | _ => exact hGenOf le_rfl

/-! ## §3. Sampler Abstract Spec (`Auto.AbsSamp`) & Layout Bit-Length / Answer Helpers -/

/-- Base-sort output abstract value for `AtomicBaseUnif` samplers. -/
@[expose] def pqBaseUnifVal : (b : AtomicBaseUnif) → pqBaseAbs.Dom b.sort
  | .bv128 | .bv256 | .bv512 => 0

/-- **`Auto.AbsSamp.SampAbsSpec`** for any PQXDH interface whose sampler table is
`pqAtomicSamplers` (`{ I with smp := pqAtomicSamplers }` is defeq to `I` for all PQXDH interfaces). -/
@[expose] def pqSampSpec {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T) (w : ℕ) :
    SampAbsSpec { I with smp := pqAtomicSamplers } pqBaseAbs where
  smpVal
    | .bool, _ => BoolAbs.top
    | .index N, _ => ⟨N, false⟩
    | .base b, _ => pqBaseUnifVal b
  smpWork _ _ := 6
  smpCoins _ := 1
  smpCond
    | .index N, _ => Fits w N
    | _, _ => True

theorem pqSampSpec_sound {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)
    {w : ℕ} (hw : 64 ≤ w) :
    (pqSampSpec I w).Sound w (fun _ _ => 6) (fun _ => 1) := by
  have h512 : Fits w 512 := by
    show 512 < 2 ^ w
    have h64 : (2 : ℕ) ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  refine ⟨fun _ => le_rfl, fun s a x _ _ hcond => ?_⟩
  cases s with
  | bool => exact ⟨fun _ _ => trivial, le_rfl, trivial⟩
  | index N =>
      refine ⟨fun y hy => ?_, le_rfl, hcond⟩
      change y ≤ N
      simp only [pqAtomicSamplers, ReductionDsl.sampleIndex] at hy
      split_ifs at hy with hpos
      · simp only [mem_support_bind_iff, mem_support_pure_iff] at hy
        rcases hy with ⟨k, _, rfl⟩
        exact Nat.le_of_lt k.isLt
      · simp only [mem_support_pure_iff] at hy
        subst hy; exact Nat.zero_le N
  | base b =>
      refine ⟨fun _ _ => by cases b <;> trivial, le_rfl, ?_⟩
      cases b <;>
        (dsimp only [AtomicBaseUnif.sort, pqSampSpec, AbsVal.Caps, pqBaseAbs, pqBaseUnifVal, Fits] at h512 ⊢; omega)

/-- Structural bit-length cap for flat `pqAtomicSig` values (`9 * len + 1` per byte leaf, `1` per
`bool`/`opt`/`sum` tag, `0` on `unit`). -/
@[expose] def pqValBitsCap : (t : Ty pqAtomicSig) → AbsVal pqBaseAbs t → Nat
  | .base (.pbytes _), a | .base (.bytes _), a => 9 * a + 1
  | .base .pu32, _ | .base .u32, _ => 32
  | .base .u8, _ => 8
  | .base .u64, _ => 64
  | .base .bv128, _ => 128
  | .base .bv256, _ | .base .pk, _ | .base .idKey, _ => 256
  | .base .bv512, _ => 512
  | .base (.fin n), _ => 2 * bits n + 2
  | .base .plain, a | .base .ghostSt, a | .base .binSt, a => a
  | .base .pt, _ => 0
  | .unit, _ => 0
  | .bool, _ => 1
  | .nat, a => 2 * bits a.cap + 2
  | .opt t, a => 1 + pqValBitsCap t a.2
  | .prod t u, a => pqValBitsCap t a.1 + pqValBitsCap u a.2
  | .sum t u, a => 1 + max (pqValBitsCap t a.2.1) (pqValBitsCap u a.2.2)
  | .list _, _ | .tbl _, _ => 0

@[expose] def baseNoPlainCheck : AtomicSort → Bool
  | .plain | .ghostSt | .binSt => false
  | _ => true

/-- Flat PQXDH answer layout check (`Lay` without `.list`, `.tag`, `.nat`, `.natFix`, or
non-PQXDH base sorts). Matches every `PqIfaceAnsBridge.codLay`. -/
@[expose] def layFlatNoNatB : {t : Ty pqAtomicSig} → Lay (S := pqAtomicSig) t → Bool
  | _, .unit | _, .bool => true
  | _, .base b _ => baseNoPlainCheck b
  | _, .opt L => layFlatNoNatB L
  | _, .sum L M | _, .prod L M => layFlatNoNatB L && layFlatNoNatB M
  | _, .nat | _, .natFix _ | _, .list _ | _, .tag _ => false

/-- Abstract value capping every byte leaf at `c` (and `.nat` at `c`, tags `.any`/`.top`). -/
@[expose] def pqCapAbs (c : ℕ) : (t : Ty pqAtomicSig) → AbsVal pqBaseAbs t
  | .base (.pbytes _) | .base (.bytes _) => c
  | .base .plain | .base .ghostSt | .base .binSt => 9 * c + 1
  | .base _ => 0
  | .unit => ()
  | .bool => BoolAbs.top
  | .nat => ⟨c, false⟩
  | .opt t => (.any, pqCapAbs c t)
  | .prod t u => (pqCapAbs c t, pqCapAbs c u)
  | .sum t u => (.any, pqCapAbs c t, pqCapAbs c u)
  | .list t => (0, pqCapAbs c t)
  | .tbl t => pqCapAbs c t

theorem pqCapAbs_sat_of_layEnc {w : ℕ} (c : ℕ) :
    ∀ {t : Ty pqAtomicSig} (lay : Lay (S := pqAtomicSig) t) (v : t.denote),
      layFlatNoNatB lay = true →
      (layEnc sEnc lay v).length ≤ c →
      AbsVal.Sat pqBaseAbs w t (pqCapAbs (c / 9) t) v
  | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
  | _, .base b _, v, hf, h => by
      simp only [layEnc] at h
      cases b with
      | pbytes m => rw [sEnc_pq_pbytes_len] at h; show v.length ≤ c / 9; omega
      | bytes m => rw [sEnc_pq_bytes_len] at h; show v.length ≤ c / 9; omega
      | plain | ghostSt | binSt => simp [layFlatNoNatB, baseNoPlainCheck] at hf
      | _ => trivial
  | _, .opt L', v, hf, h => by
      cases v with
      | none => trivial
      | some a =>
          simp only [layEnc, List.length_cons] at h
          exact pqCapAbs_sat_of_layEnc c L' a hf (by omega)
  | _, .sum L1 L2, v, hf, h => by
      simp only [layFlatNoNatB, Bool.and_eq_true] at hf
      cases v with
      | inl a =>
          simp only [layEnc, List.length_cons] at h
          exact pqCapAbs_sat_of_layEnc c L1 a hf.1 (by omega)
      | inr b =>
          simp only [layEnc, List.length_cons] at h
          exact pqCapAbs_sat_of_layEnc c L2 b hf.2 (by omega)
  | _, .prod L1 L2, v, hf, h => by
      simp only [layFlatNoNatB, Bool.and_eq_true] at hf
      simp only [layEnc, List.length_append] at h
      exact ⟨pqCapAbs_sat_of_layEnc c L1 v.1 hf.1 (by omega),
             pqCapAbs_sat_of_layEnc c L2 v.2 hf.2 (by omega)⟩
  | _, .nat, _, hf, _ | _, .natFix _, _, hf, _
  | _, .list _, _, hf, _ | _, .tag _, _, hf, _ => nomatch hf

/-! ## §4. Universal `AutoOK` Transfers Across `reSampC` -/

theorem autoOK_reSampC {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} (f : Computational.Proofs.WordRAM.Compile.ReSamp.SampFn I)
    (hfSupp : ∀ s x, support (f s x) = support (I.smp.samp s x))
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {opW : (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → ℕ}
    {qW : (g : I.Tag) → (I.dom g).denote → ℕ}
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {ε : AbsEnv pqBaseAbs Γ} {c : Comp pqAtomicOps I Γ t}
    {U : AbsVal pqBaseAbs t} {workCap : ℕ}
    (h : AutoOK w sEnc pqBaseAbs A Q ⟨opW, fun _ _ => 6, qW⟩ ε c U workCap) :
    AutoOK (I := reSampI I f) w sEnc pqBaseAbs (A : AnsPred (reSampI I f))
      (Q : ∀ g : (reSampI I f).Tag, ((reSampI I f).dom g).denote → Prop)
      ⟨opW, fun _ _ => 6, qW⟩ ε (reSampC f c) U workCap := by
  intro ρ hF hρ
  obtain ⟨hFits, hSat, hQFit, hDyn⟩ := h ρ hF hρ
  have hSupp : ∀ {Δ : List (Ty pqAtomicSig)} {u : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps I Δ u) (σ : Env Δ),
      gsupp (reSampI I f) (A : AnsPred (reSampI I f)) (wireEval (reSampC f cm) σ) =
      gsupp I A (wireEval cm σ) := fun cm σ =>
    gsupp_reSampC_eq f hfSupp A cm σ
  have hFitsR : compFitsW (I := reSampI I f) w sEnc (A : AnsPred (reSampI I f)) (reSampC f c) ρ := by
    clear hSat hQFit hDyn h hρ hF ε U workCap Q opW qW
    induction c with
    | ret e => exact hFits
    | bind c k ihc ihk =>
        refine ⟨ihc ρ hFits.1, fun a ha => ?_⟩
        rw [hSupp c ρ] at ha
        exact ⟨(hFits.2 a ha).1, ihk (.cons a ρ) (hFits.2 a ha).2⟩
    | ite b c d ihc ihd =>
        refine ⟨hFits.1, ?_⟩
        cases hb : b.eval ρ
        · simpa only [hb, Bool.false_eq_true, ↓reduceIte] using ihd ρ (by simpa only [hb, Bool.false_eq_true, ↓reduceIte] using hFits.2)
        · simpa only [hb, ↓reduceIte] using ihc ρ (by simpa only [hb, ↓reduceIte] using hFits.2)
    | caseOpt e n s ihn ihs =>
        refine ⟨hFits.1, ?_⟩
        cases he : e.eval ρ with
        | none => simpa only [he] using ihn ρ (by simpa only [he] using hFits.2)
        | some a => simpa only [he] using ihs (.cons a ρ) (by simpa only [he] using hFits.2)
    | caseSum e l r ihl ihr =>
        refine ⟨hFits.1, ?_⟩
        cases he : e.eval ρ with
        | inl a => simpa only [he] using ihl (.cons a ρ) (by simpa only [he] using hFits.2)
        | inr b => simpa only [he] using ihr (.cons b ρ) (by simpa only [he] using hFits.2)
    | sample s e =>
        refine ⟨hFits.1, fun y hy => hFits.2 y ?_⟩
        change y ∈ support (f s (e.eval ρ)) at hy
        rwa [hfSupp s (e.eval ρ)] at hy
    | query g e => exact hFits
    | iter n e body ih =>
        refine ⟨hFits.1, hFits.2.1, fun j hj a ha => ?_⟩
        have ha' : a ∈ gsupp I A (ReductionDsl.iterM (fun x => wireEval body (.cons x ρ)) j (e.eval ρ)) := by
          have hE := hSupp (.iter j e body) ρ
          simpa only [reSampC, wireEval] using hE ▸ ha
        exact ⟨(hFits.2.2 j hj a ha').1, ih (.cons a ρ) (hFits.2.2 j hj a ha').2⟩
    | findM K l p ih =>
        refine ⟨hFits.1, hFits.2.1, fun x hx => ih (.cons x ρ) (hFits.2.2 x hx)⟩
    | anyM K l p ih =>
        refine ⟨hFits.1, hFits.2.1, fun x hx => ih (.cons x ρ) (hFits.2.2 x hx)⟩
    | mapM K l bf ih =>
        refine ⟨hFits.1, hFits.2.1, fun x hx => ih (.cons x ρ) (hFits.2.2 x hx)⟩
    | consumeFirstM K l p mk ih =>
        refine ⟨hFits.1, hFits.2.1, fun x hx => ⟨ih (.cons x ρ) (hFits.2.2 x hx).1, (hFits.2.2 x hx).2⟩⟩
    | foldM K l z bf ih =>
        refine ⟨hFits.1, hFits.2.1, hFits.2.2.1, fun m hm x hx acc hacc => ?_⟩
        have hacc' : acc ∈ gsupp I A (ReductionDsl.foldML
            (fun y b => wireEval bf (.cons y (.cons b ρ))) (z.eval ρ) ((l.eval ρ).take m)) := by
          have hE := hSupp (.foldM m l z bf) ρ
          simpa only [reSampC, wireEval] using hE ▸ hacc
        exact ⟨(hFits.2.2.2 m hm x hx acc hacc').1,
               ih (.cons x (.cons acc ρ)) (hFits.2.2.2 m hm x hx acc hacc').2⟩
  have hDynR : dynX (I := reSampI I f) (A : AnsPred (reSampI I f))
      ⟨opW, fun _ _ => 6, qW⟩ (reSampC f c) ρ =
      dynX A ⟨opW, fun _ _ => 6, qW⟩ c ρ := by
    clear hFits hFitsR hSat hQFit hDyn h hρ hF ε U workCap Q
    induction c with
    | ret e => rfl
    | bind c k ihc ihk =>
        simp only [reSampC, dynX, ihc ρ, hSupp c ρ]
        simp only [ihk]
    | ite b c d ihc ihd => simp only [reSampC, dynX, ihc ρ, ihd ρ]
    | caseOpt e n s ihn ihs =>
        simp only [reSampC, dynX]
        cases e.eval ρ <;> simp [ihn, ihs]
    | caseSum e l r ihl ihr =>
        simp only [reSampC, dynX]
        cases e.eval ρ <;> simp [ihl, ihr]
    | sample s e => rfl
    | query g e => rfl
    | iter n e body ih =>
        have hS : ∀ k, gsupp (reSampI I f) (A : AnsPred (reSampI I f))
            (ReductionDsl.iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) =
            gsupp I A (ReductionDsl.iterM (fun a => wireEval body (.cons a ρ)) k (e.eval ρ)) :=
          fun k => by simpa only [reSampC, wireEval] using hSupp (.iter k e body) ρ
        simp only [reSampC, dynX, hS, ih]
    | findM K l p ih | anyM K l p ih | mapM K l p ih | consumeFirstM K l p _ ih =>
        simp only [reSampC, dynX, ih]
    | foldM K l z bf ih =>
        have hS : ∀ k, gsupp (reSampI I f) (A : AnsPred (reSampI I f))
            (ReductionDsl.foldML
              (fun x acc => wireEval (reSampC f bf) (.cons x (.cons acc ρ)))
              (z.eval ρ) ((l.eval ρ).take k)) =
            gsupp I A (ReductionDsl.foldML
              (fun x acc => wireEval bf (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take k)) :=
          fun k => by simpa only [reSampC, wireEval] using hSupp (.foldM k l z bf) ρ
        simp only [reSampC, dynX, hS, ih]
  refine ⟨hFitsR, fun y hy => hSat y (hSupp c ρ ▸ hy),
    (compQFit_reSampC_iff f hfSupp A Q c ρ).mpr hQFit,
    hDynR ▸ hDyn⟩

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAutoBase
