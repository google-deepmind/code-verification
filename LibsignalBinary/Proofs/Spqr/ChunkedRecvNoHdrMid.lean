/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Auth
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Poly
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid2 -- proof-setup: allow-public-import

/-!
# SPQR v1.6.0 `NoHeaderReceived::recv_hdr_chunk` Entry-Mid `0x140..0x27c` (`ChunkedRecvNoHdrMid`)

Proves `0x140..0x27c` of `noHdrRecvHdrChunkAtom` (64-byte `hdr` copy, 50-store
`PolyDecoder.new 1152` frame initialization, `hdrLabelAtom` `.rodata` slice setup, and
`slice::concat`), chaining into `ChunkedRecvNoHdrMid2.no_hdr_mid_27c_reaches` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit regsOwn StackBelow Reaches
  ptsTo_nil ptsTo_append ptsToUninit_add
  sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left pers_dup
)
open Carbon.Pure (readSlice)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.HMAC (toBEBytes hmacWith)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch Chunk PolyDecoder Authenticator MlKem
  compare_prefix spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (PolyDecoderOwn)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (reaches_materialize_4th reaches_materialize_5th)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement optAllocPhysCost optAllocSlotsCost
  hdrLabelAtom hdrLabelAtom_bytes noHdrRecvHdrChunkAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (NoHdrRecvHdrResOwn)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrPure (
  ekDecBucketBytes ekDecBytes ekDecBuckets_length
  leBytes64_rev64_eq_toBEBytes8 SimdEq
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrCmp (reaches_perm_tail)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrVec (
  vecHdrBytes SpqrByteVecBufOwn NoHdrExitStackOwn
  spqrByteVecBufOwn_split
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrEnd (doneRes)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid2 (errMacRes no_hdr_mid_27c_reaches)

attribute [local simp]
  Carbon.Pure.leBytes16_length Carbon.Pure.leBytes32_length
  Carbon.Pure.leBytes64_length Carbon.Pure.leBytes128_length

private theorem leBytes64_len (w : BitVec 64) : (leBytes64 w).length = 8 := rfl

private theorem readSlice_vecHdr_8_pair (cap : Nat) (ptr : BitVec 64) (len : Nat) :
    word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 0 = ptr ∧
      word64OfBytesLE (readSlice (vecHdrBytes cap ptr len) 8 16) 8 = BitVec.ofNat 64 len := by
  have hr :
      readSlice (vecHdrBytes cap ptr len) 8 16 =
        leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 len) := by
    unfold vecHdrBytes readSlice
    simp only [List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [leBytes64_len]),
        List.drop_eq_nil_of_le (by rw [leBytes64_len]), List.nil_append,
        List.take_of_length_le (by rw [List.length_append, leBytes64_len, leBytes64_len])]
  rw [hr]
  exact ⟨Carbon.word64OfBytesLE_append_leBytes64_zero _ _,
    (Carbon.word64OfBytesLE_append_leBytes64_eight ptr _).trans
      (Carbon.word64OfBytesLE_leBytes64 _)⟩

private def ekBucketAtoms (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 =>
    ptsTo base .full (leBytes64 0#64) ∗
    ptsTo (base + 8#64) .full (leBytes64 2#64) ∗
    ptsTo (base + 16#64) .full (leBytes64 0#64) ∗
    ekBucketAtoms (base + 24#64) k

private theorem ekBucketAtoms_eq_ptsTo (k : Nat) (base : BitVec 64)
    (hbnd : base.toNat + 24 * k ≤ 2 ^ 64) :
    ekBucketAtoms base k =
      ptsTo base .full (List.replicate k ekDecBucketBytes).flatten := by
  induction k generalizing base with
  | zero =>
    simp [ekBucketAtoms, ptsTo_nil]
  | succ k ih =>
    have hnext : (base + 24#64).toNat + 24 * k ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 24) (n2 := 24 * k) (by omega)
    have htail_len : (List.replicate k ekDecBucketBytes).flatten.length = 24 * k := by
      simp [ekDecBucketBytes]; omega
    dsimp only [ekBucketAtoms, List.replicate_succ, List.flatten_cons]
    rw [ih (base + 24#64) hnext]
    conv_rhs =>
      rw [ptsTo_append (by rw [htail_len]; change 24 + 24 * k ≤ 2 ^ 64; omega)]
    unfold ekDecBucketBytes
    have hb24 :
        ptsTo base .full (leBytes64 0#64 ++ leBytes64 2#64 ++ leBytes64 0#64) =
          (ptsTo base .full (leBytes64 0#64) ∗
            ptsTo (base + 8#64) .full (leBytes64 2#64) ∗
            ptsTo (base + 16#64) .full (leBytes64 0#64)) := by
      rw [List.append_assoc, ptsTo_append (by decide), ptsTo_append (by decide)]
      simp only [leBytes64_len, BitVec.add_assoc]; rfl
    rw [hb24]
    change _ = ((ptsTo base .full (leBytes64 0#64) ∗
      ptsTo (base + 8#64) .full (leBytes64 2#64) ∗
      ptsTo (base + 16#64) .full (leBytes64 0#64)) ∗
      ptsTo (base + 24#64) .full (List.replicate k _).flatten)
    simp only [Carbon.sepConj_assoc]

private theorem ekDec_50atoms_merge (sp0 : BitVec 64) {pad7Ek : List (BitVec 8)}
    (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64) (hpad7 : pad7Ek.length = 7) :
    (ekBucketAtoms (sp0 + 0x200#64) 16 ∗
      ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
      ptsTo (sp0 + 0x388#64) .full [0#8] ∗
      ptsTo (sp0 + 0x389#64) .full pad7Ek) =
      ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) := by
  have hbnd : (sp0 + 0x200#64).toNat + 0x190 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x200) (n2 := 0x190) (by omega)
  rw [ekBucketAtoms_eq_ptsTo 16 (sp0 + 0x200#64) (by omega)]
  unfold ekDecBytes
  have hl16 : (leBytes64 576#64 ++ ([0#8] ++ pad7Ek)).length = 16 := by
    rw [List.length_append, List.length_append, leBytes64_len, List.length_singleton, hpad7]
  conv_rhs =>
    rw [List.append_assoc, List.append_assoc,
        ptsTo_append (by rw [ekDecBuckets_length, hl16]; decide),
        ptsTo_append (by rw [List.length_append, leBytes64_len, List.length_singleton, hpad7]; decide),
        ptsTo_append (by rw [List.length_singleton, hpad7]; decide)]
  rw [ekDecBuckets_length]
  simp only [leBytes64_len, List.length_singleton, BitVec.add_assoc]; rfl

private def ekBucketUninit (base : BitVec 64) : Nat → SepProp
  | 0 => emp
  | k + 1 =>
    ptsToUninit base 8 ∗
    ptsToUninit (base + 8#64) 8 ∗
    ptsToUninit (base + 16#64) 8 ∗
    ekBucketUninit (base + 24#64) k

private theorem ekBucketUninit_eq (k : Nat) (base : BitVec 64)
    (hbnd : base.toNat + 24 * k ≤ 2 ^ 64) :
    ekBucketUninit base k = ptsToUninit base (24 * k) := by
  induction k generalizing base with
  | zero => simp [ekBucketUninit]
  | succ k ih =>
    have hnext : (base + 24#64).toNat + 24 * k ≤ 2 ^ 64 :=
      add_ofNat_bound (n1 := 24) (n2 := 24 * k) (by omega)
    dsimp only [ekBucketUninit]
    rw [ih (base + 24#64) hnext]
    conv_rhs =>
      rw [show 24 * (k + 1) = 8 + (8 + (8 + 24 * k)) by omega,
          ptsToUninit_add (by omega), ptsToUninit_add (by omega),
          ptsToUninit_add (by omega)]
    simp only [BitVec.add_assoc]; rfl

private def ekFlatUninit48 (sp0 : BitVec 64) : SepProp :=
    ptsToUninit (sp0 + 0x200#64) 8 ∗
    ptsToUninit (sp0 + 0x208#64) 8 ∗
    ptsToUninit (sp0 + 0x210#64) 8 ∗
    ptsToUninit (sp0 + 0x218#64) 8 ∗
    ptsToUninit (sp0 + 0x220#64) 8 ∗
    ptsToUninit (sp0 + 0x228#64) 8 ∗
    ptsToUninit (sp0 + 0x230#64) 8 ∗
    ptsToUninit (sp0 + 0x238#64) 8 ∗
    ptsToUninit (sp0 + 0x240#64) 8 ∗
    ptsToUninit (sp0 + 0x248#64) 8 ∗
    ptsToUninit (sp0 + 0x250#64) 8 ∗
    ptsToUninit (sp0 + 0x258#64) 8 ∗
    ptsToUninit (sp0 + 0x260#64) 8 ∗
    ptsToUninit (sp0 + 0x268#64) 8 ∗
    ptsToUninit (sp0 + 0x270#64) 8 ∗
    ptsToUninit (sp0 + 0x278#64) 8 ∗
    ptsToUninit (sp0 + 0x280#64) 8 ∗
    ptsToUninit (sp0 + 0x288#64) 8 ∗
    ptsToUninit (sp0 + 0x290#64) 8 ∗
    ptsToUninit (sp0 + 0x298#64) 8 ∗
    ptsToUninit (sp0 + 0x2a0#64) 8 ∗
    ptsToUninit (sp0 + 0x2a8#64) 8 ∗
    ptsToUninit (sp0 + 0x2b0#64) 8 ∗
    ptsToUninit (sp0 + 0x2b8#64) 8 ∗
    ptsToUninit (sp0 + 0x2c0#64) 8 ∗
    ptsToUninit (sp0 + 0x2c8#64) 8 ∗
    ptsToUninit (sp0 + 0x2d0#64) 8 ∗
    ptsToUninit (sp0 + 0x2d8#64) 8 ∗
    ptsToUninit (sp0 + 0x2e0#64) 8 ∗
    ptsToUninit (sp0 + 0x2e8#64) 8 ∗
    ptsToUninit (sp0 + 0x2f0#64) 8 ∗
    ptsToUninit (sp0 + 0x2f8#64) 8 ∗
    ptsToUninit (sp0 + 0x300#64) 8 ∗
    ptsToUninit (sp0 + 0x308#64) 8 ∗
    ptsToUninit (sp0 + 0x310#64) 8 ∗
    ptsToUninit (sp0 + 0x318#64) 8 ∗
    ptsToUninit (sp0 + 0x320#64) 8 ∗
    ptsToUninit (sp0 + 0x328#64) 8 ∗
    ptsToUninit (sp0 + 0x330#64) 8 ∗
    ptsToUninit (sp0 + 0x338#64) 8 ∗
    ptsToUninit (sp0 + 0x340#64) 8 ∗
    ptsToUninit (sp0 + 0x348#64) 8 ∗
    ptsToUninit (sp0 + 0x350#64) 8 ∗
    ptsToUninit (sp0 + 0x358#64) 8 ∗
    ptsToUninit (sp0 + 0x360#64) 8 ∗
    ptsToUninit (sp0 + 0x368#64) 8 ∗
    ptsToUninit (sp0 + 0x370#64) 8 ∗
    ptsToUninit (sp0 + 0x378#64) 8

private def ekMidAtoms48 (sp0 : BitVec 64) : SepProp :=
    ptsToUninit (sp0 + 0x200#64) 8 ∗
    ptsToUninit (sp0 + 0x208#64) 8 ∗
    ptsTo (sp0 + 0x210#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x218#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x220#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x228#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x230#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x238#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x240#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x248#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x250#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x258#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x260#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x268#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x270#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x278#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x280#64) 8 ∗
    ptsToUninit (sp0 + 0x288#64) 8 ∗
    ptsToUninit (sp0 + 0x290#64) 8 ∗
    ptsToUninit (sp0 + 0x298#64) 8 ∗
    ptsTo (sp0 + 0x2a0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2a8#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x2b0#64) 8 ∗
    ptsToUninit (sp0 + 0x2b8#64) 8 ∗
    ptsToUninit (sp0 + 0x2c0#64) 8 ∗
    ptsToUninit (sp0 + 0x2c8#64) 8 ∗
    ptsTo (sp0 + 0x2d0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2d8#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x2e0#64) 8 ∗
    ptsToUninit (sp0 + 0x2e8#64) 8 ∗
    ptsToUninit (sp0 + 0x2f0#64) 8 ∗
    ptsToUninit (sp0 + 0x2f8#64) 8 ∗
    ptsTo (sp0 + 0x300#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x308#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x310#64) 8 ∗
    ptsToUninit (sp0 + 0x318#64) 8 ∗
    ptsToUninit (sp0 + 0x320#64) 8 ∗
    ptsToUninit (sp0 + 0x328#64) 8 ∗
    ptsTo (sp0 + 0x330#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x338#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x340#64) 8 ∗
    ptsToUninit (sp0 + 0x348#64) 8 ∗
    ptsToUninit (sp0 + 0x350#64) 8 ∗
    ptsToUninit (sp0 + 0x358#64) 8 ∗
    ptsTo (sp0 + 0x360#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x368#64) .full (leBytes64 0#64) ∗
    ptsToUninit (sp0 + 0x370#64) 8 ∗
    ptsToUninit (sp0 + 0x378#64) 8

private def ekFlatAtoms (sp0 : BitVec 64) : SepProp :=
    ptsTo (sp0 + 0x200#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x208#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x210#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x218#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x220#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x228#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x230#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x238#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x240#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x248#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x250#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x258#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x260#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x268#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x270#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x278#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x280#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x288#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x290#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x298#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x2a0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2a8#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2b0#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x2b8#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2c0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2c8#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x2d0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2d8#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2e0#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x2e8#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2f0#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x2f8#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x300#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x308#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x310#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x318#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x320#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x328#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x330#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x338#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x340#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x348#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x350#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x358#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x360#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x368#64) .full (leBytes64 0#64) ∗
    ptsTo (sp0 + 0x370#64) .full (leBytes64 2#64) ∗
    ptsTo (sp0 + 0x378#64) .full (leBytes64 0#64)

private theorem ekDec_uninit384_flat (sp0 : BitVec 64)
    (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64) :
    ptsToUninit (sp0 + 0x200#64) 384 = ekFlatUninit48 sp0 := by
  have hbnd : (sp0 + 0x200#64).toNat + 24 * 16 ≤ 2 ^ 64 :=
    add_ofNat_bound (n1 := 0x200) (n2 := 384) (by omega)
  rw [← ekBucketUninit_eq 16 (sp0 + 0x200#64) hbnd]
  dsimp only [ekBucketUninit, ekFlatUninit48]
  simp only [Carbon.sepConj_emp, BitVec.add_assoc]
  rfl

private theorem ekDec_50atoms_flat (sp0 : BitVec 64) {pad7Ek : List (BitVec 8)}
    (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64) (hpad7 : pad7Ek.length = 7) :
    (ekFlatAtoms sp0 ∗
      ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
      ptsTo (sp0 + 0x388#64) .full [0#8] ∗
      ptsTo (sp0 + 0x389#64) .full pad7Ek) =
      ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) := by
  have heq : ekFlatAtoms sp0 = ekBucketAtoms (sp0 + 0x200#64) 16 := by
    dsimp only [ekFlatAtoms, ekBucketAtoms]
    simp only [Carbon.sepConj_emp, BitVec.add_assoc]
    rfl
  rw [heq]
  exact ekDec_50atoms_merge sp0 hsp_bnd hpad7

attribute [local irreducible] ekDecBytes

private theorem ekDec_init_1c8_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (sp0 : BitVec 64) {pad7Ek : List (BitVec 8)}
    (hsp_al : sp0.toNat % 16 = 0)
    (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64) (hpad7 : pad7Ek.length = 7)
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp0) (hx8 : rb.x8 = 2#64)
    (hcont : Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x22c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x1c8#64)
      (ctx ∗ regsOwn rb ∗ ekMidAtoms48 sp0 ∗
        ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
        ptsToUninit (sp0 + 0x388#64) 1 ∗
        ptsTo (sp0 + 0x389#64) .full pad7Ek ∗ R) post := by
  have _ := hsp_al
  have hrb : rb = { rb with sp := sp0, x8 := 2#64 } := by
    cases rb; dsimp only at hsp hx8; subst hsp hx8; rfl
  rw [hrb]
  dsimp only [ekMidAtoms48]
  sym_steps to 0x22c
  rw [show BitVec.truncate 8 0#64 = 0#8 from rfl]
  rw [← hrb]
  apply reaches_perm_tail
  · exact hcont
  · have hm := ekDec_50atoms_flat sp0 hsp_bnd hpad7
    rw [← hm]
    dsimp only [ekFlatAtoms]
    sep_perm

private theorem ekDec_init_168_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (sp0 : BitVec 64) {pad7Ek : List (BitVec 8)}
    (hsp_al : sp0.toNat % 16 = 0)
    (hsp_bnd : sp0.toNat + 0x610 ≤ 2 ^ 64) (hpad7 : pad7Ek.length = 7)
    (rb : MachineRegs) (R : SepProp) {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp0) (hx8 : rb.x8 = 2#64)
    (hcont : Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x22c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (sp0 + 0x200#64) .full (ekDecBytes pad7Ek) ∗ R) post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x168#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (sp0 + 0x200#64) 384 ∗
        ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
        ptsToUninit (sp0 + 0x388#64) 1 ∗
        ptsTo (sp0 + 0x389#64) .full pad7Ek ∗ R) post := by
  have _ := hsp_al
  rw [ekDec_uninit384_flat sp0 hsp_bnd]
  have hrb : rb = { rb with sp := sp0, x8 := 2#64 } := by
    cases rb; dsimp only at hsp hx8; subst hsp hx8; rfl
  rw [hrb]
  dsimp only [ekFlatUninit48]
  sym_steps to 0x1c8
  rw [← hrb]
  apply reaches_perm_tail
  · exact ekDec_init_1c8_reaches hcode sp0 hsp_al hsp_bnd hpad7 rb R hsp hx8 hcont
  · dsimp only [ekMidAtoms48]; sep_perm

private theorem hdr64_copy_merge (hdrPtr : BitVec 64) {hdr : List (BitVec 8)}
    (hhdr64 : hdr.length = 64) (_hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full
        (leBytes128 (word128OfBytesLE (readSlice hdr 0 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice hdr 0 32) 16)) ∗
      ptsTo (hdrPtr + 32#64) .full
        (leBytes128 (word128OfBytesLE (readSlice hdr 32 32) 0) ++
          leBytes128 (word128OfBytesLE (readSlice hdr 32 32) 16))) =
      ptsTo hdrPtr .full hdr := by
  have hr0 : (readSlice hdr 0 32).length = 32 := by
    unfold readSlice; simp [hhdr64]
  have hr32 : (readSlice hdr 32 32).length = 32 := by
    unfold readSlice; simp [hhdr64]
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega),
      Carbon.Pure.leBytes128_word128OfBytesLE (by omega)]
  simp only [List.drop_zero]
  have ht0 : ((readSlice hdr 0 32).drop 16).take 16 = (readSlice hdr 0 32).drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hr0])
  have ht32 : ((readSlice hdr 32 32).drop 16).take 16 = (readSlice hdr 32 32).drop 16 :=
    List.take_of_length_le (by rw [List.length_drop, hr32])
  rw [ht0, ht32, List.take_append_drop, List.take_append_drop]
  have hs0 : readSlice hdr 0 32 = hdr.take 32 := by unfold readSlice; simp
  have hs32 : readSlice hdr 32 32 = hdr.drop 32 := by
    unfold readSlice; exact List.take_of_length_le (by rw [List.length_drop, hhdr64])
  rw [hs0, hs32]
  have htl : (hdr.take 32).length = 32 := List.length_take_of_le (by omega)
  conv_rhs => rw [← List.take_append_drop 32 hdr]
  rw [ptsTo_append (by rw [htl, List.length_drop, hhdr64]; omega), htl]
/-! ## Full Entry-of-Mid `0x140..0x434` (`no_hdr_mid_140_reaches`) -/

theorem no_hdr_mid_140_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (hpl : SpqrRecvPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded noHdrRecvHdrChunkAtom pl)
    (hro_hdr : ctx ⊢ RODataAtomLoaded hdrLabelAtom pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (outPtr sp0 hdrPtr macPtr hdrFullPtr rootPtr macKeyPtr : BitVec 64)
    (rootCap macKeyCap hdrFullCap : Nat)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (chunk : Chunk)
    (hdr mac hdrFull : List (BitVec 8))
    (dec' : PolyDecoder) (pa0 sa0 stackCap : Nat)
    (hep : ep = self.uc.epoch)
    (hout_bnd : outPtr.toNat + 0x1e0 ≤ 2 ^ 64)
    (hsp_al : sp0.toNat % 16 = 0) (hsp_bnd : sp0.toNat + 0x670 ≤ 2 ^ 64)
    (hhdr64 : hdr.length = 64) (hhdr_nz : hdrPtr ≠ 0#64) (hhdr_bnd : hdrPtr.toNat + 64 ≤ 2 ^ 64)
    (hhf_eq : hdrFull = hdr ++ mac)
    (hmac_eq : mac.length = hdrFull.length - 64) (hmac_le : mac.length ≤ 32)
    (hmac_nz : macPtr ≠ 0#64) (hmac_bnd : mac.length = 0 ∨ macPtr.toNat + mac.length ≤ 2 ^ 64)
    (hhf_ge : 64 ≤ hdrFull.length)
    (hr_le : self.uc.auth.rootKey.length ≤ rootCap) (hr_cap : rootCap < 2 ^ 63)
    (hr_nz : rootPtr ≠ 0#64) (hr_bnd : rootPtr.toNat + rootCap ≤ 2 ^ 64)
    (hm_lt32 : self.uc.auth.macKey.length < 2 ^ 32)
    (hm_le : self.uc.auth.macKey.length ≤ macKeyCap) (hm_cap : macKeyCap < 2 ^ 63)
    (hm_nz : macKeyPtr ≠ 0#64) (hm_bnd : macKeyPtr.toNat + macKeyCap ≤ 2 ^ 64)
    (hhf_le : hdrFull.length ≤ hdrFullCap) (hhf_cap : hdrFullCap < 2 ^ 63)
    (hhf_nz : hdrFullPtr ≠ 0#64) (hhf_bnd : hdrFullPtr.toNat + hdrFullCap ≤ 2 ^ 64)
    (hpa_need : mallocPhysCost 105 + deps.hmacPhysNeed ≤ pa0)
    (hsa_need : mallocSlotsCost 105 + deps.hmacSlotsNeed ≤ sa0)
    (hsn_mc : 16 ≤ stackCap)
    (hsn_cat3 : deps.concat3SN ≤ stackCap)
    (hsn_hmac : deps.hmacSN ≤ stackCap)
    (hsn_dealloc : deps.deallocSN ≤ stackCap)
    (hsn_drop : deps.dropSortedSet16SN ≤ stackCap)
    (hok_eq :
      compare_prefix mac ((hmacWith F self.uc.auth.macKey
        (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) = 0#8 →
        self.recv_hdr_chunk ep chunk = doneRes F self.uc.auth hdr ep)
    (herr_eq :
      compare_prefix mac ((hmacWith F self.uc.auth.macKey
        (Authenticator.hdrLabel ++ toBEBytes 8 ep ++ hdr)).take 32) ≠ 0#8 →
        self.recv_hdr_chunk ep chunk = errMacRes F)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (R : SepProp)
    (hsp : rb.sp = sp0) (hx29 : rb.x29 = sp0 + 0x610#64)
    (hx0 : rb.x0 = hdrPtr)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = BitVec.ofNat 64 hdrFullCap)
    (hx21 : rb.x21 = hdrFullPtr) (hx22 : rb.x22 = BitVec.ofNat 64 mac.length)
    (hx23 : rb.x23 = macPtr) (hx24 : rb.x24 = ep)
    (hx26 : rb.x26 = BitVec.ofNat 64 hdrFull.length)
    (hcont : ∀ (rb' : MachineRegs) (pa' sa' : Nat),
      rb'.sp = sp0 →
      SimdEq rb rb' →
      pa0 - (mallocPhysCost 105 + deps.hmacPhysNeed) ≤ pa' →
      sa0 - (mallocSlotsCost 105 + deps.hmacSlotsNeed) ≤ sa' →
      Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x4dc#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow sp0 stackCap ∗
          NoHdrRecvHdrResOwn m.Block outPtr .full (self.recv_hdr_chunk ep chunk) ∗
          NoHdrExitStackOwn sp0 ∗
          ptsToUninit (sp0 + 0x50#64) 8 ∗
          ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
          m.Heap pa' sa' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr noHdrRecvHdrChunkAtom.id + 0x140#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp0 stackCap ∗
        ptsToUninit outPtr 0x1e0 ∗
        ptsToUninit (sp0 + 0x8#64) 8 ∗
        ptsToUninit (sp0 + 0x10#64) 8 ∗
        ptsTo (sp0 + 0x20#64) .full
          (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length ++
            vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length) ∗
        ptsTo (sp0 + 0x50#64) .full (leBytes64 self.uc.epoch) ∗
        PolyDecoderOwn m.Block (sp0 + 0x58#64) .full dec' ∗
        ptsToUninit (sp0 + 0x200#64) 0x190 ∗
        ptsToUninit (sp0 + 0x390#64) 0x50 ∗
        ptsToUninit (sp0 + 0x5a8#64) 0x58 ∗
        ptsToUninit hdrPtr 64 ∗ m.Block hdrPtr 64 ∗
        (if mac.length = 0 then emp else ptsTo macPtr .full mac ∗ m.Block macPtr mac.length) ∗
        SpqrByteVecBufOwn m.Block rootCap rootPtr self.uc.auth.rootKey ∗
        SpqrByteVecBufOwn m.Block macKeyCap macKeyPtr self.uc.auth.macKey ∗
        SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull ∗
        m.Heap pa0 sa0 ∗ R)
      post := by
  have hven278 : pl.veneerAt noHdrRecvHdrChunkAtom.id 0x278 = none := hpl.ven_no_hdr 0x278 (by decide)
  have hv_r_len : (vecHdrBytes rootCap rootPtr self.uc.auth.rootKey.length).length = 24 := rfl
  have hv_m_len : (vecHdrBytes macKeyCap macKeyPtr self.uc.auth.macKey.length).length = 24 := rfl
  have hek_u_split :
      ptsToUninit (sp0 + 0x200#64) 0x190 =
        (ptsToUninit (sp0 + 0x200#64) 384 ∗ ptsToUninit (sp0 + 0x380#64) 8 ∗
          ptsToUninit (sp0 + 0x388#64) 1 ∗ ptsToUninit (sp0 + 0x389#64) 7) := by
    change ptsToUninit (sp0 + 0x200#64) (384 + (8 + (1 + 7))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have h5a8_u_split :
      ptsToUninit (sp0 + 0x5a8#64) 0x58 =
        (ptsToUninit (sp0 + 0x5a8#64) 8 ∗
          ptsToUninit (sp0 + 0x5b0#64) 24 ∗
          ptsToUninit (sp0 + 0x5c8#64) 16 ∗
          ptsToUninit (sp0 + 0x5d8#64) 16 ∗
          ptsToUninit (sp0 + 0x5e8#64) 8 ∗
          ptsToUninit (sp0 + 0x5f0#64) 16) := by
    change ptsToUninit (sp0 + 0x5a8#64) (8 + (24 + (16 + (16 + (8 + 16))))) = _
    rw [ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide), ptsToUninit_add (by decide),
        ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hek_u_split, h5a8_u_split]
  refine reaches_materialize_4th outPtr 0x1e0 fun outInit480 hout_len => ?_
  apply reaches_perm_tail
  case hperm =>
    sep_rw [show (StackBelow sp0 stackCap ∗
        ptsToUninit (sp0 + 0x389#64) 7 ∗ ptsToUninit (sp0 + 0x390#64) 0x50) ⊢
      (StackBelow sp0 stackCap ∗
        ptsToUninit (sp0 + 0x389#64) 7 ∗ ptsToUninit (sp0 + 0x390#64) 0x50) from Entails.rfl]
    exact Entails.rfl
  · refine reaches_materialize_4th (sp0 + 0x389#64) 7 fun pad7Ek hpad7_ek => ?_
    refine reaches_materialize_5th (sp0 + 0x390#64) 0x50 fun scratch80 hscr_len => ?_
    · rw [spqrByteVecBufOwn_split m.Block hhf_le]
      have hhf_split :
          ptsTo hdrFullPtr .full hdrFull =
            (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac) := by
        rw [hhf_eq, ptsTo_append (by rw [hhdr64]; omega), hhdr64]
      rw [hhf_split]
      have hrb_eq :
          rb = { rb with
            sp := sp0, x29 := sp0 + 0x610#64, x0 := hdrPtr,
            x19 := outPtr, x20 := BitVec.ofNat 64 hdrFullCap,
            x21 := hdrFullPtr, x22 := BitVec.ofNat 64 mac.length,
            x23 := macPtr, x24 := ep, x26 := BitVec.ofNat 64 hdrFull.length } := by
        cases rb
        dsimp only at hsp hx29 hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx26
        subst hsp hx29 hx0 hx19 hx20 hx21 hx22 hx23 hx24 hx26
        rfl
      rw [hrb_eq]
      sym_steps to 0x14c
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 576#64) = 576#64 from rfl]
      sym_steps to 0x15c
      rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl]
      sym_steps to 0x168
      have hhdr_m := hdr64_copy_merge hdrPtr hhdr64 hhdr_bnd
      have hfold_hf :
          (ptsTo hdrFullPtr .full hdr ∗ ptsTo (hdrFullPtr + 64#64) .full mac ∗
            if hdrFullCap = 0 then emp
            else ptsToUninit (hdrFullPtr + BitVec.ofNat 64 hdrFull.length)
                (hdrFullCap - hdrFull.length) ∗
              m.Block hdrFullPtr hdrFullCap) =
          SpqrByteVecBufOwn m.Block hdrFullCap hdrFullPtr hdrFull := by
        rw [← Carbon.sepConj_assoc, ← hhf_split]
        exact (spqrByteVecBufOwn_split m.Block hhf_le).symm
      apply reaches_perm_tail
      case hperm =>
        sep_rw [Entails.of_eq hhdr_m, Entails.of_eq hfold_hf,
          show (ptsToUninit (sp0 + 0x200#64) 384 ∗
              ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
              ptsToUninit (sp0 + 0x388#64) 1 ∗
              ptsTo (sp0 + 0x389#64) .full pad7Ek) ⊢
            (ptsToUninit (sp0 + 0x200#64) 384 ∗
              ptsTo (sp0 + 0x380#64) .full (leBytes64 576#64) ∗
              ptsToUninit (sp0 + 0x388#64) 1 ∗
              ptsTo (sp0 + 0x389#64) .full pad7Ek) from Entails.rfl]
        exact Entails.rfl
      · apply ekDec_init_168_reaches hcode sp0 hsp_al (by omega) hpad7_ek _ _ ?hsp_ek ?hx8_ek
        case hsp_ek => rfl
        case hx8_ek => rfl
        sym_steps to 0x230
        have hx9_ep :
            word64OfBytesLE (readSlice (leBytes64 self.uc.epoch) 0 8) 0 = ep := by
          rw [show readSlice (leBytes64 self.uc.epoch) 0 8 = leBytes64 self.uc.epoch by
                unfold readSlice; simp,
              Carbon.word64OfBytesLE_leBytes64, hep]
        sym_branch hbr_ep
        · exfalso
          try rw [hx9_ep] at hbr_ep
          try rw [hep] at hbr_ep
          simp at hbr_ep
        · sym_steps to 0x278
          simp only [
            show BitVec.zeroExtend 64 (BitVec.truncate 32 3#64) = 3#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl,
            show BitVec.zeroExtend 64 (BitVec.truncate 32 64#64) = 64#64 from rfl]
          have hsub18 : sp0 + 0x610#64 - 0x18#64 = sp0 + 0x5f8#64 := by
            rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hsub60 : sp0 + 0x610#64 - 0x60#64 = sp0 + 0x5b0#64 := by
            rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          have hsub48 : sp0 + 0x610#64 - 0x48#64 = sp0 + 0x5c8#64 := by
            rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
          obtain ⟨hm_ptr_pair, hm_len_pair⟩ :=
            readSlice_vecHdr_8_pair macKeyCap macKeyPtr self.uc.auth.macKey.length
          rw [hsub18, hsub60, hsub48, hm_ptr_pair, hm_len_pair]
          have hro_ent :
              ctx ⊢ ⌜(pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64⌝ ∗
                (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) := by
            refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
            refine Entails.trans (sepConj_mono_right _
              (Entails.trans hro_hdr (roDataAtomLoaded_ptsTo_bounds (atom := hdrLabelAtom)))) ?_
            rw [hdrLabelAtom_bytes]
            refine Entails.trans (by sep_perm :
              (ctx ∗ ⌜(pl.atomAddr hdrLabelAtom.id).toNat % hdrLabelAtom.align.max 1 = 0 ∧
                (pl.atomAddr hdrLabelAtom.id).toNat + hdrLabelAtom.size ≤ 2 ^ 48⌝ ∗
                ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) ⊢
              ⌜(pl.atomAddr hdrLabelAtom.id).toNat % hdrLabelAtom.align.max 1 = 0 ∧
                (pl.atomAddr hdrLabelAtom.id).toNat + hdrLabelAtom.size ≤ 2 ^ 48⌝ ∗
                (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel)) ?_
            apply pure_sepConj_elim_left; rintro ⟨_, hb48⟩
            have hsz : Authenticator.hdrLabel.length = hdrLabelAtom.size := by decide
            exact pure_sepConj_intro_left (by omega) Entails.rfl
          refine Reaches.mono_pre (sepConj_mono_left _ hro_ent) ?_
          have hpulled_ro :
              ∀ {R_regs P_tail : SepProp},
                ((⌜(pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64⌝ ∗
                  (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel)) ∗
                  (R_regs ∗ P_tail)) ⊢
                ⌜(pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64⌝ ∗
                  (ctx ∗ R_regs ∗
                    (ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel ∗ P_tail)) := by
            intro R_regs P_tail; sep_perm
          refine Reaches.mono_pre hpulled_ro (Reaches.pure_left fun hlbl_bnd => ?_)
          have h5c8_pair :
              ∀ (aid : Carbon.ObjLink.AtomId), aid = hdrLabelAtom.id →
                ptsTo (sp0 + 0x5c8#64) .full (leBytes64 (pl.atomAddr aid) ++ leBytes64 33#64) =
                  (ptsToU64 (sp0 + 0x5c8#64) .full (pl.atomAddr hdrLabelAtom.id) ∗
                    ptsToU64 (sp0 + 0x5d0#64) .full (BitVec.ofNat 64 Authenticator.hdrLabel.length)) := by
            rintro _ rfl; unfold ptsToU64
            have h33 : BitVec.ofNat 64 Authenticator.hdrLabel.length = 33#64 := rfl
            rw [h33, ptsTo_append (by rw [leBytes64_len, leBytes64_len]; decide)]
            simp only [leBytes64_len, BitVec.add_assoc]; rfl
          have h5d8_pair :
              ptsTo (sp0 + 0x5d8#64) .full (leBytes64 (sp0 + 0x5f8#64) ++ leBytes64 8#64) =
                (ptsToU64 (sp0 + 0x5d8#64) .full (sp0 + 0x5f8#64) ∗
                  ptsToU64 (sp0 + 0x5e0#64) .full (BitVec.ofNat 64 (toBEBytes 8 ep).length)) := by
            unfold ptsToU64
            have h8 : BitVec.ofNat 64 (toBEBytes 8 ep).length = 8#64 := by simp [toBEBytes]
            rw [h8, ptsTo_append (by rw [leBytes64_len, leBytes64_len]; decide)]
            simp only [leBytes64_len, BitVec.add_assoc]; rfl
          have h5e8_u64 :
              ptsTo (sp0 + 0x5e8#64) .full (leBytes64 hdrPtr) =
                ptsToU64 (sp0 + 0x5e8#64) .full hdrPtr := rfl
          have h5f0_pair :
              ptsTo (sp0 + 0x5f0#64) .full (leBytes64 64#64 ++ leBytes64 (rev64 ep)) =
                (ptsToU64 (sp0 + 0x5f0#64) .full (BitVec.ofNat 64 hdr.length) ∗
                  ptsTo (sp0 + 0x5f8#64) .full (toBEBytes 8 ep)) := by
            unfold ptsToU64
            have h64 : BitVec.ofNat 64 hdr.length = 64#64 := by rw [hhdr64]
            rw [h64, ptsTo_append (by rw [leBytes64_len, leBytes64_len]; decide),
                leBytes64_rev64_eq_toBEBytes8]
            simp only [leBytes64_len, BitVec.add_assoc]; rfl
          have h5b0_bnd : (sp0 + 0x5b0#64).toNat + 24 ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := 0x5b0) (n2 := 24) (by omega)
          have h5c8_bnd48 : (sp0 + 0x5c8#64).toNat + 48 ≤ 2 ^ 64 :=
            add_ofNat_bound (n1 := 0x5c8) (n2 := 48) (by omega)
          have h5f8_bnd : (sp0 + 0x5f8#64).toNat + (toBEBytes 8 ep).length ≤ 2 ^ 64 := by
            have hl : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
            rw [hl]; exact add_ofNat_bound (n1 := 0x5f8) (n2 := 8) (by omega)
          have htot105 :
              Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length = 105 := by
            have hlbl : Authenticator.hdrLabel.length = 33 := by decide
            have hbe : (toBEBytes 8 ep).length = 8 := by simp [toBEBytes]
            rw [hlbl, hbe, hhdr64]
          have hopt_phys :
              optAllocPhysCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) =
                mallocPhysCost 105 := by
            rw [htot105]; rfl
          have hopt_slots :
              optAllocSlotsCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) =
                mallocSlotsCost 105 := by
            rw [htot105]; rfl
          have htot_max :
              Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length ≤ MAX_MALLOC_REQ := by
            rw [htot105]; unfold MAX_MALLOC_REQ; decide
          apply reaches_perm_tail
          case hperm =>
            sep_rw [h5c8_pair]
            rw [h5d8_pair, h5e8_u64, h5f0_pair]
            exact Entails.rfl
          · have hcode_full :
                (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) ⊢
                  CodeAtomLoaded noHdrRecvHdrChunkAtom pl :=
              Entails.trans (by sep_cancel) hcode
            have hctx_full :
                (ctx ∗ ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel) ⊢ ctx := by
              sep_cancel
            have hdrop_lbl :
                ptsTo (pl.atomAddr hdrLabelAtom.id) .discarded Authenticator.hdrLabel ⊢ emp :=
              Carbon.affine_elim _
            have hcat3 := deps.slice_concat3_ok (sp0 + 0x5b0#64) (sp0 + 0x5c8#64)
              (pl.atomAddr hdrLabelAtom.id) (sp0 + 0x5f8#64) hdrPtr
              .full .discarded .full .full
              Authenticator.hdrLabel (toBEBytes 8 ep) hdr pa0 sa0
            have hpure_cat3 :
                (sp0 + 0x5b0#64).toNat + 24 ≤ 2 ^ 64 ∧
                (sp0 + 0x5c8#64).toNat + 48 ≤ 2 ^ 64 ∧
                (pl.atomAddr hdrLabelAtom.id).toNat + Authenticator.hdrLabel.length ≤ 2 ^ 64 ∧
                (sp0 + 0x5f8#64).toNat + (toBEBytes 8 ep).length ≤ 2 ^ 64 ∧
                hdrPtr.toNat + hdr.length ≤ 2 ^ 64 ∧
                Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length ≤ MAX_MALLOC_REQ ∧
                optAllocPhysCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) ≤ pa0 ∧
                optAllocSlotsCost (Authenticator.hdrLabel.length + (toBEBytes 8 ep).length + hdr.length) ≤ sa0 :=
              ⟨h5b0_bnd, h5c8_bnd48, hlbl_bnd, h5f8_bnd,
                by rw [hhdr64]; exact hhdr_bnd, htot_max,
                by rw [hopt_phys]; omega, by rw [hopt_slots]; omega⟩
            sym_call hcat3
            let hc_cat3 := hcs
            refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_left _ hdrop_lbl)) ?_
            rw [Carbon.emp_sepConj, hopt_phys, hopt_slots]
            apply reaches_perm_tail
            · apply no_hdr_mid_27c_reaches hpl hcode deps outPtr sp0 hdrPtr macPtr
                hdrFullPtr rootPtr macKeyPtr rootCap macKeyCap hdrFullCap
                self ep chunk hdr mac hdrFull outInit480 scratch80 pad7Ek dec'
                (pa0 - mallocPhysCost 105) (sa0 - mallocSlotsCost 105) stackCap
                hout_bnd hout_len hsp_al hsp_bnd hscr_len hpad7_ek
                hhdr64 hhdr_nz hhdr_bnd hmac_eq hmac_le hmac_nz hmac_bnd hhf_ge
                hr_le hr_cap hr_nz hr_bnd hm_lt32 hm_le hm_cap hm_nz hm_bnd
                hhf_le hhf_cap hhf_nz hhf_bnd (by omega) (by omega)
                hsn_mc hsn_hmac hsn_dealloc hsn_drop hok_eq herr_eq R
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · intro rb_fin pa_fin sa_fin hsp_fin hsimd_fin hpa_fin hsa_fin
                exact hcont rb_fin pa_fin sa_fin hsp_fin
                  (((SimdEq.refl rb).step_cs hc_cat3).step_simd hsimd_fin) (by omega) (by omega)
            · try sep_rw [hdrop_lbl]
              have h33 : BitVec.ofNat 64 Authenticator.hdrLabel.length = 33#64 := rfl
              have h8 : BitVec.ofNat 64 (toBEBytes 8 ep).length = 8#64 := by
                simp [toBEBytes]
              have h64 : BitVec.ofNat 64 hdr.length = 64#64 := by rw [hhdr64]
              rw [h33, h8, h64]
              sep_perm
end LibsignalBinary.Proofs.Spqr.ChunkedRecvNoHdrMid
