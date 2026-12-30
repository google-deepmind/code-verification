/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.ProtocolAtoms
import GeneratedLean.VDec.ProtoV5DecodeVarintSliceDecomp

/-!
# `prost::encoding::varint::decode_varint_slice` Contract (`Protocol.CodecsProst3`)

Proves the `0-sorry` `AbiCallOk` contract `decode_varint_slice_atom_ok` (`P044`,
`decodeVarintSliceSpec`) for `decodeVarintSliceAtom` via ProofLib V5 Tier-0 `MidProg` over the
decompile certificate `GeneratedLean.VDec.ProtoV5DecodeVarintSliceDecomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.CodecsProst3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU64 ptsToUninit emp bupd_intro bupd_mono bupd_frame_r sepConj_mono_left
  pure_sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  ptsTo_append ptsToUninit_split stackFrame_ptsTo_to_uninit_len
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open ProofLib.V4 (Val SymId AllocaId)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx FrameChunksAbLayout atomLiveVeneersLoaded_of_noVeneers arm64V4Arch
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec matchGprList)
open ProofLib.Core.V5 (MidProg MidBlockCtx midAllocaRes midAllocaRes_singleton)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked
  arm64ExtSound_empty arm64ExtSound_withCallFam_abiCallOk_gpr
  arm64ProgLinked_empty abiCallOk_of_wpProgCall_gpr
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (decodeVarint decodeVarintAux)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore decodeErrorFromKindSym)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (ProtocolExtWire)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  decodeVarintSliceAtom decodeVarintSliceSpec ProstDecodeErr0Own
)
open GeneratedLean.VDec.ProtoV5DecodeVarintSliceDecomp (
  protoDecodeVarintSlice_ccTable protoDecodeVarintSlice_hints
  protoDecodeVarintSlice_l2 protoDecodeVarintSlice_lowerSoundWith_liveVeneers
)

/-! ## 1. Pure Varint & Bitvector Helpers -/

private theorem bit7_iff_le_7f (b : BitVec 8) : b.getLsbD 7 = false ↔ b.toNat ≤ 0x7F := by bv_solve
private theorem bit7_of_sext64 (b : BitVec 8) :
    (b.signExtend 64 &&& 9223372036854775808#64 != 0#64) = b.getLsbD 7 := by bv_solve
private theorem bit7_false_of_not_sext64 {b : BitVec 8}
    (h : ¬ ((b.signExtend 64 &&& 9223372036854775808#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by bv_solve
private theorem bit7_of_sext32_zext64 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64 &&& 2147483648#64 != 0#64) = b.getLsbD 7 := by bv_solve
private theorem bit7_false_of_not_sext32 {b : BitVec 8}
    (h : ¬ (((b.signExtend 32).zeroExtend 64 &&& 2147483648#64 != 0#64) = true)) :
    b.getLsbD 7 = false := by bv_solve
private theorem sext64_of_bit7_false (b : BitVec 8) (h : b.getLsbD 7 = false) :
    b.signExtend 64 = (b &&& 0x7f#8).zeroExtend 64 := by bv_solve
private theorem addr_last_eq (p : BitVec 64) {n : Nat} (hn : 0 < n) (hlt : n < 2 ^ 64) :
    p + BitVec.ofNat 64 n + 0xffffffffffffffff#64 = p + BitVec.ofNat 64 (n - 1) := by bv_solve
private theorem lt11_of_not_ule11 {n : Nat} (hlt : n < 2 ^ 64)
    (h : ¬ ((11#64).ule (BitVec.ofNat 64 n) = true)) : n < 11 := by
  by_contra hge
  exact h (by rw [BitVec.ule, decide_eq_true_iff, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt]; omega)

private theorem idx_succ_lt {bs : List (BitVec 8)} {k : Nat}
    (hk : k < bs.length) (hbk : bs[k].getLsbD 7 = true)
    (hfast : 11 ≤ bs.length ∨ (∀ hne : bs ≠ [], (bs.getLast hne).getLsbD 7 = false))
    (hk10 : k < 10) : k + 1 < bs.length := by
  rcases hfast with h11 | hlast
  · omega
  · have hne : bs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hl := hlast hne
    by_contra hge
    have heq : k = bs.length - 1 := by omega
    have : bs[k] = bs.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1
    rw [this, hl] at hbk; exact Bool.false_ne_true hbk

private theorem decodeVarintAux_drop_true {bs : List (BitVec 8)} {k : Nat} {acc : BitVec 64}
    (hk : k < bs.length) (hk9 : k < 9) (hbk : bs[k].getLsbD 7 = true) :
    decodeVarintAux k acc (bs.drop k) =
      decodeVarintAux (k + 1) (acc ||| ((bs[k] &&& 0x7F#8).zeroExtend 64 <<< (7 * k)))
        (bs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, decodeVarintAux]
  have hgt : ¬ bs[k].toNat ≤ 0x7F := fun h => by
    have := (bit7_iff_le_7f bs[k]).mpr h; rw [this] at hbk; cases hbk
  have hne9 : k ≠ 9 := by omega
  simp [hgt, hne9]

private theorem decodeVarintAux_drop_false {bs : List (BitVec 8)} {k : Nat} {acc : BitVec 64}
    (hk : k < bs.length) (hk9 : k < 9) (hbk : bs[k].getLsbD 7 = false) :
    decodeVarintAux k acc (bs.drop k) =
      some (acc ||| ((bs[k] &&& 0x7F#8).zeroExtend 64 <<< (7 * k)), bs.drop (k + 1)) := by
  rw [List.drop_eq_getElem_cons hk, decodeVarintAux]
  have hle : bs[k].toNat ≤ 0x7F := (bit7_iff_le_7f bs[k]).mp hbk
  have hne9 : k ≠ 9 := by omega
  simp [hle, hne9]

private theorem decodeVarintAux_drop_9_err {bs : List (BitVec 8)} {acc : BitVec 64}
    (h9 : 9 < bs.length) (hge2 : 2 ≤ bs[9].toNat) :
    decodeVarintAux 9 acc (bs.drop 9) = none := by
  rw [List.drop_eq_getElem_cons h9, decodeVarintAux]
  by_cases hle : bs[9].toNat ≤ 0x7F
  · simp [hle, hge2]
  · simp [hle]

private theorem decodeVarintAux_drop_9_ok {bs : List (BitVec 8)} {acc : BitVec 64}
    (h9 : 9 < bs.length) (hlt2 : bs[9].toNat < 2) :
    decodeVarintAux 9 acc (bs.drop 9) =
      some (acc ||| ((bs[9] &&& 0x7F#8).zeroExtend 64 <<< 63), bs.drop 10) := by
  rw [List.drop_eq_getElem_cons h9, decodeVarintAux]
  have hle : bs[9].toNat ≤ 0x7F := by omega
  have hng : ¬ (2 ≤ bs[9].toNat) := by omega
  simp [hle, hng]

private theorem u64_ule2_iff (b : BitVec 8) :
    (2#64).ule (b.zeroExtend 64) = true ↔ 2 ≤ b.toNat := by
  bv_solve

private theorem fast32_s1 (b0 b1 : BitVec 8) (hb0 : b0.getLsbD 7 = true) :
    let w1 : BitVec 32 := ((b1.signExtend 32 &&& 255#32) <<< 7) +
      ((b0.signExtend 64).truncate 8).zeroExtend 32 - 128#32
    let p0 : BitVec 32 := (b0 &&& 0x7f#8).zeroExtend 32
    let p1 : BitVec 32 := (b1 &&& 0x7f#8).zeroExtend 32
    (p0 ||| (p1 <<< 7)) >>> 14 = 0#32 ∧
    (b1.getLsbD 7 = false → w1 = p0 ||| (p1 <<< 7)) ∧
    (b1.getLsbD 7 = true → w1 = (p0 ||| (p1 <<< 7)) + 16384#32) := by
  bv_solve

private theorem fast32_s1_hi (b4 b5 : BitVec 8) (hb4 : b4.getLsbD 7 = true) :
    let w1 : BitVec 32 := (b4.signExtend 32 &&& 255#32) +
      ((b5.signExtend 32 &&& 255#32) <<< 7) - 128#32
    let p4 : BitVec 32 := (b4 &&& 0x7f#8).zeroExtend 32
    let p5 : BitVec 32 := (b5 &&& 0x7f#8).zeroExtend 32
    (p4 ||| (p5 <<< 7)) >>> 14 = 0#32 ∧
    (b5.getLsbD 7 = false → w1 = p4 ||| (p5 <<< 7)) ∧
    (b5.getLsbD 7 = true → w1 = (p4 ||| (p5 <<< 7)) + 16384#32) := by
  bv_solve

private theorem fast32_s2 (acc : BitVec 32) (b2 : BitVec 8) (hacc : acc >>> 14 = 0#32) :
    let w := acc + 16384#32
    let w' := w + ((b2.signExtend 32 &&& 255#32) <<< 14) - 16384#32
    let p2 : BitVec 32 := (b2 &&& 0x7f#8).zeroExtend 32
    w.ult 16384#32 = false ∧
    (acc ||| (p2 <<< 14)) >>> 21 = 0#32 ∧
    (b2.getLsbD 7 = false → w' = acc ||| (p2 <<< 14)) ∧
    (b2.getLsbD 7 = true → w' = (acc ||| (p2 <<< 14)) + 2097152#32) := by
  bv_solve

private theorem fast32_s3 (acc : BitVec 32) (b3 : BitVec 8) (hacc : acc >>> 21 = 0#32) :
    let w := acc + 2097152#32
    let w' := w + ((b3.signExtend 32 &&& 255#32) <<< 21) - 2097152#32
    let p3 : BitVec 32 := (b3 &&& 0x7f#8).zeroExtend 32
    w.ult 2097152#32 = false ∧
    (acc ||| (p3 <<< 21)) >>> 28 = 0#32 ∧
    (b3.getLsbD 7 = false → w' = acc ||| (p3 <<< 21)) ∧
    (b3.getLsbD 7 = true → w' = (acc ||| (p3 <<< 21)) + 268435456#32) := by
  bv_solve

private theorem fast32_s4 (acc : BitVec 32) (hacc : acc >>> 28 = 0#32) :
    let w := acc + 268435456#32
    (w >>> 28 == 0#32) = false ∧ w + 4026531840#32 = acc := by
  bv_solve

private theorem combine_lo_hi (lo hi : BitVec 32)
    (hlo : lo >>> 28 = 0#32) (hhi : hi >>> 28 = 0#32) :
    lo.zeroExtend 64 + (hi.zeroExtend 64 <<< 28) =
      lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 28) ∧
    (lo.zeroExtend 64 ||| (hi.zeroExtend 64 <<< 28)) >>> 56 = 0#64 := by
  bv_solve

private theorem fast64_s8_false (acc8 : BitVec 64) (b8 : BitVec 8)
    (hacc8 : acc8 >>> 56 = 0#64) (hb8 : b8.getLsbD 7 = false) :
    acc8 + (b8.signExtend 64 <<< 56) =
      acc8 ||| ((b8 &&& 0x7f#8).zeroExtend 64 <<< 56) := by
  bv_solve

private theorem fast64_s9_ok (acc8 : BitVec 64) (b8 b9 : BitVec 8)
    (hacc8 : acc8 >>> 56 = 0#64) :
    let res := (acc8 + (((b8.signExtend 64).truncate 32 &&& 127#32).zeroExtend 64 <<< 56)) |||
      (b9.zeroExtend 64 <<< 63)
    res.ult acc8 = false ∧
    res = (acc8 ||| ((b8 &&& 0x7f#8).zeroExtend 64 <<< 56)) |||
      ((b9 &&& 0x7f#8).zeroExtend 64 <<< 63) := by
  bv_solve

private theorem zext64_or_shl_32 (a : BitVec 32) (b : BitVec 8) (s : Nat)
    (hs : s = 7 ∨ s = 14 ∨ s = 21) :
    (a ||| ((b &&& 0x7f#8).zeroExtend 32 <<< s)).zeroExtend 64 =
      a.zeroExtend 64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< s) := by
  rcases hs with rfl | rfl | rfl <;> bv_solve

private theorem hi_shift28_step (lo sub : BitVec 32) (b : BitVec 8) (s : Nat)
    (hs : s = 7 ∨ s = 14 ∨ s = 21) :
    lo.zeroExtend 64 |||
        ((sub ||| ((b &&& 0x7f#8).zeroExtend 32 <<< s)).zeroExtend 64 <<< 28) =
      (lo.zeroExtend 64 ||| (sub.zeroExtend 64 <<< 28)) |||
        ((b &&& 0x7f#8).zeroExtend 64 <<< (28 + s)) := by
  rcases hs with rfl | rfl | rfl <;> bv_solve

private theorem sext32_and_ff_bit7_false (b : BitVec 8) (hb : b.getLsbD 7 = false) :
    (b.signExtend 32 &&& 255#32) = (b &&& 0x7f#8).zeroExtend 32 ∧
    ((b &&& 0x7f#8).zeroExtend 32) >>> 28 = 0#32 := by
  bv_solve

private theorem zext64_zext32_8 (b : BitVec 8) :
    (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by bv_solve
private theorem shr28_of_shr14 (x : BitVec 32) (h : x >>> 14 = 0#32) : x >>> 28 = 0#32 := by bv_solve
private theorem shr28_of_shr21 (x : BitVec 32) (h : x >>> 21 = 0#32) : x >>> 28 = 0#32 := by bv_solve
private theorem ptsToUninit_64_split (p : BitVec 64) :
    ptsToUninit p 64 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 40) := by
  have h1 := ptsToUninit_split p 8 56 (by omega)
  have h2 := ptsToUninit_split (p + 8#64) 8 48 (by omega)
  have h3 := ptsToUninit_split (p + 16#64) 8 40 (by omega)
  have ha1 : p + 8#64 + 8#64 = p + 16#64 := by bv_solve
  have ha2 : p + 16#64 + 8#64 = p + 24#64 := by bv_solve
  rw [h1, h2, ha1, h3, ha2]

/-! ## 2. ProofLib V5 `MidProg` Environment & Linking -/

private def sliceSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr decodeErrorFromKindSym
  | 1 => pl.atomAddr decodeVarintSliceAtom.id
  | _ => 0#64

private def sliceStackOf (mallocStackNeed : Nat) : SymId → Nat
  | 0 => 32 + mallocStackNeed
  | 1 => 80 + (32 + mallocStackNeed)
  | _ => 0

private def errFromPre (heap : Nat → Nat → SepProp) (pa sa : Nat)
    (x : BitVec 64 × List (BitVec 8)) : List (BitVec 64) → SepProp
  | [kp] =>
      ⌜kp = x.1 ∧ x.1.toNat + 48 ≤ 2 ^ 64 ∧ x.2.length = 48 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      ptsTo x.1 .full x.2 ∗ heap pa sa
  | _ => ⌜False⌝

private def errFromPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (x : BitVec 64 × List (BitVec 8)) :
    List (BitVec 64) → List (BitVec 64) → SepProp
  | _, [boxPtr] =>
      ptsTo x.1 .full x.2 ∗
      ProstDecodeErrorInnerOwn block boxPtr x.2 0 [] ∗
      heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)
  | _, _ => ⌜False⌝

private def sliceExt (pl : LinkPlacement) (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (pa sa : Nat) : Arm64EnvCtx :=
  (Arm64EnvCtx.empty (sliceSymAddr pl) protoDecodeVarintSlice_ccTable).withCallFam 0 1
    (fun x => mkV4GprSpec 1 1 1 (errFromPre heap pa sa x) (errFromPost heap block pa sa x))

private def sliceProg : MidProg :=
  MidProg.add MidProg.empty 1 {
    fn := protoDecodeVarintSlice_l2,
    cc := 0,
    abPred := FrameChunksAbLayout protoDecodeVarintSlice_hints.frameSize
      protoDecodeVarintSlice_hints.chunks
  }

private def slicePre (heap : Nat → Nat → SepProp) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : List (BitVec 64) → SepProp
  | [x0, x1, x2] =>
      ⌜x0 = sretPtr ∧ x1 = dataPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
        (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
        bs.length < 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗
      ptsToUninit sretPtr 24 ∗
      ptsTo dataPtr dq bs ∗
      heap pa sa
  | _ => ⌜False⌝

private def slicePostBody (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  match decodeVarint bs with
  | some (val, bs') =>
    ptsToU64 sretPtr .full 0#64 ∗
    ptsToU64 (sretPtr + 8#64) .full val ∗
    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length - bs'.length)) ∗
    ptsTo dataPtr dq bs ∗
    heap pa sa
  | none =>
    ∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
      ⌜pad8.length = 8⌝ ∗
      ptsToU64 sretPtr .full 1#64 ∗
      ptsToU64 (sretPtr + 8#64) .full boxPtr ∗
      ptsTo (sretPtr + 16#64) .full pad8 ∗
      ProstDecodeErr0Own block boxPtr ∗
      ptsTo dataPtr dq bs ∗
      heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)

private def slicePost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat) :
    List (BitVec 64) → List (BitVec 64) → SepProp :=
  fun _ _ => slicePostBody heap block sretPtr dataPtr dq bs pa sa

private theorem slice_allocas :
    protoDecodeVarintSlice_l2.allocas = [{ size := 64, align := 16 }] := by
  decide +kernel

private abbrev sliceMidCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (pa sa : Nat) (ab : AllocaId → BitVec 64) : MidBlockCtx arm64V4Arch .erased where
  prog := sliceProg
  ext := sliceExt pl heap block pa sa
  cfg := { tlsBase := 0#64 }
  onExit := fun o _ => onExit o
  fn := protoDecodeVarintSlice_l2
  ab := ab
  post := fun rets =>
    |==> (midAllocaRes arm64V4Arch.logic protoDecodeVarintSlice_l2.allocas ab ∗
      matchGprList 0 rets (fun _ => slicePostBody heap block sretPtr dataPtr dq bs pa sa))

/-! ## 3. V5 Block Proofs & Top-Level Contract -/

section BlockProofs

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  {sretPtr dataPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
  {pa sa : Nat} {ab : AllocaId → BitVec 64}

private theorem slicePostBody_some {val : BitVec 64} {k : Nat}
    (hdec : decodeVarint bs = some (val, bs.drop k)) (hk : k ≤ bs.length) :
    slicePostBody heap block sretPtr dataPtr dq bs pa sa =
      (ptsToU64 sretPtr .full 0#64 ∗ ptsToU64 (sretPtr + 8#64) .full val ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 k) ∗
        ptsTo dataPtr dq bs ∗ heap pa sa) := by
  unfold slicePostBody; rw [hdec]; simp [List.length_drop, Nat.sub_sub_self hk]

private theorem slicePostBody_none (hdec : decodeVarint bs = none) :
    slicePostBody heap block sretPtr dataPtr dq bs pa sa =
      (∃ₛ boxPtr : BitVec 64, ∃ₛ pad8 : List (BitVec 8),
        ⌜pad8.length = 8⌝ ∗ ptsToU64 sretPtr .full 1#64 ∗
        ptsToU64 (sretPtr + 8#64) .full boxPtr ∗ ptsTo (sretPtr + 16#64) .full pad8 ∗
        ProstDecodeErr0Own block boxPtr ∗ ptsTo dataPtr dq bs ∗
        heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72)) := by
  unfold slicePostBody; rw [hdec]

private theorem prostDecodeErr0Own_of_invalidVarint {boxPtr : BitVec 64} {pad40 : List (BitVec 8)}
    (hpad : pad40.length = 40) :
    ProstDecodeErrorInnerOwn block boxPtr (leBytes64 9223372036854775809#64 ++ pad40) 0 [] ⊢
      ProstDecodeErr0Own block boxPtr := by
  have hk : ProstKindNonOwning (leBytes64 9223372036854775809#64 ++ pad40) := by
    refine ⟨by simp [leBytes64, hpad], 1, by omega, ?_⟩
    rw [List.take_left' (by simp [leBytes64])]; rfl
  unfold ProstDecodeErr0Own
  exact Entails.trans (pure_sepConj_intro_left hk Entails.rfl)
    (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗
      ProstDecodeErrorInnerOwn block boxPtr kb 0 []) (leBytes64 9223372036854775809#64 ++ pad40))

private theorem finish_ok_ret {val val' : BitVec 64} {k : Nat}
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64)
    (hdec : decodeVarint bs = some (val, bs.drop k)) (hk : k ≤ bs.length) (hval : val' = val) :
    (ptsTo sretPtr .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
      ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 k))) ∗
      ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 val')) ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 64) ⊢
    |==> (midAllocaRes arm64V4Arch.logic protoDecodeVarintSlice_l2.allocas ab ∗
      matchGprList 0 [] (fun _ => slicePostBody heap block sretPtr dataPtr dq bs pa sa)) := by
  subst hval; dsimp only [matchGprList, Val.encodeLE]
  rw [slicePostBody_some hdec hk, slice_allocas, midAllocaRes_singleton]
  refine Entails.trans ?_ (bupd_intro _)
  change _ ⊢ (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp) ∗ _
  refine Entails.trans (pure_sepConj_intro_left hab Entails.rfl) ?_
  change _ ⊢ _ ∗ ptsTo sretPtr .full (leBytes64 0#64) ∗
    ptsTo (sretPtr + 8#64) .full (leBytes64 val') ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k)) ∗ _
  sep_perm

private theorem finish_ok_ret_split {val val' : BitVec 64} {k : Nat}
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64)
    (hdec : decodeVarint bs = some (val, bs.drop k)) (hk : k ≤ bs.length) (hval : val' = val) :
    (ptsTo sretPtr .full (Val.encodeLE .w64 (Val.int .w64 0#64)) ∗
      ptsTo (sretPtr + 16#64) .full (Val.encodeLE .w64 (Val.int .w64 (BitVec.ofNat 64 k))) ∗
      ptsTo (sretPtr + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 val')) ∗
      ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (Val.int .w64 sretPtr)) ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 40) ⊢
    |==> (midAllocaRes arm64V4Arch.logic protoDecodeVarintSlice_l2.allocas ab ∗
      matchGprList 0 [] (fun _ => slicePostBody heap block sretPtr dataPtr dq bs pa sa)) := by
  subst hval; dsimp only [matchGprList, Val.encodeLE]
  rw [slicePostBody_some hdec hk, slice_allocas, midAllocaRes_singleton]
  have hrecl : ptsTo (ab 0 + 8#64) .full (leBytes64 sretPtr) ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 :=
    stackFrame_ptsTo_to_uninit_len (by simp [leBytes64])
  refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0 + 8#64) .full (leBytes64 sretPtr) ∗
      (ptsTo sretPtr .full (leBytes64 0#64) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 val') ∗ ptsTo dataPtr dq bs ∗ heap pa sa ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 40)) ?_
  refine Entails.trans (sepConj_mono_left _ hrecl) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  change _ ⊢ (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp) ∗ _
  rw [ptsToUninit_64_split (ab 0)]
  refine Entails.trans (pure_sepConj_intro_left hab Entails.rfl) ?_
  change _ ⊢ _ ∗ ptsTo sretPtr .full (leBytes64 0#64) ∗
    ptsTo (sretPtr + 8#64) .full (leBytes64 val') ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 k)) ∗ _
  sep_perm

private theorem wp_blk_err_30
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hdec : decodeVarint bs = none) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 (ab 0 + 8#64) .full sretPtr ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
      ptsToUninit (ab 0 + 24#64) 40) ⊢
      (sliceMidCtx onExit pl heap block sretPtr dataPtr dq bs pa sa ab).wpBlk 30 [] := by
  prog_enter; prog_steps_block
  prog_materialize (ab 0 + 24#64); intro pad40 hpad40
  prog_materialize (sretPtr + 16#64); intro pad8 hpad8
  have hkind_eq : (ptsTo (ab 0 + 16#64) .full (leBytes64 (0#64 ||| 9223372036854775809#64)) ∗
      ptsTo (ab 0 + 24#64) .full pad40) =
      ptsTo (ab 0 + 16#64) .full (leBytes64 9223372036854775809#64 ++ pad40) := by
    have h := @ptsTo_append (ab 0 + 16#64) .full (leBytes64 9223372036854775809#64) pad40
      (by simp [leBytes64, hpad40])
    have hor : (0#64 ||| 9223372036854775809#64 : BitVec 64) = 9223372036854775809#64 := rfl
    rw [hor]; simpa [leBytes64, BitVec.add_assoc] using h.symm
  have hab16 : (ab 0 + 16#64).toNat + 48 ≤ 2 ^ 64 := by bv_solve
  sep_rw [hkind_eq]
  prog_ext_call! (Arm64EnvCtx.withCallFam_self _ 0 1 _
    (ab 0 + 16#64, leBytes64 9223372036854775809#64 ++ pad40)) => boxPtr
  · exact ⟨rfl, hab16, by simp [leBytes64, hpad40], hbudget.1, hbudget.2⟩
  prog_steps_block
  dsimp only [sliceMidCtx, matchGprList]
  rw [slicePostBody_none hdec, slice_allocas]
  prog_reclaim
  refine Entails.trans ?_ (sepExists_intro _ boxPtr)
  refine Entails.trans ?_ (sepExists_intro _ pad8)
  refine pure_sepConj_intro_left hpad8 ?_
  sep_apply (prostDecodeErr0Own_of_invalidVarint (block := block) hpad40)
  sep_perm

private theorem wp_blk_stage7_20 (lo4 sub6 : BitVec 32)
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64) (h7 : 7 < bs.length)
    (hfast : 11 ≤ bs.length ∨ (∀ h : bs ≠ [], (bs.getLast h).getLsbD 7 = false))
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hlo4 : lo4 >>> 28 = 0#32) (hsub6 : sub6 >>> 21 = 0#32)
    (hdec7 : decodeVarint bs =
      decodeVarintAux 7 (lo4.zeroExtend 64 ||| (sub6.zeroExtend 64 <<< 28)) (bs.drop 7)) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 64) ⊢
      (sliceMidCtx onExit pl heap block sretPtr dataPtr dq bs pa sa ab).wpBlk 20
        [Val.int .w64 sretPtr, Val.int .w64 dataPtr,
          Val.int .w64 (lo4.zeroExtend 64), Val.int .w64 ((sub6 + 2097152#32).zeroExtend 64)] := by
  have ⟨hult7, hsub7_28, hs7_f, hs7_t⟩ := fast32_s3 sub6 bs[7] hsub6
  have hcomb := combine_lo_hi lo4 _ hlo4 hsub7_28
  prog_enter; prog_steps_block
  simp only [hult7, Bool.false_eq_true, ite_false]
  prog_enter; prog_steps_block
  split_ifs with hbr7
  · have hb7 : bs[7].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr7
    have h8 : 8 < bs.length := idx_succ_lt h7 hb7 hfast (by omega)
    have hs8 := fast32_s4 _ hsub7_28
    have hdec8 := hdec7.trans (by
      rw [decodeVarintAux_drop_true h7 (by omega) hb7,
        ← hi_shift28_step lo4 sub6 bs[7] 21 (.inr (.inr rfl))])
    prog_enter; prog_steps_block
    rw [hs7_t hb7, hs8.1]; simp only [Bool.false_eq_true, ite_false]
    prog_enter; prog_steps_block
    split_ifs with hbr8
    · have hb8 : bs[8].getLsbD 7 = true := by simpa [bit7_of_sext64] using hbr8
      have h9 : 9 < bs.length := idx_succ_lt h8 hb8 hfast (by omega)
      have hdec9 := hdec8.trans (decodeVarintAux_drop_true h8 (by omega) hb8)
      rw [ptsToUninit_64_split (ab 0)]
      prog_enter; prog_steps_block
      split_ifs with hge2
      · refine Entails.trans (by sep_perm) (wp_blk_err_30 hab hbudget
          (hdec9.trans (decodeVarintAux_drop_9_err h9 ((u64_ule2_iff bs[9]).mp hge2))))
      · have hlt2 : bs[9].toNat < 2 := by
          by_contra hge; exact hge2 ((u64_ule2_iff bs[9]).mpr (by omega))
        have ⟨hult9, hval9⟩ := fast64_s9_ok _ bs[8] bs[9] hcomb.2
        prog_enter; prog_steps_block
        rw [hcomb.1, hult9]; simp only [Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        exact finish_ok_ret_split hab (hdec9.trans (decodeVarintAux_drop_9_ok h9 hlt2))
          (by omega) hval9
    · have hb8 := bit7_false_of_not_sext64 hbr8
      prog_enter; prog_steps_block
      exact finish_ok_ret hab (hdec8.trans (decodeVarintAux_drop_false h8 (by omega) hb8))
        (by omega) (by rw [hcomb.1, fast64_s8_false _ bs[8] hcomb.2 hb8])
  · have hb7 := bit7_false_of_not_sext32 hbr7
    have hdec_ok := hdec7.trans (by
      rw [decodeVarintAux_drop_false h7 (by omega) hb7,
        ← hi_shift28_step lo4 sub6 bs[7] 21 (.inr (.inr rfl))])
    prog_enter; prog_steps_block
    exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs7_f hb7, hcomb.1])

private theorem wp_blk_stage4_13 (lo4 : BitVec 32)
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64) (h4 : 4 < bs.length)
    (hfast : 11 ≤ bs.length ∨ (∀ h : bs ≠ [], (bs.getLast h).getLsbD 7 = false))
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa)
    (hlo4 : lo4 >>> 28 = 0#32)
    (hdec4 : decodeVarint bs = decodeVarintAux 4 (lo4.zeroExtend 64) (bs.drop 4)) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 64) ⊢
      (sliceMidCtx onExit pl heap block sretPtr dataPtr dq bs pa sa ab).wpBlk 13
        [Val.int .w64 sretPtr, Val.int .w64 dataPtr,
          Val.int .w64 ((lo4 + 268435456#32).zeroExtend 64)] := by
  prog_enter; prog_steps_block
  split_ifs with hbr4
  · have hb4 : bs[4].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr4
    have h5 : 5 < bs.length := idx_succ_lt h4 hb4 hfast (by omega)
    have ⟨hsub5_14, hs5_f, hs5_t⟩ := fast32_s1_hi bs[4] bs[5] hb4
    have hdec5 := hdec4.trans (by
      rw [decodeVarintAux_drop_true h4 (by omega) hb4, ← zext64_zext32_8 (bs[4] &&& 0x7f#8)])
    prog_enter; prog_steps_block
    split_ifs with hbr5
    · have hb5 : bs[5].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr5
      have h6 : 6 < bs.length := idx_succ_lt h5 hb5 hfast (by omega)
      have ⟨hult6, hsub6_21, hs6_f, hs6_t⟩ := fast32_s2 _ bs[6] hsub5_14
      have hdec6 := hdec5.trans (by
        rw [decodeVarintAux_drop_true h5 (by omega) hb5,
          ← hi_shift28_step lo4 _ bs[5] 7 (.inl rfl)])
      prog_enter; prog_steps_block
      rw [hs5_t hb5, hult6]; simp only [Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      split_ifs with hbr6
      · have hb6 : bs[6].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr6
        have h7 : 7 < bs.length := idx_succ_lt h6 hb6 hfast (by omega)
        have hdec7 := hdec6.trans (by
          rw [decodeVarintAux_drop_true h6 (by omega) hb6,
            ← hi_shift28_step lo4 _ bs[6] 14 (.inr (.inl rfl))])
        rw [hs6_t hb6]
        exact wp_blk_stage7_20 lo4 _ hab h7 hfast hbudget hlo4 hsub6_21 hdec7
      · have hb6 := bit7_false_of_not_sext32 hbr6
        have hcomb := combine_lo_hi lo4 _ hlo4 (shr28_of_shr21 _ hsub6_21)
        have hdec_ok := hdec6.trans (by
          rw [decodeVarintAux_drop_false h6 (by omega) hb6,
            ← hi_shift28_step lo4 _ bs[6] 14 (.inr (.inl rfl))])
        prog_enter; prog_steps_block
        exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs6_f hb6, hcomb.1])
    · have hb5 := bit7_false_of_not_sext32 hbr5
      have hcomb := combine_lo_hi lo4 _ hlo4 (shr28_of_shr14 _ hsub5_14)
      have hdec_ok := hdec5.trans (by
        rw [decodeVarintAux_drop_false h5 (by omega) hb5,
          ← hi_shift28_step lo4 _ bs[5] 7 (.inl rfl)])
      prog_enter; prog_steps_block
      exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs5_f hb5, hcomb.1])
  · have hb4 := bit7_false_of_not_sext32 hbr4
    have ⟨h4m, h4sh⟩ := sext32_and_ff_bit7_false bs[4] hb4
    have hcomb := combine_lo_hi lo4 _ hlo4 h4sh
    prog_enter; prog_steps_block
    exact finish_ok_ret hab (hdec4.trans (decodeVarintAux_drop_false h4 (by omega) hb4))
      (by omega) (by rw [h4m, hcomb.1, zext64_zext32_8])

private theorem wp_blk_stage0_2
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64) (hne : bs ≠ [])
    (hfast : 11 ≤ bs.length ∨ (∀ h : bs ≠ [], (bs.getLast h).getLsbD 7 = false))
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 64) ⊢
      (sliceMidCtx onExit pl heap block sretPtr dataPtr dq bs pa sa ab).wpBlk 2
        [Val.int .w64 sretPtr, Val.int .w64 dataPtr] := by
  have h0 : 0 < bs.length := List.length_pos_of_ne_nil hne
  have hdec0 : decodeVarint bs = decodeVarintAux 0 0#64 (bs.drop 0) := rfl
  prog_enter; prog_steps_block
  split_ifs with hbr0
  · have hb0 : bs[0].getLsbD 7 = true := by simpa [bit7_of_sext64] using hbr0
    have h1 : 1 < bs.length := idx_succ_lt h0 hb0 hfast (by omega)
    have ⟨hsub2_14, hs1_f, hs1_t⟩ := fast32_s1 bs[0] bs[1] hb0
    have hdec1 : decodeVarint bs =
        decodeVarintAux 1 (((bs[0] &&& 0x7f#8).zeroExtend 32).zeroExtend 64) (bs.drop 1) := by
      rw [hdec0, decodeVarintAux_drop_true h0 (by omega) hb0, zext64_zext32_8]; simp
    prog_enter; prog_steps_block
    split_ifs with hbr1
    · have hb1 : bs[1].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr1
      have h2 : 2 < bs.length := idx_succ_lt h1 hb1 hfast (by omega)
      have ⟨hult2, hsub3_21, hs2_f, hs2_t⟩ := fast32_s2 _ bs[2] hsub2_14
      have hdec2 := hdec1.trans (by
        rw [decodeVarintAux_drop_true h1 (by omega) hb1,
          ← zext64_or_shl_32 _ bs[1] 7 (.inl rfl)])
      prog_enter; prog_steps_block
      rw [hs1_t hb1, hult2]; simp only [Bool.false_eq_true, ite_false]
      prog_enter; prog_steps_block
      split_ifs with hbr2
      · have hb2 : bs[2].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr2
        have h3 : 3 < bs.length := idx_succ_lt h2 hb2 hfast (by omega)
        have ⟨hult3, hsub4_28, hs3_f, hs3_t⟩ := fast32_s3 _ bs[3] hsub3_21
        have hdec3 := hdec2.trans (by
          rw [decodeVarintAux_drop_true h2 (by omega) hb2,
            ← zext64_or_shl_32 _ bs[2] 14 (.inr (.inl rfl))])
        prog_enter; prog_steps_block
        rw [hs2_t hb2, hult3]; simp only [Bool.false_eq_true, ite_false]
        prog_enter; prog_steps_block
        split_ifs with hbr3
        · have hb3 : bs[3].getLsbD 7 = true := by simpa [bit7_of_sext32_zext64] using hbr3
          have h4 : 4 < bs.length := idx_succ_lt h3 hb3 hfast (by omega)
          have hs4 := fast32_s4 _ hsub4_28
          have hdec4 := hdec3.trans (by
            rw [decodeVarintAux_drop_true h3 (by omega) hb3,
              ← zext64_or_shl_32 _ bs[3] 21 (.inr (.inr rfl))])
          prog_enter; prog_steps_block
          rw [hs3_t hb3, hs4.1]; simp only [Bool.false_eq_true, ite_false]
          exact wp_blk_stage4_13 _ hab h4 hfast hbudget hsub4_28 hdec4
        · have hb3 := bit7_false_of_not_sext32 hbr3
          have hdec_ok := hdec3.trans (by
            rw [decodeVarintAux_drop_false h3 (by omega) hb3,
              ← zext64_or_shl_32 _ bs[3] 21 (.inr (.inr rfl))])
          prog_enter; prog_steps_block
          exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs3_f hb3])
      · have hb2 := bit7_false_of_not_sext32 hbr2
        have hdec_ok := hdec2.trans (by
          rw [decodeVarintAux_drop_false h2 (by omega) hb2,
            ← zext64_or_shl_32 _ bs[2] 14 (.inr (.inl rfl))])
        prog_enter; prog_steps_block
        exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs2_f hb2])
    · have hb1 := bit7_false_of_not_sext32 hbr1
      have hdec_ok := hdec1.trans (by
        rw [decodeVarintAux_drop_false h1 (by omega) hb1,
          ← zext64_or_shl_32 _ bs[1] 7 (.inl rfl)])
      prog_enter; prog_steps_block
      exact finish_ok_ret hab hdec_ok (by omega) (by rw [hs1_f hb1])
  · have hb0 := bit7_false_of_not_sext64 hbr0
    have hdec_ok : decodeVarint bs = some ((bs[0] &&& 0x7f#8).zeroExtend 64, bs.drop 1) := by
      rw [hdec0, decodeVarintAux_drop_false h0 (by omega) hb0]; simp
    prog_enter; prog_steps_block
    exact finish_ok_ret hab hdec_ok (by omega) (sext64_of_bit7_false bs[0] hb0)

private theorem wp_blk_entry
    (hab : (ab 0).toNat + 64 ≤ 2 ^ 64) (hne : bs ≠ [])
    (hfast : 11 ≤ bs.length ∨ (∀ h : bs ≠ [], (bs.getLast h).getLsbD 7 = false))
    (hbs_lt : bs.length < 2 ^ 64)
    (hbudget : mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa) :
    (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
      ptsTo dataPtr dq bs ∗ heap pa sa ∗ ptsToUninit (ab 0) 64) ⊢
      (sliceMidCtx onExit pl heap block sretPtr dataPtr dq bs pa sa ab).wpBlk 0
        [Val.int .w64 sretPtr, Val.int .w64 dataPtr, Val.int .w64 (BitVec.ofNat 64 bs.length)] := by
  prog_enter; prog_steps_block
  split_ifs with hge11
  · exact wp_blk_stage0_2 hab hne hfast hbudget
  · prog_enter; prog_steps_block
    have hlt11 := lt11_of_not_ule11 hbs_lt hge11
    have hpos : 0 < bs.length := List.length_pos_of_ne_nil hne
    rw [addr_last_eq dataPtr hpos hbs_lt]
    prog_steps_block
    have hbit_f : (((bs[bs.length - 1]'(by omega)).signExtend 32).zeroExtend 64 &&&
        2147483648#64 != 0#64) = false := by
      rw [bit7_of_sext32_zext64, ← List.getLast_eq_getElem hne]
      exact hfast.resolve_left (by omega) hne
    simp only [hbit_f, Bool.false_eq_true, ite_false]
    exact wp_blk_stage0_2 hab hne hfast hbudget

end BlockProofs

/-- `0-sorry` `AbiCallOk` contract for `prost::encoding::varint::decode_varint_slice`
(`decodeVarintSliceAtom`, `P044`). -/
theorem decode_varint_slice_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (sretPtr dataPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcodecs : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl)
    (hwire : ProtocolExtWire onExit pl ctx m) :
    AbiCallOk onExit (pl.atomAddr decodeVarintSliceAtom.id) ctx
      (decodeVarintSliceSpec m.Heap m.Block sretPtr dataPtr dq bs
        physAvail slotsAvail m.mallocStackNeed) := by
  have hCode : ctx ⊢ CodeAtomLoaded decodeVarintSliceAtom pl :=
    Entails.trans hcodecs (by unfold ProtocolCodecsCoreNoTryFromCtx; sep_cancel)
  have hVen : ctx ⊢ ProofLib.Arm64.V4.AtomLiveVeneersLoaded decodeVarintSliceAtom
      protoDecodeVarintSlice_hints pl :=
    Entails.trans (by sep_cancel)
      (atomLiveVeneersLoaded_of_noVeneers (hpl.no_veneers decodeVarintSliceAtom.id))
  have hExtSound : Arm64ExtSound onExit ctx (sliceExt pl m.Heap m.Block physAvail slotsAvail)
      (sliceStackOf m.mallocStackNeed) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (arm64ExtSound_empty (sliceSymAddr pl) protoDecodeVarintSlice_ccTable
        (sliceStackOf m.mallocStackNeed))
      rfl (fun _ => Nat.le_refl _) (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun x => hwire.prost_err_from_ok x.1 .full x.2 physAvail slotsAvail)
  have hLinked : Arm64ProgLinked onExit ctx sliceProg
      (sliceExt pl m.Heap m.Block physAvail slotsAvail) (sliceStackOf m.mallocStackNeed) .sysv :=
    (arm64ProgLinked_empty hExtSound).add rfl fun envCtx _ _ hCc hCalls => by
      refine protoDecodeVarintSlice_lowerSoundWith_liveVeneers onExit pl ctx envCtx
        (32 + m.mallocStackNeed) (fun _ => 32 + m.mallocStackNeed)
        hCode hVen (fun _ _ => Nat.le_refl _)
        fun desc calleeCc sig spec hMem hLk hSig hCall => ?_
      simp only [protoDecodeVarintSlice_hints, List.mem_singleton] at hMem
      subst hMem
      refine ⟨rfl, ?_⟩
      rw [LinkPlacement.resolveTarget_sym_zero]
      exact hCalls 0 1 calleeCc sig spec hLk hSig hCall
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) (sym := 1) (ccId := 0) (nArgs := 3) (nRets := 0)
    hLinked rfl (show 80 + (32 + m.mallocStackNeed) ≤ 80 + 32 + m.mallocStackNeed by omega)
    (slicePre m.Heap sretPtr dataPtr dq bs physAvail slotsAvail)
    (slicePost m.Heap m.Block sretPtr dataPtr dq bs physAvail slotsAvail)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro xs hLen
  match xs with
  | [x0, x1, x2] =>
    prog_inline
    intro ab _
    have hsplit24 : ptsToUninit sretPtr 24 =
        (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
          ptsToUninit (sretPtr + 16#64) 8) := by
      have h1 := ptsToUninit_split sretPtr 8 16 (by omega)
      have h2 := ptsToUninit_split (sretPtr + 8#64) 8 8 (by omega)
      rw [h1, h2, BitVec.add_assoc]; rfl
    refine Entails.trans (Q :=
        ⌜x0 = sretPtr ∧ x1 = dataPtr ∧ x2 = BitVec.ofNat 64 bs.length ∧
          (∃ hne : bs ≠ [], 11 ≤ bs.length ∨ (bs.getLast hne).getLsbD 7 = false) ∧
          bs.length < 2 ^ 64 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ dataPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          mallocPhysCost 72 ≤ physAvail ∧ mallocSlotsCost 72 ≤ slotsAvail⌝ ∗
        (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
            ptsToUninit (sretPtr + 16#64) 8 ∗ ptsTo dataPtr dq bs ∗
            m.Heap physAvail slotsAvail ∗ ptsToUninit (ab 0) 64))) ?_ ?_
    · dsimp only [slicePre]
      rw [slice_allocas, midAllocaRes_singleton, hsplit24]
      change (_ ∗ (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64 ∗ emp)) ⊢ _
      sep_cancel
    · refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, ⟨hne, hcond⟩, hbs_lt, hsret24, _, hp, hs⟩ => ?_
      subst x0 x1 x2
      refine pure_sepConj_elim_left fun hab => ?_
      exact wp_blk_entry hab hne (hcond.imp id fun hf _ => hf) hbs_lt ⟨hp, hs⟩

end LibsignalBinary.Proofs.Protocol.CodecsProst3
