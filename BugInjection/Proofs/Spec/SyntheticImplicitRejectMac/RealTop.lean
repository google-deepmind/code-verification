/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Proofs.Spec.SyntheticImplicitRejectMac.Memo
public import BugInjection.Proofs.Spec.Common.CoinsFresh
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.MacGuardGen
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
meta import LibsignalBinary.Proofs.Common.RflKernel

/-!
# Real-Primitive Spec-Half (`SpecHalf`) Disproof for `ImplicitRejectMacCli` (`implicit-reject-mac`)

Proves `cliCompShapeRealSpec.SpecHalf` (`RealSpqrMatch S`), satisfiability
`cliSetupMatchesRealPinned_satisfiable`, coin freshness `coinsFresh_realPinned_implicitRejectMacCli`,
and `not_signalSessionSecureReal_of_implHalf` for `Witnesses.ImplicitRejectMacCli` against
`SignalSessionSecureLegacy` (`C1 + C2`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.RealTop

/-! ## 0a. Pure-`Nat` SHA-256 / HMAC Evaluator & Algebraic SPQR Bridges -/

section SpqrBridges

open ByteSpecs (hmacWith)
open CryptoGames.HMAC (ShaState chunks64 sha256IV sha256Pad sha256With toBEBytes)
open CryptoGames.HKDF (hkdfBlocks hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1
open DY.Libsignal (HwBytes)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Ref
  (beBytesOfU32 beU32OfBytes sha256BigSigma0 sha256BigSigma1 sha256Ch sha256CompressBlock sha256K
   sha256Maj sha256Round sha256Schedule sha256SmallSigma0 sha256SmallSigma1)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math
  (chunks64_eq_map_range foldl_sha256CompressState_toList sha256CompressState
   toBEBytes_4_eq_beBytesOfU32)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.SpqrBridge
  (sha256CompressState_eq_spqrSha256Compress)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard
  (sha256CompressBlockFast sha256CompressFast textBytesFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak
  (forceListBV8 forceListBV8_eq withForcedNat withForcedNat_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast sha256CompressFast_eq_spqr)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (realSpqrInit realSpqrInit_eq_spqrInitB realSpqrSendMsg realSpqrSendMsg_eq_spqrSendMsgB
   spqrChainKeyFast spqrChainKeyFast_eq_real)
open Symbolic.Swarm.SHARED.HookAuth
  (HmacFn hmacFnOfSha spqrAuthApiWithMac spqrDepsWithMac spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes
  (spqrChainKeyB spqrDirOfParams? spqrIdxOfBytes? spqrInitB spqrLeBytes4 spqrSendB spqrSendMsgB)

private noncomputable def add32N (x y : Nat) : Nat :=
  withForcedNat (Nat.mod (Nat.add x y) 4294967296) id

private noncomputable def rotr32N (x s : Nat) : Nat :=
  let p := Nat.pow 2 s
  withForcedNat (Nat.add (Nat.div x p) (Nat.mul (Nat.mod x p) (Nat.pow 2 (Nat.sub 32 s)))) id

private noncomputable def sSig0N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 7) (rotr32N x 18)) (Nat.shiftRight x 3)) id
private noncomputable def sSig1N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 17) (rotr32N x 19)) (Nat.shiftRight x 10)) id
private noncomputable def bSig0N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 2) (rotr32N x 13)) (rotr32N x 22)) id
private noncomputable def bSig1N (x : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (rotr32N x 6) (rotr32N x 11)) (rotr32N x 25)) id
private noncomputable def chN (x y z : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.land x y) (Nat.land (Nat.sub 4294967295 x) z)) id
private noncomputable def majN (x y z : Nat) : Nat :=
  withForcedNat (Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)) id

private noncomputable def sha256KNat : List Nat := sha256K.map BitVec.toNat

private noncomputable def beU32Nat : List (BitVec 8) → Nat
  | [b0, b1, b2, b3] =>
    withForcedNat
      (Nat.add (Nat.mul b0.toNat 16777216)
        (Nat.add (Nat.mul b1.toNat 65536) (Nat.add (Nat.mul b2.toNat 256) b3.toNat))) id
  | bs => (beU32OfBytes bs).toNat

private noncomputable def sha256ScheduleNat (w16 : List Nat) : List Nat :=
  (List.range 48).foldl (fun ws i =>
    withForcedNat (add32N (add32N (add32N (ws.getD i 0) (sSig0N (ws.getD (i + 1) 0)))
      (ws.getD (i + 9) 0)) (sSig1N (ws.getD (i + 14) 0))) fun next =>
    ws ++ [next]) (w16.take 16)

private noncomputable def sha256RoundNat (st : List Nat) (k w : Nat) : List Nat :=
  let a := st.getD 0 0; let b := st.getD 1 0; let c := st.getD 2 0; let d := st.getD 3 0
  let e := st.getD 4 0; let f := st.getD 5 0; let g := st.getD 6 0; let h := st.getD 7 0
  let t1 := add32N (add32N (add32N (add32N h (bSig1N e)) (chN e f g)) k) w
  let t2 := add32N (bSig0N a) (majN a b c)
  withForcedNat (add32N t1 t2) fun a' =>
  withForcedNat (add32N d t1) fun e' =>
  [a', a, b, c, e', e, f, g]

private noncomputable def sha256BlockNat (st : List Nat) (block : List (BitVec 8)) : List Nat :=
  let w16 := (List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)
  let ws := sha256ScheduleNat w16
  let st' := (List.range 64).foldl (fun cur i =>
    sha256RoundNat cur (sha256KNat.getD i 0) (ws.getD i 0)) st
  (List.range 8).map fun i => add32N (st.getD i 0) (st'.getD i 0)

private noncomputable def beBytes4Nat (w : Nat) : HwBytes :=
  [BitVec.ofNat 8 (Nat.div w 16777216),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 65536) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 256) 256),
   BitVec.ofNat 8 (Nat.mod w 256)]

private noncomputable def beBytes8Fast (n : Nat) : HwBytes :=
  let w := Nat.mod n 18446744073709551616
  [BitVec.ofNat 8 (Nat.div w 72057594037927936),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 281474976710656) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 1099511627776) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 4294967296) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 16777216) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 65536) 256),
   BitVec.ofNat 8 (Nat.mod (Nat.div w 256) 256),
   BitVec.ofNat 8 (Nat.mod w 256)]

private noncomputable def chunks64Fast (bs : HwBytes) : List HwBytes :=
  (List.range (bs.length / 64)).map fun i => (bs.drop (64 * i)).take 64

private noncomputable def xorByteFast (x c : BitVec 8) : BitVec 8 :=
  BitVec.ofNat 8 (Nat.xor x.toNat c.toNat)

private noncomputable def sha256PureFast (m : HwBytes) : HwBytes :=
  let pad := m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    beBytes8Fast (8 * m.length)
  let st := (chunks64Fast pad).foldl sha256BlockNat
    [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
     0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
  st.flatMap beBytes4Nat

private noncomputable def hmacPureFast (k m : HwBytes) : HwBytes :=
  forceListBV8 k fun k =>
  forceListBV8 m fun m =>
  let k' := if Nat.blt 64 k.length then sha256PureFast k else k
  let k0 := k' ++ List.replicate (64 - k'.length) 0#8
  forceListBV8 (sha256PureFast (k0.map (xorByteFast · 0x36#8) ++ m)) fun inner =>
  forceListBV8 (sha256PureFast (k0.map (xorByteFast · 0x5c#8) ++ inner)) id

private noncomputable def hkdfBlock2PureFast (prk info : HwBytes) : HwBytes :=
  forceListBV8 (hmacPureFast prk (info ++ [1#8])) fun t1 =>
  hmacPureFast prk (t1 ++ (info ++ [2#8]))

private theorem add32N_eq_toNat (x y : BitVec 32) :
    add32N x.toNat y.toNat = (x + y).toNat := by
  unfold add32N; rw [withForcedNat_eq, id_eq, BitVec.toNat_add]; rfl

private theorem rotr32N_eq_toNat (x : BitVec 32) (s : Nat) (hs : 0 < s ∧ s < 32) :
    rotr32N x.toNat s = (x.rotateRight s).toNat := by
  unfold rotr32N; rw [withForcedNat_eq, id_eq]
  change x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s) = (x.rotateRight s).toNat
  have hmod : s % 32 = s := Nat.mod_eq_of_lt hs.2
  rw [BitVec.toNat_rotateRight, hmod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hpow : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hs.2)]
  have h1 : x.toNat / 2 ^ s < 2 ^ (32 - s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, ← hpow]; exact x.isLt
  have hlt : x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s) < 2 ^ 32 := by
    have h2 := Nat.le_sub_one_of_lt (Nat.mod_lt x.toNat (Nat.two_pow_pos s))
    calc x.toNat / 2 ^ s + (x.toNat % 2 ^ s) * 2 ^ (32 - s)
      _ < 2 ^ (32 - s) + (2 ^ s - 1) * 2 ^ (32 - s) :=
          Nat.add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
      _ = (1 + (2 ^ s - 1)) * 2 ^ (32 - s) := by rw [Nat.add_mul, Nat.one_mul]
      _ = 2 ^ s * 2 ^ (32 - s) := by rw [Nat.add_sub_cancel' (Nat.two_pow_pos s)]
      _ = 2 ^ 32 := hpow.symm
  have hm2 : (x.toNat * 2 ^ (32 - s)) % 2 ^ 32 = (x.toNat % 2 ^ s) * 2 ^ (32 - s) := by
    have hdiv : x.toNat = 2 ^ s * (x.toNat / 2 ^ s) + x.toNat % 2 ^ s := (Nat.div_add_mod _ _).symm
    conv_lhs => rw [hdiv, Nat.add_mul, Nat.mul_right_comm (2 ^ s), ← hpow, Nat.mul_add_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt)
  rw [hm2]
  have hdisj : (x.toNat / 2 ^ s) &&& ((x.toNat % 2 ^ s) * 2 ^ (32 - s)) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < 32 - s
    · have hlow : ((x.toNat % 2 ^ s) * 2 ^ (32 - s)).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [Nat.not_le_of_lt hi]
      rw [hlow, Bool.and_false]
    · rw [Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]
  have ha_lt : x.toNat / 2 ^ s < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have hb_lt : (x.toNat % 2 ^ s) * 2 ^ (32 - s) < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hlt
  have hand0 : (BitVec.ofNat 32 (x.toNat / 2 ^ s) &&&
      BitVec.ofNat 32 ((x.toNat % 2 ^ s) * 2 ^ (32 - s))) = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, hdisj]; rfl
  have h := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero _ _ hand0)
  rw [BitVec.toNat_add, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hlt] at h
  exact h

private theorem sSig0N_eq (x : BitVec 32) : sSig0N x.toNat = (sha256SmallSigma0 x).toNat := by
  unfold sSig0N sha256SmallSigma0
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 7 (by decide), rotr32N_eq_toNat x 18 (by decide)]
  simp [BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem sSig1N_eq (x : BitVec 32) : sSig1N x.toNat = (sha256SmallSigma1 x).toNat := by
  unfold sSig1N sha256SmallSigma1
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 17 (by decide), rotr32N_eq_toNat x 19 (by decide)]
  simp [BitVec.toNat_xor, BitVec.toNat_ushiftRight]

private theorem bSig0N_eq (x : BitVec 32) : bSig0N x.toNat = (sha256BigSigma0 x).toNat := by
  unfold bSig0N sha256BigSigma0
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 2 (by decide), rotr32N_eq_toNat x 13 (by decide),
      rotr32N_eq_toNat x 22 (by decide)]
  simp [BitVec.toNat_xor]

private theorem bSig1N_eq (x : BitVec 32) : bSig1N x.toNat = (sha256BigSigma1 x).toNat := by
  unfold bSig1N sha256BigSigma1
  rw [withForcedNat_eq, id_eq, rotr32N_eq_toNat x 6 (by decide), rotr32N_eq_toNat x 11 (by decide),
      rotr32N_eq_toNat x 25 (by decide)]
  simp [BitVec.toNat_xor]

private theorem chN_eq (x y z : BitVec 32) :
    chN x.toNat y.toNat z.toNat = (sha256Ch x y z).toNat := by
  unfold chN sha256Ch
  rw [withForcedNat_eq, id_eq]
  change (x.toNat &&& y.toNat) ^^^ ((4294967295 - x.toNat) &&& z.toNat) = (x &&& y ^^^ ~~~x &&& z).toNat
  have hnot : 4294967295 - x.toNat = (~~~x).toNat := by rw [BitVec.toNat_not]
  rw [hnot]; simp [BitVec.toNat_xor, BitVec.toNat_and]

private theorem majN_eq (x y z : BitVec 32) :
    majN x.toNat y.toNat z.toNat = (sha256Maj x y z).toNat := by
  unfold majN sha256Maj; rw [withForcedNat_eq, id_eq]; simp [BitVec.toNat_xor, BitVec.toNat_and]

private theorem beU32Nat_eq (bs : List (BitVec 8)) :
    beU32Nat bs = (beU32OfBytes bs).toNat := by
  have step (acc : BitVec 32) (b : BitVec 8) (hacc : acc.toNat < 2 ^ 24) :
      (acc <<< 8 ||| b.zeroExtend 32).toNat = acc.toNat * 256 + b.toNat := by
    have hsh : (acc <<< 8).toNat = acc.toNat * 256 := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by omega)
    have hze : (b.zeroExtend 32).toNat = b.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
    have hand : ((acc <<< 8) &&& b.zeroExtend 32) = 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_and, hsh, hze]; change _ = 0
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit]; by_cases hi : i < 8
      · have h1 : (acc.toNat * 256).testBit i = false := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
          simp [Nat.not_le_of_lt hi]
        rw [h1, Bool.false_and]
      · rw [Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by omega) (by omega))), Bool.and_false]
    rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, hsh, hze]
    exact Nat.mod_eq_of_lt (by have := b.isLt; omega)
  unfold beU32Nat; split
  · next b0 b1 b2 b3 =>
    rw [withForcedNat_eq, id_eq]
    change b0.toNat * 16777216 + (b1.toNat * 65536 + (b2.toNat * 256 + b3.toNat)) =
      (beU32OfBytes [b0, b1, b2, b3]).toNat
    unfold beU32OfBytes; simp only [List.foldl_cons, List.foldl_nil]
    have hz : (0#32).toNat = 0 := rfl
    have s0 := step 0#32 b0 (by decide)
    have s1 := step (0#32 <<< 8 ||| b0.zeroExtend 32) b1 (by rw [s0, hz]; have := b0.isLt; omega)
    have s2 := step ((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) b2
      (by rw [s1, s0, hz]; have := b0.isLt; have := b1.isLt; omega)
    have s3 := step (((0#32 <<< 8 ||| b0.zeroExtend 32) <<< 8 ||| b1.zeroExtend 32) <<< 8 ||| b2.zeroExtend 32) b3
      (by rw [s2, s1, s0, hz]; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega)
    rw [s3, s2, s1, s0, hz]; omega
  · rfl

private theorem getD_map_toNat (xs : List (BitVec 32)) (i : Nat) :
    (xs.map BitVec.toNat).getD i 0 = (xs.getD i 0#32).toNat := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem sha256ScheduleNat_eq (w16 : List (BitVec 32)) :
    sha256ScheduleNat (w16.map BitVec.toNat) = (sha256Schedule w16).map BitVec.toNat := by
  unfold sha256ScheduleNat sha256Schedule
  rw [← List.map_take]
  generalize w16.take 16 = init
  suffices ∀ (idxs : List Nat) (acc : List (BitVec 32)),
      idxs.foldl (fun ws i =>
        withForcedNat (add32N (add32N (add32N (ws.getD i 0) (sSig0N (ws.getD (i + 1) 0)))
          (ws.getD (i + 9) 0)) (sSig1N (ws.getD (i + 14) 0))) fun next =>
        ws ++ [next]) (acc.map BitVec.toNat) =
      (idxs.foldl (fun ws i =>
        ws ++ [ws.getD i 0#32 + sha256SmallSigma0 (ws.getD (i + 1) 0#32) +
          ws.getD (i + 9) 0#32 + sha256SmallSigma1 (ws.getD (i + 14) 0#32)]) acc).map
        BitVec.toNat from this (List.range 48) init
  intro idxs
  induction idxs with
  | nil => intro _; rfl
  | cons i idxs ih =>
    intro acc
    rw [List.foldl_cons, List.foldl_cons]
    rw [withForcedNat_eq, getD_map_toNat, getD_map_toNat, getD_map_toNat, getD_map_toNat,
        sSig0N_eq, sSig1N_eq, add32N_eq_toNat, add32N_eq_toNat, add32N_eq_toNat]
    have happ := ih (acc ++ [acc.getD i 0#32 + sha256SmallSigma0 (acc.getD (i + 1) 0#32) +
        acc.getD (i + 9) 0#32 + sha256SmallSigma1 (acc.getD (i + 14) 0#32)])
    rw [List.map_append, List.map_singleton] at happ
    exact happ

private theorem sha256RoundNat_eq (st : List (BitVec 32)) (k w : BitVec 32) :
    sha256RoundNat (st.map BitVec.toNat) k.toNat w.toNat =
      (sha256Round st k w).map BitVec.toNat := by
  unfold sha256RoundNat sha256Round
  simp only [withForcedNat_eq, getD_map_toNat, bSig1N_eq, chN_eq, bSig0N_eq, majN_eq,
    add32N_eq_toNat, List.map_cons, List.map_nil]

private theorem sha256BlockNat_eq (st : List (BitVec 32)) (block : List (BitVec 8)) :
    sha256BlockNat (st.map BitVec.toNat) block =
      (sha256CompressBlock st block).map BitVec.toNat := by
  unfold sha256BlockNat sha256CompressBlock
  dsimp only
  have hw16 : ((List.range 16).map fun i => beU32Nat ((block.drop (4 * i)).take 4)) =
      ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)).map BitVec.toNat := by
    rw [List.map_map]; congr 1; funext i; exact beU32Nat_eq _
  rw [hw16, sha256ScheduleNat_eq]
  generalize sha256Schedule ((List.range 16).map fun i => beU32OfBytes ((block.drop (4 * i)).take 4)) = ws
  have hfold : ∀ (idxs : List Nat) (cur : List (BitVec 32)),
      idxs.foldl (fun c i => sha256RoundNat c (sha256KNat.getD i 0)
        ((ws.map BitVec.toNat).getD i 0)) (cur.map BitVec.toNat) =
      (idxs.foldl (fun c i => sha256Round c (sha256K.getD i 0#32) (ws.getD i 0#32)) cur).map
        BitVec.toNat := by
    intro idxs
    induction idxs with
    | nil => intro _; rfl
    | cons i idxs ih =>
      intro cur
      rw [List.foldl_cons, List.foldl_cons]
      dsimp only [sha256KNat]
      rw [getD_map_toNat, getD_map_toNat, sha256RoundNat_eq]
      exact ih _
  rw [hfold]
  generalize (List.range 64).foldl (fun c i => sha256Round c (sha256K.getD i 0#32) (ws.getD i 0#32)) st = st'
  rw [List.map_map]
  congr 1; funext i
  simp only [Function.comp_apply, getD_map_toNat, add32N_eq_toNat]

private theorem beBytes4Nat_eq (w : BitVec 32) :
    beBytes4Nat w.toNat = toBEBytes 4 w := by
  rw [toBEBytes_4_eq_beBytesOfU32]
  unfold beBytes4Nat beBytesOfU32
  change [BitVec.ofNat 8 (w.toNat / 16777216),
          BitVec.ofNat 8 (w.toNat / 65536 % 256),
          BitVec.ofNat 8 (w.toNat / 256 % 256),
          BitVec.ofNat 8 (w.toNat % 256)] =
    [(w >>> 24).truncate 8, (w >>> 16).truncate 8, (w >>> 8).truncate 8, (w >>> 0).truncate 8]
  have h1 : BitVec.ofNat 8 (w.toNat / 16777216) = (w >>> 24).truncate 8 := by
    apply BitVec.eq_of_toNat_eq; have := w.isLt
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h2 : BitVec.ofNat 8 (w.toNat / 65536 % 256) = (w >>> 16).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h3 : BitVec.ofNat 8 (w.toNat / 256 % 256) = (w >>> 8).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have h4 : BitVec.ofNat 8 (w.toNat % 256) = (w >>> 0).truncate 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h1, h2, h3, h4]

private theorem beBytes8Fast_eq (n : Nat) :
    beBytes8Fast n = toBEBytes 8 (BitVec.ofNat 64 n) := by
  unfold beBytes8Fast toBEBytes
  dsimp only
  change [BitVec.ofNat 8 ((n % 18446744073709551616) / 72057594037927936),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 281474976710656 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 1099511627776 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 4294967296 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 16777216 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 65536 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) / 256 % 256),
          BitVec.ofNat 8 ((n % 18446744073709551616) % 256)] =
    List.ofFn fun j : Fin 8 => (BitVec.ofNat 64 n).extractLsb' (8 * (8 - 1 - j.val)) 8
  have hw : n % 18446744073709551616 = (BitVec.ofNat 64 n).toNat := by
    simp [BitVec.toNat_ofNat]
  rw [hw]
  generalize (BitVec.ofNat 64 n) = x
  change [BitVec.ofNat 8 (x.toNat / 72057594037927936),
          BitVec.ofNat 8 (x.toNat / 281474976710656 % 256),
          BitVec.ofNat 8 (x.toNat / 1099511627776 % 256),
          BitVec.ofNat 8 (x.toNat / 4294967296 % 256),
          BitVec.ofNat 8 (x.toNat / 16777216 % 256),
          BitVec.ofNat 8 (x.toNat / 65536 % 256),
          BitVec.ofNat 8 (x.toNat / 256 % 256),
          BitVec.ofNat 8 (x.toNat % 256)] =
    [x.extractLsb' 56 8, x.extractLsb' 48 8, x.extractLsb' 40 8, x.extractLsb' 32 8,
     x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]
  have hex : ∀ (s : Nat), x.extractLsb' s 8 = BitVec.ofNat 8 ((x.toNat / 2 ^ s) % 256) := by
    intro s
    have htr : x.extractLsb' s 8 = (x >>> s).truncate 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    rw [htr]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hex 56, hex 48, hex 40, hex 32, hex 24, hex 16, hex 8, hex 0]
  have h56 : (x.toNat / 72057594037927936) % 256 = x.toNat / 72057594037927936 :=
    Nat.mod_eq_of_lt (by have := x.isLt; omega)
  simp only [Nat.pow_zero, Nat.div_one]
  congr 2
  exact h56.symm

private theorem sha256PureFast_eq (m : HwBytes) :
    sha256PureFast m = sha256With sha256CompressFast m := by
  have hF : sha256CompressFast = sha256CompressState :=
    sha256CompressFast_eq_spqr.trans sha256CompressState_eq_spqrSha256Compress.symm
  rw [hF]
  unfold sha256PureFast sha256With sha256Pad chunks64Fast
  dsimp only
  rw [beBytes8Fast_eq, ← chunks64_eq_map_range, foldl_sha256CompressState_toList]
  have hiv : ([0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
               0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19] : List Nat) =
      sha256IV.toList.map BitVec.toNat := rfl
  rw [hiv]
  generalize chunks64 (m ++ [0x80#8] ++ List.replicate ((119 - m.length % 64) % 64) 0#8 ++
    toBEBytes 8 (BitVec.ofNat 64 (8 * m.length))) = blocks
  have hfold : ∀ (bs : List HwBytes) (st : List (BitVec 32)),
      bs.foldl sha256BlockNat (st.map BitVec.toNat) =
        (bs.foldl sha256CompressBlock st).map BitVec.toNat := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih =>
      intro st; simp only [List.foldl_cons, sha256BlockNat_eq]; exact ih _
  rw [hfold, List.flatMap_map]
  congr 1; funext w; exact beBytes4Nat_eq w

private theorem xorByteFast_eq (x c : BitVec 8) : xorByteFast x c = x ^^^ c := by
  apply BitVec.eq_of_toNat_eq
  unfold xorByteFast
  change (x.toNat ^^^ c.toNat) % 256 = (x ^^^ c).toNat
  rw [← BitVec.toNat_xor, Nat.mod_eq_of_lt (x ^^^ c).isLt]

private theorem byteSpecs_hmacWith_eq (F : ShaCompress) (k m : HwBytes) :
    CryptoGames.HMAC.hmacWith F k m = ByteSpecs.hmacWith F k m := by
  unfold CryptoGames.HMAC.hmacWith ByteSpecs.hmacWith
    CryptoGames.HMAC.sha256With ByteSpecs.sha256With
    CryptoGames.HMAC.sha256Pad ByteSpecs.sha256Pad
    CryptoGames.HMAC.chunks64 ByteSpecs.chunks64
    CryptoGames.HMAC.sha256IV ByteSpecs.sha256IV
    CryptoGames.HMAC.toBEBytes ByteSpecs.toBEBytes
  rfl

private theorem hmacPureFast_eq (k m : HwBytes) :
    hmacPureFast k m = hmacSha256Fast k m := by
  unfold hmacPureFast hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, ← byteSpecs_hmacWith_eq]
  unfold CryptoGames.HMAC.hmacWith
  simp only [sha256PureFast_eq]
  have hxor36 : (fun b => xorByteFast b 0x36#8) = (· ^^^ 0x36#8) := by
    funext b; exact xorByteFast_eq b 0x36#8
  have hxor5c : (fun b => xorByteFast b 0x5c#8) = (· ^^^ 0x5c#8) := by
    funext b; exact xorByteFast_eq b 0x5c#8
  rw [hxor36, hxor5c]
  by_cases hlt : 64 < k.length
  · have hb : Nat.blt 64 k.length = true := Nat.blt_eq.mpr hlt
    simp only [hb, hlt, ↓reduceIte]; rfl
  · have hb : Nat.blt 64 k.length = false := Bool.eq_false_iff.mpr (fun h => hlt (Nat.blt_eq.mp h))
    simp only [hb, hlt, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem hkdfBlock2PureFast_eq (prk info : HwBytes) :
    hkdfBlock2PureFast prk info =
      CryptoGames.HMAC.hmacWith sha256CompressFast prk
        (CryptoGames.HMAC.hmacWith sha256CompressFast prk (info ++ [1#8]) ++ (info ++ [2#8])) := by
  unfold hkdfBlock2PureFast
  simp only [forceListBV8_eq, hmacPureFast_eq]
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, byteSpecs_hmacWith_eq]

private theorem spqrIdxOfBytes?_spqrLeBytes4 (idx : BitVec 32) :
    spqrIdxOfBytes? (spqrLeBytes4 idx) = some idx := by
  simp only [spqrLeBytes4, spqrIdxOfBytes?, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have hlt : idx.toNat < 4294967296 := idx.isLt
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  change (idx.toNat % 256 + idx.toNat / 256 % 256 * 256 +
    idx.toNat / 65536 % 256 * 65536 + idx.toNat / 16777216 % 256 * 16777216) % 4294967296 = idx.toNat
  have hd1 : idx.toNat / 65536 = idx.toNat / 256 / 256 := by rw [Nat.div_div_eq_div_mul]
  have hd2 : idx.toNat / 16777216 = idx.toNat / 65536 / 256 := by rw [Nat.div_div_eq_div_mul]
  have hm0 := Nat.mod_add_div idx.toNat 256
  have hm1 := Nat.mod_add_div (idx.toNat / 256) 256
  have hm2 := Nat.mod_add_div (idx.toNat / 65536) 256
  rw [← hd1] at hm1
  rw [← hd2] at hm2
  have hq3 : idx.toNat / 16777216 < 256 := by omega
  have hm3 : idx.toNat / 16777216 % 256 = idx.toNat / 16777216 := Nat.mod_eq_of_lt hq3
  rw [hm3]
  have hsum : idx.toNat % 256 + idx.toNat / 256 % 256 * 256 +
      idx.toNat / 65536 % 256 * 65536 + idx.toNat / 16777216 * 16777216 = idx.toNat := by omega
  rw [hsum, Nat.mod_eq_of_lt hlt]

private theorem hkdfToVecUnchecked_64_length (F : ShaCompress) (salt ikm info : Bytes) :
    (hkdfToVecUnchecked F salt ikm info 64).length = 64 := by
  unfold hkdfToVecUnchecked hkdfToSliceUnchecked hkdfExpand
  change ((hkdfBlocks F (hkdfExtractBytes F salt ikm) info 2).flatten.take 64).length = 64
  dsimp only [hkdfBlocks, List.nil_append, List.cons_append, List.flatten_cons, List.flatten_nil]
  simp only [List.length_take, List.length_append, List.length_nil, length_hmacWith]
  rfl

private theorem authenticator_update_eq (F : ShaCompress) (self : Authenticator) (ep : Epoch) (k : Bytes) :
    self.update F ep k =
      { rootKey := (hkdfToVecUnchecked F (List.replicate 32 0) (self.rootKey ++ k)
          (Authenticator.updateLabel ++ toBEBytes 8 ep) 64).take 32
        macKey := (hkdfToVecUnchecked F (List.replicate 32 0) (self.rootKey ++ k)
          (Authenticator.updateLabel ++ toBEBytes 8 ep) 64).drop 32 } := rfl

private theorem authenticator_update_lengths (F : ShaCompress) (self : Authenticator) (ep : Epoch) (k : Bytes) :
    (self.update F ep k).rootKey.length = 32 ∧
    (self.update F ep k).macKey.length = 32 := by
  rw [authenticator_update_eq]
  dsimp only
  rw [List.length_take, List.length_drop, hkdfToVecUnchecked_64_length]
  exact ⟨rfl, rfl⟩

private theorem authenticator_new_lengths (F : ShaCompress) (k : Bytes) (ep : Epoch) :
    (Authenticator.new F k ep).rootKey.length = 32 ∧
    (Authenticator.new F k ep).macKey.length = 32 :=
  authenticator_update_lengths F { rootKey := List.replicate 32 0, macKey := List.replicate 32 0 } ep k

private theorem proto_takeExact_append (xs ys : Bytes) :
    Proto.takeExact xs.length (xs ++ ys) = .ok (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.cons_append, Proto.takeExact, ih, Bind.bind, Except.bind]

private theorem proto_takeExact_of_length {n : Nat} {xs : Bytes} (h : xs.length = n) (ys : Bytes) :
    Proto.takeExact n (xs ++ ys) = .ok (xs, ys) := by
  subst h; exact proto_takeExact_append xs ys

private theorem isEmpty_eq_false_of_length_eq_32 {xs : Bytes} (h : xs.length = 32) :
    xs.isEmpty = false := by
  cases xs with
  | nil => cases h
  | cons _ _ => rfl

private theorem encodeBytesField_1_of_length_32 {xs : Bytes} (h : xs.length = 32) :
    Proto.encodeBytesField 1#32 xs = [0x0a#8, 0x20#8] ++ xs := by
  simp only [Proto.encodeBytesField, isEmpty_eq_false_of_length_eq_32 h, Bool.false_eq_true,
    ↓reduceIte, Proto.encodeBytesUncond, h]
  rfl

private theorem encodeBytesField_2_of_length_32 {xs : Bytes} (h : xs.length = 32) :
    Proto.encodeBytesField 2#32 xs = [0x12#8, 0x20#8] ++ xs := by
  simp only [Proto.encodeBytesField, isEmpty_eq_false_of_length_eq_32 h, Bool.false_eq_true,
    ↓reduceIte, Proto.encodeBytesUncond, h]
  rfl

private theorem protoAuthenticator_encodeRaw_of_lengths (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    ProtoAuthenticator.encodeRaw auth.intoPb =
      0x0a#8 :: 0x20#8 :: (auth.rootKey ++ (0x12#8 :: 0x20#8 :: auth.macKey)) := by
  unfold ProtoAuthenticator.encodeRaw Authenticator.intoPb
  rw [encodeBytesField_1_of_length_32 hrk, encodeBytesField_2_of_length_32 hmk]
  simp only [List.cons_append, List.nil_append]

private theorem protoAuthenticator_encodeRaw_length (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (ProtoAuthenticator.encodeRaw auth.intoPb).length = 68 := by
  rw [protoAuthenticator_encodeRaw_of_lengths auth hrk hmk]
  simp only [List.length_cons, List.length_append, hrk, hmk]

private theorem proto_mergeBytes_32 {xs : Bytes} (h : xs.length = 32) (after : Bytes) :
    Proto.mergeBytes .lengthDelimited (0x20#8 :: (xs ++ after)) = .ok (xs, after) := by
  unfold Proto.mergeBytes Proto.checkWireType
  have hd : Proto.decodeVarint (0x20#8 :: (xs ++ after)) = .ok (32#64, xs ++ after) := rfl
  dsimp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [hd]; dsimp only
  exact proto_takeExact_of_length h after

private theorem mergeFieldsLoop_step {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (fuel : Nat) (m m' : M) (b : BitVec 8) (rest rest' : Bytes) (depth : Nat)
    (tag : BitVec 32) (wt : WireType)
    (hkey : Proto.decodeKey (b :: rest) = .ok ((tag, wt), rest))
    (hfield : mergeField m tag wt rest depth = .ok (m', rest')) :
    Proto.mergeFieldsLoop mergeField (fuel + 1) m (b :: rest) depth =
      Proto.mergeFieldsLoop mergeField fuel m' rest' depth := by
  conv_lhs => unfold Proto.mergeFieldsLoop
  dsimp only [Bind.bind, Except.bind]
  rw [hkey]; dsimp only
  rw [hfield]

private theorem protoAuthenticator_mergeFieldsLoop (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) (depth : Nat) :
    Proto.mergeFieldsLoop ProtoAuthenticator.mergeField 68 default
      (ProtoAuthenticator.encodeRaw auth.intoPb) depth = .ok auth.intoPb := by
  rw [protoAuthenticator_encodeRaw_of_lengths auth hrk hmk]
  have hf1 : ProtoAuthenticator.mergeField default 1#32 .lengthDelimited
      (0x20#8 :: (auth.rootKey ++ (0x12#8 :: 0x20#8 :: auth.macKey))) depth =
      .ok ({ rootKey := auth.rootKey, macKey := [] }, 0x12#8 :: 0x20#8 :: auth.macKey) := by
    unfold ProtoAuthenticator.mergeField
    dsimp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [proto_mergeBytes_32 hrk]; rfl
  have hf2 : ProtoAuthenticator.mergeField { rootKey := auth.rootKey, macKey := [] } 2#32 .lengthDelimited
      (0x20#8 :: (auth.macKey ++ [])) depth =
      .ok (auth.intoPb, []) := by
    unfold ProtoAuthenticator.mergeField
    dsimp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [proto_mergeBytes_32 hmk]; rfl
  rw [mergeFieldsLoop_step _ 67 _ _ 0x0a#8 _ _ depth 1#32 .lengthDelimited rfl hf1]
  rw [← List.append_nil auth.macKey]
  rw [mergeFieldsLoop_step _ 66 _ _ 0x12#8 _ _ depth 2#32 .lengthDelimited rfl hf2]
  rfl

private theorem proto_mergeMessage_of_length {M : Type}
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (m m' : M) (raw after : Bytes) (n depth' : Nat) (b : BitVec 8)
    (hb : Proto.decodeVarint (b :: (raw ++ after)) = .ok (BitVec.ofNat 64 n, raw ++ after))
    (hn : (BitVec.ofNat 64 n).toNat = n)
    (hlen : raw.length = n)
    (hloop : Proto.mergeFieldsLoop mergeField n m raw depth' = .ok m') :
    Proto.mergeMessage mergeField .lengthDelimited m (b :: (raw ++ after)) (depth' + 1) =
      .ok (m', after) := by
  unfold Proto.mergeMessage Proto.checkWireType
  dsimp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [hb]; dsimp only
  rw [hn, proto_takeExact_of_length hlen after]; dsimp only
  rw [hlen, hloop]; rfl

private theorem proto_mergeOptMessage_of_length {M : Type} [Inhabited M]
    (mergeField : M → BitVec 32 → WireType → Bytes → Nat → Except DecodeErr (M × Bytes))
    (m' : M) (raw after : Bytes) (n depth' : Nat) (b : BitVec 8)
    (hb : Proto.decodeVarint (b :: (raw ++ after)) = .ok (BitVec.ofNat 64 n, raw ++ after))
    (hn : (BitVec.ofNat 64 n).toNat = n)
    (hlen : raw.length = n)
    (hloop : Proto.mergeFieldsLoop mergeField n default raw depth' = .ok m') :
    Proto.mergeOptMessage mergeField .lengthDelimited none (b :: (raw ++ after)) (depth' + 1) =
      .ok (some m', after) := by
  unfold Proto.mergeOptMessage Option.getD
  rw [proto_mergeMessage_of_length mergeField default m' raw after n depth' b hb hn hlen hloop]
  rfl

private def vnInitPb (dir : Direction) (k : Bytes) : VersionNegotiationPB :=
  { authKey := k, direction := dir.toI32, minVersion := Version.v1.toI32,
    chainParams := some DEFAULT_CHAIN_PARAMS.intoPb }

private abbrev vnTailA2B : Bytes := [0x18#8, 0x01#8, 0x22#8, 0x00#8]

private theorem vnInitPb_a2b_encodeRaw {k : Bytes} (hk : k.length = 32) :
    VersionNegotiationPB.encodeRaw (vnInitPb .a2b k) = 0x0a#8 :: 0x20#8 :: (k ++ vnTailA2B) := by
  unfold VersionNegotiationPB.encodeRaw vnInitPb; rw [encodeBytesField_1_of_length_32 hk]
  change ([0x0a#8, 0x20#8] ++ k) ++ [] ++ [0x18#8, 0x01#8] ++ [0x22#8, 0x00#8] =
    0x0a#8 :: 0x20#8 :: (k ++ vnTailA2B)
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem vnInitPb_a2b_encodeRaw_length {k : Bytes} (hk : k.length = 32) :
    (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k)).length = 38 := by
  rw [vnInitPb_a2b_encodeRaw hk]; simp only [List.length_cons, List.length_append, List.length_nil, hk]

private theorem vnInitPb_a2b_mergeFieldsLoop {k : Bytes} (hk : k.length = 32) (depth : Nat) :
    Proto.mergeFieldsLoop VersionNegotiationPB.mergeField 38 default
      (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k)) (depth + 1) = .ok (vnInitPb .a2b k) := by
  rw [vnInitPb_a2b_encodeRaw hk]
  have hf1 : VersionNegotiationPB.mergeField default 1#32 .lengthDelimited
      (0x20#8 :: (k ++ vnTailA2B)) (depth + 1) =
      .ok ({ (default : VersionNegotiationPB) with authKey := k }, vnTailA2B) := by
    unfold VersionNegotiationPB.mergeField
    dsimp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]; rw [proto_mergeBytes_32 hk]; rfl
  rw [mergeFieldsLoop_step _ 37 _ _ 0x0a#8 _ _ (depth + 1) 1#32 .lengthDelimited rfl hf1]; rfl

private def ucKeysUnsampledPb (auth : Authenticator) : V1State.Unchunked.KeysUnsampled :=
  { epoch := 1#64, auth := some auth.intoPb }

private theorem ucKeysUnsampledPb_encodeRaw (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth) =
      0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (ProtoAuthenticator.encodeRaw auth.intoPb ++ []) := by
  unfold V1State.Unchunked.KeysUnsampled.encodeRaw ucKeysUnsampledPb
    Proto.encodeOptMessage Proto.encodeMessage; dsimp only
  rw [protoAuthenticator_encodeRaw_length auth hrk hmk, List.append_nil]; rfl

private theorem ucKeysUnsampledPb_encodeRaw_length (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)).length = 72 := by
  rw [ucKeysUnsampledPb_encodeRaw auth hrk hmk, List.append_nil]
  simp only [List.length_cons, protoAuthenticator_encodeRaw_length auth hrk hmk]

private theorem ucKeysUnsampledPb_mergeFieldsLoop (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) (depth : Nat) :
    Proto.mergeFieldsLoop V1State.Unchunked.KeysUnsampled.mergeField 72 default
      (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)) (depth + 1) =
        .ok (ucKeysUnsampledPb auth) := by
  rw [ucKeysUnsampledPb_encodeRaw auth hrk hmk]
  have hf2 : V1State.Unchunked.KeysUnsampled.mergeField { epoch := 1#64, auth := none } 2#32 .lengthDelimited
      (0x44#8 :: (ProtoAuthenticator.encodeRaw auth.intoPb ++ [])) (depth + 1) =
      .ok (ucKeysUnsampledPb auth, []) := by
    unfold V1State.Unchunked.KeysUnsampled.mergeField
    dsimp only [Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [proto_mergeOptMessage_of_length ProtoAuthenticator.mergeField auth.intoPb
      (ProtoAuthenticator.encodeRaw auth.intoPb) [] 68 depth 0x44#8 rfl rfl
      (protoAuthenticator_encodeRaw_length auth hrk hmk)
      (protoAuthenticator_mergeFieldsLoop auth hrk hmk depth)]; rfl
  rw [mergeFieldsLoop_step _ 71 _ { epoch := 1#64, auth := none } 0x08#8 _
    (0x12#8 :: 0x44#8 :: (ProtoAuthenticator.encodeRaw auth.intoPb ++ [])) (depth + 1) 1#32 .varint rfl rfl]
  rw [mergeFieldsLoop_step _ 70 _ _ 0x12#8 _ _ (depth + 1) 2#32 .lengthDelimited rfl hf2]; rfl

private def v1StateA0Pb (auth : Authenticator) : V1State :=
  { innerState := some (.keysUnsampled { uc := some (ucKeysUnsampledPb auth) }) }

private theorem chunkedKeysUnsampledPb_encodeRaw (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) } =
      0x0a#8 :: 0x48#8 :: (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth) ++ []) := by
  unfold V1State.Chunked.KeysUnsampled.encodeRaw Proto.encodeOptMessage Proto.encodeMessage; dsimp only
  rw [ucKeysUnsampledPb_encodeRaw_length auth hrk hmk, List.append_nil]; rfl

private theorem chunkedKeysUnsampledPb_encodeRaw_length (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }).length = 74 := by
  rw [chunkedKeysUnsampledPb_encodeRaw auth hrk hmk, List.append_nil]
  simp only [List.length_cons, ucKeysUnsampledPb_encodeRaw_length auth hrk hmk]

private theorem chunkedKeysUnsampledPb_mergeFieldsLoop (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) (depth : Nat) :
    Proto.mergeFieldsLoop V1State.Chunked.KeysUnsampled.mergeField 74 default
      (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }) (depth + 2) =
        .ok { uc := some (ucKeysUnsampledPb auth) } := by
  rw [chunkedKeysUnsampledPb_encodeRaw auth hrk hmk]
  have hf1 : V1State.Chunked.KeysUnsampled.mergeField default 1#32 .lengthDelimited
      (0x48#8 :: (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth) ++ [])) (depth + 2) =
      .ok ({ uc := some (ucKeysUnsampledPb auth) }, []) := by
    change V1State.Chunked.KeysUnsampled.mergeField { uc := none } 1#32 .lengthDelimited _ ((depth + 1) + 1) = _
    unfold V1State.Chunked.KeysUnsampled.mergeField
    dsimp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [proto_mergeOptMessage_of_length V1State.Unchunked.KeysUnsampled.mergeField (ucKeysUnsampledPb auth)
      (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)) [] 72 (depth + 1) 0x48#8 rfl rfl
      (ucKeysUnsampledPb_encodeRaw_length auth hrk hmk)
      (ucKeysUnsampledPb_mergeFieldsLoop auth hrk hmk depth)]; rfl
  rw [mergeFieldsLoop_step _ 73 _ _ 0x0a#8 _ _ (depth + 2) 1#32 .lengthDelimited rfl hf1]; rfl

private theorem v1State_mergeField_1 (bs : Bytes) (depth : Nat)
    (v : V1State.Chunked.KeysUnsampled) (bs' : Bytes)
    (h : Proto.mergeMessage V1State.Chunked.KeysUnsampled.mergeField .lengthDelimited default bs depth = .ok (v, bs')) :
    V1State.mergeField default 1#32 .lengthDelimited bs depth =
    .ok ({ innerState := some (.keysUnsampled v) }, bs') := by
  unfold V1State.mergeField V1State.InnerState.merge
  change (do
    let (is', bs'') ← (do
      let (v, bs') ← Proto.mergeMessage V1State.Chunked.KeysUnsampled.mergeField .lengthDelimited default bs depth
      Except.ok (some (V1State.InnerState.keysUnsampled v), bs'))
    Except.ok ({ innerState := is' : V1State }, bs'')) = _
  rw [h]; rfl

private theorem pqRatchetState_mergeField_3 (vn : Option VersionNegotiationPB)
    (bs : Bytes) (depth : Nat) (v : V1State) (bs' : Bytes)
    (h : Proto.mergeMessage V1State.mergeField .lengthDelimited default bs depth = .ok (v, bs')) :
    PqRatchetState.mergeField { versionNegotiation := vn, chain := none, inner := none }
      3#32 .lengthDelimited bs depth =
    .ok ({ versionNegotiation := vn, chain := none, inner := some (.v1 v) }, bs') := by
  unfold PqRatchetState.mergeField PqRatchetState.Inner.merge
  change (do
    let (i', bs'') ← (do
      let (v, bs') ← Proto.mergeMessage V1State.mergeField .lengthDelimited default bs depth
      Except.ok (some (PqRatchetState.Inner.v1 v), bs'))
    Except.ok ({ versionNegotiation := vn, chain := none, inner := i' : PqRatchetState }, bs'')) = _
  rw [h]; rfl

private theorem v1StateA0Pb_encodeRaw (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    V1State.encodeRaw (v1StateA0Pb auth) =
      0x0a#8 :: 0x4a#8 :: (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) } ++ []) := by
  unfold V1State.encodeRaw v1StateA0Pb V1State.InnerState.encode Proto.encodeMessage; dsimp only
  rw [chunkedKeysUnsampledPb_encodeRaw_length auth hrk hmk, List.append_nil]; rfl

private theorem v1StateA0Pb_encodeRaw_length (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (V1State.encodeRaw (v1StateA0Pb auth)).length = 76 := by
  rw [v1StateA0Pb_encodeRaw auth hrk hmk, List.append_nil]
  simp only [List.length_cons, chunkedKeysUnsampledPb_encodeRaw_length auth hrk hmk]

private theorem v1StateA0Pb_mergeFieldsLoop (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) (depth : Nat) :
    Proto.mergeFieldsLoop V1State.mergeField 76 default
      (V1State.encodeRaw (v1StateA0Pb auth)) (depth + 3) = .ok (v1StateA0Pb auth) := by
  rw [v1StateA0Pb_encodeRaw auth hrk hmk]
  have hf1 := v1State_mergeField_1
    (0x4a#8 :: (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) } ++ []))
    (depth + 3) { uc := some (ucKeysUnsampledPb auth) } []
    (proto_mergeMessage_of_length V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some (ucKeysUnsampledPb auth) }
      (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }) [] 74 (depth + 2) 0x4a#8 rfl rfl
      (chunkedKeysUnsampledPb_encodeRaw_length auth hrk hmk)
      (chunkedKeysUnsampledPb_mergeFieldsLoop auth hrk hmk depth))
  rw [mergeFieldsLoop_step _ 75 _ _ 0x0a#8 _ _ (depth + 3) 1#32 .lengthDelimited rfl hf1]; rfl

private def pqRatchetStateA0 (k : Bytes) (auth : Authenticator) : PqRatchetState :=
  { versionNegotiation := some (vnInitPb .a2b k), chain := none, inner := some (.v1 (v1StateA0Pb auth)) }

private theorem pqRatchetStateA0_encode {k : Bytes} (hk : k.length = 32) (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    PqRatchetState.encode (pqRatchetStateA0 k auth) =
      0x0a#8 :: 0x26#8 :: (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k) ++
        (0x1a#8 :: 0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ []))) := by
  unfold PqRatchetState.encode PqRatchetState.encodeRaw pqRatchetStateA0
    PqRatchetState.Inner.encode Proto.encodeOptMessage Proto.encodeMessage; dsimp only
  rw [vnInitPb_a2b_encodeRaw_length hk, v1StateA0Pb_encodeRaw_length auth hrk hmk]
  change ([0x0a#8, 0x26#8] ++ VersionNegotiationPB.encodeRaw (vnInitPb .a2b k)) ++ [] ++
    ([0x1a#8, 0x4c#8] ++ V1State.encodeRaw (v1StateA0Pb auth)) =
    0x0a#8 :: 0x26#8 :: (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k) ++
      (0x1a#8 :: 0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ [])))
  simp only [List.cons_append, List.nil_append, List.append_nil]

private theorem pqRatchetStateA0_encode_length {k : Bytes} (hk : k.length = 32) (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (PqRatchetState.encode (pqRatchetStateA0 k auth)).length = 118 := by
  rw [pqRatchetStateA0_encode hk auth hrk hmk, List.append_nil]
  simp only [List.length_cons, List.length_append, vnInitPb_a2b_encodeRaw_length hk,
    v1StateA0Pb_encodeRaw_length auth hrk hmk]

private theorem proto_decodeState_pqRatchetStateA0 {k : Bytes} (hk : k.length = 32) (auth : Authenticator)
    (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    Proto.decodeState (Proto.encodeState (pqRatchetStateA0 k auth)) = .ok (pqRatchetStateA0 k auth) := by
  unfold Proto.decodeState PqRatchetState.decode Proto.decodeTopLevelMessage
    Proto.mergeTopLevelMessage Proto.encodeState Proto.RECURSION_LIMIT
  rw [pqRatchetStateA0_encode_length hk auth hrk hmk, pqRatchetStateA0_encode hk auth hrk hmk]
  have hf1 : PqRatchetState.mergeField default 1#32 .lengthDelimited
      (0x26#8 :: (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k) ++
        (0x1a#8 :: 0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ [])))) 100 =
      .ok ({ versionNegotiation := some (vnInitPb .a2b k), chain := none, inner := none },
        0x1a#8 :: 0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ [])) := by
    change PqRatchetState.mergeField { versionNegotiation := none, chain := none, inner := none }
      1#32 .lengthDelimited _ (99 + 1) = _
    unfold PqRatchetState.mergeField
    dsimp only [beq_self_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [proto_mergeOptMessage_of_length VersionNegotiationPB.mergeField (vnInitPb .a2b k)
      (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k))
      (0x1a#8 :: 0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ []))
      38 99 0x26#8 rfl rfl (vnInitPb_a2b_encodeRaw_length hk)
      (vnInitPb_a2b_mergeFieldsLoop hk 98)]; rfl
  have hf3 := pqRatchetState_mergeField_3 (some (vnInitPb .a2b k))
    (0x4c#8 :: (V1State.encodeRaw (v1StateA0Pb auth) ++ [])) 100 (v1StateA0Pb auth) []
    (proto_mergeMessage_of_length V1State.mergeField default (v1StateA0Pb auth)
      (V1State.encodeRaw (v1StateA0Pb auth)) [] 76 99 0x4c#8 rfl rfl
      (v1StateA0Pb_encodeRaw_length auth hrk hmk)
      (v1StateA0Pb_mergeFieldsLoop auth hrk hmk 96))
  rw [mergeFieldsLoop_step _ 117 _ _ 0x0a#8 _ _ 100 1#32 .lengthDelimited rfl hf1]
  rw [mergeFieldsLoop_step _ 116 _ _ 0x1a#8 _ _ 100 3#32 .lengthDelimited rfl hf3]; rfl

private theorem spqrInitB_a2b_eq (F : ShaCompress) (K : MlKem) (mac : HmacFn) (k : Bytes) :
    spqrInitB F K mac k [0#8] =
      Proto.encodeState (pqRatchetStateA0 k (Authenticator.new F k 1#64)) := rfl

private theorem decodeState_spqrInitB_a2b (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    {k : Bytes} (hk : k.length = 32) :
    decodeState (spqrDepsWithMac F K mac) (spqrInitB F K mac k [0#8]) =
      .ok (pqRatchetStateToPb (pqRatchetStateA0 k (Authenticator.new F k 1#64))) := by
  have ⟨hrk, hmk⟩ := authenticator_new_lengths F k 1#64
  rw [spqrInitB_a2b_eq]
  generalize Authenticator.new F k 1#64 = auth at hrk hmk ⊢
  unfold decodeState
  have hemp : (Proto.encodeState (pqRatchetStateA0 k auth)).isEmpty = false := by
    unfold Proto.encodeState; rw [pqRatchetStateA0_encode hk auth hrk hmk]; rfl
  rw [hemp]
  dsimp only [Bool.false_eq_true, ↓reduceIte, spqrDepsWithMac]
  rw [proto_decodeState_pqRatchetStateA0 hk auth hrk hmk]; rfl

private def firstA2BMk (F : ShaCompress) (k : Bytes) : Bytes :=
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96
  let next0 := (genr8r.drop 32).take 32
  let genNext := spqrHkdfWith F (List.replicate 32 0#8) next0 (toBEBytes 4 1#32 ++ chainNextInfo) 64
  (genNext.drop 32).take 32

private theorem ced0_a2b_next_length (F : ShaCompress) (k : Bytes) :
    ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32 |>.take 32).length = 32 := by
  simp [length_spqrHkdfWith]

private theorem ced0_a2b_nextKeyInternal (F : ShaCompress) (k : Bytes) :
    ChainEpochDirection.nextKeyInternal (spqrHkdfWith F)
      ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32 |>.take 32) 0#32 =
      .ok ((spqrHkdfWith F (List.replicate 32 0#8)
        ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32 |>.take 32)
        (toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32, 1#32, (1#32, firstA2BMk F k)) := by
  unfold ChainEpochDirection.nextKeyInternal firstA2BMk
  rw [ced0_a2b_next_length F k]
  rfl

private def chain0 (F : ShaCompress) (k : Bytes) (dir : Direction) : Chain :=
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96
  { dir := dir
    currentEpoch := 0#64
    sendEpoch := 0#64
    links := [{ send := Chain.cedForDirection genr8r dir
                recv := Chain.cedForDirection genr8r dir.switch }]
    nextRoot := genr8r.take 32
    params := DEFAULT_CHAIN_PARAMS.intoPb }

private theorem spqrChainKeyB_a2b (F : ShaCompress) (k : Bytes) (idx : BitVec 32) :
    spqrChainKeyB F k [0#8] (spqrLeBytes4 idx) =
      match (chain0 F k .b2a).recvKey (spqrHkdfWith F) 0#64 idx with
      | .ok (_, key) => key
      | .error _ => [] := by
  unfold spqrChainKeyB
  rw [show spqrDirOfParams? [0#8] = some .a2b from rfl, spqrIdxOfBytes?_spqrLeBytes4]
  rfl

private theorem keyAdvanceLoop_zero_one (F : ShaCompress) (next0 : Bytes) :
    ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F)
      { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 DEFAULT_CHAIN_PARAMS.intoPb =
      .ok { ctr := 0#32, next := next0, prev := KeyHistory.new } := by
  unfold ChainEpochDirection.keyAdvanceLoop; rfl

private theorem chain0_b2a_recvKey_one (F : ShaCompress) (k : Bytes) :
    ∃ c', (chain0 F k .b2a).recvKey (spqrHkdfWith F) 0#64 1#32 = .ok (c', firstA2BMk F k) := by
  let next0 := (spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32 |>.take 32
  have hkey :
      ChainEpochDirection.key (spqrHkdfWith F)
        { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 DEFAULT_CHAIN_PARAMS.intoPb =
      .ok ({ ctr := 1#32
             next := (spqrHkdfWith F (List.replicate 32 0#8) next0
               (toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32
             prev := KeyHistory.new }, firstA2BMk F k) := by
    unfold ChainEpochDirection.key
    have h1 : ¬ (1#32 < 0#32) := by decide
    have h2 : (1#32 == 0#32) = false := rfl
    have h3 : ¬ (1#32 - 0#32 > DEFAULT_CHAIN_PARAMS.intoPb.maxJumpOrDefault) := by decide
    have h4 : ¬ ((0#32).toNat + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) := by decide
    have h5 : ¬ (1#32 > 0#32 + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault) := by decide
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    rw [keyAdvanceLoop_zero_one F next0]
    dsimp only [KeyHistory.gc, KeyHistory.new, ChainResult.ofPanic, Pure.pure, Except.pure, ↓reduceIte]
    rw [ced0_a2b_nextKeyInternal F k]
    rfl
  unfold Chain.recvKey
  have h0 : (0#64 == 0#64 && 1#32 == 0#32) = false := rfl
  have hep : (chain0 F k .b2a).epochIdx 0#64 = .ok 0 := by unfold Chain.epochIdx chain0; simp
  have hlink : (chain0 F k .b2a).links[0]? =
      some { send := Chain.cedForDirection
               (spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96) .b2a
             recv := { ctr := 0#32, next := next0, prev := KeyHistory.new } } := rfl
  have hparams : (chain0 F k .b2a).params = DEFAULT_CHAIN_PARAMS.intoPb := rfl
  simp only [h0, hep, Bool.false_eq_true, ↓reduceIte, ChainResult.ofError, Bind.bind, Except.bind]
  rw [hlink]; dsimp only; rw [hparams, hkey]
  exact ⟨_, rfl⟩

private theorem spqrChainKeyB_a2b_one (F : ShaCompress) (k : Bytes) :
    spqrChainKeyB F k [0#8] [1#8, 0#8, 0#8, 0#8] = firstA2BMk F k := by
  change spqrChainKeyB F k [0#8] (spqrLeBytes4 1#32) = firstA2BMk F k
  rw [spqrChainKeyB_a2b]
  obtain ⟨c', hc'⟩ := chain0_b2a_recvKey_one F k
  rw [hc']

private theorem spqrHkdf_drop32_take32_96 (F : ShaCompress) (salt ikm info : Bytes) :
    ((spqrHkdfWith F salt ikm info 96).drop 32).take 32 =
      CryptoGames.HMAC.hmacWith F (CryptoGames.HMAC.hmacWith F salt ikm)
        (CryptoGames.HMAC.hmacWith F (CryptoGames.HMAC.hmacWith F salt ikm)
          (info ++ [1#8]) ++ (info ++ [2#8])) := by
  unfold spqrHkdfWith hkdfExpand
  generalize CryptoGames.HMAC.hmacWith F salt ikm = prk
  let t1 := CryptoGames.HMAC.hmacWith F prk (info ++ [1#8])
  let t2 := CryptoGames.HMAC.hmacWith F prk (t1 ++ info ++ [2#8])
  let t3 := CryptoGames.HMAC.hmacWith F prk (t2 ++ info ++ [3#8])
  change (([t1, t2, t3].flatten.take 96).drop 32).take 32 = _
  dsimp only [List.flatten_cons, List.flatten_nil]
  rw [List.append_nil]
  have h1 : t1.length = 32 := length_hmacWith _ _ _
  have h2 : t2.length = 32 := length_hmacWith _ _ _
  have h3 : t3.length = 32 := length_hmacWith _ _ _
  have htot : (t1 ++ (t2 ++ t3)).length = 96 := by
    rw [List.length_append, List.length_append, h1, h2, h3]
  rw [List.take_of_length_le (Nat.le_of_eq htot), List.drop_left' h1, List.take_left' h2]
  dsimp only [t2, t1]
  rw [List.append_assoc]

private theorem spqrHkdf_drop32_take32_64 (F : ShaCompress) (salt ikm info : Bytes) :
    ((spqrHkdfWith F salt ikm info 64).drop 32).take 32 =
      CryptoGames.HMAC.hmacWith F (CryptoGames.HMAC.hmacWith F salt ikm)
        (CryptoGames.HMAC.hmacWith F (CryptoGames.HMAC.hmacWith F salt ikm)
          (info ++ [1#8]) ++ (info ++ [2#8])) := by
  unfold spqrHkdfWith hkdfExpand
  generalize CryptoGames.HMAC.hmacWith F salt ikm = prk
  let t1 := CryptoGames.HMAC.hmacWith F prk (info ++ [1#8])
  let t2 := CryptoGames.HMAC.hmacWith F prk (t1 ++ info ++ [2#8])
  change (([t1, t2].flatten.take 64).drop 32).take 32 = _
  dsimp only [List.flatten_cons, List.flatten_nil]
  rw [List.append_nil]
  have h1 : t1.length = 32 := length_hmacWith _ _ _
  have h2 : t2.length = 32 := length_hmacWith _ _ _
  have htot : (t1 ++ t2).length = 64 := by
    rw [List.length_append, h1, h2]
  rw [List.take_of_length_le (Nat.le_of_eq htot), List.drop_left' h1,
    List.take_of_length_le (Nat.le_of_eq h2)]
  dsimp only [t2, t1]
  rw [List.append_assoc]

private theorem spqrChainKeyFast_a2b_one_eq (k : HwBytes) :
    spqrChainKeyFast k [0#8] [1#8, 0#8, 0#8, 0#8] =
      let prk0 := hmacPureFast (List.replicate 32 0#8) k
      let next0 := hkdfBlock2PureFast prk0 (textBytesFast "Signal PQ Ratchet V1 Chain  Start")
      let prk1 := hmacPureFast (List.replicate 32 0#8) next0
      hkdfBlock2PureFast prk1 ([0#8, 0#8, 0#8, 1#8] ++ textBytesFast "Signal PQ Ratchet V1 Chain Next") := by
  unfold spqrChainKeyFast
  rw [spqrChainKeyB_a2b_one]
  unfold firstA2BMk
  dsimp only
  rw [spqrHkdf_drop32_take32_96, spqrHkdf_drop32_take32_64]
  have hcs : chainStartInfo = textBytesFast "Signal PQ Ratchet V1 Chain  Start" := rfl
  have hcn : toBEBytes 4 1#32 ++ chainNextInfo =
      [0#8, 0#8, 0#8, 1#8] ++ textBytesFast "Signal PQ Ratchet V1 Chain Next" := rfl
  rw [hcs, hcn]
  simp only [hkdfBlock2PureFast_eq, hmacPureFast_eq]
  unfold hmacSha256Fast
  simp only [forceListBV8_eq, id_eq, byteSpecs_hmacWith_eq]

private theorem realSpqrSendMsg_init_a2b_of_lt64 {k c : HwBytes}
    (hk : k.length = 32) (hc : c.length < 64) :
    realSpqrSendMsg (realSpqrInit k [0#8]) c = [] := by
  rw [realSpqrSendMsg_eq_spqrSendMsgB, realSpqrInit_eq_spqrInitB]
  generalize CryptoVerification.SignalSession.realCrypto.F = F
  generalize CryptoVerification.SignalSession.realPqxdhPrims.K = K
  generalize hmacFnOfSha F = mac
  unfold spqrSendMsgB spqrSendB spqrV1WithMac toSpqrModel
  dsimp only
  unfold send
  rw [decodeState_spqrInitB_a2b F K mac hk]
  generalize Authenticator.new F k 1#64 = auth
  have hinner : (pqRatchetStateToPb (pqRatchetStateA0 k auth)).inner = some (v1StateA0Pb auth) := rfl
  have hfrom : (spqrDepsWithMac F K mac).statesFromPb (v1StateA0Pb auth) =
      .ok (.keysUnsampled { uc := { epoch := 1#64, auth := auth } }) := rfl
  dsimp only; rw [hinner]; dsimp only; rw [hfrom]
  dsimp only [spqrDepsWithMac, States.send, liftStatesResult, Bind.bind, Except.bind]
  unfold Chunked.SendEk.KeysUnsampled.send_hdr_chunk
    Unchunked.SendEk.KeysUnsampled.send_header generate KEY_GENERATION_SEED_SIZE bytesToVector?
  have htake_lt : (c.take 64).length ≠ 64 := by rw [List.length_take]; omega
  simp only [htake_lt, ↓reduceDIte]
  rfl

end SpqrBridges

/-! ## 0b. Ground Witness Pool & Kernel-Evaluated Certificates (`rfl_kernel`) -/

section GroundCerts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement (parsePreKeyWire spqrKeyBytes)
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
  (cliCoins0_eq_fast cliCoins0Fast initiateDrawsOfCoins_cliCoins0_eq)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (textBytesFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0.Interp0 (compDhByIdx compPubOfIdx)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq leBytesFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberE0 compKyberPk compKyberSk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519 (compSecretOfIdx compSecretOfIdx_length)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (x25519DhBytesFast x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision (CandEntry noCandCollisionHsBool)

private noncomputable def pqPrkLit : HwBytes := leBytesFast 32 0xec19597384b08680a028b22d7cc7f415e6979b2ee95643f6b6e07905d9c622df
private noncomputable def rk0Lit : HwBytes := leBytesFast 32 0x61ee114c7c6218231d5dc8989c493e319e457ca30a25aa7f31b40835507e86c9
private noncomputable def ck0Lit : HwBytes := leBytesFast 32 0xe44d7386028958b64ebb5f751324b0e67d621f120eeea63263e77b2c71ece3af
private noncomputable def pqrLit : HwBytes := leBytesFast 32 0x4db1c7d7cb3f0ef2dd4c4f71b3da39d48a6630179242aaa06c341d1277e3fb11
private noncomputable def ccPrkLit : HwBytes := leBytesFast 32 0x2429541396799c82dbc778deb105e581ba091898f74195fbdb85a45283c6396a
private noncomputable def stRkLit : HwBytes := leBytesFast 32 0x181e9b485bd683950efcead5d67ad9ab817002ab7bf0cda342af9a4ddc2daeca
private noncomputable def stCksLit : HwBytes := leBytesFast 32 0xdcb7063ba7528d591eaa850906cb91213281bfa0c4c4420d30bbf4d01eca2095
private noncomputable def nextCksLit : HwBytes := leBytesFast 32 0x2a6e1f242c3d680cda0d09f5bd834db9c1b98f83db8a933cf67408f91325c283
private noncomputable def seedLit : HwBytes := leBytesFast 32 0x8f064f78ad3e6ac583d25b8fb206870a41be7644b58f31f2328ec8b147ea7c64
private noncomputable def spqrSaltLit : HwBytes := leBytesFast 32 0xdca7c61aa7a987e18382419a29f1af5a7776e03585c50f7f88f11132219b39b5
private noncomputable def aPrkLit : HwBytes := leBytesFast 32 0xfd7b2845c14e83b95fb8cc3b4f7b8116cf6f3fd3bdd9462380c6c76996fc28ec
private noncomputable def aCkLit : HwBytes := leBytesFast 32 0x675cd8931fad91165aab9f19384fad036b91292bc99dd88b42fda26566aeaa51
private noncomputable def aMkLit : HwBytes := leBytesFast 32 0xfa0686eb97c86347027b689913b7ba1e2ea4b2b26943ef9d48d98f7782bc0314
private noncomputable def aIvLit : HwBytes := leBytesFast 32 0x7ab867650dbf293ba64ca99b028a06ccb7ca7a35cbdbee763f0a1a89736fc326
private noncomputable def zPrkLit : HwBytes := leBytesFast 32 0xb5e53a7bd51dd917c4fdb2838501a931a839665eb2f0fedf15f76dc7f4aa8956
private noncomputable def zCkLit : HwBytes := leBytesFast 32 0xbc411701e330f5176b293fd889c741ba14416b7b49b18e7b3fcf524e872fd137
private noncomputable def zMkLit : HwBytes := leBytesFast 32 0xc9abd3c224641d27ad61f8806127ea1d251b37314e816b305ed1602c93a79a28
private noncomputable def zIvLit : HwBytes := leBytesFast 32 0xbf487bc3b847e08130629f3b1cb2743cec3ea1cded8cde450afb615ea5adf1f6
private noncomputable def aesCtLit : HwBytes := leBytesFast 16 0x7c6c2aec8510f4291f9dd3397ce8a4fc
private noncomputable def encMacFullLit : HwBytes := leBytesFast 32 0x701928c37399970390aad1f8bbd9c5dc6e8ffc24c1b8da0839aacfc7fb2629e9
private noncomputable def zMacFullLit : HwBytes := leBytesFast 32 0x6d9a8d575a10f19ae6afe9c3bc1055ecb29380b24046676e41b1126eb59cc5b6
private noncomputable def wirePrefixLit : HwBytes := leBytesFast 135 0x1f6e5d4c3b2a10f8e9d4c8b7a102f3e5d00016b5a4f3e2d1c0b9a5f4e4d3b2e1c6f8a0024320b8cdd0fe997174ce780528bf9ecc13020f000fc44144b1638e063bc8c1218a50001010101252a7c6c2aec8510f4291f9dd3397ce8a4fc1022001800103fd3bf370a6f0d82bce23a6bc81073a3968030a12fd4407213598fb0a385fc5b05210a44

private noncomputable def pqLblLit : HwBytes := textBytesFast "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024"
private noncomputable def wrLblLit : HwBytes := textBytesFast "WhisperRatchet"
private noncomputable def wmLblLit : HwBytes := textBytesFast "WhisperMessageKeys"
private noncomputable def z32Lit : HwBytes := List.replicate 32 0#8
private noncomputable def ff32Lit : HwBytes := List.replicate 32 0xFF#8

private noncomputable def ikALit : HwBytes := compSecretOfIdx ⟨0, by decide⟩
private noncomputable def ikBLit : HwBytes := compSecretOfIdx ⟨4, by decide⟩
private noncomputable def spkLit : HwBytes := compSecretOfIdx ⟨3, by decide⟩
private noncomputable def ekALit : HwBytes := forceListBV8 (cliCoins0Fast.take 32) id
private noncomputable def dhsALit : HwBytes := forceListBV8 ((cliCoins0Fast.drop 160).take 32) id
private noncomputable def ptBLit : HwBytes := textBytesFast "hello bob"
private noncomputable def coinsBLit : HwBytes := leBytesFast 64 0xd29f4b1ebb34c5fb9a88a065d0c64af252f6b36390ab32da16b3db3cf2c0f2e13e0edf525b5b21aa9072c613b3758df356802ad08725469c98b873b9461f2523

private theorem ekALit_len32 : ekALit.length = 32 := by rfl_kernel
private theorem dhsALit_len32 : dhsALit.length = 32 := by rfl_kernel

private noncomputable def pkIkALit : HwBytes := compPubOfIdx ⟨0, by decide⟩
private noncomputable def pkIkBLit : HwBytes := compPubOfIdx ⟨4, by decide⟩
private noncomputable def pkSpkLit : HwBytes := compPubOfIdx ⟨3, by decide⟩
private noncomputable def pkEkALit : HwBytes := compPubOfIdx ⟨1, by decide⟩
private noncomputable def pkDhsALit : HwBytes := compPubOfIdx ⟨2, by decide⟩

private noncomputable def dh1Lit : HwBytes := compDhByIdx ⟨0, by decide⟩ ⟨3, by decide⟩
private noncomputable def dh2Lit : HwBytes := compDhByIdx ⟨1, by decide⟩ ⟨4, by decide⟩
private noncomputable def dh3Lit : HwBytes := compDhByIdx ⟨1, by decide⟩ ⟨3, by decide⟩
private noncomputable def dhRatLit : HwBytes := compDhByIdx ⟨2, by decide⟩ ⟨3, by decide⟩

private theorem setup_aliceId_eq : Witnesses.ImplicitRejectMacCli.setup.aliceId = ikALit := by rfl_kernel
private theorem setup_bobId_eq : Witnesses.ImplicitRejectMacCli.setup.bobId = ikBLit := by rfl_kernel
private theorem setup_spk_eq : Witnesses.ImplicitRejectMacCli.setup.spk = spkLit := by rfl_kernel
private theorem setup_kyberPk_eq : Witnesses.ImplicitRejectMacCli.setup.kyberPk = compKyberPk := by rfl_kernel
private theorem setup_kyberSec_drop1_eq :
    Witnesses.ImplicitRejectMacCli.setup.kyberSec.drop 1 = compKyberSk := by rfl_kernel

private theorem ptB_eq_ptBLit : CompRX0SS38.ptB = ptBLit :=
  ImplTrace.ptB_eq_ssC1Pt.trans (by rfl_kernel)

private theorem cB_eq_coinsBLit : CompRX0SS38.cB = coinsBLit :=
  ImplTrace.cB_eq_ssC1Coins.trans (by rfl_kernel)

private theorem b0Bytes_eq_ekALit : CompRX0SS38.b0Bytes = ekALit := by
  have h := congrArg List.head? initiateDrawsOfCoins_cliCoins0_eq
  rw [cliCoins0_eq_fast] at h
  dsimp only [CliCoinSplit.initiateDrawsOfCoins, List.cons_append, List.map_cons, List.head?_cons] at h
  injection h with h1; injection h1 with h2

private theorem rsT_drop32_eq_dhsALit : CompRX0SS38.rsT.drop 32 = [MachineEvent.rng dhsALit] := by
  have h := congrArg (List.drop 33) initiateDrawsOfCoins_cliCoins0_eq
  rw [cliCoins0_eq_fast, ← List.map_drop] at h
  have hdrop : (CliCoinSplit.initiateDrawsOfCoins cliCoins0Fast).drop 33 = [dhsALit] := by rfl_kernel
  rw [hdrop] at h
  exact h.symm

private noncomputable def irPoolLits : List CandEntry :=
  let mkAi (t : Nat) (b : HwBytes) : CandEntry := { shapeTag := t, ai := true, isPt := false, bytes := b }
  let mkLo (b : HwBytes) : CandEntry := { shapeTag := 0, ai := false, isPt := false, bytes := b }
  let ikm3 := dh3Lit ++ compKyberSs0
  let ikm2 := dh2Lit ++ ikm3
  let ikm1 := dh1Lit ++ ikm2
  let ikm := ff32Lit ++ ikm1
  let myIk := [5#8] ++ pkIkALit
  let peerIk := [5#8] ++ pkIkBLit
  let peerWire := peerIk ++ wirePrefixLit
  let macData := myIk ++ peerWire
  [mkAi 1 ikALit, mkAi 2 ikBLit, mkAi 3 spkLit, mkAi 4 (fillFresh 16 64),
   mkAi 5 ekALit, mkAi 6 compKyberE0, mkAi 7 dhsALit,
   { shapeTag := 8, ai := true, isPt := true, bytes := ptBLit },
   mkAi 9 coinsBLit,
   mkAi 10 pkIkALit, mkAi 11 pkIkBLit, mkAi 12 pkSpkLit, mkAi 13 pkEkALit, mkAi 14 pkDhsALit,
   mkAi 15 compKyberCt0, mkAi 16 compKyberSs0,
   mkAi 17 dh1Lit, mkAi 18 dh2Lit, mkAi 19 dh3Lit, mkAi 20 dhRatLit,
   mkAi 21 pqPrkLit, mkAi 22 rk0Lit, mkAi 23 ck0Lit, mkAi 24 pqrLit,
   mkAi 25 ccPrkLit, mkAi 26 stRkLit, mkAi 27 stCksLit, mkAi 28 nextCksLit, mkAi 29 seedLit,
   mkAi 30 aPrkLit, mkAi 31 aCkLit, mkAi 32 aMkLit, mkAi 33 aIvLit,
   mkAi 34 zPrkLit, mkAi 35 zCkLit, mkAi 36 zMkLit, mkAi 37 zIvLit,
   mkAi 38 aesCtLit, mkAi 39 (encMacFullLit.take 8), mkAi 40 encMacFullLit,
   mkAi 41 (zMacFullLit.take 8), mkAi 42 zMacFullLit,
   mkLo ff32Lit, mkLo z32Lit, mkLo pqLblLit, mkLo wrLblLit, mkLo wmLblLit,
   mkLo [0#8], mkLo [1#8], mkLo [2#8], mkLo [3#8], mkLo [5#8], mkLo [1#8, 0#8, 0#8, 0#8], mkLo zeros8,
   mkLo ikm3, mkLo ikm2, mkLo ikm1, mkLo ikm,
   mkLo (pqLblLit ++ [1#8]), mkLo (pqLblLit ++ [2#8]), mkLo (rk0Lit ++ (pqLblLit ++ [2#8])),
   mkLo (pqLblLit ++ [3#8]), mkLo (ck0Lit ++ (pqLblLit ++ [3#8])),
   mkLo (wrLblLit ++ [1#8]), mkLo (wrLblLit ++ [2#8]), mkLo (stRkLit ++ (wrLblLit ++ [2#8])),
   mkLo (wmLblLit ++ [1#8]), mkLo (wmLblLit ++ [2#8]), mkLo (aCkLit ++ (wmLblLit ++ [2#8])),
   mkLo (wmLblLit ++ [3#8]), mkLo (aMkLit ++ (wmLblLit ++ [3#8])),
   mkLo (zCkLit ++ (wmLblLit ++ [2#8])), mkLo (zMkLit ++ (wmLblLit ++ [3#8])),
   mkLo wirePrefixLit, mkLo myIk, mkLo peerIk, mkLo peerWire, mkLo macData,
   mkLo (wirePrefixLit ++ encMacFullLit.take 8), mkLo (wirePrefixLit ++ zeros8),
   mkLo (pkDhsALit ++ rk0Lit)]

private theorem pool_mem_at (k : Nat) {c : CandEntry}
    (h : irPoolLits[k]? = some c := by rfl) : c ∈ irPoolLits :=
  List.mem_of_getElem? h

private noncomputable def spqrChainKeyPureFast (k : HwBytes) : HwBytes :=
  forceListBV8 (hmacPureFast z32Lit k) fun spqrPrk0 =>
  forceListBV8 (hkdfBlock2PureFast spqrPrk0 (textBytesFast "Signal PQ Ratchet V1 Chain  Start")) fun spqrNext0 =>
  forceListBV8 (hmacPureFast z32Lit spqrNext0) fun spqrPrk1 =>
  hkdfBlock2PureFast spqrPrk1 ([0#8, 0#8, 0#8, 1#8] ++ textBytesFast "Signal PQ Ratchet V1 Chain Next")

private theorem spqrChainKeyFast_eq_pure (k : HwBytes) :
    spqrChainKeyFast k [0#8] [1#8, 0#8, 0#8, 0#8] = spqrChainKeyPureFast k := by
  unfold spqrChainKeyPureFast z32Lit
  simp only [forceListBV8_eq, spqrChainKeyFast_a2b_one_eq]

private noncomputable def checkCertsA : Bool :=
  let H := hmacPureFast
  let ikm := ff32Lit ++ (dh1Lit ++ (dh2Lit ++ (dh3Lit ++ compKyberSs0)))
  (x25519PubBytesFast ikALit == pkIkALit) &&
  (x25519PubBytesFast ikBLit == pkIkBLit) &&
  (x25519PubBytesFast spkLit == pkSpkLit) &&
  (x25519PubBytesFast ekALit == pkEkALit) &&
  (x25519PubBytesFast dhsALit == pkDhsALit) &&
  (x25519DhBytesFast ikALit pkSpkLit == dh1Lit) &&
  (x25519DhBytesFast ekALit pkIkBLit == dh2Lit) &&
  (x25519DhBytesFast ekALit pkSpkLit == dh3Lit) &&
  (x25519DhBytesFast dhsALit pkSpkLit == dhRatLit) &&
  (H z32Lit ikm == pqPrkLit) &&
  (H pqPrkLit (pqLblLit ++ [1#8]) == rk0Lit) &&
  (H pqPrkLit (rk0Lit ++ (pqLblLit ++ [2#8])) == ck0Lit) &&
  (H pqPrkLit (ck0Lit ++ (pqLblLit ++ [3#8])) == pqrLit) &&
  (H rk0Lit dhRatLit == ccPrkLit) &&
  (H ccPrkLit (wrLblLit ++ [1#8]) == stRkLit) &&
  (H ccPrkLit (stRkLit ++ (wrLblLit ++ [2#8])) == stCksLit) &&
  (H stCksLit [2#8] == nextCksLit) &&
  (H stCksLit [1#8] == seedLit)

private noncomputable def checkCertsB : Bool :=
  let H := hmacPureFast
  (spqrKeyBytes (spqrChainKeyPureFast pqrLit) == spqrSaltLit) &&
  (H spqrSaltLit seedLit == aPrkLit) &&
  (H aPrkLit (wmLblLit ++ [1#8]) == aCkLit) &&
  (H aPrkLit (aCkLit ++ (wmLblLit ++ [2#8])) == aMkLit) &&
  (H aPrkLit (aMkLit ++ (wmLblLit ++ [3#8])) == aIvLit) &&
  (H z32Lit seedLit == zPrkLit) &&
  (H zPrkLit (wmLblLit ++ [1#8]) == zCkLit) &&
  (H zPrkLit (zCkLit ++ (wmLblLit ++ [2#8])) == zMkLit) &&
  (H zPrkLit (zMkLit ++ (wmLblLit ++ [3#8])) == zIvLit)

private noncomputable def irSecretAnchors : List HwBytes :=
  [ikALit, ikBLit, spkLit, fillFresh 16 64]

private noncomputable def checkCertsC : Bool :=
  let H := hmacPureFast
  let macData := ([5#8] ++ pkIkALit) ++ (([5#8] ++ pkIkBLit) ++ wirePrefixLit)
  (H aMkLit macData == encMacFullLit) &&
  (H zMkLit macData == zMacFullLit) &&
  (match parsePreKeyWire CompRPlantWire.sentWireFast with
   | some q₀ =>
     (q₀.message.take (q₀.message.length - 8) == wirePrefixLit) &&
     (q₀.inner.ciphertext == aesCtLit)
   | none => false) &&
  noCandCollisionHsBool irPoolLits [] [] &&
  decide (pqrLit.length = 32) &&
  decide (aCkLit.length = 32) &&
  decide (16 ≤ aIvLit.length) &&
  decide (coinsBLit.length = 64) &&
  decide (ck0Lit.length = 32) &&
  (irPoolLits.all fun c₁ =>
    !c₁.ai ||
      (decide (8 ≤ c₁.bytes.length) &&
       (irSecretAnchors.all fun sfx =>
         !(decide (sfx.length < c₁.bytes.length) &&
           (c₁.bytes.drop (c₁.bytes.length - sfx.length) == sfx))) &&
       !(decide (38 ≤ c₁.bytes.length) &&
         ((c₁.bytes.drop (c₁.bytes.length - 38)).take 32 == ck0Lit))))

private theorem certs_a_ok : checkCertsA = true := by rfl_kernel
private theorem certs_b_ok : checkCertsB = true := by rfl_kernel
private theorem certs_c_ok : checkCertsC = true := by rfl_kernel

private theorem unpack_certs_a :
    x25519PubBytesFast ikALit = pkIkALit ∧
    x25519PubBytesFast ikBLit = pkIkBLit ∧
    x25519PubBytesFast spkLit = pkSpkLit ∧
    x25519PubBytesFast ekALit = pkEkALit ∧
    x25519PubBytesFast dhsALit = pkDhsALit ∧
    x25519DhBytesFast ikALit pkSpkLit = dh1Lit ∧
    x25519DhBytesFast ekALit pkIkBLit = dh2Lit ∧
    x25519DhBytesFast ekALit pkSpkLit = dh3Lit ∧
    x25519DhBytesFast dhsALit pkSpkLit = dhRatLit ∧
    hmacPureFast z32Lit (ff32Lit ++ (dh1Lit ++ (dh2Lit ++ (dh3Lit ++ compKyberSs0)))) = pqPrkLit ∧
    hmacPureFast pqPrkLit (pqLblLit ++ [1#8]) = rk0Lit ∧
    hmacPureFast pqPrkLit (rk0Lit ++ (pqLblLit ++ [2#8])) = ck0Lit ∧
    hmacPureFast pqPrkLit (ck0Lit ++ (pqLblLit ++ [3#8])) = pqrLit ∧
    hmacPureFast rk0Lit dhRatLit = ccPrkLit ∧
    hmacPureFast ccPrkLit (wrLblLit ++ [1#8]) = stRkLit ∧
    hmacPureFast ccPrkLit (stRkLit ++ (wrLblLit ++ [2#8])) = stCksLit ∧
    hmacPureFast stCksLit [2#8] = nextCksLit ∧
    hmacPureFast stCksLit [1#8] = seedLit := by
  have h := certs_a_ok
  unfold checkCertsA at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h18⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h17⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h16⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h15⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h14⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h13⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h12⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h11⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8,
    beq_iff_eq.mp h9, beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12,
    beq_iff_eq.mp h13, beq_iff_eq.mp h14, beq_iff_eq.mp h15, beq_iff_eq.mp h16,
    beq_iff_eq.mp h17, beq_iff_eq.mp h18⟩

private theorem unpack_certs_b :
    spqrKeyBytes (spqrChainKeyFast pqrLit [0#8] [1#8, 0#8, 0#8, 0#8]) = spqrSaltLit ∧
    hmacPureFast spqrSaltLit seedLit = aPrkLit ∧
    hmacPureFast aPrkLit (wmLblLit ++ [1#8]) = aCkLit ∧
    hmacPureFast aPrkLit (aCkLit ++ (wmLblLit ++ [2#8])) = aMkLit ∧
    hmacPureFast aPrkLit (aMkLit ++ (wmLblLit ++ [3#8])) = aIvLit ∧
    hmacPureFast z32Lit seedLit = zPrkLit ∧
    hmacPureFast zPrkLit (wmLblLit ++ [1#8]) = zCkLit ∧
    hmacPureFast zPrkLit (zCkLit ++ (wmLblLit ++ [2#8])) = zMkLit ∧
    hmacPureFast zPrkLit (zMkLit ++ (wmLblLit ++ [3#8])) = zIvLit := by
  have h := certs_b_ok
  unfold checkCertsB at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  rw [spqrChainKeyFast_eq_pure]
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, beq_iff_eq.mp h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, beq_iff_eq.mp h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8,
    beq_iff_eq.mp h9⟩

private theorem unpack_certs_c :
    hmacPureFast aMkLit (([5#8] ++ pkIkALit) ++ (([5#8] ++ pkIkBLit) ++ wirePrefixLit)) = encMacFullLit ∧
    hmacPureFast zMkLit (([5#8] ++ pkIkALit) ++ (([5#8] ++ pkIkBLit) ++ wirePrefixLit)) = zMacFullLit ∧
    (match parsePreKeyWire CompRPlantWire.sentWireFast with
     | some q₀ =>
       (q₀.message.take (q₀.message.length - 8) == wirePrefixLit) &&
       (q₀.inner.ciphertext == aesCtLit)
     | none => false) = true ∧
    noCandCollisionHsBool irPoolLits [] [] = true ∧
    pqrLit.length = 32 ∧
    aCkLit.length = 32 ∧
    16 ≤ aIvLit.length ∧
    coinsBLit.length = 64 ∧
    ck0Lit.length = 32 ∧
    (irPoolLits.all fun c₁ =>
      !c₁.ai ||
        (decide (8 ≤ c₁.bytes.length) &&
         (irSecretAnchors.all fun sfx =>
           !(decide (sfx.length < c₁.bytes.length) &&
             (c₁.bytes.drop (c₁.bytes.length - sfx.length) == sfx))) &&
         !(decide (38 ≤ c₁.bytes.length) &&
           ((c₁.bytes.drop (c₁.bytes.length - 38)).take 32 == ck0Lit)))) = true := by
  have h := certs_c_ok
  unfold checkCertsC at h
  dsimp only at h
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h10⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h9⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h8⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h7⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h6⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h5⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h4⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h, h3⟩
  rcases Bool.and_eq_true _ _ |>.mp h with ⟨h1, h2⟩
  exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, h3, h4,
    of_decide_eq_true h5, of_decide_eq_true h6, of_decide_eq_true h7,
    of_decide_eq_true h8, of_decide_eq_true h9, h10⟩

end GroundCerts

cref_hide_foreign_instances

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Proofs.Swarm.UA.Defs (callsOf SchedFits flatEvents)
open Symbolic.Proofs.Swarm.UA.ClassicalBridge (BreakFree breakFree_nil explainsClassical_of)
open Symbolic.BugInjection
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.Common443
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit evSend rngMsg39 ptB_eq_ptMsg35 schedFits_evInit schedFits_evInit_evSend)
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Defs
open Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.Memo
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt0 compKyberCt0_length compKyberE0 compKyberPk compKyberPk_length compKyberSk compKyberSs0)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealX25519
  (compPubOfIdx_length compSecretOfIdx_length)
open Symbolic.BugInjection.Proofs.RealPrims
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_dh_pack_real gamma'_dhPk_real gamma'_kdfExtract_real gamma'_kemPk
   gamma'_litOf gamma'_literalToBytes gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg
   gamma'_trunc8 gamma_agree_dhPk_real gamma_concat gamma_dhPk_real gamma_litOf_eq
   gamma_randTerm_nz gamma_symEnc_real gamma_trunc8 hmacSha256Fast interp_x25519Pub_real
   x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (compKyberRow0_encaps_decaps)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real spqrChainKeyFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers assumedInjective_concat assumedInjective_lit
   assumedInjective_litOf assumedInjective_trWireMsg candPairSafe listCovers_nil
   noCandCollisionHsBool not_kyberMismatchOn_compKyberRow0)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce forceTrieOnce_eq trieBucket trieInsert
   withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq
   trStateProxyRoots)
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. Satisfiability & `CoinsFresh` Under `CliSetupMatchesRealPinned` -/

theorem cliSetupMatchesRealPinned_satisfiable :
    ∃ iw r, CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup iw r :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.cliSetupMatchesRealPinned_satisfiable
    Witnesses.ImplicitRejectMacCli.setup (by decide +kernel)

theorem coinsFresh_realPinned_implicitRejectMacCli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup iw r →
      CoinsFresh r Witnesses.ImplicitRejectMacCli.trace :=
  fun _ _ hf =>
    Symbolic.BugInjection.Proofs.Common.CoinsFresh.coinsFresh_of_compFits hf.1.1 (by decide +kernel)

private theorem realSpqrSemantics_of_match {S : OpaqueSymbolSemantics}
    (h : DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch S) :
    RealSpqrSemantics S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1.trans ?_, h2.trans ?_, h3, h4, h5, h6, h7⟩
  · funext k p; rfl
  · funext k p idx
    rcases idx with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> rfl

/-! ## 2. Interpretation-Polymorphic 2-Call Prefix Decomposition & `RealSpqrMatch` Pinning -/

open CompPrefixInvStruct CompPrefixInvAlice CompPrefixInvBundle CompPrefixInvEnc in
private theorem pia_x0_decomp_split_gen {i : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {g : Ghost}
    {ms : List Move} {bun : HwBytes} {rs : List MachineEvent} {pt c w : HwBytes}
    {blk₂ : List MachineEvent}
    (hNe : r.alice ≠ r.bob) (hnb : CompSetupSecrecy.NoBrk r ms)
    (hcs : CoinSplit [.pt pt, .rng c, .send w] blk₂)
    (hmp : DY.Libsignal.Composed.Refinement.MatchedPrefix i r S who g ms
      ((.recv bun :: rs) ++ blk₂))
    (hrs_len : rs.length = 34) (hrs_kind : ∀ e ∈ rs, eventKind e = .rng)
    (hbun4 : bun[4]? ≠ some 1#8)
    (hw : w.head? ≠ some DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) :
    ∃ (pre : List Move) (a : Participant) (idS : Nat) (hb : DY.Libsignal.PQXDH.BundleHandles)
      (shown : Nat) (mid : List Move) (cl e c' : Nat) (post : List Move) (ikA : DY.Bytes)
      (tr₁ tr₂ : ExecTrace) (o : DY.Libsignal.PQXDH.AliceHandshakeOut)
      (stA : DY.Libsignal.TripleRatchet.TRState),
      tr₁ = (runMoves pre (setupTrace r)).1 ∧
      o = aliceOut tr₁ ikA (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none ∧
      stA = CompPrefixInvBundle.aliceStartState tr₁ r.bob o ∧
      tr₂ = (runMoves mid ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁)).1 ∧
      ms = pre ++ .aliceStart a r.bob idS 6 hb shown :: mid ++
          .encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post ∧
      ((idS = 4 ∧ a = r.alice ∧ ikA = setupSecret r 0) ∨
        (idS = 9 ∧ a = r.bob ∧ ikA = setupSecret r 1)) ∧
      NetMsgAt o.ek (tr₁.length + 3) tr₂ ∧ NetMsgAt o.ct (tr₁.length + 4) tr₂ ∧
      o.ek.AttackerKnows (runTraceMoves r ms) ∧ o.ct.AttackerKnows (runTraceMoves r ms) ∧
      (encOut tr₂ stA cl (tr₂.length + 2)).AttackerKnows (runTraceMoves r ms) ∧
      bobDoneBaseKeys (runTraceMoves r ms) = [] ∧
      List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
        (aliceVis tr₁ ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) hb) ∧
      CompRPreKeyWire.SendMatchesMoves i r S g w
        (received tr₂ [e, c'] ++ [encOut tr₂ stA cl (tr₂.length + 2)]) ∧
      (Move.aliceStart a r.bob idS 6 hb shown).next tr₁ =
        CompPrefixInvBundle.aliceStartTrOfOut tr₁ a r.bob o ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect ((Move.aliceStart a r.bob idS 6 hb shown).next tr₁) mid ∧
      MovesFrom InvisibleNoEffect
        ((Move.encrypt a (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post := by
  have hmp' := Symbolic.Swarm.CREF.MatchedPrefix.of_composed hmp
  obtain ⟨pre, a, idS, hb, shown, mid, me, sIdx, cl, pq, wr, post, ikA, spkSig, pqpkSig, hms,
    hrest⟩ :=
    CliCoinSplit.matchedPrefix_ini_send_bundle_legacy_split hNe hnb hcs hmp' hrs_len hrs_kind hbun4 hw
  dsimp only at hrest
  obtain ⟨hpre, hmid, hpost, _hshown, _hopk, _hbun0, hdisj, _hspk, _hspkSig, _hpqpk, _hpqpkSig,
    _hcore, hm₀, hls, hvis₀, hvis₁⟩ := hrest
  rcases wr with ⟨e, c'⟩
  have hown : ownSaltsFrom (setupTrace r) ms = true := hmp'.2.1.2.2.2.2.1
  have hntr : NoTRState (runMoves pre (setupTrace r)).1 :=
    noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre
  have hek₁ : NetMsgAt (aliceOut (runMoves pre (setupTrace r)).1 ikA (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none).ek ((runMoves pre (setupTrace r)).1.length + 3)
      ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) := by
    rw [hm₀]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _
  have hct₁ : NetMsgAt (aliceOut (runMoves pre (setupTrace r)).1 ikA (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none).ct ((runMoves pre (setupTrace r)).1.length + 4)
      ((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1) := by
    rw [hm₀]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _
  have hst₁ : ∀ j : Nat,
      (((Move.aliceStart a r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1).at? j :
        Option TRStEntry) =
      if j = (runMoves pre (setupTrace r)).1.length + 8 then
        some (TRStE a (CompPrefixInvBundle.aliceStartState (runMoves pre (setupTrace r)).1 r.bob
          (aliceOut (runMoves pre (setupTrace r)).1 ikA (setupPublic r 2) (setupPublic r 4)
            (setupPublic r 6) none)))
      else none := by
    rw [hm₀]; exact at?_trSt_iniAliceStartTr_of_noTRState hntr _ _ _
  obtain ⟨_hE1, hme, hsIdx, hpq, _hns, _hnext, hlastSent, hek₂, hct₂, _hekr, _hctr, _hencr,
    hekK, hctK, hencK, hnil⟩ :=
    pia_enc_inv (stA := CompPrefixInvBundle.aliceStartState (runMoves pre (setupTrace r)).1 r.bob
      (aliceOut (runMoves pre (setupTrace r)).1 ikA (setupPublic r 2) (setupPublic r 4)
        (setupPublic r 6) none)) hms hpre hmid hpost hown hek₁ hct₁ hst₁ hls
  have hsm := CliCoinSplit.sendMatches_of_encVis_split hcs hlastSent hvis₁
  subst hme hsIdx hpq
  exact ⟨pre, me, idS, hb, shown, mid, cl, e, c', post, ikA, (runMoves pre (setupTrace r)).1,
    (runMoves mid ((Move.aliceStart me r.bob idS 6 hb shown).next (runMoves pre (setupTrace r)).1)).1,
    _, _, rfl, rfl, rfl, rfl, hms, hdisj, hek₂, hct₂, hekK, hctK, hencK, hnil, hvis₀, hsm, hm₀,
    hpre, hmid, hpost⟩

private theorem faithfulInner_xIrMsg_gen {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {tr₂ : ExecTrace} {stA : DY.Libsignal.TripleRatchet.TRState} {cl pq : Nat} {q₀ p : PreKeyFields}
    (hfi₀ : FaithfulInner i S g (CompPrefixInvEnc.encOut tr₂ stA cl pq) q₀)
    (hinner : InnerFieldsEq p.inner q₀.inner)
    (hpm : p.message = q₀.message.take (q₀.message.length - 8) ++ zeros8) :
    FaithfulInner i S g (xIrMsg tr₂ stA cl pq) p ∧
      p.message = gamma i S g (xIrMsg tr₂ stA cl pq) := by
  obtain ⟨hct_eq, hrk_eq, hcnt_eq, hver_eq, hpq_eq⟩ := hinner
  obtain ⟨m₀, hp₀, hwire₀, _, _, hct₀, hrk₀, hpq₀, hcnt₀, hver₀⟩ := hfi₀
  change DY.Libsignal.TripleRatchet.parseTrSignalMsg (Census443Defs.encOut tr₂ stA cl pq) = some m₀ at hp₀
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp₀
  injection hp₀ with hm₀_eq; subst hm₀_eq
  have htake : p.message.take (p.message.length - 8) = q₀.message.take (q₀.message.length - 8) := by
    rw [hpm, take_sub_eight_append zeros8_len]
  have hdrop : p.message.drop (p.message.length - 8) = zeros8 := by
    rw [hpm, drop_sub_eight_append zeros8_len]
  have hγmsg : p.message = gamma i S g (xIrMsg tr₂ stA cl pq) := by
    rw [xIrMsg, CompExcuse.gamma_concat, gamma_litOf_eq, hpm]
    have hw : (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire =
        CompPrefixInvEnc.encWire tr₂ stA cl pq := rfl
    rw [← hw, hwire₀]
  refine ⟨⟨msgIr tr₂ stA cl pq, parseTrSignalMsg_xIrMsg tr₂ stA cl pq, ?_⟩, hγmsg⟩
  refine ⟨?_, ?_, spqrHeaded_litOf zeros8, ?_, ?_, ?_, ?_, ?_⟩
  · change gamma i S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).wire = _
    rw [htake]; exact hwire₀
  · change gamma i S g (litOf zeros8) = _
    rw [gamma_litOf_eq, hdrop]
  · change gamma i S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ciphertext = _
    rw [hct_eq]; exact hct₀
  · change gamma i S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ratchetKey = _
    rw [hrk_eq]; exact hrk₀
  · change gamma i S g (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).pqRatchet = _
    rw [hpq_eq]; exact hpq₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).counter.toNat = _
    rw [hcnt_eq]; exact hcnt₀
  · change (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).version.toNat = _
    rw [hver_eq]; exact hver₀

private noncomputable def checkOuterIrReal : Bool :=
  match parsePreKeyWire msg38IrFast with
  | some q =>
    (q.version == 4) &&
    (q.signedPreKeyId == Witnesses.ImplicitRejectMacCli.setup.spkId) &&
    (q.kyberPreKeyId == some Witnesses.ImplicitRejectMacCli.setup.kpkId) &&
    (q.identityKey.take 33 == ecKey pkIkALit) &&
    (q.preKeyId == none)
  | none => false

private theorem checkOuterIrReal_ok : checkOuterIrReal = true := by rfl_kernel

private theorem outer_ir_real {i : ExternInterpretation} {r : Records} {p : PreKeyFields}
    (hfits : CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup (i, realCliHooks) r)
    (hp : parsePreKeyWire msg38_ir = some p) :
    CompRPreKeyWire.PreKeyOuterMatches i r msg38_ir p := by
  have hc := checkOuterIrReal_ok
  unfold checkOuterIrReal at hc
  have hpFast : parsePreKeyWire msg38IrFast = some p := by rwa [← msg38_ir_eq_fast]
  rw [hpFast] at hc
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc, hopk⟩
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc, hik⟩
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hc, hkpk⟩
  rcases Bool.and_eq_true _ _ |>.mp hc with ⟨hver, hspk⟩
  have hs0 : secretBytes r 0 = ikALit :=
    hfits.1.1.2.2.2.2.2.2.1.trans setup_aliceId_eq
  have haliceLen : ikALit.length = 32 := compSecretOfIdx_length ⟨0, by decide⟩
  have hpub : pubBytes i (secretBytes r 0) = pkIkALit := by
    rw [hs0]
    unfold pubBytes
    exact (interp_x25519Pub_real hfits.1.2.2 haliceLen).trans unpack_certs_a.1
  have hrSpk : r.spkId = Witnesses.ImplicitRejectMacCli.setup.spkId := hfits.1.1.2.2.2.2.1
  have hrKpk : r.kpkId = Witnesses.ImplicitRejectMacCli.setup.kpkId := hfits.1.1.2.2.2.2.2.1
  exact ⟨beq_iff_eq.mp hver, (beq_iff_eq.mp hspk).trans hrSpk.symm,
    (beq_iff_eq.mp hkpk).trans (congrArg some hrKpk.symm),
    (beq_iff_eq.mp hik).trans (congrArg ecKey hpub.symm), false, p, hp, beq_iff_eq.mp hopk⟩

private theorem swap_and_mem_ir_gen {i : ExternInterpretation} {r : Records} {S : Sem}
    {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {τ₁ : List MachineEvent} {p q₀ : PreKeyFields}
    {pre mid post : List Move} {m₀ : Move} {me : Participant} {s cl e c' : Nat}
    {tr₁ tr₂ : ExecTrace} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {stA : DY.Libsignal.TripleRatchet.TRState}
    (htr₁ : tr₁ = (runMoves pre (setupTrace r)).1)
    (htr₂ : tr₂ = (runMoves mid (m₀.next tr₁)).1)
    (hek : NetMsgAt o.ek (tr₁.length + 3) tr₂)
    (hct : NetMsgAt o.ct (tr₁.length + 4) tr₂)
    (hsm : CompRPreKeyWire.SendMatchesMoves i r S g CompRPlantWire.sentWireBytes
      (received tr₂ [e, c'] ++ [CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)]))
    (hns : stA.ns = 0) (hpn : stA.pn = 0)
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hcan₀ : CompRFaithfulInner.InnerWireCanonical q₀)
    (hbk₀ : q₀.baseKey = ecKey (gamma i S g o.ek))
    (hkc₀ : q₀.kyberCiphertext = some (kyberKey (gamma i S g o.ct)))
    (hp : parsePreKeyWire msg38_ir = some p)
    (hbk_take : p.baseKey.take 33 = ecKey (gamma i S g o.ek))
    (hout : CompRPreKeyWire.PreKeyOuterMatches i r msg38_ir p)
    (hex : ExplainsMoves i r S who ok g
      (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post) τ₁)
    (hkek : o.ek.AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post)))
    (hkct : o.ct.AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post)))
    (hkmsg : (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)).AttackerKnows (runTraceMoves r
      (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post))) :
    ExplainsMoves i r S who ok g
      (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post) τ₁ ∧
    (⟨o.ek, o.ct, xIrMsg tr₂ stA cl (tr₂.length + 2)⟩ : PreKeyRep) ∈
      preKeyRepresentations i r S g
        (pre ++ m₀ :: mid ++ .encrypt me s cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: post)
        msg38_ir := by
  subst htr₁
  have hlen := CompRX0SS38.sentWireBytes_len
  have hγ := CompRX0Mem.hγ_of_sendMatches hsm hlen hq₀ hbk₀ hkc₀
  obtain ⟨_, _, _, _, _, hmsg₀⟩ := CompRX0Mem.sendMatches_append_inv hsm hlen hq₀
  have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic i S g tr₂ stA cl _ q₀
    hns hpn hmsg₀.symm hcan₀
  obtain ⟨_, hkc_p, hinner_p, hpm_p, _, _⟩ := wirePairIr_spec hq₀ hp
  obtain ⟨hfi, hγmsg⟩ := faithfulInner_xIrMsg_gen hfi₀ hinner_p hpm_p
  have hmem := CompRX0Mem.x0_mem_of_parts hkek hkct (attackerKnows_xIrMsg hkmsg)
    hp hbk_take (hkc_p.trans hkc₀) hγmsg hout hfi
  have hk : (pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post)[(pre ++ m₀ :: mid).length]? =
      some (.encrypt me s cl (tr₂.length + 2) (some (e, c'))) := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have htake : (pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post).take
      (pre ++ m₀ :: mid).length = pre ++ m₀ :: mid := List.take_left
  have hrt : runTraceMoves r (pre ++ m₀ :: mid) = tr₂ := by
    have h := CompPrefixInvStruct.runTrace_append r [] (pre ++ m₀ :: mid)
    rw [List.nil_append] at h; rw [h, htr₂, CompPrefixInvStruct.runMoves_append_fst]; rfl
  have hset : (pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post).set
      (pre ++ m₀ :: mid).length
      (.encrypt me s cl (tr₂.length + 2)
        (some ((runMoves pre (setupTrace r)).1.length + 3,
               (runMoves pre (setupTrace r)).1.length + 4))) =
      pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2)
        (some ((runMoves pre (setupTrace r)).1.length + 3,
               (runMoves pre (setupTrace r)).1.length + 4)) :: post := by
    rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]; rfl
  have hγ' :
      (received (runTraceMoves r ((pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post).take (pre ++ m₀ :: mid).length)) [e, c']).map (gamma i S g) =
      (received (runTraceMoves r ((pre ++ m₀ :: mid ++ Move.encrypt me s cl (tr₂.length + 2) (some (e, c')) :: post).take (pre ++ m₀ :: mid).length)) [(runMoves pre (setupTrace r)).1.length + 3, (runMoves pre (setupTrace r)).1.length + 4]).map
        (gamma i S g) := by
    rw [htake, hrt, hγ, CompRX0Assembly.received_pair_of_netMsgAt hek hct]; rfl
  have hex' := CompPrefixInvSwap.explains_set_wrap hk hγ' hex
  have htr_eq := CompPrefixInvSwap.runTrace_set_wrap
    (r := r)
    (w₂ := some ((runMoves pre (setupTrace r)).1.length + 3,
                 (runMoves pre (setupTrace r)).1.length + 4)) hk
  rw [hset] at hex' htr_eq
  refine ⟨hex', ?_⟩
  unfold preKeyRepresentations at hmem ⊢
  rw [htr_eq]; exact hmem

private theorem compKyberE0_len32 : compKyberE0.length = 32 := by rfl_kernel

private theorem interp_kyberEncaps_compKyberRow0 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) :
    interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
      some (compKyberCt0 ++ compKyberSs0) := by
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  let eV : List.Vector (BitVec 8) 32 := ⟨compKyberE0, compKyberE0_len32⟩
  have henc := hReal.2.2.2.2.2.1 pkV eV
  change interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [compKyberPk, compKyberE0] =
    some ((CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList ++
          (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList) at henc
  have hf : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).1.toList = compKyberCt0 :=
    congrArg Prod.fst compKyberRow0_encaps_decaps.1
  have hs : (CryptoGames.MLKEM.kyber1024EncapsVec pkV eV).2.toList = compKyberSs0 :=
    congrArg Prod.snd compKyberRow0_encaps_decaps.1
  rw [hf, hs] at henc
  exact henc

private theorem real_b0_baseKey_eq {q₀ : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀) :
    q₀.baseKey = ecKey (x25519PubBytesFast CompRX0SS38.b0Bytes) ∧
    (ecKey (x25519PubBytesFast CompRX0SS38.b0Bytes)).take 33 =
      ecKey (x25519PubBytesFast CompRX0SS38.b0Bytes) := by
  have h1 := CompRX0SS38.sentWireBytes_baseKey hq₀
  rw [CompRX0SS38.clamp_b0_lookup] at h1
  have hpk : x25519PubBytesFast CompRX0SS38.b0Bytes = pkEkALit := by
    rw [b0Bytes_eq_ekALit]
    exact unpack_certs_a.2.2.2.1
  have hcomp : Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0.compEkAPub = pkEkALit := rfl
  rw [hcomp, ← hpk] at h1
  refine ⟨h1, ?_⟩
  rw [hpk]
  have hlen : (ecKey pkEkALit).length = 33 := by
    unfold ecKey
    simp only [List.length_cons, pkEkALit, compPubOfIdx_length]
  exact List.take_of_length_le (Nat.le_of_eq hlen)

private theorem split38_decomp_swap_rep_ir_real {i : ExternInterpretation}
    {σ₁ blk₁ : List MachineEvent}
    (hcs : Cli.CoinSplit [.pt CompRX0SS38.ptB, .rng CompRX0SS38.cB, .send CompRPlantWire.sentWireBytes] blk₁)
    (r : Records) (S : Sem) (g : Ghost) (ms : List Move) (p : PreKeyFields)
    (hfits : CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup (i, realCliHooks) r)
    (hnb : CompSetupSecrecy.NoBrk r ms)
    (hex_cli : ExplainsCli i r S
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok σ₁
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) g ms)
    (hp : parsePreKeyWire msg38_ir = some p) :
    ∃ (pre mid post : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles) (shown cl e c' : Nat),
      let tr₁ := (runMoves pre (setupTrace r)).1
      let o := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
      let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
      let tr₂ := (runMoves mid (m₀.next tr₁)).1
      let ms₀ := pre ++ m₀ :: mid ++ .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
      let ms' := pre ++ m₀ :: mid ++ .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (tr₁.length + 3, tr₁.length + 4)) :: post
      ms = ms₀ ∧ Compat i r S g ∧ ModelRun r ms₀ ∧
      List.Forall₂ (EventMatchesEntry i r S g)
        ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) (runVis r ms₀) ∧
      MovesFrom InvisibleNoEffect (setupTrace r) pre ∧
      MovesFrom InvisibleNoEffect (m₀.next tr₁) mid ∧
      MovesFrom InvisibleNoEffect
        ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post ∧
      m₀.next tr₁ = CompPrefixInvBundle.aliceStartTrOfOut tr₁ r.alice r.bob o ∧
      bobDoneBaseKeys (runTraceMoves r ms₀) = [] ∧
      ExplainsCli i r S
        Witnesses.Cheval26SmallSubgroupHighBitComp.who
        Witnesses.Cheval26SmallSubgroupHighBitComp.ok σ₁
        ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) g ms' ∧
      xIr r tr₁ tr₂ cl ∈ preKeyRepresentations i r S g ms' msg38_ir := by
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hReal : RealPrimsMatch i := hfits.1.2.2
  obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
  obtain ⟨hpbk, _, _, _, _, _⟩ := wirePairIr_spec hq₀ hp
  have hex : ExplainsMoves i r S
      Witnesses.Cheval26SmallSubgroupHighBitComp.who
      Witnesses.Cheval26SmallSubgroupHighBitComp.ok g ms
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) :=
    ⟨hex_cli.2.1, hex_cli.2.2.1.1⟩
  obtain ⟨pre, a, idS, hb, shown, mid, cl, e, c', post, ikA, tr₁, tr₂, o, stA,
    htr₁, ho, hstA, htr₂, hms, hdisj, hek, hct, hekK, hctK, hencK, hnil, hvis₀, hsm, hm₀,
    hpre, hmid, hpost⟩ :=
    pia_x0_decomp_split_gen hwf.1 hnb hcs hex.1 (by simp [CompRX0SS38.rsT_len])
      CompRX0SS38.rsT_kind CompRX0SS38.bunBytes_getElem4_ne CompRX0SS38.sentWireBytes_head_ne
  have hc : Compat i r S g := hex.1.1
  have hmr : ModelRun r ms := hex.1.2.1
  have hvis := hex.1.2.2.2.2.2
  rcases hdisj with ⟨hidS, ha, hikA⟩ | ⟨hidS, ha, _hikA⟩
  · subst hidS ha hikA ho hstA htr₂ htr₁ hms
    rw [hm₀] at hvis₀
    obtain ⟨hγek_s, hγe⟩ := CompRX0Gamma.aliceVis_rng_coins hvis₀
    have hb0 : gamma i S g (randTerm (runMoves pre (setupTrace r)).1.length 32) =
        CompRX0SS38.b0Bytes := CompRX0NBSC38Wire.single_eq_inv hγek_s
    have hb0Len : (gamma i S g (randTerm (runMoves pre (setupTrace r)).1.length 32)).length = 32 := by
      rw [hb0, b0Bytes_eq_ekALit]
      exact ekALit_len32
    have hek_γ : gamma i S g
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).ek =
        x25519PubBytesFast CompRX0SS38.b0Bytes := by
      show gamma i S g (DY.DiffieHellman.dhPk (randTerm _ 32)) = _
      rw [gamma_dhPk_real S g hReal hb0Len, hb0]
    have he0 : gamma i S g (randTerm ((runMoves pre (setupTrace r)).1.length + 1) 32) =
        compKyberE0 := hγe.trans CompRX0SS38.rsT_coinHeads_eq
    have he0Len : (gamma i S g (randTerm ((runMoves pre (setupTrace r)).1.length + 1) 32)).length = 32 := by
      rw [he0]; exact compKyberE0_len32
    have hpqpk_γ : gamma i S g (setupPublic r 6) = compKyberPk := by
      have hc6 := hc.2.1 r.pqpkPubTerm (by simp)
      exact hc6.trans (hfits.1.1.2.2.2.2.2.2.2.2.2.2.1.trans setup_kyberPk_eq)
    have hqkc : q₀.kyberCiphertext = some (kyberKey compKyberCt0) :=
      CompRX0SS38.sentWireBytes_kyberCiphertext hq₀
    have hiEnc : i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [gamma i S g (setupPublic r 6),
         gamma i S g (randTerm ((runMoves pre (setupTrace r)).1.length + 1) 32)] =
        some (compKyberCt0 ++ compKyberSs0) := by
      rw [hpqpk_γ, he0]
      exact interp_kyberEncaps_compKyberRow0 hReal
    have hct_γ : gamma i S g
        (CompPrefixInvAlice.iniAliceOut (runMoves pre (setupTrace r)).1
          (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none).ct =
        compKyberCt0 := by
      rw [CompRX0Gamma.gamma_iniAliceOut_ct _ _ _ _ _ he0Len, hiEnc, Option.getD_some,
        List.take_left' compKyberCt0_length]
    obtain ⟨hqbk, hqbk_take⟩ := real_b0_baseKey_eq hq₀
    have hbk₀ : q₀.baseKey = ecKey (gamma i S g
        (aliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none).ek) := by
      rw [CompRX0Join.aliceOut_eq_iniAliceOut, hek_γ]; exact hqbk
    have hkc₀ : q₀.kyberCiphertext = some (kyberKey (gamma i S g
        (aliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none).ct)) := by
      rw [CompRX0Join.aliceOut_eq_iniAliceOut, hct_γ]; exact hqkc
    have hbk_take : p.baseKey.take 33 = ecKey (gamma i S g
        (aliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none).ek) := by
      rw [hpbk, hqbk, hqbk_take, CompRX0Join.aliceOut_eq_iniAliceOut, hek_γ]
    obtain ⟨hex', hmem'⟩ := swap_and_mem_ir_gen rfl rfl hek hct hsm rfl rfl hq₀ hcan₀ hbk₀ hkc₀
      hp hbk_take (outer_ir_real hfits hp) hex hekK hctK hencK
    exact ⟨pre, mid, post, hb, shown, cl, e, c', rfl, hc, hmr, hvis, hpre, hmid, hpost, hm₀, hnil,
      CliCoinSplitClose.explainsCli_of_explains_mid_encrypt_swap hex_cli hex', hmem'⟩
  · exfalso
    -- `RoleFaithful` at `pre.length` forces `who[0]? = some r.bob`, contradicting `r.alice ≠ r.bob`!
    subst hidS ha hms
    have hrole := hex.1.2.2.1
    have hget : (pre ++ Move.aliceStart r.bob r.bob 9 6 hb shown :: mid ++
        Move.encrypt r.bob (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)[pre.length]? =
        some (Move.aliceStart r.bob r.bob 9 6 hb shown) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have htk : (pre ++ Move.aliceStart r.bob r.bob 9 6 hb shown :: mid ++
        Move.encrypt r.bob (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post).take pre.length =
        pre := by
      rw [List.append_assoc, List.take_left]
    have hvis_pre : runVis r pre = [] := by
      change r.setupMove.vis Trace.nil ++ (runMoves pre (setupTrace r)).2 = []
      rw [CompRVariantFree38.setupMove_vis_nil hwf.1, List.nil_append]
      exact CompRVariantFree38.runMoves_snd_of_movesFrom_invisibleNoEffect hpre
    have hwho0 := hrole pre.length _ r.bob hget rfl
    rw [htk, hvis_pre] at hwho0
    change Witnesses.Cheval26SmallSubgroupHighBitComp.who[0]? = some r.bob at hwho0
    have hbob_eq : ("alice" : String) = "bob" := by
      have h1 : some "alice" = some r.bob := hwho0
      injection h1 with h1'
      exact h1'.trans hfits.2.2.2
    exact absurd hbob_eq (by decide)

/-! ## 3. Branch A: Refuting `Explains` on `cliEventsIR` Under `RealPrimsMatch` -/

private theorem matchesEventsClassicalAt_exit0_inv {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry} {out : HwBytes}
    (hexit : ev.exit = some (0, out))
    (hme : MatchesEventsClassicalAt i r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      ss = pre ++ s :: ss' ∧
      vis = v ++ vs ∧
      (∀ x ∈ pre, x.cls = .invisible) ∧
      RunMatches i r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsClassicalAt i r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hme with
  | run0 _ hrej _ => exact False.elim (hrej out hexit)
  | run1 hinv hrm hrest => exact ⟨_, _, _, _, _, rfl, rfl, hinv, hrm, hrest⟩

private theorem matchesEventsClassicalAt_nil_inv {i : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (hme : MatchesEventsClassicalAt i r S g initIds tr ss [] vis) :
    (∀ x ∈ ss, x.cls = .invisible) ∧ vis = [] := by
  cases hme with
  | nil hinv => exact ⟨hinv, rfl⟩

private theorem stepsWF_append_left :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace),
      StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | _ :: ss₁, ss₂, _tr, ⟨hp, hl, hw⟩ => ⟨hp, hl, stepsWF_append_left ss₁ ss₂ _ hw⟩

private theorem modelRunWF_prefix {r : ProtocolSetup} {ss₁ ss₂ : List Step}
    (h : ModelRunWF r (ss₁ ++ ss₂)) : ModelRunWF r ss₁ := by
  obtain ⟨hrnd, hreach, hwf, hsf⟩ := h
  refine ⟨hrnd, hreach, stepsWF_append_left ss₁ ss₂ _ hwf, ?_⟩
  intro i j si sj p k b hij hsi hsj hli hoki hlj
  have hi_lt : i < ss₁.length := (List.getElem?_eq_some_iff.mp hsi).1
  have hj_lt : j < ss₁.length := (List.getElem?_eq_some_iff.mp hsj).1
  have hsi' : (ss₁ ++ ss₂)[i]? = some si := by rwa [List.getElem?_append_left hi_lt]
  have hsj' : (ss₁ ++ ss₂)[j]? = some sj := by rwa [List.getElem?_append_left hj_lt]
  have htk : (ss₁ ++ ss₂).take i = ss₁.take i := List.take_append_of_le_length (Nat.le_of_lt hi_lt)
  exact hsf i j si sj p k b hij hsi' hsj' hli (by rwa [htk]) hlj

private theorem ghostWF_prefix {g : Ghost} {v₁ v₂ : List VisEntry}
    (h : GhostWF g (v₁ ++ v₂)) : GhostWF g v₁ :=
  ⟨fun v hv => h.1 v (List.mem_append_left _ hv),
   h.2.1,
   fun v hv => h.2.2 v (List.mem_append_left _ hv)⟩

private theorem setupTrace_getEventAt_tr_none {r : ProtocolSetup} (hNe : r.alice ≠ r.bob) (k : Nat) :
    (setupTrace r).getEventAt DY.Libsignal.TripleRatchet.TREvent k = none := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?
    DY.Libsignal.TripleRatchet.TREvent]
  rcases hev : ((setupTrace r).at? k : Option CompTrace.TREntry) with _ | ⟨⟨ev⟩⟩
  · rfl
  · exfalso
    have hlog : (setupTrace r).EventLoggedAt ev k :=
      (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at?
        DY.Libsignal.TripleRatchet.TREvent _ _ _).mpr hev
    rw [Symbolic.Swarm.CREF.TR.setupTrace_eq r hNe] at hlog
    have hstep : ∀ {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E),
        (∀ ev' j, ¬ tr.EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j) →
        (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option CompTrace.TREntry) = none →
        ∀ ev' j, ¬ (tr.append e).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j :=
      fun _ h hnone ev' j hj => h ev' j (CompTrace.eventLoggedAt_append_other hnone hj)
    have hnil : ∀ ev' j, ¬ (Trace.nil : ExecTrace).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j :=
      fun _ _ hj => Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.not_eventLoggedAt_nil hj
    have h1 : ∀ ev' j, ¬ (Symbolic.Swarm.CREF.TR.setupTr1 r.alice).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j := by
      unfold Symbolic.Swarm.CREF.TR.setupTr1
      exact hstep _ (hstep _ (hstep _ (hstep _ (hstep _ hnil rfl) rfl) rfl) rfl) rfl
    have h2 : ∀ ev' j, ¬ (Symbolic.Swarm.CREF.TR.setupTr2 r.alice r.bob).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j := by
      unfold Symbolic.Swarm.CREF.TR.setupTr2
      exact hstep _ (hstep _ (hstep _ (hstep _ (hstep _ h1 rfl) rfl) rfl) rfl) rfl
    have h3 : ∀ ev' j, ¬ (Symbolic.Swarm.CREF.TR.setupTr3 r.alice r.bob).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j := by
      unfold Symbolic.Swarm.CREF.TR.setupTr3
      exact hstep _ (hstep _ (hstep _ (hstep _ (hstep _ (hstep _ h2 rfl) rfl) rfl) rfl) rfl) rfl
    have h4 : ∀ ev' j, ¬ (Symbolic.Swarm.CREF.TR.setupTr4 r.alice r.bob).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j := by
      unfold Symbolic.Swarm.CREF.TR.setupTr4
      exact hstep _ (hstep _ (hstep _ (hstep _ (hstep _ (hstep _ h3 rfl) rfl) rfl) rfl) rfl) rfl
    have h5 : ∀ ev' j, ¬ (Symbolic.Swarm.CREF.TR.setupTr5 r.alice r.bob).EventLoggedAt (EventT := DY.Libsignal.TripleRatchet.TREvent) ev' j := by
      unfold Symbolic.Swarm.CREF.TR.setupTr5
      exact hstep _ (hstep _ (hstep _ (hstep _ h4 rfl) rfl) rfl) rfl
    cases hw : r.withOpk <;> rw [hw] at hlog
    · exact h4 ev k hlog
    · exact h5 ev k hlog

private theorem allSentNet_split38 {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    (hNe : r.alice ≠ r.bob)
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles} {shown cl e c' : Nat}
    {q₀ : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      CompPrefixInvBundle.aliceStartTrOfOut (runMoves pre (setupTrace r)).1 r.alice r.bob
        (aliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none))
    (hsm : CompRPreKeyWire.SendMatchesMoves i r S g CompRPlantWire.sentWireBytes
      (received (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
        (runMoves pre (setupTrace r)).1)).1 [e, c'] ++
        [CompPrefixInvEnc.encOut
          (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1
          (CompPrefixInvBundle.aliceStartState (runMoves pre (setupTrace r)).1 r.bob
            (aliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
              (setupPublic r 4) (setupPublic r 6) none))
          cl
          ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
            (runMoves pre (setupTrace r)).1)).1.length + 2)])) :
    Cheval26WeakStateIdx1.MacGuardGen.AllSentNet 0
      (fun raw => gamma i S g raw = q₀.message)
      (runTraceMoves r
        (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
          Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
            ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
              (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)) := by
  open Cheval26WeakStateIdx1.MacGuardGen in
  let P : DY.Bytes → Prop := fun raw => gamma i S g raw = q₀.message
  let tr₁ := (runMoves pre (setupTrace r)).1
  let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let o := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvBundle.aliceStartState tr₁ r.bob o
  let tr₂ := (runMoves mid (m₀.next tr₁)).1
  let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))
  have hsetup : AllSentNet 0 P (setupTrace r) := by
    intro k ev _ hev _
    rw [setupTrace_getEventAt_tr_none hNe k] at hev; cases hev
  have htr₁ : AllSentNet 0 P tr₁ := allSentNet_runMoves_of_movesFrom hpre hsetup
  have hm₀_net : AllSentNet 0 P (m₀.next tr₁) := by
    rw [hm₀]; dsimp only [CompPrefixInvBundle.aliceStartTrOfOut]
    exact allSentNet_of_xnoSent (Trace.append_le _ _)
      (allSentNet_of_xnoSent (Trace.append_le _ _)
        (allSentNet_of_xnoSent (Trace.append_le _ _)
          (allSentNet_of_xnoSent (Trace.append_le _ _)
            (allSentNet_of_xnoSent (Trace.append_le _ _)
              (allSentNet_of_xnoSent (Trace.append_le _ _)
                (allSentNet_of_xnoSent (Trace.append_le _ _)
                  (allSentNet_of_xnoSent (Trace.append_le _ _)
                    (allSentNet_of_xnoSent (Trace.append_le _ _) htr₁
                      (xnoSent_append_other _ (CompTrace.RndE 32) rfl))
                    (xnoSent_append_other _ (CompTrace.RndE 32) rfl))
                  (xnoSent_append_other _ (CompTrace.RndE 32) rfl))
                (xnoSent_append_other _ (CompTrace.NetE _) rfl))
              (xnoSent_append_other _ (CompTrace.NetE _) rfl))
            (xnoSent_append_other _ (CompTrace.PQEvE _) rfl))
          (xnoSent_append_tr _ _ rfl))
        (xnoSent_append_other _ (CompTrace.CEvE _) rfl))
      (xnoSent_append_other _ (CompTrace.TRStE r.alice _) rfl)
  have htr₂ : AllSentNet 0 P tr₂ := allSentNet_runMoves_of_movesFrom hmid hm₀_net
  obtain ⟨_, _, _, _, _, hmsg₀⟩ :=
    CompRX0Mem.sendMatches_append_inv hsm CompRX0SS38.sentWireBytes_len hq₀
  have hls_enc : lastSent tr₂ (m₁.next tr₂) =
      some (CompPrefixInvEnc.encOut tr₂ stA cl (tr₂.length + 2)) := by
    have henc_next := CompRVariantFree38.encrypt_next_split38_eq (cl := cl) (some (e, c')) hm₀ hmid rfl
    rw [henc_next]
    exact CompPrefixInvEnc.lastSent_encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2)
  have hm₁_net : AllSentNet 0 P (m₁.next tr₂) :=
    allSentNet_encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) tr₂ htr₂
      fun raw hls => by
        rw [hls_enc] at hls; injection hls with hraw; subst hraw; exact hmsg₀.symm
  have hpost_net := allSentNet_runMoves_of_movesFrom hpost hm₁_net
  have hrt : runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) = (runMoves post (m₁.next tr₂)).1 := by
    change (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).1 = _
    rw [CompPrefixInvStruct.runMoves_append_fst, CompPrefixInvStruct.runMoves_append_fst, runMoves, runMoves]
  rwa [hrt]

private theorem sentWire_msg_ne_ir_msg {q₀ p : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀)
    (hp : parsePreKeyWire msg38_ir = some p) :
    p.message ≠ q₀.message := by
  rw [CompRPlantWire.sentWireBytes_eq] at hq₀
  change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
  rw [msg38_ir_eq_fast] at hp
  have hchk :
      (match parsePreKeyWire CompRPlantWire.sentWireFast, parsePreKeyWire msg38IrFast with
       | some q, some p' => decide (p'.message ≠ q.message)
       | _, _ => false) = true := by decide +kernel
  rw [hq₀, hp, decide_eq_true_eq] at hchk
  exact hchk

private theorem netAt_inj {tr : ExecTrace} {m₁ m₂ : DY.Bytes} {idx₁ idx₂ : Nat}
    (hidx : idx₁ = idx₂)
    (h₁ : Symbolic.Swarm.COMPOSED.CompInv.NetAt tr m₁ idx₁)
    (h₂ : Symbolic.Swarm.COMPOSED.CompInv.NetAt tr m₂ idx₂) :
    m₁ = m₂ := by
  subst hidx
  unfold Symbolic.Swarm.COMPOSED.CompInv.NetAt at h₁ h₂
  have h := h₁.symm.trans h₂
  injection h with h'
  cases h'; rfl

private theorem move_bobStart_next_eq_step (b a : Participant)
    (kh : DY.Libsignal.PQXDH.BobKeyHandles) (regA : Nat)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat)
    (spqrMsgIdx : UInt32) (shown : Nat) (tr : ExecTrace) :
    (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx shown).next tr =
      (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr := by
  dsimp only [Move.next, Move.act, Step.next, Step.toInput]
  erw [Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next]
  exact Symbolic.Proofs.Swarm.UA.XlateSteps.run_bind_pure_snd _ tr

private theorem bobStart_runMatches_vis_inv {i : ExternInterpretation} {r : ProtocolSetup}
    {S : Sem} {g : Ghost} {tr : ExecTrace} {v₂ : List VisEntry}
    {initIds : Option BundlePreKeyIds} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hrm : RunMatches i r S g tr (Step.bobStart b a kh regA mh pqIdx spqrMsgIdx)
      evRecvIR v₂ initIds) :
    ∃ inp drs vo,
      v₂ = inp :: (drs ++ [vo]) ∧
      vo.kind = .accept ∧
      (∀ v ∈ v₂, v.kind ≠ .leak) ∧
      BytesMatchEntry i r S g .recv msg38_ir inp ∧
      (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr = v₂ := by
  obtain ⟨_, _, _, _, hok, _, hv_eq, inp, drs, outs, hv_split, hinp, hdrs, houts, _, _⟩ := hrm
  have hexit_ir : evRecvIR.exit = some (0, []) := rfl
  have hcmd_ir : evRecvIR.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  unfold OutputsMatch at houts; rw [hexit_ir, hcmd_ir] at houts
  obtain ⟨vo, rfl, hvo⟩ := houts
  have hvo_kind : vo.kind = .accept := hvo.1.symm
  have hinp_kind : inp.kind = .recv := hinp.1.symm
  have hdrs_rng : ∀ d ∈ drs, d.kind = .rng := by
    obtain ⟨pieces, hne_p, hpref_p, hf2⟩ := hdrs
    intro d hd
    clear hne_p hpref_p hv_split hv_eq
    induction hf2 with
    | nil => cases hd
    | @cons pc dv _ _ hpd _ ih =>
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hpd.1.symm
      · exact ih hd'
  have hnoleak_v₂ : ∀ v ∈ v₂, v.kind ≠ .leak := by
    rw [hv_split]
    intro v hv
    rcases List.mem_cons.mp hv with hvi | hv'
    · rw [hvi, hinp_kind]; intro h; cases h
    · rcases List.mem_append.mp hv' with hdr | hacc
      · rw [hdrs_rng v hdr]; intro h; cases h
      · rw [List.mem_singleton.mp hacc, hvo_kind]; intro h; cases h
  have hm₂_next := move_bobStart_next_eq_step b a kh regA mh pqIdx spqrMsgIdx v₂.length tr
  have hexp_nil : exposures tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have hv_in : v ∈ v₂ := by
      rw [hv_eq]; dsimp only [stepView]; exact List.mem_append_right _ hv
    exact hnoleak_v₂ v hv_in (xpl_exposures_kind hv)
  have hv₂_bobVis : v₂ =
      bobVis tr ((Step.bobStart b a kh regA mh pqIdx spqrMsgIdx).next tr) mh (bobOpkPk b kh tr) := by
    rw [hv_eq]; dsimp only [stepView]
    simp only [hok, ↓reduceIte]
    rw [hexp_nil, List.append_nil]
  have hm₂_vis : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr = v₂ := by
    rw [xpl_vis_eq]
    change List.take v₂.length
        (bobVis tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).next tr)
          mh (bobOpkPk b kh tr)) ++
        exposures tr ((Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).next tr) = v₂
    rw [hm₂_next, hexp_nil, List.append_nil, ← hv₂_bobVis, List.take_length]
  exact ⟨inp, drs, vo, hv_split, hvo_kind, hnoleak_v₂, hinp, hm₂_vis⟩

private theorem bobStart_vis_accept_raw {i : ExternInterpretation} {r : ProtocolSetup}
    {S : Sem} {g : Ghost} {tr : ExecTrace} {v₂ : List VisEntry}
    {b a : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    {rawBytes : HwBytes} {p : PreKeyFields} {inp : VisEntry} {drs : List VisEntry} {vo : VisEntry}
    (hp : parsePreKeyWire rawBytes = some p)
    (hv_split : v₂ = inp :: (drs ++ [vo]))
    (hvo_kind : vo.kind = .accept)
    (hnoleak_v₂ : ∀ v ∈ v₂, v.kind ≠ .leak)
    (hinp : BytesMatchEntry i r S g .recv rawBytes inp)
    (hm₂_vis : (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr = v₂) :
    ∃ w : CompSetupSecrecy.BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx,
      p.message = gamma i S g w.raw := by
  have hvo_mem : vo ∈ (Move.bobStart b a kh regA mh pqIdx spqrMsgIdx v₂.length).vis tr := by
    rw [hm₂_vis, hv_split]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨w⟩ := CompSetupSecrecy.bobStart_accept_ok hvo_mem hvo_kind
  have hinp_ev : EventMatchesEntry i r S g (.recv rawBytes) inp :=
    Symbolic.Proofs.Swarm.UA.XlateSteps.eventMatchesEntry_of_bytesMatchEntry
      (e := .recv rawBytes) hinp
  have hnoleak' : ∀ v ∈ inp :: (drs ++ [vo]), v.kind ≠ .leak := by
    rwa [← hv_split]
  have hpm := w.preKeyRecvMatches_of_vis (hm₂_vis.trans hv_split) hnoleak' hinp_ev
  obtain ⟨p', hp', _, _, hmsg_w, _⟩ := hpm
  have hp_eq : p' = p := Option.some.inj (hp'.symm.trans hp)
  exact ⟨w, hp_eq ▸ hmsg_w⟩

private theorem explains_ir_prefix_inv {i : ExternInterpretation} {r : ProtocolSetup} {S : Sem}
    (hwf : ProtocolSetupWF r)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains i r S g ss vis cliEventsIR) :
    ∃ (τ₁₂ : List MachineEvent) (ms₁₂ : List Move) (s₂ : Step) (v₂ : List VisEntry)
      (initIds₂ : Option BundlePreKeyIds),
      CompSetupSecrecy.NoBrk r ms₁₂ ∧
      ExplainsCli i r S Witnesses.Cheval26SmallSubgroupHighBitComp.who
        Witnesses.Cheval26SmallSubgroupHighBitComp.ok
        (flatEvents [.run evInit, .run evSend]) τ₁₂ g ms₁₂ ∧
      RunMatches i r S g (runTraceMoves r ms₁₂) s₂ evRecvIR v₂ initIds₂ := by
  have hex_cl := explainsClassical_of hex
    (breakFree_cons_run _ (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil)))
  obtain ⟨pre₀, s₀, rest₀, v₀, vs₀, rfl, rfl, hinv₀, hrm₀, hme₁⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := []) rfl hex_cl.2.2.2
  obtain ⟨pre₁, s₁, rest₁, v₁, vs₁, rfl, rfl, hinv₁, hrm₁, hme₂⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := CompRPlantWire.sentWireBytes) rfl hme₁
  obtain ⟨pre₂, s₂, post₂, v₂, vs₂, rfl, rfl, hinv₂, hrm₂, hme₃⟩ :=
    matchesEventsClassicalAt_exit0_inv (out := []) rfl hme₂
  obtain ⟨_hinv₃, rfl⟩ := matchesEventsClassicalAt_nil_inv hme₃
  let ss₁₂ := pre₀ ++ s₀ :: (pre₁ ++ s₁ :: pre₂)
  let vis₁₂ := v₀ ++ (v₁ ++ [])
  have hss_split : pre₀ ++ s₀ :: (pre₁ ++ s₁ :: (pre₂ ++ s₂ :: post₂)) = ss₁₂ ++ (s₂ :: post₂) := by
    simp [ss₁₂, List.append_assoc]
  have hvis_split : v₀ ++ (v₁ ++ (v₂ ++ [])) = vis₁₂ ++ v₂ := by
    simp [vis₁₂, List.append_assoc]
  have hme₁₂ : MatchesEventsClassical i r S g (setupTrace r) ss₁₂ [.run evInit, .run evSend] vis₁₂ :=
    .run1 hinv₀ hrm₀ (.run1 hinv₁ hrm₁ (.nil hinv₂))
  have hex₁₂ : ExplainsClassical i r S g ss₁₂ vis₁₂ [.run evInit, .run evSend] :=
    ⟨hex_cl.1, ghostWF_prefix (hvis_split ▸ hex_cl.2.1),
     modelRunWF_prefix (hss_split ▸ hex_cl.2.2.1), hme₁₂⟩
  have hnrc₁₂ : ¬ ReadCollisionCliClassical i r S g ss₁₂ [.run evInit, .run evSend] := by
    refine not_readCollisionCliClassical_of_no_recv ?_
    intro ev' out' hev' ⟨_, hcmd'⟩ _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
    rcases hev' with h1 | h2
    · injection h1 with h1'; subst h1'; cases hcmd'
    · injection h2 with h2'; subst h2'; cases hcmd'
  obtain ⟨τ₁₂, ms₁₂, hex_cli₁₂, _, hnb₁₂, htr₁₂, _, _, _⟩ :=
    xlate_inv_with_noBrk hwf schedFits_evInit_evSend hex₁₂ hnrc₁₂
  have htr_s₂ : runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) =
      runTraceMoves r ms₁₂ := by
    have hr : ∀ (a b : List Step) (t : ExecTrace), runSteps (a ++ b) t = runSteps b (runSteps a t) := by
      intro a b t; induction a generalizing t with | nil => rfl | cons x xs ih => exact ih (x.next t)
    have hrt : runTrace r ss₁₂ =
        runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) := by
      dsimp only [runTrace, ss₁₂]; rw [hr]; dsimp only [runSteps]; rw [hr]; rfl
    exact hrt.symm.trans htr₁₂.symm
  rw [htr_s₂] at hrm₂
  exact ⟨τ₁₂, ms₁₂, s₂, v₂, _, hnb₁₂, hex_cli₁₂, hrm₂⟩

private theorem not_explains_ir_real {i : ExternInterpretation} {r : ProtocolSetup} {S : Sem}
    (hfits : CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup (i, realCliHooks) r)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains i r S g ss vis cliEventsIR) : False := by
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  obtain ⟨τ₁₂, ms₁₂, s₂, v₂, _initIds₂, hnb₁₂, hex_cli₁₂, hrm₂⟩ := explains_ir_prefix_inv hwf hex
  obtain ⟨blk₁, hτ₁₂, hcs₁, _⟩ :=
    CliCoinSplit.explainsCli_init_send_decomp (by decide) cliCoins0_length hex_cli₁₂
  rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ₁₂
  subst hτ₁₂
  obtain ⟨_, hq38, _, _⟩ := msg38_ir_props
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hq38
  obtain ⟨pre, mid, post, hb, shown, cl, e, c', hms_eq, _hc, hmr, hvis, hpre, hmid, hpost, hm₀,
    hbob_nil, _, _⟩ :=
    split38_decomp_swap_rep_ir_real hcs₁ r S g ms₁₂ p hfits hnb₁₂ hex_cli₁₂ hp
  cases hs₂ : s₂ with
  | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpf⟩ := hrm₂
    rw [hs₂] at hpf
    obtain ⟨ek, hek, _⟩ := hpf p hp
    rw [hms_eq, hbob_nil] at hek; cases hek
  | bobStart b a kh regA mh pqIdx spqrMsgIdx =>
    rw [hs₂] at hrm₂
    obtain ⟨inp, drs, vo, hv_split, hvo_kind, hnoleak_v₂, hinp, hm₂_vis⟩ :=
      bobStart_runMatches_vis_inv hrm₂
    obtain ⟨w, hmsg_w⟩ := bobStart_vis_accept_raw hp hv_split hvo_kind hnoleak_v₂ hinp hm₂_vis
    have hnoleak_τ : ∀ ev_m ∈ (.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁,
        eventKind ev_m ≠ .leak := by
      obtain ⟨pieces1, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hcs₁
      intro ev_m hev_m
      rcases List.mem_append.mp hev_m with h0 | h1
      · rcases List.mem_cons.mp h0 with rfl | h0'
        · intro h; cases h
        · rcases List.mem_cons.mp h0' with rfl | hrs
          · intro h; cases h
          · rw [CompRX0SS38.rsT_kind ev_m (List.mem_cons_of_mem _ hrs)]; intro h; cases h
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · intro h; cases h
        · rcases List.mem_append.mp h1' with hrng | hsnd
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrng; intro h; cases h
          · rw [List.mem_singleton.mp hsnd]; intro h; cases h
    have hnoleak_ms : ∀ v ∈ runVis r ms₁₂, v.kind ≠ .leak :=
      CompSetupSecrecy.crit_noleak_of_forall2 hnoleak_τ (hms_eq ▸ hvis)
    obtain ⟨t, me, peer, dhs, ns, m_pt, _, hsent_ev, hnet_raw, _⟩ :=
      Cheval26WeakStateIdx1.MacGuardGen.BobStartOk.sentMac_of_no_leak hwf.1
        (hms_eq ▸ hmr.2.1) (hms_eq ▸ hmr.2.2.1.1) hnb₁₂ hnoleak_ms w
    obtain ⟨q₀, hq₀, _⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
    have hget_sent : (runTraceMoves r ms₁₂).getEventAt DY.Libsignal.TripleRatchet.TREvent (t + 3) =
        some (.Sent me peer dhs ns m_pt) := by
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?]
      rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.TripleRatchet.TREvent)] at hsent_ev
      rw [hsent_ev]
    have hm₁_vis := (CompC3RestPre38HB.split38_forall2_vis_inv_split hwf.1 rfl hpre hmid hpost hm₀
      CompRX0SS38.rsT_len CompC3RestPre38HB.rsT_kind' hvis).2
    have hsm₀ := CliCoinSplit.sendMatches_of_encVis_split hcs₁
      (CompPrefixInvEnc.lastSent_encNextTr _ _ _ _ _ _) hm₁_vis
    have hallSent := allSentNet_split38 hwf.1 hq₀ hpre hmid hpost hm₀ hsm₀
    rw [← hms_eq] at hallSent
    obtain ⟨raw', _, hnet', hγ_raw'⟩ := hallSent (t + 3) _ (Nat.zero_le _) hget_sent rfl
    have hraw_eq : w.raw = raw' := netAt_inj (by omega) hnet_raw hnet'
    exact sentWire_msg_ne_ir_msg hq₀ hp (hmsg_w.trans (hraw_eq ▸ hγ_raw'))
  | _ =>
    obtain ⟨_, _, hfits_cmd, _⟩ := hrm₂
    rw [hs₂] at hfits_cmd; cases hfits_cmd

/-! ## 4. Branch B: `MemoCollisionOn` & `BobStartCollision` Refutation Under `RealSpqrMatch` -/

private theorem sentWire_pqRatchet_nonempty {q₀ : PreKeyFields}
    (hq₀ : parsePreKeyWire CompRPlantWire.sentWireBytes = some q₀) :
    q₀.inner.pqRatchet ≠ [] := by
  rw [CompRPlantWire.sentWireBytes_eq] at hq₀
  change parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ at hq₀
  have hchk :
      (match parsePreKeyWire CompRPlantWire.sentWireFast with
       | some q => !q.inner.pqRatchet.isEmpty
       | none => false) = true := by rfl_kernel
  rw [hq₀, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hchk
  exact hchk

section PoolCovers

private def CoversIn (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (pts : List DY.Bytes) (shapeFn : Nat → DY.Bytes) (P : List CandEntry)
    (t : DY.Bytes) (bs : HwBytes) : Prop :=
  gamma i S g t = bs ∧ ListCovers pts shapeFn P (gamma' i S g t).memo

private theorem listCovers_pool_append {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {P : List CandEntry} {xs₁ xs₂ : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h₁ : ListCovers pts shapeFn P xs₁) (h₂ : ListCovers pts shapeFn P xs₂) :
    ListCovers pts shapeFn P (xs₁ ++ xs₂) :=
  fun x hx => (List.mem_append.mp hx).elim (h₁ x) (h₂ x)

private theorem listCovers_pool_cons {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes}
    {P : List CandEntry} {c : CandEntry}
    {x : DY.Bytes × DY.Bytes × HwBytes} {xs : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hmem : c ∈ P) (hx : EntryCovered pts shapeFn c x) (hxs : ListCovers pts shapeFn P xs) :
    ListCovers pts shapeFn P (x :: xs) :=
  fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ ⟨c, hmem, hx⟩) (hxs y)

private theorem listCovers_flatMap_cons {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {t : DY.Bytes} {ts : List DY.Bytes}
    (ht : ListCovers pts shapeFn P (gamma' i S g t).memo)
    (hts : ListCovers pts shapeFn P (ts.flatMap fun u => (gamma' i S g u).memo)) :
    ListCovers pts shapeFn P ((t :: ts).flatMap fun u => (gamma' i S g u).memo) :=
  listCovers_pool_append ht hts

private theorem coversIn_rand {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0) (hγ : gamma i S g (randTerm ts sz) = bs)
    (hmem : ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → randTerm ts sz = shapeFn tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts) :
    CoversIn i S g pts shapeFn P (randTerm ts sz) bs := by
  refine ⟨hγ, ?_⟩
  rw [gamma'_randTerm_nz i S g hsz]
  simp only [node, List.flatMap_nil]
  have hγ' : g.σ ts sz = bs := by rw [← gamma_randTerm_nz i S g hsz, hγ]
  exact listCovers_pool_cons hmem ⟨hγ'.symm, fun _ => rfl, hsh, hpt⟩ (listCovers_nil _ _ _)

private theorem coversIn_litBytes {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {b : ByteArray} {bs : HwBytes}
    (hob : ofByteArray b = bs)
    (hmem : ({ shapeTag := 0, ai := false, isPt := false, bytes := bs } : CandEntry) ∈ P) :
    CoversIn i S g pts shapeFn P (DY.Literal.literalToBytes b) bs := by
  have hai : assumedInjective (DY.Literal.literalToBytes b) = false := assumedInjective_lit b
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hob, ?_⟩
  rw [gamma'_literalToBytes]
  simp only [node, List.flatMap_nil]
  exact listCovers_pool_cons hmem
    ⟨hob.symm, fun h => Bool.noConfusion (hai.symm.trans h), fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)

private theorem coversIn_litOf {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {bs : HwBytes}
    (hmem : ({ shapeTag := 0, ai := false, isPt := false, bytes := bs } : CandEntry) ∈ P) :
    CoversIn i S g pts shapeFn P (litOf bs) bs := by
  have hai : assumedInjective (litOf bs) = false := NoCollision.assumedInjective_litOf bs
  refine ⟨gamma_litOf_eq i S g bs, ?_⟩
  rw [gamma'_litOf]
  simp only [node, List.flatMap_nil]
  exact listCovers_pool_cons hmem
    ⟨rfl, fun h => Bool.noConfusion (hai.symm.trans h), fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_nil _ _ _)

private theorem coversIn_concat {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {ta tb : DY.Bytes} {bsA bsB : HwBytes}
    (ha : CoversIn i S g pts shapeFn P ta bsA)
    (hb : CoversIn i S g pts shapeFn P tb bsB)
    (hmem : ({ shapeTag := 0, ai := false, isPt := false, bytes := bsA ++ bsB } : CandEntry) ∈ P) :
    CoversIn i S g pts shapeFn P (DY.Concat.concat ta tb) (bsA ++ bsB) := by
  have hai : assumedInjective (DY.Concat.concat ta tb) = false := assumedInjective_concat ta tb
  refine ⟨by rw [gamma_concat, ha.1, hb.1], ?_⟩
  rw [gamma'_concat]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨by change bsA ++ bsB = gamma i S g ta ++ gamma i S g tb; rw [ha.1, hb.1],
     fun h => Bool.noConfusion (hai.symm.trans h),
     fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_pool_append ha.2 hb.2)

private theorem coversIn_dhPk {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hReal : RealPrimsMatch i)
    {tag : Nat} {tsk : DY.Bytes} {bsSk bs : HwBytes}
    (hsk : CoversIn i S g pts shapeFn P tsk bsSk)
    (hlen : bsSk.length = 32)
    (hpub : x25519PubBytesFast bsSk = bs)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := bs } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.DiffieHellman.dhPk tsk)).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.DiffieHellman.dhPk tsk) bs := by
  have hsk32 : (gamma i S g tsk).length = 32 := hsk.1 ▸ hlen
  have hpk := gamma'_dhPk_real S g hReal hsk32
  refine ⟨by rw [gamma_dhPk_real S g hReal hsk32, hsk.1, hpub], ?_⟩
  rw [hpk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨by change bs = x25519PubBytesFast (gamma i S g tsk); rw [hsk.1, hpub],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hpk] at this; exact this,
     fun h => Bool.noConfusion h⟩ hsk.2

private theorem coversIn_agree {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hc : ExternContractsHoldCli i) (hReal : RealPrimsMatch i)
    {tag : Nat} {tsk1 tsk2 : DY.Bytes} {bs1 bs2 pk1 pk2 bs : HwBytes}
    (h1 : CoversIn i S g pts shapeFn P tsk1 bs1)
    (h2 : CoversIn i S g pts shapeFn P tsk2 bs2)
    (hpk1 : CoversIn i S g pts shapeFn P (DY.DiffieHellman.dhPk tsk1) pk1)
    (hpk2 : CoversIn i S g pts shapeFn P (DY.DiffieHellman.dhPk tsk2) pk2)
    (hlen1 : bs1.length = 32) (hlen2 : bs2.length = 32)
    (hpub2 : x25519PubBytesFast bs2 = pk2)
    (hdh : x25519DhBytesFast bs1 pk2 = bs)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := bs } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 →
      (gamma' i S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1)).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1) bs := by
  have hsk1 : (gamma i S g tsk1).length = 32 := h1.1 ▸ hlen1
  have hsk2 : (gamma i S g tsk2).length = 32 := h2.1 ▸ hlen2
  have hγ_ag := gamma_agree_dhPk_real S g hc hReal hsk1 hsk2
  rw [h1.1, h2.1, hpub2, hdh] at hγ_ag
  refine ⟨hγ_ag, ?_⟩
  set u := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk tsk2) tsk1
  have hnorm : DY.X25519.normalizeX25519Key (DY.DiffieHellman.dhPk tsk2) =
      DY.DiffieHellman.dhPk tsk2 :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq tsk2
  have hu_eq : u =
      if tsk1 ≤ tsk2 then
        ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
      else
        ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by
    dsimp only [u]
    unfold DY.X25519.agree
    rw [hnorm]
    dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
    have hview : (DY.DiffieHellman.dhPk tsk2).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨tsk2⟩ := DY.BytesView.view_pack _
    rw [hview]; rfl
  have hpk1_len : (gamma i S g (DY.DiffieHellman.dhPk tsk1)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk1, x25519PubBytesFast_length]
  have hpk2_len : (gamma i S g (DY.DiffieHellman.dhPk tsk2)).length = 32 := by
    rw [gamma_dhPk_real S g hReal hsk2, x25519PubBytesFast_length]
  by_cases hord : tsk1 ≤ tsk2
  · have hu1 : u = ({ pk := DY.DiffieHellman.dhPk tsk2, sk := tsk1 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh_g := gamma'_dh_pack_real S g hReal hpk2_len hsk1
    rw [← hu1] at hdh_g
    have hb_u : (gamma' i S g u).bytes = bs := hγ_ag
    rw [hdh_g] at hb_u ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_pool_cons hmem
      ⟨hb_u.symm, fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hdh_g] at this; exact this,
       fun h => Bool.noConfusion h⟩
      (listCovers_pool_append hpk2.2 h1.2)
  · have hu2 : u = ({ pk := DY.DiffieHellman.dhPk tsk1, sk := tsk2 } :
        DY.DiffieHellman.Dh.SubF DY.Bytes).pack := by rw [hu_eq]; simp [hord]
    have hdh_g := gamma'_dh_pack_real S g hReal hpk1_len hsk2
    rw [← hu2] at hdh_g
    have hb_u : (gamma' i S g u).bytes = bs := hγ_ag
    rw [hdh_g] at hb_u ⊢
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact listCovers_pool_cons hmem
      ⟨hb_u.symm, fun _ => rfl,
       fun hnz => by have := hsh hnz; rw [hdh_g] at this; exact this,
       fun h => Bool.noConfusion h⟩
      (listCovers_pool_append hpk1.2 h2.2)

private theorem coversIn_kdf {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hReal : RealPrimsMatch i)
    {tag : Nat} {tsalt tikm : DY.Bytes} {bsS bsI bs : HwBytes}
    (hs : CoversIn i S g pts shapeFn P tsalt bsS)
    (hi : CoversIn i S g pts shapeFn P tikm bsI)
    (hhmac : hmacPureFast bsS bsI = bs)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := bs } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.KdfExtract.kdfExtract tsalt tikm)).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.KdfExtract.kdfExtract tsalt tikm) bs := by
  have hk := gamma'_kdfExtract_real S g hReal tsalt tikm
  have hval : hmacSha256Fast (gamma' i S g tsalt).bytes (gamma' i S g tikm).bytes = bs := by
    change hmacSha256Fast (gamma i S g tsalt) (gamma i S g tikm) = bs
    rw [hs.1, hi.1, ← hmacPureFast_eq, hhmac]
  refine ⟨by unfold gamma; rw [hk]; dsimp only [node]; exact hval, ?_⟩
  rw [hk]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨hval.symm, fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hk] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_pool_append hs.2 hi.2)

private theorem coversIn_trunc8 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {tag : Nat} {ta : DY.Bytes} {bsA : HwBytes}
    (ha : CoversIn i S g pts shapeFn P ta bsA)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := bsA.take 8 } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.Trunc.trunc8 ta)).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.Trunc.trunc8 ta) (bsA.take 8) := by
  have ht8 := gamma'_trunc8 i S g ta
  refine ⟨by rw [gamma_trunc8, ha.1], ?_⟩
  rw [ht8]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨by change bsA.take 8 = (gamma i S g ta).take 8; rw [ha.1],
     fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [ht8] at this; exact this,
     fun h => Bool.noConfusion h⟩ ha.2

private theorem coversIn_symEnc_known {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hReal : RealPrimsMatch i)
    {tag : Nat} {tk tiv tm : DY.Bytes} {bsK bsIv bsM bs : HwBytes}
    (hk : CoversIn i S g pts shapeFn P tk bsK)
    (hiv : CoversIn i S g pts shapeFn P tiv bsIv)
    (hm : CoversIn i S g pts shapeFn P tm bsM)
    (hklen : bsK.length = 32) (hivlen : 16 ≤ bsIv.length)
    (hγ : gamma i S g (DY.SymEnc.symEnc tk tiv tm) = bs)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := bs } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.SymEnc.symEnc tk tiv tm)).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.SymEnc.symEnc tk tiv tm) bs := by
  have hk32 : (gamma i S g tk).length = 32 := hk.1 ▸ hklen
  have hiv16 : 16 ≤ (gamma i S g tiv).length := hiv.1 ▸ hivlen
  have hse := gamma'_symEnc_real (m := tm) S g hReal hk32 hiv16
  have hb_se : (gamma' i S g (DY.SymEnc.symEnc tk tiv tm)).bytes = bs := hγ
  rw [hse] at hb_se
  refine ⟨hγ, ?_⟩
  rw [hse]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨hb_se.symm, fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hse] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_pool_append hk.2 (listCovers_pool_append hiv.2 hm.2))

private theorem coversIn_trWireKnown {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {ver : UInt8} {trk : DY.Bytes} {c pc : UInt32} {tct tpq : DY.Bytes}
    {ev : DY.TrWire.EncodingVariation} {wireBytes : HwBytes}
    (hγw : gamma i S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) = wireBytes)
    (hrk : ListCovers pts shapeFn P (gamma' i S g trk).memo)
    (hct : ListCovers pts shapeFn P (gamma' i S g tct).memo)
    (hpq : ListCovers pts shapeFn P (gamma' i S g tpq).memo)
    (hmem : ({ shapeTag := 0, ai := false, isPt := false, bytes := wireBytes } : CandEntry) ∈ P) :
    CoversIn i S g pts shapeFn P (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) wireBytes := by
  have hai : assumedInjective (DY.TrWire.trWireMsg ver trk c pc tct tpq ev) = false :=
    assumedInjective_trWireMsg ver trk c pc tct tpq ev
  have htw := gamma'_trWireMsg i S g ver trk c pc tct tpq ev
  have hb_w : (gamma' i S g (DY.TrWire.trWireMsg ver trk c pc tct tpq ev)).bytes = wireBytes := hγw
  rw [htw] at hb_w
  refine ⟨hγw, ?_⟩
  rw [htw]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨hb_w.symm,
     fun h => Bool.noConfusion (hai.symm.trans h),
     fun h => absurd rfl h, fun h => Bool.noConfusion h⟩
    (listCovers_pool_append hrk (listCovers_pool_append hct hpq))

private theorem coversIn_kemPk {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {tsk : DY.Bytes} {bsSk pkBytes : HwBytes}
    (hγpk : gamma i S g (DY.PQKem.kemPk tsk) = pkBytes)
    (hsk : CoversIn i S g pts shapeFn P tsk bsSk) :
    CoversIn i S g pts shapeFn P (DY.PQKem.kemPk tsk) pkBytes := by
  refine ⟨hγpk, ?_⟩
  rw [gamma'_kemPk]
  simpa [opaqueNode] using hsk.2

private theorem coversIn_kemEncapFst_row0 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hReal : RealPrimsMatch i)
    {tag : Nat} {tpk te : DY.Bytes}
    (hpk : CoversIn i S g pts shapeFn P tpk compKyberPk)
    (he : CoversIn i S g pts shapeFn P te compKyberE0)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := compKyberCt0 } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.PQKem.kemEncap tpk te).1).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.PQKem.kemEncap tpk te).1 compKyberCt0 := by
  have he32 : (gamma i S g te).length = 32 := he.1 ▸ compKyberE0_len32
  have henc : i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [gamma i S g tpk, gamma i S g te] =
      some (compKyberCt0 ++ compKyberSs0) := by
    rw [hpk.1, he.1]; exact interp_kyberEncaps_compKyberRow0 hReal
  have hk1 : gamma' i S g (DY.PQKem.kemEncap tpk te).1 =
      let cp := gamma' i S g tpk
      let ce := gamma' i S g te
      node compKyberCt0 (DY.PQKem.kemEncap tpk te).1 (DY.PQKem.kemEncap cp.shape ce.shape).1 [cp, ce] := by
    unfold gamma'
    change ((({ pk := tpk, entropy := te } : DY.PQKem.Encap.SubF DY.Bytes).pack).rec
      (concretizeAll i S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g)]
    dsimp only [concretizeKemEncap]
    change (if (gamma i S g te).length = 32 then _ else _) = _
    simp only [he32, ↓reduceIte]
    change node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma i S g tpk, gamma i S g te]).getD []).take 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.take_left' compKyberCt0_length]; rfl
  refine ⟨by unfold gamma; rw [hk1]; rfl, ?_⟩
  rw [hk1]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨rfl, fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hk1] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_pool_append hpk.2 he.2)

private theorem coversIn_kemEncapSnd_row0 {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hReal : RealPrimsMatch i)
    {tag : Nat} {tpk te : DY.Bytes}
    (hpk : CoversIn i S g pts shapeFn P tpk compKyberPk)
    (he : CoversIn i S g pts shapeFn P te compKyberE0)
    (hmem : ({ shapeTag := tag, ai := true, isPt := false, bytes := compKyberSs0 } : CandEntry) ∈ P)
    (hsh : tag ≠ 0 → (gamma' i S g (DY.PQKem.kemEncap tpk te).2).shape = shapeFn tag) :
    CoversIn i S g pts shapeFn P (DY.PQKem.kemEncap tpk te).2 compKyberSs0 := by
  have he32 : (gamma i S g te).length = 32 := he.1 ▸ compKyberE0_len32
  have henc : i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol [gamma i S g tpk, gamma i S g te] =
      some (compKyberCt0 ++ compKyberSs0) := by
    rw [hpk.1, he.1]; exact interp_kyberEncaps_compKyberRow0 hReal
  have hk2 : gamma' i S g (DY.PQKem.kemEncap tpk te).2 =
      let cp := gamma' i S g tpk
      let ce := gamma' i S g te
      node compKyberSs0 (DY.PQKem.kemEncap tpk te).2 (DY.PQKem.kemEncap cp.shape ce.shape).2 [cp, ce] := by
    unfold gamma'
    change ((({ pk := tpk, entropy := te } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).rec
      (concretizeAll i S g)) = _
    rw [DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g)]
    dsimp only [concretizeKemSS]
    change (if (gamma i S g te).length = 32 then _ else _) = _
    simp only [he32, ↓reduceIte]
    change node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
      [gamma i S g tpk, gamma i S g te]).getD []).drop 1568) _ _ _ = _
    rw [henc, Option.getD_some, List.drop_left' compKyberCt0_length]; rfl
  refine ⟨by unfold gamma; rw [hk2]; rfl, ?_⟩
  rw [hk2]
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_cons hmem
    ⟨rfl, fun _ => rfl,
     fun hnz => by have := hsh hnz; rw [hk2] at this; exact this,
     fun h => Bool.noConfusion h⟩
    (listCovers_pool_append hpk.2 he.2)

private theorem listCovers_spqrInit {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {ta tp : DY.Bytes}
    (ha : ListCovers pts shapeFn P (gamma' i S g ta).memo)
    (hp : ListCovers pts shapeFn P (gamma' i S g tp).memo) :
    ListCovers pts shapeFn P (gamma' i S g (DY.Spqr.spqrInit ta tp)).memo := by
  have hm : (gamma' i S g (DY.Spqr.spqrInit ta tp)).memo =
      (gamma' i S g ta).memo ++ (gamma' i S g tp).memo := by
    conv_lhs => unfold gamma' DY.Spqr.spqrInit
    rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g)]
    simp only [concretizeSpqrInit, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hm]; exact listCovers_pool_append ha hp

private theorem listCovers_spqrSendState {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {tst tc : DY.Bytes}
    (hst : ListCovers pts shapeFn P (gamma' i S g tst).memo)
    (hc : ListCovers pts shapeFn P (gamma' i S g tc).memo) :
    ListCovers pts shapeFn P
      (gamma' i S g (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack)).memo := by
  have hm : (gamma' i S g (({ st := tst, coins := tc } : DY.Spqr.SendState.SubF DY.Bytes).pack)).memo =
      (gamma' i S g tst).memo ++ (gamma' i S g tc).memo := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll i S g)]
    simp only [concretizeSpqrSendState, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hm]; exact listCovers_pool_append hst hc

private theorem listCovers_spqrSendMsg {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    {tst tc : DY.Bytes}
    (hst : ListCovers pts shapeFn P (gamma' i S g tst).memo)
    (hc : ListCovers pts shapeFn P (gamma' i S g tc).memo) :
    ListCovers pts shapeFn P
      (gamma' i S g (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)).memo := by
  have hm : (gamma' i S g (({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)).memo =
      (gamma' i S g tst).memo ++ (gamma' i S g tc).memo := by
    conv_lhs => unfold gamma'
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g)]
    simp only [concretizeSpqrSendMsg, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rfl
  rw [hm]; exact listCovers_pool_append hst hc

private theorem gamma_spqrInit_eq (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (ta tp : DY.Bytes) :
    gamma i S g (DY.Spqr.spqrInit ta tp) = S.init (gamma i S g ta) (gamma i S g tp) := by
  conv_lhs => unfold gamma gamma' DY.Spqr.spqrInit
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g)]
  rfl

private theorem gamma_spqrSendMsg_eq (i : ExternInterpretation) (S : Sem) (g : Ghost)
    (tst tc : DY.Bytes) :
    gamma i S g (DY.Spqr.spqrSend tst tc).2.2 = S.sendMsg (gamma i S g tst) (gamma i S g tc) := by
  conv_lhs => unfold gamma gamma'
  change ((({ st := tst, coins := tc } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).rec
    (concretizeAll i S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g)]
  rfl

private theorem coversIn_spqrChainKey {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {P : List CandEntry}
    (hSpqrSem : RealSpqrSemantics S)
    {ta tp ti : DY.Bytes} {bsA bsP bsI bs : HwBytes}
    (ha : CoversIn i S g pts shapeFn P ta bsA)
    (hp : CoversIn i S g pts shapeFn P tp bsP)
    (hi : CoversIn i S g pts shapeFn P ti bsI)
    (hck : spqrKeyBytes (spqrChainKeyFast bsA bsP bsI) = bs) :
    CoversIn i S g pts shapeFn P (DY.Spqr.spqrChainKey ta tp ti) bs := by
  have hsc := gamma'_spqrChainKey_real i g hSpqrSem ta tp ti
  refine ⟨by unfold gamma; rw [hsc]; dsimp only [spqrKeyNode, opaqueNode]
             rw [← gamma, ← gamma, ← gamma, ha.1, hp.1, hi.1, hck], ?_⟩
  rw [hsc]
  simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_pool_append ha.2 (listCovers_pool_append hp.2 hi.2)

end PoolCovers

private theorem literalToBytes_memo_short {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {ba : ByteArray} (hsz : ba.size < 8)
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' i S g (DY.Literal.literalToBytes ba)).memo) :
    assumedInjective x.1 = false ∧ x.2.2.length < 8 := by
  rw [gamma'_literalToBytes] at hx
  simp only [node, List.flatMap_nil, List.mem_singleton] at hx
  subst hx
  refine ⟨Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_lit_eq ba, ?_⟩
  dsimp only
  unfold ofByteArray
  simp
  exact hsz

private theorem mem_slowNat_short {i : ExternInterpretation} {S : Sem} {g : Ghost} :
    ∀ (n : Nat) {t : DY.Bytes},
      t ∈ (Comparse.NonExtensibleMessageFormat.slowNat.serialize n : List DY.Bytes) →
      ∀ {x : DY.Bytes × DY.Bytes × HwBytes},
        x ∈ (gamma' i S g t).memo → assumedInjective x.1 = false ∧ x.2.2.length < 8
  | 0, t, ht, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero] at ht
    obtain ⟨ba, hsz, hser⟩ :=
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton false
    rw [hser, List.mem_singleton] at ht; subst ht
    exact literalToBytes_memo_short (by omega) hx
  | n + 1, t, ht, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ] at ht
    rcases List.mem_append.mp ht with h1 | h2
    · obtain ⟨ba, hsz, hser⟩ :=
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton true
      rw [hser, List.mem_singleton] at h1; subst h1
      exact literalToBytes_memo_short (by omega) hx
    · exact mem_slowNat_short n h2 hx

private theorem mem_participant_slowString_short {i : ExternInterpretation} {S : Sem} {g : Ghost}
    {part : String} (hpart : part = "alice" ∨ part = "bob")
    {t : DY.Bytes}
    (ht : t ∈ (Comparse.NonExtensibleMessageFormat.slowString.serialize part : List DY.Bytes))
    {x : DY.Bytes × DY.Bytes × HwBytes} (hx : x ∈ (gamma' i S g t).memo) :
    assumedInjective x.1 = false ∧ x.2.2.length < 8 := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowString_serialize_eq] at ht
  rcases List.mem_append.mp ht with h1 | h2
  · exact mem_slowNat_short _ h1 hx
  · rw [List.mem_singleton] at h2; subst h2
    rcases hpart with rfl | rfl
    · exact literalToBytes_memo_short
        (by rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.alice_utf8_sizes.2]; decide) hx
    · exact literalToBytes_memo_short
        (by rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bob_utf8_sizes.2]; decide) hx

private theorem concatPrefixes_memo_short {i : ExternInterpretation} {S : Sem} {g : Ghost} :
    ∀ (ps : List DY.Bytes) (s : DY.Bytes),
      (∀ t ∈ s :: ps, ∀ x ∈ (gamma' i S g t).memo, assumedInjective x.1 = false ∧ x.2.2.length < 8) →
      (gamma i S g (Comparse.concatPrefixes ps s)).length < 8 →
      ∀ x ∈ (gamma' i S g (Comparse.concatPrefixes ps s)).memo,
        assumedInjective x.1 = false ∧ x.2.2.length < 8
  | [], s, hs, _, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil] at hx
    exact hs s List.mem_cons_self x hx
  | p :: ps, s, hs, hlen, x, hx => by
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons] at hlen hx
    have hlen' : (gamma i S g (Comparse.concatPrefixes ps s)).length < 8 := by
      rw [CompExcuse.gamma_concat, List.length_append] at hlen; omega
    rw [gamma'_concat] at hx
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hxp | hxrest
    · refine ⟨Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_concat_eq _ _, ?_⟩
      show ((gamma' i S g p).bytes ++ (gamma' i S g (Comparse.concatPrefixes ps s)).bytes).length < 8
      rw [← gamma, ← gamma, ← CompExcuse.gamma_concat]
      exact hlen
    · exact hs p (List.mem_cons_of_mem _ List.mem_cons_self) x hxp
    · exact concatPrefixes_memo_short ps s
        (fun t ht => by
          rcases List.mem_cons.mp ht with hts | ht'
          · rw [hts]; exact hs s List.mem_cons_self
          · exact hs t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht')))
        hlen' x hxrest

private theorem recvTailTerm_one_memo {i : ExternInterpretation} {S : Sem} {g : Ghost}
    (c₀ : DY.Libsignal.TripleRatchet.RecvChain) (hidx : c₀.index = 0) (hridx : c₀.rIdx = 1) :
    (gamma i S g (recvTailTerm c₀)).length = 6 ∧
    ∀ x ∈ (gamma' i S g (recvTailTerm c₀)).memo,
      assumedInjective x.1 = false ∧ x.2.2.length < 8 := by
  unfold recvTailTerm
  rw [hidx, hridx,
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_succ,
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.slowNat_serialize_zero]
  obtain ⟨b4, hb4, hu32⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton (0 : UInt32)
  obtain ⟨bT, hbT, hboolT⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton true
  obtain ⟨bF, hbF, hboolF⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton false
  rw [hu32, hboolT, hboolF]
  have hemp : (Comparse.BytesLike.empty : DY.Bytes) = DY.Literal.literalToBytes .empty := rfl
  rw [hemp]
  have hps_eq : ([DY.Literal.literalToBytes b4] ++ ([DY.Literal.literalToBytes bT] ++ [DY.Literal.literalToBytes bF]) : List DY.Bytes) =
      [DY.Literal.literalToBytes b4, DY.Literal.literalToBytes bT, DY.Literal.literalToBytes bF] := rfl
  rw [hps_eq]
  have hlen_lit : ∀ ba : ByteArray,
      (gamma i S g (DY.Literal.literalToBytes ba)).length = ba.size := by
    intro ba
    unfold gamma; rw [gamma'_literalToBytes]; dsimp only [node]
    unfold ofByteArray; simp
  have hlen_tot :
      (gamma i S g (Comparse.concatPrefixes
        [DY.Literal.literalToBytes b4, DY.Literal.literalToBytes bT, DY.Literal.literalToBytes bF]
        (DY.Literal.literalToBytes ByteArray.empty))).length = 6 := by
    rw [CompExcuse.gamma_concatPrefixes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      hlen_lit, hb4, hbT, hbF]
    rfl
  refine ⟨hlen_tot, concatPrefixes_memo_short _ _ (fun t ht x hx => ?_) (by rw [hlen_tot]; decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact literalToBytes_memo_short (by decide) hx
  · exact literalToBytes_memo_short (by omega) hx
  · exact literalToBytes_memo_short (by omega) hx
  · exact literalToBytes_memo_short (by omega) hx

private theorem pqxdhState_serialize_memo {i : ExternInterpretation} {S : Sem} {g : Ghost}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
    (hpart : ls.participant = "alice" ∨ ls.participant = "bob")
    {x : DY.Bytes × DY.Bytes × HwBytes}
    (hx : x ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo) :
    x ∈ (gamma' i S g ls.state.sk).memo ∨
    (assumedInjective x.1 = false ∧ x.2.2.length < 8) ∨
    (assumedInjective x.1 = false ∧
     (gamma i S g ls.state.sk).length < x.2.2.length ∧
     gamma i S g ls.state.sk <:+ x.2.2) := by
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge ls] at hx
  obtain ⟨ba2, hsz2, hser2⟩ :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton
      ls.state.kind.toBits.2
  rw [hser2, ← List.append_assoc,
      ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_append_eq] at hx
  simp only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons,
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil] at hx
  set tail₁ := DY.Concat.concat (DY.Literal.literalToBytes ba2) ls.state.sk
  have hba2_len : (gamma i S g (DY.Literal.literalToBytes ba2)).length = 1 := by
    unfold gamma; rw [gamma'_literalToBytes]; dsimp only [node]
    unfold ofByteArray; simp [hsz2]
  have htail_len : (gamma i S g ls.state.sk).length < (gamma i S g tail₁).length := by
    dsimp only [tail₁]; rw [gamma_concat, List.length_append, hba2_len]; omega
  have htail_suf : gamma i S g ls.state.sk <:+ gamma i S g tail₁ := by
    dsimp only [tail₁]; rw [gamma_concat]; exact List.suffix_append _ _
  have haux : ∀ (ps : List DY.Bytes),
      (∀ p ∈ ps, ∀ y ∈ (gamma' i S g p).memo, assumedInjective y.1 = false ∧ y.2.2.length < 8) →
      gamma i S g tail₁ <:+ (gamma' i S g (Comparse.concatPrefixes ps tail₁)).bytes ∧
      ∀ y ∈ (gamma' i S g (Comparse.concatPrefixes ps tail₁)).memo,
        y ∈ (gamma' i S g tail₁).memo ∨
        (assumedInjective y.1 = false ∧ y.2.2.length < 8) ∨
        (assumedInjective y.1 = false ∧ gamma i S g tail₁ <:+ y.2.2) := by
    intro ps hps
    induction ps with
    | nil =>
      simp only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_nil]
      exact ⟨List.suffix_rfl, fun y hy => Or.inl hy⟩
    | cons p ps ih =>
      obtain ⟨ihSuf, ihMem⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      simp only [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.concatPrefixes_cons]
      rw [gamma'_concat]
      simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hsuf' : gamma i S g tail₁ <:+
          (gamma' i S g p).bytes ++ (gamma' i S g (Comparse.concatPrefixes ps tail₁)).bytes :=
        ihSuf.trans (List.suffix_append _ _)
      refine ⟨hsuf', fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (Or.inr
          ⟨Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_concat_eq _ _, hsuf'⟩)
      · rcases List.mem_append.mp hy' with hyp | hyps
        · exact Or.inr (Or.inl (hps p List.mem_cons_self y hyp))
        · exact ihMem y hyps
  have hps₁ : ∀ p ∈ (Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 : List DY.Bytes),
      ∀ y ∈ (gamma' i S g p).memo, assumedInjective y.1 = false ∧ y.2.2.length < 8 := by
    intro p hp y hy
    rcases List.mem_append.mp hp with hs | hb1
    · exact mem_participant_slowString_short hpart hs hy
    · obtain ⟨ba1, hsz1, hser1⟩ :=
        Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton
          ls.state.kind.toBits.1
      rw [hser1, List.mem_singleton] at hb1; subst hb1
      exact literalToBytes_memo_short (by omega) hy
  rcases (haux _ hps₁).2 x hx with hxt | hshort | ⟨hai, hsuf⟩
  · dsimp only [tail₁] at hxt
    rw [gamma'_concat] at hxt
    simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.mem_append] at hxt
    rcases hxt with rfl | hxba2 | hxsk
    · refine Or.inr (Or.inr
        ⟨Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.ai_concat_eq _ _, ?_, ?_⟩)
      · show (gamma i S g ls.state.sk).length <
          ((gamma' i S g (DY.Literal.literalToBytes ba2)).bytes ++
            (gamma' i S g ls.state.sk).bytes).length
        rw [List.length_append, ← gamma, ← gamma, hba2_len]; omega
      · show gamma i S g ls.state.sk <:+
          (gamma' i S g (DY.Literal.literalToBytes ba2)).bytes ++ (gamma' i S g ls.state.sk).bytes
        exact List.suffix_append _ _
    · exact Or.inr (Or.inl (literalToBytes_memo_short (by omega) hxba2))
    · exact Or.inl hxsk
  · exact Or.inr (Or.inl hshort)
  · exact Or.inr (Or.inr ⟨hai, Nat.lt_of_lt_of_le htail_len hsuf.length_le, htail_suf.trans hsuf⟩)

private theorem ofByteArray_toUTF8_eq_textBytesFast (s : String) :
    ofByteArray s.toUTF8 = Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.textBytesFast s := by
  have hs : String.ofList s.toList = s := by simp
  conv_lhs => rw [← hs]
  unfold ofByteArray Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard.textBytesFast
  simp only [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode,
    List.data_toByteArray, List.toList_toArray]
  congr 1
  funext b
  rw [← UInt8.toNat_toBitVec, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ofByteArray_pqLbl :
    ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8 = pqLblLit :=
  ofByteArray_toUTF8_eq_textBytesFast _

private theorem ofByteArray_wrLbl :
    ofByteArray "WhisperRatchet".toUTF8 = wrLblLit :=
  ofByteArray_toUTF8_eq_textBytesFast _

private theorem ofByteArray_wmLbl :
    ofByteArray "WhisperMessageKeys".toUTF8 = wmLblLit :=
  ofByteArray_toUTF8_eq_textBytesFast _

private theorem killCand_of_noCandCollisionHsBool {pool : List CandEntry}
    (hok : noCandCollisionHsBool pool [] [] = true)
    {pts : List DY.Bytes} {shapeFn : Nat → DY.Bytes} {known : DY.Bytes → Prop}
    {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes} {c₁ c₂ : CandEntry}
    (hc₁_mem : c₁ ∈ pool) (hc₁_cov : EntryCovered pts shapeFn c₁ x₁)
    (hc₂_mem : c₂ ∈ pool) (hc₂_cov : EntryCovered pts shapeFn c₂ x₂)
    (hcol : x₁.2.1 ≠ x₂.2.1 ∧
      (assumedInjective x₁.1 = true ∨ assumedInjective x₂.1 = true) ∧
      (x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧ ¬ known x₂.1) ∧
      (x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧ ¬ known x₁.1) ∧
      x₁.2.2 = x₂.2.2) : False := by
  unfold noCandCollisionHsBool at hok
  rw [withForcedList_eq, List.reverse_nil, List.nil_append, List.nil_append,
      withForcedList_eq, List.reverse_nil, List.nil_append,
      forceTrieOnce_eq] at hok
  obtain ⟨_, hallPairs⟩ := Bool.and_eq_true _ _ |>.mp hok
  by_cases hb_eq : c₁.bytes = c₂.bytes
  · have hkey : firstTwoBytesKey c₁.bytes = firstTwoBytesKey c₂.bytes := by rw [hb_eq]
    have hbuck : c₂ ∈ trieBucket
        (pool.foldl (fun mt m => trieInsert mt (firstTwoBytesKey m.bytes) m) (emptyTrie 8))
        (firstTwoBytesKey c₁.bytes) := by
      rw [hkey]
      exact foldl_memoTrie_mem (fun m => firstTwoBytesKey m.bytes) pool (emptyTrie 8) c₂
        (Or.inl hc₂_mem)
    have hsafe := List.all_eq_true.mp (List.all_eq_true.mp hallPairs c₁ hc₁_mem) c₂ hbuck
    exact NoCollision.candPairSafe_sound hc₁_cov hc₂_cov hsafe hcol
  · exact hb_eq (hc₁_cov.1.trans (hcol.2.2.2.2.trans hc₂_cov.1.symm))

private theorem not_bobStartCollision_xIr_real {i : ExternInterpretation}
    {blk₁ : List MachineEvent}
    (hcs : Cli.CoinSplit [.pt CompRX0SS38.ptB, .rng CompRX0SS38.cB, .send CompRPlantWire.sentWireBytes] blk₁)
    {r : Records} {S : Sem} {g : Ghost} {p : PreKeyFields}
    (hfits : CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup (i, realCliHooks) r)
    (hSpqr : DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch S)
    (hp : parsePreKeyWire msg38_ir = some p)
    (pre mid post : List Move) (hb : DY.Libsignal.PQXDH.BundleHandles) (shown cl e c' : Nat) :
    let tr₁ := (runMoves pre (setupTrace r)).1
    let o := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
    let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    let ms := pre ++ m₀ :: mid ++ .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post
    let ms' := pre ++ m₀ :: mid ++ .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (tr₁.length + 3, tr₁.length + 4)) :: post
    Compat i r S g → ModelRun r ms →
    List.Forall₂ (EventMatchesEntry i r S g)
      ((.recv CompRX0SS38.bunBytes :: .rng CompRX0SS38.b0Bytes :: CompRX0SS38.rsT) ++ blk₁) (runVis r ms) →
    MovesFrom InvisibleNoEffect (setupTrace r) pre →
    MovesFrom InvisibleNoEffect (m₀.next tr₁) mid →
    MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂) post →
    m₀.next tr₁ = CompPrefixInvBundle.aliceStartTrOfOut tr₁ r.alice r.bob o →
    ¬ BobStartCollision i r S g ms' p (xIr r tr₁ tr₂ cl) := by
  intro tr₁ o m₀ tr₂ ms ms' hc hmr hvis hpre hmid hpost hm₀
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hNe : r.alice ≠ r.bob := hwf.1
  have hEc : ExternContractsHoldCli i := hfits.1.2.1
  have hReal : RealPrimsMatch i := hfits.1.2.2
  have hSpqrSem : RealSpqrSemantics S := realSpqrSemantics_of_match hSpqr
  obtain ⟨q₀, hq₀, hcan₀⟩ := CompRPlantWire.sentWireBytes_innerWireCanonical.1
  obtain ⟨_, _, _, _, hopk_p, hidx_p⟩ := wirePairIr_spec hq₀ hp
  -- 1. Refute `KyberMismatchOn` on `xIr`:
  obtain ⟨hvis₀, hm₁⟩ := CompC3RestPre38HB.split38_forall2_vis_inv_split hNe rfl hpre hmid hpost hm₀
    CompRX0SS38.rsT_len CompC3RestPre38HB.rsT_kind' hvis
  obtain ⟨hb0_s, hcoins, hdhs_s⟩ := CompRX0NBSC38Wire.aliceVis_dhs_coin CompRX0SS38.rsT_len
    rsT_drop32_eq_dhsALit hvis₀
  have hb0 : gamma i S g (randTerm tr₁.length 32) = ekALit :=
    (CompRX0NBSC38Wire.single_eq_inv hb0_s).trans b0Bytes_eq_ekALit
  have he0 : gamma i S g (randTerm (tr₁.length + 1) 32) = compKyberE0 :=
    (CompRX0Gamma.gamma_of_kyberCoins hcoins).trans CompRX0SS38.rsT_coinHeads_eq
  have hdhs : gamma i S g (randTerm (tr₁.length + 2) 32) = dhsALit :=
    CompRX0NBSC38Wire.single_eq_inv hdhs_s
  have hpk_opaque : r.opaqueBytes r.pqpkPubTerm = compKyberPk :=
    hfits.1.1.2.2.2.2.2.2.2.2.2.2.1.trans setup_kyberPk_eq
  have hsk_drop : r.kyberSecB.drop 1 = compKyberSk :=
    congrArg (List.drop 1) hfits.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1 |>.trans setup_kyberSec_drop1_eq
  have hnkm : ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn i r S g p (xIr r tr₁ tr₂ cl) :=
    not_kyberMismatchOn_compKyberRow0 hReal rfl hpk_opaque hsk_drop he0
  -- 2. Refute `BobOwnKeyMacGuess` on `xIr`:
  have hek_key : DY.X25519.x25519Key (xIr r tr₁ tr₂ cl).ek =
      (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none).ek :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq (randTerm tr₁.length 32)
  have hkeys : bobKeys r p (xIr r tr₁ tr₂ cl) =
      some (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none).keys :=
    CompRNoBSC.bobKeys_x0_eq_some hNe hopk_p hek_key rfl
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post := by
    rwa [CompC3RestFn38HB.encrypt_next_wrap_eq r.alice (tr₁.length + 8) cl (tr₂.length + 2)
      (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4)) tr₂] at hpost
  have henc_step := CompRVariantFree38.encrypt_next_split38_eq (cl := cl)
    (some (tr₁.length + 3, tr₁.length + 4)) hm₀ hmid rfl
  have hsalts := CompRNoBSC.honestSalts_split_eq rfl rfl hpre hmid hpost' henc_step
  have hsalt_mem : DY.Spqr.spqrChainKey
      (CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
        (setupPublic r 4) (setupPublic r 6) none).keys.pqr
      DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ∈ honestSalts r ms' :=
    CompRNoBSC.spqrChainKey_mem_honestSalts_of_split rfl rfl hpre hmid hpost' henc_step
  have hnbomg : ¬ CompExcuse.BobOwnKeyMacGuess i r S g
      (fun u => u.AttackerKnows (runTraceMoves r ms')) ms' p (xIr r tr₁ tr₂ cl) :=
    CompRNoBSC.not_bobOwnKeyMacGuess_x0 hkeys (Or.inr (by unfold spqrIdx; rw [hidx_p])) hsalt_mem
  -- 3. Refute `MemoCollisionOn` on `xIr`:
  refine CompExcuse.not_bobStartCollision_of_parts hnkm ?_ hnbomg
  -- Unpack ground certificates (`certs_a_ok`, `certs_b_ok`, `certs_c_ok`):
  obtain ⟨hpub_ikA, hpub_ikB, hpub_spk, hpub_ekA, hpub_dhsA,
    hdh1_eq, hdh2_eq, hdh3_eq, hdhRat_eq,
    hh_pqPrk, hh_rk0, hh_ck0, hh_pqr, hh_ccPrk, hh_stRk, hh_stCks, hh_nextCks, hh_seed⟩ :=
    unpack_certs_a
  obtain ⟨hck_spqrSalt, hh_aPrk, hh_aCk, hh_aMk, hh_aIv, hh_zPrk, hh_zCk, hh_zMk, hh_zIv⟩ :=
    unpack_certs_b
  obtain ⟨hh_encMacFull, hh_zMacFull, hwire_cert, hcandOk,
    hpqr_len32, haCk_len32, haIv_ge16, hcoinsB_len64, hck0_len32, hlenCkOk⟩ :=
    unpack_certs_c
  -- Pin setup secrets, `ptB`, and inner ciphertext/wire bytes:
  have h0 : gamma i S g (randTerm 0 32) = ikALit := by
    rw [gamma_randTerm_nz i S g (by decide),
      hc.1 (0, 32) (CompPrefixInvFresh.mem_setupRandomsAt_32 hNe (.inl (.inl rfl)))]
    have hs := hfits.1.1.2.2.2.2.2.2.1.trans setup_aliceId_eq
    rw [secretBytes, Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hs
    cases r.withOpk <;> simpa using hs
  have h5 : gamma i S g (randTerm 5 32) = ikBLit := by
    rw [gamma_randTerm_nz i S g (by decide),
      hc.1 (5, 32) (CompPrefixInvFresh.mem_setupRandomsAt_32 hNe (.inl (.inr (.inl rfl))))]
    have hs := hfits.1.1.2.2.2.2.2.2.2.1.trans setup_bobId_eq
    rw [secretBytes, Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hs
    cases r.withOpk <;> simpa using hs
  have h10 : gamma i S g (randTerm 10 32) = spkLit := by
    rw [gamma_randTerm_nz i S g (by decide),
      hc.1 (10, 32) (CompPrefixInvFresh.mem_setupRandomsAt_32 hNe (.inl (.inr (.inr rfl))))]
    have hs := hfits.1.1.2.2.2.2.2.2.2.2.1.trans setup_spk_eq
    rw [secretBytes, Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hs
    cases r.withOpk <;> simpa using hs
  have h16 : gamma i S g (randTerm 16 64) = fillFresh 16 64 := by
    rw [gamma_randTerm_nz i S g (by decide),
      hc.1 (16, 64) (CompPrefixInvFresh.mem_setupRandomsAt_64 r hNe (by simp))]
    have hs := hfits.2.1.2.1
    rw [secretBytes, Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r hNe] at hs
    cases r.withOpk <;> simpa using hs
  have hpqpk_γ : gamma i S g (DY.PQKem.kemPk (randTerm 16 64)) = compKyberPk := by
    rw [← CompSetupSecrecy.setupPublic_6 hNe]
    exact (hc.2.1 r.pqpkPubTerm (by simp)).trans hpk_opaque
  obtain ⟨hpt_s, ⟨n, hn_le, hcl_iff, hc_eq, _⟩, _⟩ :=
    CliCoinSplit.encVis_of_coinSplit_send hcs hm₁
  have hpt : gamma i S g (randTerm tr₂.length 32) = ptBLit :=
    (CompRX0NBSC38Wire.single_eq_inv hpt_s.2).trans ptB_eq_ptBLit
  let o' := CompPrefixInvAlice.iniAliceOut tr₁ (setupSecret r 0) (setupPublic r 2)
    (setupPublic r 4) (setupPublic r 6) none
  let stA := CompPrefixInvAlice.iniAliceStartState tr₁ r.bob o'
  let pq := tr₂.length + 2
  have hsm_enc := CliCoinSplit.sendMatches_of_encVis_split hcs
    (CompPrefixInvEnc.lastSent_encNextTr _ _ _ _ _ _) hm₁
  obtain ⟨_, _, _, _, _, hmsg₀⟩ :=
    CompRX0Mem.sendMatches_append_inv hsm_enc CompRX0SS38.sentWireBytes_len hq₀
  have hfi₀ := CompRFaithfulInner.faithfulInner_of_gamma_encOut_generic i S g tr₂ stA cl pq q₀
    rfl rfl hmsg₀.symm hcan₀
  obtain ⟨m_enc, hp_enc, hwire₀, _, _, hct₀, _, hpq₀, _, _⟩ := hfi₀
  change DY.Libsignal.TripleRatchet.parseTrSignalMsg (Census443Defs.encOut tr₂ stA cl pq) = some m_enc at hp_enc
  rw [CompRFaithfulInner.parseTrSignalMsg_encOut] at hp_enc
  injection hp_enc with hm_enc_eq; subst hm_enc_eq
  have hq₀' : parsePreKeyWire CompRPlantWire.sentWireFast = some q₀ := by
    rwa [CompRPlantWire.sentWireBytes_eq] at hq₀
  rw [hq₀'] at hwire_cert
  rcases Bool.and_eq_true _ _ |>.mp hwire_cert with ⟨hw_pref, hw_ct⟩
  have hwire_γ : gamma i S g (CompPrefixInvEnc.encWire tr₂ stA cl pq) = wirePrefixLit :=
    hwire₀.trans (beq_iff_eq.mp hw_pref)
  -- Define `shapeFn` mapping tags `1..42` directly to `.shape` of each symbolic node:
  let ikmSym := DY.Libsignal.PQXDH.pqxdhIkm
    (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))
    (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))
    (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))
    none
    (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2
  let pqPrkSym := DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt ikmSym
  let rk0Sym := (DY.Libsignal.PQXDH.pqxdhKdf ikmSym).rk
  let ck0Sym := (DY.Libsignal.PQXDH.pqxdhKdf ikmSym).ck
  let pqrSym := (DY.Libsignal.PQXDH.pqxdhKdf ikmSym).pqr
  let dhRatSym := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32))
    (randTerm (tr₁.length + 2) 32)
  let ccPrkSym := DY.Libsignal.TripleRatchet.hmac rk0Sym dhRatSym
  let stRkSym := (DY.Libsignal.TripleRatchet.createChain rk0Sym
    (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)).1
  let stCksSym := (DY.Libsignal.TripleRatchet.createChain rk0Sym
    (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm (tr₁.length + 2) 32)).2
  let nextCksSym := (DY.Libsignal.TripleRatchet.kdfCk stCksSym).1
  let seedSym := (DY.Libsignal.TripleRatchet.kdfCk stCksSym).2
  let spqrSaltSym := DY.Spqr.spqrChainKey pqrSym DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1)
  let akeysSym := DY.Libsignal.TripleRatchet.trMsgKeys spqrSaltSym seedSym
  let zkeysSym := DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey seedSym
  let shapeFn : Nat → DY.Bytes := fun tag =>
    match tag with
    | 1 => randTerm 0 32
    | 2 => randTerm 5 32
    | 3 => randTerm 10 32
    | 4 => randTerm 16 64
    | 5 => randTerm tr₁.length 32
    | 6 => randTerm (tr₁.length + 1) 32
    | 7 => randTerm (tr₁.length + 2) 32
    | 8 => randTerm tr₂.length 32
    | 9 => randTerm (tr₂.length + 1) cl
    | 10 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 0 32))).shape
    | 11 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 5 32))).shape
    | 12 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm 10 32))).shape
    | 13 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm tr₁.length 32))).shape
    | 14 => (gamma' i S g (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32))).shape
    | 15 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).1).shape
    | 16 => (gamma' i S g (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).2).shape
    | 17 => (gamma' i S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 0 32))).shape
    | 18 => (gamma' i S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₁.length 32))).shape
    | 19 => (gamma' i S g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm tr₁.length 32))).shape
    | 20 => (gamma' i S g dhRatSym).shape
    | 21 => (gamma' i S g pqPrkSym).shape
    | 22 => (gamma' i S g rk0Sym).shape
    | 23 => (gamma' i S g ck0Sym).shape
    | 24 => (gamma' i S g pqrSym).shape
    | 25 => (gamma' i S g ccPrkSym).shape
    | 26 => (gamma' i S g stRkSym).shape
    | 27 => (gamma' i S g stCksSym).shape
    | 28 => (gamma' i S g nextCksSym).shape
    | 29 => (gamma' i S g seedSym).shape
    | 30 => (gamma' i S g (DY.Libsignal.TripleRatchet.hmac spqrSaltSym seedSym)).shape
    | 31 => (gamma' i S g akeysSym.cipherKey).shape
    | 32 => (gamma' i S g akeysSym.macKey).shape
    | 33 => (gamma' i S g akeysSym.iv).shape
    | 34 => (gamma' i S g (DY.Libsignal.TripleRatchet.hmac DY.Spqr.zeroKey seedSym)).shape
    | 35 => (gamma' i S g zkeysSym.cipherKey).shape
    | 36 => (gamma' i S g zkeysSym.macKey).shape
    | 37 => (gamma' i S g zkeysSym.iv).shape
    | 38 => (gamma' i S g (DY.SymEnc.symEnc akeysSym.cipherKey akeysSym.iv (randTerm tr₂.length 32))).shape
    | 39 => (gamma' i S g (CompPrefixInvEnc.encMac tr₂ stA cl pq)).shape
    | 40 => (gamma' i S g (DY.Libsignal.TripleRatchet.hmac akeysSym.macKey
              (DY.Concat.concat stA.myIk (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq))))).shape
    | 41 => (gamma' i S g (DY.Libsignal.TripleRatchet.computeMac zkeysSym.macKey
              stA.myIk stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq))).shape
    | 42 => (gamma' i S g (DY.Libsignal.TripleRatchet.hmac zkeysSym.macKey
              (DY.Concat.concat stA.myIk (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq))))).shape
    | _ => DY.Literal.literalToBytes .empty
  let pts : List DY.Bytes := [randTerm tr₂.length 32]
  -- Build `CoversIn` into `irPoolLits` for PQXDH handshake nodes:
  have hc_ikA := coversIn_rand (by decide) h0 (pool_mem_at 0)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_ikB := coversIn_rand (by decide) h5 (pool_mem_at 1)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_spk := coversIn_rand (by decide) h10 (pool_mem_at 2)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_pqSk := coversIn_rand (by decide) h16 (pool_mem_at 3)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_ekA := coversIn_rand (by decide) hb0 (pool_mem_at 4)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_ent0 := coversIn_rand (by decide) he0 (pool_mem_at 5)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_dhsA := coversIn_rand (by decide) hdhs (pool_mem_at 6)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  have hc_ptB := coversIn_rand (by decide) hpt (pool_mem_at 7)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun _ => List.mem_singleton_self _)
  have hc_pkIkA := coversIn_dhPk hReal hc_ikA (compSecretOfIdx_length ⟨0, by decide⟩)
    hpub_ikA (pool_mem_at 9) (fun _ => rfl)
  have hc_pkIkB := coversIn_dhPk hReal hc_ikB (compSecretOfIdx_length ⟨4, by decide⟩)
    hpub_ikB (pool_mem_at 10) (fun _ => rfl)
  have hc_pkSpk := coversIn_dhPk hReal hc_spk (compSecretOfIdx_length ⟨3, by decide⟩)
    hpub_spk (pool_mem_at 11) (fun _ => rfl)
  have hc_pkEkA := coversIn_dhPk hReal hc_ekA ekALit_len32
    hpub_ekA (pool_mem_at 12) (fun _ => rfl)
  have hc_pkDhsA := coversIn_dhPk hReal hc_dhsA dhsALit_len32
    hpub_dhsA (pool_mem_at 13) (fun _ => rfl)
  have hc_kemPk := coversIn_kemPk hpqpk_γ hc_pqSk
  have hc_kemCt := coversIn_kemEncapFst_row0 hReal hc_kemPk hc_ent0 (pool_mem_at 14) (fun _ => rfl)
  have hc_kemSs := coversIn_kemEncapSnd_row0 hReal hc_kemPk hc_ent0 (pool_mem_at 15) (fun _ => rfl)
  have hc_dh1 := coversIn_agree hEc hReal hc_ikA hc_spk hc_pkIkA hc_pkSpk
    (compSecretOfIdx_length ⟨0, by decide⟩) (compSecretOfIdx_length ⟨3, by decide⟩)
    hpub_spk hdh1_eq (pool_mem_at 16) (fun _ => rfl)
  have hc_dh2 := coversIn_agree hEc hReal hc_ekA hc_ikB hc_pkEkA hc_pkIkB
    ekALit_len32 (compSecretOfIdx_length ⟨4, by decide⟩)
    hpub_ikB hdh2_eq (pool_mem_at 17) (fun _ => rfl)
  have hc_dh3 := coversIn_agree hEc hReal hc_ekA hc_spk hc_pkEkA hc_pkSpk
    ekALit_len32 (compSecretOfIdx_length ⟨3, by decide⟩)
    hpub_spk hdh3_eq (pool_mem_at 18) (fun _ => rfl)
  have hc_ff32 : CoversIn i S g pts shapeFn irPoolLits DY.Libsignal.PQXDH.discontinuity ff32Lit :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 42)
  have hc_z32 : CoversIn i S g pts shapeFn irPoolLits DY.Libsignal.TripleRatchet.zeroSalt z32Lit :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 43)
  have hc_pqLbl : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.lit "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024") pqLblLit :=
    coversIn_litBytes ofByteArray_pqLbl (pool_mem_at 44)
  have hc_wrLbl : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") wrLblLit :=
    coversIn_litBytes ofByteArray_wrLbl (pool_mem_at 45)
  have hc_wmLbl : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") wmLblLit :=
    coversIn_litBytes ofByteArray_wmLbl (pool_mem_at 46)
  have hc_b0 : CoversIn i S g pts shapeFn irPoolLits DY.Libsignal.TripleRatchet.spqrA2B [0#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 47)
  have hc_b1 : CoversIn i S g pts shapeFn irPoolLits (DY.Libsignal.TripleRatchet.litByte 1) [1#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 48)
  have hc_b2 : CoversIn i S g pts shapeFn irPoolLits (DY.Libsignal.TripleRatchet.litByte 2) [2#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 49)
  have hc_b3 : CoversIn i S g pts shapeFn irPoolLits (DY.Libsignal.TripleRatchet.litByte 3) [3#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 50)
  have hc_b5 : CoversIn i S g pts shapeFn irPoolLits (DY.Libsignal.TripleRatchet.litByte 5) [5#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 51)
  have hc_spqrIdx1 : CoversIn i S g pts shapeFn irPoolLits (DY.Spqr.spqrIdx 1) [1#8, 0#8, 0#8, 0#8] :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 52)
  have hc_ikm : CoversIn i S g pts shapeFn irPoolLits ikmSym
      (ff32Lit ++ (dh1Lit ++ (dh2Lit ++ (dh3Lit ++ compKyberSs0)))) :=
    coversIn_concat hc_ff32
      (coversIn_concat hc_dh1
        (coversIn_concat hc_dh2
          (coversIn_concat hc_dh3 hc_kemSs (pool_mem_at 54))
          (pool_mem_at 55))
        (pool_mem_at 56))
      (pool_mem_at 57)
  have hc_pqPrk : CoversIn i S g pts shapeFn irPoolLits pqPrkSym pqPrkLit :=
    coversIn_kdf hReal hc_z32 hc_ikm hh_pqPrk (pool_mem_at 20) (fun _ => rfl)
  have hc_rk0 : CoversIn i S g pts shapeFn irPoolLits rk0Sym rk0Lit :=
    coversIn_kdf hReal hc_pqPrk (coversIn_concat hc_pqLbl hc_b1 (pool_mem_at 58))
      hh_rk0 (pool_mem_at 21) (fun _ => rfl)
  have hc_ck0 : CoversIn i S g pts shapeFn irPoolLits ck0Sym ck0Lit :=
    coversIn_kdf hReal hc_pqPrk
      (coversIn_concat hc_rk0 (coversIn_concat hc_pqLbl hc_b2 (pool_mem_at 59)) (pool_mem_at 60))
      hh_ck0 (pool_mem_at 22) (fun _ => rfl)
  have hc_pqr : CoversIn i S g pts shapeFn irPoolLits pqrSym pqrLit :=
    coversIn_kdf hReal hc_pqPrk
      (coversIn_concat hc_ck0 (coversIn_concat hc_pqLbl hc_b3 (pool_mem_at 61)) (pool_mem_at 62))
      hh_pqr (pool_mem_at 23) (fun _ => rfl)
  have ho_keys_eq : o'.keys = DY.Libsignal.PQXDH.pqxdhKdf ikmSym := by
    dsimp only [o', CompPrefixInvAlice.iniAliceOut]
    rw [CompSetupSecrecy.setupSecret_0 hNe, CompSetupSecrecy.setupPublic_2 hNe,
      CompSetupSecrecy.setupPublic_4 hNe, CompSetupSecrecy.setupPublic_6 hNe]
    rfl
  have hstA_spqr_eq : stA.spqr = DY.Spqr.spqrInit pqrSym DY.Libsignal.TripleRatchet.spqrA2B := by
    change DY.Spqr.spqrInit o'.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B = _
    rw [ho_keys_eq]
  -- Prove `n = 64` (`cl ≠ 0`, `cB.take n = coinsBLit`) algebraically via `realSpqrSendMsg_init_a2b_of_lt64`:
  have hn64 : n = 64 := by
    by_contra hne64
    have hcB_len64 : CompRX0SS38.cB.length = 64 := by
      rw [cB_eq_coinsBLit]; exact hcoinsB_len64
    have hlt64 : n < 64 := by omega
    have htake_lt : (CompRX0SS38.cB.take n).length < 64 :=
      Nat.lt_of_le_of_lt (List.length_take_le _ _) hlt64
    have hpqMsg_nil : gamma i S g (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.2 = [] := by
      rw [gamma_spqrSendMsg_eq, hstA_spqr_eq, gamma_spqrInit_eq,
          hc_pqr.1, hc_b0.1, hSpqrSem.1, hc_eq, hSpqrSem.2.2.2.2.1]
      exact realSpqrSendMsg_init_a2b_of_lt64 hpqr_len32 htake_lt
    exact sentWire_pqRatchet_nonempty hq₀ (hpq₀.symm.trans hpqMsg_nil)
  have hcl_nz : cl ≠ 0 := fun h0 => by rw [hcl_iff.mp h0] at hn64; cases hn64
  have hcB_γ : gamma i S g (randTerm (tr₂.length + 1) cl) = coinsBLit := by
    rw [hc_eq, hn64, cB_eq_coinsBLit]
    exact List.take_of_length_le (Nat.le_of_eq hcoinsB_len64)
  have hc_coinsB := coversIn_rand hcl_nz hcB_γ (pool_mem_at 8)
    (shapeFn := shapeFn) (pts := pts) (fun _ => rfl) (fun h => Bool.noConfusion h)
  -- Complete `CoversIn` / `ListCovers` for Triple Ratchet & Bob trial nodes:
  have hc_dhRat := coversIn_agree hEc hReal hc_dhsA hc_spk hc_pkDhsA hc_pkSpk
    dhsALit_len32 (compSecretOfIdx_length ⟨3, by decide⟩)
    hpub_spk hdhRat_eq (pool_mem_at 19) (fun _ => rfl)
  have hc_ccPrk : CoversIn i S g pts shapeFn irPoolLits ccPrkSym ccPrkLit :=
    coversIn_kdf hReal hc_rk0 hc_dhRat hh_ccPrk (pool_mem_at 24) (fun _ => rfl)
  have hc_stRk : CoversIn i S g pts shapeFn irPoolLits stRkSym stRkLit :=
    coversIn_kdf hReal hc_ccPrk (coversIn_concat hc_wrLbl hc_b1 (pool_mem_at 63))
      hh_stRk (pool_mem_at 25) (fun _ => rfl)
  have hc_stCks : CoversIn i S g pts shapeFn irPoolLits stCksSym stCksLit :=
    coversIn_kdf hReal hc_ccPrk
      (coversIn_concat hc_stRk (coversIn_concat hc_wrLbl hc_b2 (pool_mem_at 64)) (pool_mem_at 65))
      hh_stCks (pool_mem_at 26) (fun _ => rfl)
  have hc_nextCks : CoversIn i S g pts shapeFn irPoolLits nextCksSym nextCksLit :=
    coversIn_kdf hReal hc_stCks hc_b2 hh_nextCks (pool_mem_at 27) (fun _ => rfl)
  have hc_seed : CoversIn i S g pts shapeFn irPoolLits seedSym seedLit :=
    coversIn_kdf hReal hc_stCks hc_b1 hh_seed (pool_mem_at 28) (fun _ => rfl)
  have hl_spqrSt0 := listCovers_spqrInit hc_pqr.2 hc_b0.2
  have hl_spqrSt1 := listCovers_spqrSendState hl_spqrSt0 hc_coinsB.2
  have hl_spqrMsg := listCovers_spqrSendMsg hl_spqrSt0 hc_coinsB.2
  have hc_spqrSalt : CoversIn i S g pts shapeFn irPoolLits spqrSaltSym spqrSaltLit :=
    coversIn_spqrChainKey hSpqrSem hc_pqr hc_b0 hc_spqrIdx1 hck_spqrSalt
  have hc_aPrk : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.hmac spqrSaltSym seedSym) aPrkLit :=
    coversIn_kdf hReal hc_spqrSalt hc_seed hh_aPrk (pool_mem_at 29) (fun _ => rfl)
  have hc_aCk : CoversIn i S g pts shapeFn irPoolLits akeysSym.cipherKey aCkLit :=
    coversIn_kdf hReal hc_aPrk (coversIn_concat hc_wmLbl hc_b1 (pool_mem_at 66))
      hh_aCk (pool_mem_at 30) (fun _ => rfl)
  have hc_aMk : CoversIn i S g pts shapeFn irPoolLits akeysSym.macKey aMkLit :=
    coversIn_kdf hReal hc_aPrk
      (coversIn_concat hc_aCk (coversIn_concat hc_wmLbl hc_b2 (pool_mem_at 67)) (pool_mem_at 68))
      hh_aMk (pool_mem_at 31) (fun _ => rfl)
  have hc_aIv : CoversIn i S g pts shapeFn irPoolLits akeysSym.iv aIvLit :=
    coversIn_kdf hReal hc_aPrk
      (coversIn_concat hc_aMk (coversIn_concat hc_wmLbl hc_b3 (pool_mem_at 69)) (pool_mem_at 70))
      hh_aIv (pool_mem_at 32) (fun _ => rfl)
  have hc_zKey : CoversIn i S g pts shapeFn irPoolLits DY.Spqr.zeroKey z32Lit :=
    coversIn_litBytes (by decide +kernel) (pool_mem_at 43)
  have hc_zPrk : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.hmac DY.Spqr.zeroKey seedSym) zPrkLit :=
    coversIn_kdf hReal hc_zKey hc_seed hh_zPrk (pool_mem_at 33) (fun _ => rfl)
  have hc_zCk : CoversIn i S g pts shapeFn irPoolLits zkeysSym.cipherKey zCkLit :=
    coversIn_kdf hReal hc_zPrk (coversIn_concat hc_wmLbl hc_b1 (pool_mem_at 66))
      hh_zCk (pool_mem_at 34) (fun _ => rfl)
  have hc_zMk : CoversIn i S g pts shapeFn irPoolLits zkeysSym.macKey zMkLit :=
    coversIn_kdf hReal hc_zPrk
      (coversIn_concat hc_zCk (coversIn_concat hc_wmLbl hc_b2 (pool_mem_at 67)) (pool_mem_at 71))
      hh_zMk (pool_mem_at 35) (fun _ => rfl)
  have hc_zIv : CoversIn i S g pts shapeFn irPoolLits zkeysSym.iv zIvLit :=
    coversIn_kdf hReal hc_zPrk
      (coversIn_concat hc_zMk (coversIn_concat hc_wmLbl hc_b3 (pool_mem_at 69)) (pool_mem_at 72))
      hh_zIv (pool_mem_at 36) (fun _ => rfl)
  have hstA_fields :
      stA.myIk = DY.Concat.concat (DY.Libsignal.TripleRatchet.litByte 5)
        (DY.DiffieHellman.dhPk (randTerm 0 32)) ∧
      stA.peerIk = DY.Concat.concat (DY.Libsignal.TripleRatchet.litByte 5)
        (DY.DiffieHellman.dhPk (randTerm 5 32)) ∧
      stA.rk = stRkSym ∧
      stA.dhs = randTerm (tr₁.length + 2) 32 ∧
      stA.cks = stCksSym ∧
      stA.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) rk0Sym := by
    dsimp only [stA, CompPrefixInvAlice.iniAliceStartState, o', CompPrefixInvAlice.iniAliceOut]
    rw [CompSetupSecrecy.setupSecret_0 hNe, CompSetupSecrecy.setupPublic_2 hNe,
      CompSetupSecrecy.setupPublic_4 hNe, CompSetupSecrecy.setupPublic_6 hNe]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hencSalt_eq : CompPrefixInvEnc.encSalt tr₂ stA cl pq = spqrSaltSym := by
    rw [CompRNoBSC.encSalt_iniAliceStartState_eq_spqrChainKey tr₁ tr₂ r.bob o' cl, ho_keys_eq]
  have hencKeys_eq : CompRNoBSC.encMsgKeys tr₂ stA cl pq = akeysSym := by
    unfold CompRNoBSC.encMsgKeys; rw [hencSalt_eq, hstA_fields.2.2.2.2.1]
  have hct_γ_aes :
      gamma i S g (DY.SymEnc.symEnc akeysSym.cipherKey akeysSym.iv (randTerm tr₂.length 32)) =
        aesCtLit := by
    have hct_parsed : (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq).ciphertext =
        DY.SymEnc.symEnc akeysSym.cipherKey akeysSym.iv (randTerm tr₂.length 32) := by
      change DY.SymEnc.symEnc (CompRNoBSC.encMsgKeys tr₂ stA cl pq).cipherKey
        (CompRNoBSC.encMsgKeys tr₂ stA cl pq).iv (randTerm tr₂.length 32) = _
      rw [hencKeys_eq]
    rw [← hct_parsed]
    exact hct₀.trans (beq_iff_eq.mp hw_ct)
  have hc_aesCt := coversIn_symEnc_known hReal hc_aCk hc_aIv hc_ptB haCk_len32 haIv_ge16
    hct_γ_aes (pool_mem_at 37) (fun _ => rfl)
  have hc_encWire : CoversIn i S g pts shapeFn irPoolLits
      (CompPrefixInvEnc.encWire tr₂ stA cl pq) wirePrefixLit := by
    have hew : CompPrefixInvEnc.encWire tr₂ stA cl pq =
        DY.TrWire.trWireMsg 4 (DY.DiffieHellman.dhPk (randTerm (tr₁.length + 2) 32)) 0 0
          (DY.SymEnc.symEnc akeysSym.cipherKey akeysSym.iv (randTerm tr₂.length 32))
          (DY.Spqr.spqrSend (DY.Spqr.spqrInit pqrSym DY.Libsignal.TripleRatchet.spqrA2B)
            (randTerm (tr₂.length + 1) cl)).2.2
          DY.TrWire.canonicalVariation := by
      change DY.TrWire.trWireMsg 4 (DY.DiffieHellman.dhPk stA.dhs) stA.ns stA.pn
        (DY.SymEnc.symEnc (CompRNoBSC.encMsgKeys tr₂ stA cl pq).cipherKey
          (CompRNoBSC.encMsgKeys tr₂ stA cl pq).iv (randTerm tr₂.length 32))
        (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).2.2
        DY.TrWire.canonicalVariation = _
      have hns0 : stA.ns = 0 := rfl
      have hpn0 : stA.pn = 0 := rfl
      rw [hns0, hpn0, hstA_fields.2.2.2.1, hstA_spqr_eq, hencKeys_eq]
    rw [hew]
    exact coversIn_trWireKnown (hew ▸ hwire_γ) hc_pkDhsA.2 hc_aesCt.2 hl_spqrMsg (pool_mem_at 73)
  have hc_myIk : CoversIn i S g pts shapeFn irPoolLits stA.myIk ([5#8] ++ pkIkALit) := by
    rw [hstA_fields.1]; exact coversIn_concat hc_b5 hc_pkIkA (pool_mem_at 74)
  have hc_peerIk : CoversIn i S g pts shapeFn irPoolLits stA.peerIk ([5#8] ++ pkIkBLit) := by
    rw [hstA_fields.2.1]; exact coversIn_concat hc_b5 hc_pkIkB (pool_mem_at 75)
  have hc_macData := coversIn_concat hc_myIk
    (coversIn_concat hc_peerIk hc_encWire (pool_mem_at 76)) (pool_mem_at 77)
  have hc_encMac : CoversIn i S g pts shapeFn irPoolLits
      (CompPrefixInvEnc.encMac tr₂ stA cl pq) (encMacFullLit.take 8) := by
    have hem : CompPrefixInvEnc.encMac tr₂ stA cl pq =
        DY.Trunc.trunc8 (DY.Libsignal.TripleRatchet.hmac akeysSym.macKey
          (DY.Concat.concat stA.myIk
            (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq)))) := by
      change DY.Trunc.trunc8 (DY.Libsignal.TripleRatchet.hmac
        (CompRNoBSC.encMsgKeys tr₂ stA cl pq).macKey
        (DY.Concat.concat stA.myIk
          (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq)))) = _
      rw [hencKeys_eq]
    have hsh40 : (40 ≠ 0 →
        (gamma' i S g (DY.Libsignal.TripleRatchet.hmac akeysSym.macKey
          (DY.Concat.concat stA.myIk
            (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq))))).shape =
        shapeFn 40) := fun _ => rfl
    have hsh39 : (39 ≠ 0 →
        (gamma' i S g (DY.Trunc.trunc8 (DY.Libsignal.TripleRatchet.hmac akeysSym.macKey
          (DY.Concat.concat stA.myIk
            (DY.Concat.concat stA.peerIk (CompPrefixInvEnc.encWire tr₂ stA cl pq)))))).shape =
        shapeFn 39) := fun _ => by
      change _ = (gamma' i S g (CompPrefixInvEnc.encMac tr₂ stA cl pq)).shape; rw [hem]
    rw [hem]
    exact coversIn_trunc8
      (coversIn_kdf hReal hc_aMk hc_macData hh_encMacFull (pool_mem_at 39) hsh40)
      (pool_mem_at 38) hsh39
  have hc_zMac : CoversIn i S g pts shapeFn irPoolLits
      (DY.Libsignal.TripleRatchet.computeMac zkeysSym.macKey stA.myIk stA.peerIk
        (CompPrefixInvEnc.encWire tr₂ stA cl pq)) (zMacFullLit.take 8) :=
    coversIn_trunc8
      (coversIn_kdf hReal hc_zMk hc_macData hh_zMacFull (pool_mem_at 41) (fun _ => rfl))
      (pool_mem_at 40) (fun _ => rfl)
  have hc_encOut : CoversIn i S g pts shapeFn irPoolLits
      (CompPrefixInvEnc.encOut tr₂ stA cl pq) (wirePrefixLit ++ encMacFullLit.take 8) :=
    coversIn_concat hc_encWire hc_encMac (pool_mem_at 78)
  have hc_xIrMsg : CoversIn i S g pts shapeFn irPoolLits
      (xIrMsg tr₂ stA cl pq) (wirePrefixLit ++ zeros8) :=
    coversIn_concat hc_encWire (coversIn_litOf (pool_mem_at 53)) (pool_mem_at 79)
  have hc_sid : CoversIn i S g pts shapeFn irPoolLits stA.sid (pkDhsALit ++ rk0Lit) := by
    rw [hstA_fields.2.2.2.2.2]; exact coversIn_concat hc_pkDhsA hc_rk0 (pool_mem_at 80)
  have hγ_ck0 : gamma i S g o'.keys.ck = ck0Lit := by
    have hck_eq : o'.keys.ck = ck0Sym := by rw [ho_keys_eq]
    rw [hck_eq]; exact hc_ck0.1
  -- Assemble `ListCovers pts shapeFn irPoolLits` for `newTermsList` and `proxyTermsList`:
  let newTermsList : List DY.Bytes :=
    [(xIr r tr₁ tr₂ cl).ek, (xIr r tr₁ tr₂ cl).ct, xIrMsg tr₂ stA cl pq,
     o'.keys.rk, o'.keys.ck, o'.keys.pqr, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
     (CompRNoBSC.encMsgKeys tr₂ stA cl pq).cipherKey,
     (CompRNoBSC.encMsgKeys tr₂ stA cl pq).macKey,
     (CompRNoBSC.encMsgKeys tr₂ stA cl pq).iv,
     CompPrefixInvEnc.encMac tr₂ stA cl pq, randTerm tr₂.length 32,
     zkeysSym.cipherKey, zkeysSym.macKey, zkeysSym.iv,
     DY.Libsignal.TripleRatchet.computeMac zkeysSym.macKey stA.myIk stA.peerIk
       (CompPrefixInvEnc.encWire tr₂ stA cl pq)]
  have hNewCov : ListCovers pts shapeFn irPoolLits
      (newTermsList.flatMap fun t => (gamma' i S g t).memo) := by
    have hek_ir : (xIr r tr₁ tr₂ cl).ek = DY.DiffieHellman.dhPk (randTerm tr₁.length 32) := rfl
    have hct_ir : (xIr r tr₁ tr₂ cl).ct =
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).1 := by
      show (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).1 = _
      rw [CompSetupSecrecy.setupPublic_6 hNe]
    have hencSt_cks : (CompPrefixInvEnc.encSt tr₂ stA cl).cks = nextCksSym := by
      change (DY.Libsignal.TripleRatchet.kdfCk stA.cks).1 = nextCksSym
      rw [hstA_fields.2.2.2.2.1]
    dsimp only [newTermsList]
    rw [hek_ir, hct_ir, ho_keys_eq, hstA_fields.2.2.2.2.1, hencSt_cks, hencKeys_eq]
    exact listCovers_flatMap_cons hc_pkEkA.2
      (listCovers_flatMap_cons hc_kemCt.2
        (listCovers_flatMap_cons hc_xIrMsg.2
          (listCovers_flatMap_cons hc_rk0.2
            (listCovers_flatMap_cons hc_ck0.2
              (listCovers_flatMap_cons hc_pqr.2
                (listCovers_flatMap_cons hc_stCks.2
                  (listCovers_flatMap_cons hc_nextCks.2
                    (listCovers_flatMap_cons hc_aCk.2
                      (listCovers_flatMap_cons hc_aMk.2
                        (listCovers_flatMap_cons hc_aIv.2
                          (listCovers_flatMap_cons hc_encMac.2
                            (listCovers_flatMap_cons hc_ptB.2
                              (listCovers_flatMap_cons hc_zCk.2
                                (listCovers_flatMap_cons hc_zMk.2
                                  (listCovers_flatMap_cons hc_zIv.2
                                    (listCovers_flatMap_cons hc_zMac.2
                                      (listCovers_nil _ _ _)))))))))))))))))
  let proxyTermsList : List DY.Bytes :=
    [(xIr r tr₁ tr₂ cl).ek, (xIr r tr₁ tr₂ cl).ct, CompPrefixInvEnc.encOut tr₂ stA cl pq,
     stA.myIk, stA.peerIk, stA.rk, stA.dhs, stA.cks, (CompPrefixInvEnc.encSt tr₂ stA cl).cks,
     stA.sid, stA.spqr, (CompPrefixInvEnc.encSt tr₂ stA cl).spqr,
     DY.DiffieHellman.dhPk (randTerm 10 32), o'.keys.ck,
     randTerm 0 32, randTerm 5 32, randTerm 10 32, randTerm 16 64, randTerm tr₂.length 32]
  have hProxyCov : ListCovers pts shapeFn irPoolLits
      (proxyTermsList.flatMap fun t => (gamma' i S g t).memo) := by
    have hek_ir : (xIr r tr₁ tr₂ cl).ek = DY.DiffieHellman.dhPk (randTerm tr₁.length 32) := rfl
    have hct_ir : (xIr r tr₁ tr₂ cl).ct =
        (DY.PQKem.kemEncap (DY.PQKem.kemPk (randTerm 16 64)) (randTerm (tr₁.length + 1) 32)).1 := by
      show (DY.PQKem.kemEncap (setupPublic r 6) (randTerm (tr₁.length + 1) 32)).1 = _
      rw [CompSetupSecrecy.setupPublic_6 hNe]
    have hencSt_cks : (CompPrefixInvEnc.encSt tr₂ stA cl).cks = nextCksSym := by
      change (DY.Libsignal.TripleRatchet.kdfCk stA.cks).1 = nextCksSym
      rw [hstA_fields.2.2.2.2.1]
    have hencSt_spqr : (CompPrefixInvEnc.encSt tr₂ stA cl).spqr =
        (DY.Spqr.spqrSend (DY.Spqr.spqrInit pqrSym DY.Libsignal.TripleRatchet.spqrA2B)
          (randTerm (tr₂.length + 1) cl)).1 := by
      change (DY.Spqr.spqrSend stA.spqr (randTerm (tr₂.length + 1) cl)).1 = _
      rw [hstA_spqr_eq]
    dsimp only [proxyTermsList]
    rw [hek_ir, hct_ir, hstA_fields.2.2.1, hstA_fields.2.2.2.1, hstA_fields.2.2.2.2.1,
      hencSt_cks, hstA_spqr_eq, hencSt_spqr, ho_keys_eq]
    exact listCovers_flatMap_cons hc_pkEkA.2
      (listCovers_flatMap_cons hc_kemCt.2
        (listCovers_flatMap_cons hc_encOut.2
          (listCovers_flatMap_cons hc_myIk.2
            (listCovers_flatMap_cons hc_peerIk.2
              (listCovers_flatMap_cons hc_stRk.2
                (listCovers_flatMap_cons hc_dhsA.2
                  (listCovers_flatMap_cons hc_stCks.2
                    (listCovers_flatMap_cons hc_nextCks.2
                      (listCovers_flatMap_cons hc_sid.2
                        (listCovers_flatMap_cons hl_spqrSt0
                          (listCovers_flatMap_cons hl_spqrSt1
                            (listCovers_flatMap_cons hc_pkSpk.2
                              (listCovers_flatMap_cons hc_ck0.2
                                (listCovers_flatMap_cons hc_ikA.2
                                  (listCovers_flatMap_cons hc_ikB.2
                                    (listCovers_flatMap_cons hc_spk.2
                                      (listCovers_flatMap_cons hc_pqSk.2
                                        (listCovers_flatMap_cons hc_ptB.2
                                          (listCovers_nil _ _ _)))))))))))))))))))
  -- Pin `plaintextTerms (runVis r ms') = [randTerm tr₂.length 32]`:
  have hpts_eq : plaintextTerms (runVis r ms') ⊆ pts := by
    intro u hu
    unfold plaintextTerms at hu
    obtain ⟨v, hv_f, hu_v⟩ := List.mem_flatMap.mp hu
    obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
    rw [beq_iff_eq] at hv_k
    rw [CompRX0NBSC38Parts.pt_terms_split38_mem hNe rfl hpre hmid hpost' hm₀ hv_mem hv_k hu_v]
    exact List.mem_singleton_self _
  -- Now refute `MemoCollisionOn`:
  rintro ⟨x₁, hx₁, x₂, hx₂, hne_sh, hinj, hpt₁, hpt₂, hbytes⟩
  have hpt_in : randTerm tr₂.length 32 ∈ plaintextTerms (runVis r ms') := by
    have hv_pt : (⟨.pt, [randTerm tr₂.length 32], .single, none⟩ : VisEntry) ∈ runVis r ms' := by
      dsimp only [ms']
      rw [CompRX0NBSC38Parts.runVis_split38_eq hNe hpre hmid hpost',
          CompRX0NBSC38Parts.encrypt_vis_eq, henc_step]
      refine List.mem_append_right _ ?_
      unfold encVis; simp only [↓reduceIte]
      refine List.mem_append_left _ ?_
      rw [CompPrefixInvFresh.newRandoms_encNextTr]
      exact List.mem_cons_self
    unfold plaintextTerms
    exact List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hv_pt, rfl⟩, List.mem_singleton_self _⟩
  have hpts_iff : ∀ z, z ∈ plaintextTerms (runVis r ms') ++ [] ↔ z ∈ pts := fun z => by
    rw [List.append_nil]
    exact ⟨fun hz => hpts_eq hz, fun hz => (List.mem_singleton.mp hz) ▸ hpt_in⟩
  have hpt₁_pts : x₁.1 ∈ pts → x₂.1 ∉ pts ∧ assumedInjective x₂.1 = true ∧
      ¬ x₂.1.AttackerKnows (runTraceMoves r ms') := fun hp1 => by
    obtain ⟨hn2, hai2, hnk2⟩ := hpt₁ ((hpts_iff x₁.1).mpr hp1)
    exact ⟨fun hp2 => hn2 ((hpts_iff x₂.1).mpr hp2), hai2, hnk2⟩
  have hpt₂_pts : x₂.1 ∈ pts → x₁.1 ∉ pts ∧ assumedInjective x₁.1 = true ∧
      ¬ x₁.1.AttackerKnows (runTraceMoves r ms') := fun hp2 => by
    obtain ⟨hn1, hai1, hnk1⟩ := hpt₂ ((hpts_iff x₂.1).mpr hp2)
    exact ⟨fun hp1 => hn1 ((hpts_iff x₁.1).mpr hp1), hai1, hnk1⟩
  have hbt_eq : bobTerms r (honestSalts r ms') p (xIr r tr₁ tr₂ cl) =
      bobTerms r (honestSalts r ms') p ⟨o'.ek, o'.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩ := by
    have hkeys₀ : bobKeys r p ⟨o'.ek, o'.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩ = some o'.keys :=
      CompRNoBSC.bobKeys_x0_eq_some hNe hopk_p hek_key rfl
    have hp1 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (xIr r tr₁ tr₂ cl).msg =
        some (msgIr tr₂ stA cl pq) := parseTrSignalMsg_xIrMsg tr₂ stA cl pq
    have hp2 : DY.Libsignal.TripleRatchet.parseTrSignalMsg (CompPrefixInvEnc.encOut tr₂ stA cl pq) =
        some (CompRFaithfulInner.encParsedMsg tr₂ stA cl pq) :=
      CompRFaithfulInner.parseTrSignalMsg_encOut tr₂ stA cl pq
    unfold bobTerms
    dsimp only
    rw [hkeys, hkeys₀, hp1, hp2]
    rfl
  -- Map `[(xIr ...).ek, (xIr ...).ct, (xIr ...).msg] ++ bobTerms ...` into `newTermsList`:
  have hsub_new : ∀ u ∈ [(xIr r tr₁ tr₂ cl).ek, (xIr r tr₁ tr₂ cl).ct, (xIr r tr₁ tr₂ cl).msg] ++
      bobTerms r (honestSalts r ms') p (xIr r tr₁ tr₂ cl), u ∈ newTermsList := by
    intro u hu
    rcases List.mem_append.mp hu with htop | hbt
    · rcases List.mem_cons.mp htop with rfl | htop1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp htop1 with rfl | htop2
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [List.mem_singleton.mp htop2]
          change xIrMsg tr₂ stA cl pq ∈ newTermsList
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have ho_eq : o = o' := rfl
      have hsalts' : honestSalts r ms' =
          [DY.Spqr.zeroKey, DY.Spqr.spqrChainKey o'.keys.pqr DY.Libsignal.TripleRatchet.spqrA2B
            (DY.Spqr.spqrIdx 1)] := by
        dsimp only [ms', m₀]; rw [hsalts, ho_eq]
      rw [hbt_eq, hsalts'] at hbt
      have hek_o' : DY.X25519.x25519Key o'.ek = o'.ek := hek_key
      have hmem14 := CompRNoBSC.mem_bobTerms_x0_iff
        (x₀ := ⟨o'.ek, o'.ct, CompPrefixInvEnc.encOut tr₂ stA cl pq⟩)
        (tr₁ := tr₁) (tr₂ := tr₂) (cl := cl)
        hNe hopk_p hek_o' rfl rfl u hbt
      have hz_eq : DY.Libsignal.TripleRatchet.trMsgKeys DY.Spqr.zeroKey
          (DY.Libsignal.TripleRatchet.kdfCk stA.cks).2 = zkeysSym := by
        rw [hstA_fields.2.2.2.2.1]
      rw [hz_eq] at hmem14
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem14))
  have hx₁_list : x₁ ∈ newTermsList.flatMap (fun t => (gamma' i S g t).memo) := by
    obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx₁
    exact List.mem_flatMap.mpr ⟨u, hsub_new u hu, hxu⟩
  obtain ⟨c₁, hc₁_mem, hc₁_cov⟩ := hNewCov x₁ hx₁_list
  -- Helper: kill any `c₂ ∈ irPoolLits` covering `x₂`:
  have hkillCand : ∀ {c₂ : CandEntry}, c₂ ∈ irPoolLits → EntryCovered pts shapeFn c₂ x₂ → False :=
    fun hc₂_mem hc₂_cov =>
      killCand_of_noCandCollisionHsBool
        (known := fun u => u.AttackerKnows (runTraceMoves r ms'))
        hcandOk hc₁_mem hc₁_cov hc₂_mem hc₂_cov
        ⟨hne_sh, hinj, hpt₁_pts, hpt₂_pts, hbytes⟩
  -- Helper: kill any short non-injective `x₂` (`assumedInjective x₂.1 = false ∧ x₂.2.2.length < 8`):
  have hkillShort : assumedInjective x₂.1 = false → x₂.2.2.length < 8 → False := by
    intro hai₂ hlt8
    have hai₁ : assumedInjective x₁.1 = true := by
      rcases hinj with h1 | h2
      · exact h1
      · rw [hai₂] at h2; cases h2
    have hc₁_ai := hc₁_cov.2.1 hai₁
    have hchk₁ := List.all_eq_true.mp hlenCkOk c₁ hc₁_mem
    rw [hc₁_ai] at hchk₁
    simp only [Bool.not_true, Bool.false_or] at hchk₁
    rcases Bool.and_eq_true _ _ |>.mp hchk₁ with ⟨hchk₁', _⟩
    rcases Bool.and_eq_true _ _ |>.mp hchk₁' with ⟨hge8, _⟩
    have h8 : 8 ≤ c₁.bytes.length := of_decide_eq_true hge8
    have hlen_eq : c₁.bytes.length = x₂.2.2.length := by rw [hc₁_cov.1, hbytes]
    omega
  -- Dispatch `hx₂ ∈ preMemo ++ newMemo`:
  rcases List.mem_append.mp hx₂ with hx₂_pre | hx₂_new
  · obtain ⟨t₂, ht₂, hmx₂⟩ := List.mem_flatMap.mp hx₂_pre
    dsimp only [prefixTerms, principalTerms] at ht₂
    simp only [List.mem_append, List.mem_map] at ht₂
    rcases ht₂ with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt_mem
    · -- `sends`:
      obtain ⟨v, hv_f, ht_v⟩ := List.mem_flatMap.mp hsend
      obtain ⟨hv_mem, hv_k⟩ := List.mem_filter.mp hv_f
      rw [beq_iff_eq] at hv_k
      have ht_proxy : t₂ ∈ proxyTermsList := by
        rcases CompRX0NBSC38Parts.send_terms_split38_mem hNe rfl hpre hmid hpost' hm₀ hv_mem hv_k ht_v with
          rfl | rfl | rfl <;>
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
      obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxyCov x₂ (List.mem_flatMap.mpr ⟨t₂, ht_proxy, hmx₂⟩)
      exact hkillCand hc₂_mem hc₂_cov
    · -- `storedStates`:
      have hls_cases := CompRX0NBSC38Parts.storedStates_split38_cases rfl hpre hmid hpost' hm₀ hls
      have hc₀_def : ∀ st, (st = stA ∨ st = CompPrefixInvEnc.encSt tr₂ stA cl) →
          st.peer = r.bob ∧
          (st.ns = 0 ∨ st.ns = 1) ∧
          st.pn = 0 ∧
          st.recv = [{ ratchetKey := DY.DiffieHellman.dhPk (randTerm 10 32)
                       chainKey := o'.keys.ck
                       index := 0
                       rIdx := 1 }] := by
        intro st hst
        have hrecv_stA : stA.recv = [{ ratchetKey := DY.DiffieHellman.dhPk (randTerm 10 32)
                                       chainKey := o'.keys.ck
                                       index := 0
                                       rIdx := 1 }] := by
          dsimp only [stA, CompPrefixInvAlice.iniAliceStartState, o', CompPrefixInvAlice.iniAliceOut]
          rw [CompSetupSecrecy.setupPublic_4 hNe]
        rcases hst with rfl | rfl
        · exact ⟨rfl, Or.inl rfl, rfl, hrecv_stA⟩
        · exact ⟨rfl, Or.inr rfl, rfl, hrecv_stA⟩
      have hpart_ls : ls.participant = "alice" := by
        rcases hls_cases with rfl | rfl <;> exact hfits.2.2.1
      have hst_or : ls.state = stA ∨ ls.state = CompPrefixInvEnc.encSt tr₂ stA cl := by
        rcases hls_cases with h1 | h2
        · exact Or.inl (congrArg DY.PersistentLocalState.LocalState.state h1)
        · exact Or.inr (congrArg DY.PersistentLocalState.LocalState.state h2)
      obtain ⟨hpeer_ls, _, _, hrecv_ls⟩ := hc₀_def ls.state hst_or
      let c₀ : DY.Libsignal.TripleRatchet.RecvChain :=
        { ratchetKey := DY.DiffieHellman.dhPk (randTerm 10 32), chainKey := o'.keys.ck, index := 0, rIdx := 1 }
      have hrecv_c₀ : ls.state.recv = [c₀] := hrecv_ls
      have hanchor_ls : stateAnchorPair ls = (o'.keys.ck, recvTailTerm c₀) := by
        unfold stateAnchorPair; rw [hrecv_ls]; rfl
      rcases serialize_localTR_memo i S g ls hmx₂ with ⟨p_root, hp_root, hmx_root⟩ | ⟨hai₂, hsfx₂⟩
      · -- `p_root ∈ trStateProxyRoots ls`:
        unfold trStateProxyRoots at hp_root
        rw [hanchor_ls] at hp_root
        dsimp only at hp_root
        rw [hrecv_c₀] at hp_root
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp_root
        have hp_dispatch : p_root ∈ proxyTermsList ∨
            (assumedInjective x₂.1 = false ∧ x₂.2.2.length < 8) := by
          rcases hp_root with
            (((((((((hbT | hbF) | hpartS) | hpeerS) | hst5) | hnsS) | hpnS) | hsidS) | hridxS) | hspqr4) |
              ((hcRkCk | hcIdx) | hcRidx)
          · obtain ⟨ba, hsz, hs⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton true
            rw [hs, List.mem_singleton] at hbT; subst hbT
            exact Or.inr (literalToBytes_memo_short (by omega) hmx_root)
          · obtain ⟨ba, hsz, hs⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.bool_serialize_singleton false
            rw [hs, List.mem_singleton] at hbF; subst hbF
            exact Or.inr (literalToBytes_memo_short (by omega) hmx_root)
          · exact Or.inr (mem_participant_slowString_short (Or.inl hpart_ls) hpartS hmx_root)
          · exact Or.inr (mem_participant_slowString_short (Or.inr (hpeer_ls.trans hfits.2.2.2)) hpeerS hmx_root)
          · left
            rcases hst_or with hst_eq | hst_eq <;> rw [hst_eq] at hst5 <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hst5 <;>
              (rcases hst5 with rfl | rfl | rfl | rfl | rfl <;>
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
          · obtain ⟨ba, hsz, hs⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton ls.state.ns
            rw [hs, List.mem_singleton] at hnsS; subst hnsS
            exact Or.inr (literalToBytes_memo_short (by omega) hmx_root)
          · obtain ⟨ba, hsz, hs⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton ls.state.pn
            rw [hs, List.mem_singleton] at hpnS; subst hpnS
            exact Or.inr (literalToBytes_memo_short (by omega) hmx_root)
          · left
            rw [List.mem_singleton] at hsidS; subst hsidS
            rcases hst_or with hst_eq | hst_eq <;> rw [hst_eq] <;>
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
          · exact Or.inr (mem_slowNat_short _ hridxS hmx_root)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hspqr4
            rcases hspqr4 with rfl | rfl | rfl | rfl
            · left
              rcases hst_or with hst_eq | hst_eq <;> rw [hst_eq] <;>
                repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
            · exact Or.inr (literalToBytes_memo_short (ba := .empty) (by decide) hmx_root)
            · left; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
            · exact Or.inr ((recvTailTerm_one_memo c₀ rfl rfl).2 x₂ hmx_root)
          · left
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcRkCk
            rcases hcRkCk with rfl | rfl <;>
              repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
          · obtain ⟨ba, hsz, hs⟩ := Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.uint32_serialize_singleton c₀.index
            rw [hs, List.mem_singleton] at hcIdx; subst hcIdx
            exact Or.inr (literalToBytes_memo_short (by omega) hmx_root)
          · exact Or.inr (mem_slowNat_short _ hcRidx hmx_root)
        rcases hp_dispatch with hp_mem | ⟨hai₂, hlt8⟩
        · obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxyCov x₂ (List.mem_flatMap.mpr ⟨p_root, hp_mem, hmx_root⟩)
          exact hkillCand hc₂_mem hc₂_cov
        · exact hkillShort hai₂ hlt8
      · -- `TRState` `Concat` spine suffix `(ck0Lit ++ tail6) <:+ x₂.2.2`:
        rw [hanchor_ls] at hsfx₂
        dsimp only at hsfx₂
        have hai₁ : assumedInjective x₁.1 = true := by
          rcases hinj with h1 | h2
          · exact h1
          · rw [hai₂] at h2; cases h2
        have hc₁_ai := hc₁_cov.2.1 hai₁
        have hchk₁ := List.all_eq_true.mp hlenCkOk c₁ hc₁_mem
        rw [hc₁_ai] at hchk₁
        simp only [Bool.not_true, Bool.false_or] at hchk₁
        rcases Bool.and_eq_true _ _ |>.mp hchk₁ with ⟨_, hnot38⟩
        have htail_len : (gamma i S g (recvTailTerm c₀)).length = 6 :=
          (recvTailTerm_one_memo c₀ rfl rfl).1
        rw [hγ_ck0, ← hbytes, ← hc₁_cov.1] at hsfx₂
        obtain ⟨hlen_sfx, hdrop_sfx⟩ := suffix_drop_eq hsfx₂
        have hsfx_len38 : (ck0Lit ++ gamma i S g (recvTailTerm c₀)).length = 38 := by
          rw [List.length_append, hck0_len32, htail_len]
        rw [hsfx_len38] at hlen_sfx hdrop_sfx
        have htake32 : ((c₁.bytes.drop (c₁.bytes.length - 38)).take 32) = ck0Lit := by
          rw [hdrop_sfx, List.take_left' hck0_len32]
        rw [decide_eq_true hlen_sfx, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hnot38
        exact hnot38 htake32
    · -- `storedSecrets`:
      have htr_swap := CompRX0NBSC38Parts.runTrace_split38_swap_eq r pre mid post m₀ r.alice
        (tr₁.length + 8) cl pq (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
      rw [← htr_swap] at hsec
      obtain ⟨ls_pq, rfl, hls_pq⟩ := CompC2RestCore.mem_storedSecrets_setup_cases
        hNe hfits.1.1.2.1 hmr.2.1 hmr.2.2.1.1 hsec
      have hpart_pq : ls_pq.participant = "alice" ∨ ls_pq.participant = "bob" := by
        rcases hls_pq with ⟨hp_a, _⟩ | ⟨hp_b, _⟩
        · exact Or.inl (hp_a.trans hfits.2.2.1)
        · exact Or.inr (hp_b.trans hfits.2.2.2)
      rcases pqxdhState_serialize_memo ls_pq hpart_pq hmx₂ with hsk_memo | ⟨hai₂, hlt8⟩ | ⟨hai₂, hlt_sk, hsfx_sk⟩
      · have hsk_mem : ls_pq.state.sk ∈ proxyTermsList := by
          rcases hls_pq with ⟨_, hsk⟩ | ⟨_, hsk | hsk | hsk⟩ <;> rw [hsk] <;>
            repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
        obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxyCov x₂ (List.mem_flatMap.mpr ⟨ls_pq.state.sk, hsk_mem, hsk_memo⟩)
        exact hkillCand hc₂_mem hc₂_cov
      · exact hkillShort hai₂ hlt8
      · have hai₁ : assumedInjective x₁.1 = true := by
          rcases hinj with h1 | h2
          · exact h1
          · rw [hai₂] at h2; cases h2
        have hc₁_ai := hc₁_cov.2.1 hai₁
        have hchk₁ := List.all_eq_true.mp hlenCkOk c₁ hc₁_mem
        rw [hc₁_ai] at hchk₁
        simp only [Bool.not_true, Bool.false_or] at hchk₁
        rcases Bool.and_eq_true _ _ |>.mp hchk₁ with ⟨hchk₁', _⟩
        rcases Bool.and_eq_true _ _ |>.mp hchk₁' with ⟨_, hanc₁⟩
        have hsk_bytes_mem : gamma i S g ls_pq.state.sk ∈ irSecretAnchors := by
          rcases hls_pq with ⟨_, hsk⟩ | ⟨_, hsk | hsk | hsk⟩
          · rw [hsk, h0]; exact List.mem_cons_self
          · rw [hsk, h5]; exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [hsk, h10]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rw [hsk, h16]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        have hno_sfx := List.all_eq_true.mp hanc₁ _ hsk_bytes_mem
        rw [← hbytes, ← hc₁_cov.1] at hlt_sk hsfx_sk
        obtain ⟨_, hdrop_sfx⟩ := suffix_drop_eq hsfx_sk
        rw [decide_eq_true hlt_sk, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at hno_sfx
        exact hno_sfx hdrop_sfx
    · -- `visPts`:
      have ht_pt := hpts_eq hpt_mem
      have ht_proxy : t₂ ∈ proxyTermsList := by
        rw [List.mem_singleton.mp ht_pt]
        repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
      obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hProxyCov x₂ (List.mem_flatMap.mpr ⟨t₂, ht_proxy, hmx₂⟩)
      exact hkillCand hc₂_mem hc₂_cov
  · -- `hx₂ ∈ new`:
    have hx₂_list : x₂ ∈ newTermsList.flatMap (fun t => (gamma' i S g t).memo) := by
      obtain ⟨u, hu, hxu⟩ := List.mem_flatMap.mp hx₂_new
      exact List.mem_flatMap.mpr ⟨u, hsub_new u hu, hxu⟩
    obtain ⟨c₂, hc₂_mem, hc₂_cov⟩ := hNewCov x₂ hx₂_list
    exact hkillCand hc₂_mem hc₂_cov

/-! ## 5. Scoped `not_nextEventCollidesClassical_recv_preKey` & Main `spec_half_real_pinned` -/

private theorem not_nextEventCollidesClassical_recv_preKey_scoped
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool}
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    {tag : BitVec 8} {body : HwBytes} {p : PreKeyFields}
    (hwf : ProtocolSetupWF r) (hsched : SchedFits (callsOf evs₁) who ok)
    (hex : ExplainsClassical interp r S g ss vis evs₁)
    (hnrc : ¬ ReadCollisionCliClassical interp r S g ss evs₁)
    (hcmd : ev.cmd = .recv peer) (hinp : ev.input = tag :: body)
    (htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag)
    (hp : parsePreKeyWire (tag :: body) = some p)
    (hnkb : ¬ KnownBaseKeyOn interp S g (runTrace r ss) p)
    (hno_bsc : ∀ (τ : List MachineEvent) (ms : List Move),
      ExplainsCli interp r S who ok (flatEvents evs₁) τ g ms →
      ¬ ReadCollision interp r S g ms τ → CompSetupSecrecy.NoBrk r ms →
      runTraceMoves r ms = runTrace r ss → honestSalts r ms = honestSaltsOf r ss →
      prefixTerms r (runTrace r ss) (runVis r ms) = prefixTerms r (runTrace r ss) vis →
      plaintextTerms (runVis r ms) = plaintextTerms vis →
      ∃ (ms' : List Move) (x : PreKeyRep),
        runTraceMoves r ms' = runTrace r ss ∧ honestSalts r ms' = honestSaltsOf r ss ∧
        prefixTerms r (runTrace r ss) (runVis r ms') = prefixTerms r (runTrace r ss) vis ∧
        plaintextTerms (runVis r ms') = plaintextTerms vis ∧
        x ∈ preKeyRepresentations interp r S g ms' (tag :: body) ∧
        ¬ BobStartCollision interp r S g ms' p x) :
    ¬ NextEventCollidesClassical interp r S g ss vis evs₁ ev := by
  intro hcol
  simp only [NextEventCollidesClassical, hcmd, hinp] at hcol
  rcases hcol.2 with ⟨htag_eq, _⟩ | ⟨p', hp', ⟨hkb, _⟩ | ⟨_, hpk⟩⟩
  · exact htag htag_eq
  · rw [hp] at hp'; cases Option.some.inj hp'; exact hnkb hkb
  · rw [hp] at hp'; cases Option.some.inj hp'
    obtain ⟨τ, ms, hex_cli, hnrc_cli, hnb, htr, hsalts, hpre, hpt⟩ :=
      xlate_inv_with_noBrk hwf hsched hex hnrc
    obtain ⟨ms', x, htr', hsalts', hpre', hpt', hx, hnbsc⟩ :=
      hno_bsc τ ms hex_cli hnrc_cli hnb htr hsalts hpre hpt
    have hx_on : x ∈ preKeyRepresentationsOn interp r S g (runTrace r ss) (tag :: body) := by
      rwa [← Symbolic.Proofs.Swarm.UA.XlateSteps.preKeyRepresentations_eq htr']
    exact hnbsc ((Symbolic.Proofs.Swarm.UA.XlateSteps.bobStartCollision_iff htr' hsalts' hpre' hpt').mpr
      (hpk.2 g ss vis hex hnrc x hx_on))

private theorem list_eq_three_splits {α : Type} {a b c x : α} {xs ys : List α}
    (h : [a, b, c] = xs ++ x :: ys) :
    (xs = [] ∧ x = a ∧ ys = [b, c]) ∨
    (xs = [a] ∧ x = b ∧ ys = [c]) ∨
    (xs = [a, b] ∧ x = c ∧ ys = []) := by
  rcases xs with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
  · simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  · simp at h

private theorem runWrapped_evSend : runWrapped evSend = true := by
  unfold runWrapped evSend
  dsimp only [Option.bind]
  rw [CompRPlantWire.sentWireBytes_eq]
  rfl_kernel

private theorem ptSend_lt_32 : evSend.input.length < 32 := by
  change CompRX0SS38.ptB.length < 32
  rw [ptB_eq_ptBLit]
  decide

section Split38SwapGen

open Symbolic.Proofs.Swarm.UA.Base (runSteps_append)
open CompPrefixInvAlice CompPrefixInvBundle CompPrefixInvEnc CompPrefixInvFresh
  CompPrefixInvStruct CompPrefixInvSwap CompRNoBSC CompRVariantFree38

private theorem matchesEventsClassical_nil_vis_gen {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry}
    (h : MatchesEventsClassicalAt interp r S g initIds tr ss [] vis) : vis = [] := by
  cases h; rfl

private theorem matchesEventsClassical_run_exit0_inv_gen {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry} {out : HwBytes}
    (hexit : ev.exit = some (0, out))
    (h : MatchesEventsClassicalAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs, ss = pre ++ s :: ss' ∧ vis = v ++ vs ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsClassicalAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases h with
  | run0 _ hrej _ => exact False.elim (hrej out hexit)
  | run1 _ hrm hmev => exact ⟨_, _, _, _, _, rfl, rfl, hrm, hmev⟩

private theorem step_le_next_gen (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

private theorem runSteps_le_gen : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (step_le_next_gen s tr) (runSteps_le_gen ss (s.next tr))

private theorem matchesEventsClassical_init_send_sendTerms_gen
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {ev0 ev1 : RunEvent} {vis : List VisEntry}
    {peer0 peer1 : CryptoVerification.SignalSession.Address} {bdir : String} {out0 out1 : HwBytes}
    (hmev : MatchesEventsClassical interp r S g (setupTrace r) ss [.run ev0, .run ev1] vis)
    (hcmd0 : ev0.cmd = .init peer0 bdir) (hexit0 : ev0.exit = some (0, out0))
    (hcmd1 : ev1.cmd = .send peer1) (hexit1 : ev1.exit = some (0, out1))
    (hwrap1 : runWrapped ev1 = true) :
    ∃ tr₁ stateIdx ek ct msg, tr₁ ≤ runTrace r ss ∧ pendingPreKey tr₁ stateIdx = some (ek, ct) ∧
      (vis.filter (·.kind == .send)).flatMap (·.terms) = [ek, ct, msg] := by
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hrm₀, hmev₁⟩ :=
    matchesEventsClassical_run_exit0_inv_gen hexit0 hmev
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hrm₁, hmev₂⟩ :=
    matchesEventsClassical_run_exit0_inv_gen hexit1 hmev₁
  cases matchesEventsClassical_nil_vis_gen hmev₂
  have hv₀ := runMatches_filter_send_init hcmd0 hrm₀
  obtain ⟨stateIdx, _, _, msg, _, _, hwrap_fn, _⟩ := runMatches_filter_send_send hcmd1 hrm₁
  obtain ⟨ek, ct, hppk, hv₁⟩ := hwrap_fn hwrap1
  have htr_eq : runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂)) =
      runSteps ss₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))))) := by
    change runSteps (pre₀ ++ (s₀ :: (pre₁ ++ (s₁ :: ss₂)))) (setupTrace r) = _
    rw [runSteps_append, runSteps, runSteps_append, runSteps]
  have hle : runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r))) ≤
      runTrace r (pre₀ ++ s₀ :: (pre₁ ++ s₁ :: ss₂)) := by
    rw [htr_eq]; exact DY.Trace.le_trans _ _ _ (step_le_next_gen s₁ _) (runSteps_le_gen ss₂ _)
  refine ⟨_, stateIdx, ek, ct, msg, hle, hppk, ?_⟩
  rw [List.append_nil, List.filter_append, hv₀, hv₁]; rfl

private theorem exists_aliceDone_of_pendingPreKey_gen {tr₀ tr : ExecTrace} {stateIdx : Nat}
    {ek ct : DY.Bytes}
    (hle : tr₀ ≤ tr) (hppk : pendingPreKey tr₀ stateIdx = some (ek, ct)) :
    ∃ d a b ikA ikB spk pqpk opk keys,
      tr.EventLoggedAt (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b ikA ikB spk pqpk opk ek ct keys) d := by
  unfold pendingPreKey DY.ExecTrace.getLocalStateAt at hppk
  cases hat_st : (tr₀.at? stateIdx :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState DY.Libsignal.TripleRatchet.TRState))) with
  | none => rw [hat_st] at hppk; cases hppk
  | some e =>
    rw [hat_st] at hppk
    dsimp only [Option.map, Option.bind] at hppk
    split at hppk
    · cases hppk
    · rw [List.findSome?_eq_some_iff] at hppk
      obtain ⟨_, ev, _, heq_evs, hmatch, _⟩ := hppk
      have hev_mem : ev ∈ DY.Libsignal.Composed.Refinement.sessionHandshakeEvents tr₀
          (e.st.state.sessionInfo e.st.participant) := by
        rw [heq_evs]; simp
      unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents at hev_mem
      obtain ⟨i, _, hcev_ev⟩ := List.mem_filterMap.mp hev_mem
      split at hcev_ev <;> try simp at hcev_ev
      rename_i s d hcev
      obtain ⟨_, hcev_ev⟩ := hcev_ev
      cases ev <;> simp at hmatch
      rename_i a b ikA ikB spk pqpk opk ek' ct' keys
      obtain ⟨rfl, rfl⟩ := hmatch
      have hat₀ : (tr₀.at? d : Option PQXDHEntry) =
          some ⟨.AliceDone a b ikA ikB spk pqpk opk ek' ct' keys⟩ := by
        rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.getEventAt_eq_at?] at hcev_ev
        rcases hat : (tr₀.at? d : Option PQXDHEntry) with _ | ⟨⟨ev'⟩⟩ <;>
          rw [hat] at hcev_ev <;> cases hcev_ev; rfl
      exact ⟨d, a, b, ikA, ikB, spk, pqpk, opk, keys,
        (Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_iff_at?
          DY.Libsignal.PQXDH.PQXDHEvent _ _ _).mpr (CompTrace.at?_le_some hle hat₀)⟩

private theorem at?_pqEv_encNextTr_gen (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) :
    ((encNextTr tr₂ me sIdx stA cl pq).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    (tr₂.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold encNextTr encPreSaltTr; dsimp only; repeat rw [CompPrefixInvAlice.at?_append_other_eq _ _ rfl]

private theorem at?_pqEv_iniAliceStartTr_gen (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((iniAliceStartTr tr a b o).at? j :
      Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) =
    if j = tr.length + 5 then
      some ⟨DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys⟩
    else (tr.at? j : Option (DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent)) := by
  unfold iniAliceStartTr; dsimp only
  rw [CompPrefixInvAlice.at?_append_other_eq _ (TRStE _ _) rfl,
      CompPrefixInvAlice.at?_append_other_eq _ (CEvE _) rfl,
      CompPrefixInvAlice.at?_append_other_eq _ (TREvE _) rfl]
  by_cases hj : j = tr.length + 5
  · subst hj; simp only [↓reduceIte]
    exact CompPrefixInvSwap.at?_append_eq_of_eq _ _
      (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq])
  · simp only [hj, ↓reduceIte]
    by_cases hlt : j < tr.length + 5
    · rw [CompTrace.at?_append_of_lt _ _
        (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega)]
      repeat rw [CompPrefixInvAlice.at?_append_other_eq _ _ rfl]
    · rw [Symbolic.Swarm.CREF.at?_ge_length _
        (by simp [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.length_append_entry_eq]; omega),
        Symbolic.Swarm.CREF.at?_ge_length tr (by omega)]

private theorem aliceDone_split38_pin_gen {r : Records} (hNe : r.alice ≠ r.bob)
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl : Nat} {wrap : Option (Nat × Nat)} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (ho : o = iniAliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) wrap).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o)
    {d : Nat} {a' b' : Participant} {ikA ikB spk pqpk : DY.Bytes} {opk : Option DY.Bytes}
    {ek ct : DY.Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys}
    (hEv : (runTraceMoves r (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) wrap :: post)).EventLoggedAt
        (DY.Libsignal.PQXDH.PQXDHEvent.AliceDone a' b' ikA ikB spk pqpk opk ek ct keys) d) :
    ek = o.ek ∧ ct = o.ct := by
  let tr₁ := (runMoves pre (setupTrace r)).1; let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1; let stA := iniAliceStartState tr₁ r.bob o
  let m₁ := Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) wrap
  have henc : m₁.next tr₂ = encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2) := by
    subst ho; exact encrypt_next_split38_eq wrap hm₀ hmid rfl
  have htr_eq : runTraceMoves r (pre ++ m₀ :: mid ++ m₁ :: post) = (runMoves post (m₁.next tr₂)).1 := by
    change (runMoves ((pre ++ m₀ :: mid) ++ m₁ :: post) (setupTrace r)).1 = _
    rw [runMoves_append_fst, runMoves_append_fst, runMoves, runMoves]
  rw [htr_eq, eventLoggedAt_of_movesFrom_invisibleNoEffect hpost, henc] at hEv
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent),
      at?_pqEv_encNextTr_gen,
      ← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent)] at hEv
  dsimp only [tr₂] at hEv; rw [eventLoggedAt_of_movesFrom_invisibleNoEffect hmid, hm₀] at hEv
  change (iniAliceStartTr tr₁ r.alice r.bob o).EventLoggedAt _ d at hEv
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent),
      at?_pqEv_iniAliceStartTr_gen] at hEv
  split at hEv
  · cases hEv; exact ⟨rfl, rfl⟩
  · rw [← Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.eventLoggedAt_eq_at?
        (E := DY.Libsignal.PQXDH.PQXDHEvent)] at hEv
    dsimp only [tr₁] at hEv; rw [eventLoggedAt_of_movesFrom_invisibleNoEffect hpre] at hEv
    rcases setupTrace_eventLoggedAt_cases hNe hEv with
      ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

private theorem filter_send_aliceVis_take_nil_gen (tr₁ tr' : ExecTrace)
    (hb : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat) :
    ((aliceVis tr₁ tr' hb).take shown).filter (·.kind == .send) = [] := by
  rw [List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases xpl_aliceVis_kind (List.mem_of_mem_take hv) with hk | hk <;> (rw [hk]; decide)

private theorem filter_send_encDraws_nil_gen (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq : Nat) :
    (encDraws (newRandoms tr₂ (encNextTr tr₂ me sIdx stA cl pq))).filter (·.kind == .send) = [] := by
  rw [List.filter_eq_nil_iff]; intro v hv; simp only [beq_iff_eq]
  rcases mem_encDraws_encNextTr hv with rfl | rfl <;> intro h <;> cases h

private theorem sendTerms_split38_eq_gen {r : Records} (hNe : r.alice ≠ r.bob)
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (ho : o = iniAliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o) :
    let tr₁ := (runMoves pre (setupTrace r)).1; let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1; let stA := iniAliceStartState tr₁ r.bob o
    ((runVis r (pre ++ m₀ :: mid ++
      Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c')) :: post)).filter
      (·.kind == .send)).flatMap (·.terms) =
      received tr₂ [e, c'] ++ [encOut tr₂ stA cl (tr₂.length + 2)] := by
  dsimp only
  let tr₁ := (runMoves pre (setupTrace r)).1; let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1; let stA := iniAliceStartState tr₁ r.bob o
  have henc : (Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2) (some (e, c'))).next tr₂ =
      encNextTr tr₂ r.alice (tr₁.length + 8) stA cl (tr₂.length + 2) := by
    subst ho; exact encrypt_next_split38_eq (some (e, c')) hm₀ hmid rfl
  dsimp only [tr₁, m₀, tr₂, stA] at henc
  rw [runVis_split38_eq hNe hpre hmid hpost, aliceStart_vis_eq, encrypt_vis_eq, henc]; unfold encVis
  simp only [↓reduceIte, List.filter_append, filter_send_aliceVis_take_nil_gen,
    filter_send_encDraws_nil_gen, List.nil_append]
  unfold encSend; rw [lastSent_encNextTr]; simp

private theorem received_split38_handles_eq_gen {tr₁ : ExecTrace} {a b : Participant}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {m₀ : Move} {mid : List Move}
    (hm₀ : m₀.next tr₁ = iniAliceStartTr tr₁ a b o)
    (_hmid : MovesFrom InvisibleNoEffect (m₀.next tr₁) mid) :
    received (runMoves mid (m₀.next tr₁)).1 [tr₁.length + 3, tr₁.length + 4] = [o.ek, o.ct] := by
  have hek₀ : NetMsgAt o.ek (tr₁.length + 3) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ek_iniAliceStartTr tr₁ a b o
  have hct₀ : NetMsgAt o.ct (tr₁.length + 4) (m₀.next tr₁) := by
    rw [hm₀]; exact netMsgAt_ct_iniAliceStartTr tr₁ a b o
  have hek := CompPrefixInvAlice.getMessageSentAt_of_netMsgAt
    (CompTrace.at?_le_some (CompPrefixInvEnc.runMoves_le mid (m₀.next tr₁)) hek₀)
  have hct := CompPrefixInvAlice.getMessageSentAt_of_netMsgAt
    (CompTrace.at?_le_some (CompPrefixInvEnc.runMoves_le mid (m₀.next tr₁)) hct₀)
  simp [received, hek, hct]

private theorem getLast?_append_singleton_gen :
    ∀ (xs : List DY.Bytes) (y : DY.Bytes), (xs ++ [y]).getLast? = some y
  | [], _ | [_], _ => rfl
  | _ :: b :: xs, y => getLast?_append_singleton_gen (b :: xs) y

private theorem prefixTerms_split38_swap_eq_of_init_send_gen
    {interp : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    {ev0 ev1 : RunEvent} {peer0 peer1 : CryptoVerification.SignalSession.Address}
    {bdir : String} {out0 out1 : HwBytes}
    {pre mid post : List Move} {hb : DY.Libsignal.PQXDH.BundleHandles}
    {shown cl e c' : Nat} {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (hNe : r.alice ≠ r.bob)
    (hmev : MatchesEventsClassical interp r S g (setupTrace r) ss [.run ev0, .run ev1] vis)
    (hcmd0 : ev0.cmd = .init peer0 bdir) (hexit0 : ev0.exit = some (0, out0))
    (hcmd1 : ev1.cmd = .send peer1) (hexit1 : ev1.exit = some (0, out1))
    (hwrap1 : runWrapped ev1 = true)
    (ho : o = iniAliceOut (runMoves pre (setupTrace r)).1 (setupSecret r 0) (setupPublic r 2)
      (setupPublic r 4) (setupPublic r 6) none)
    (hpre : MovesFrom InvisibleNoEffect (setupTrace r) pre)
    (hmid : MovesFrom InvisibleNoEffect
      ((Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1) mid)
    (hpost : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c'))).next
        (runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1) post)
    (hm₀ : (Move.aliceStart r.alice r.bob 4 6 hb shown).next (runMoves pre (setupTrace r)).1 =
      iniAliceStartTr (runMoves pre (setupTrace r)).1 r.alice r.bob o)
    (htr : runTraceMoves r (pre ++ Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post) = runTrace r ss)
    (hpre_vis : prefixTerms r (runTrace r ss) (runVis r (pre ++
      Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)) =
      prefixTerms r (runTrace r ss) vis)
    (hpt_vis : plaintextTerms (runVis r (pre ++
      Move.aliceStart r.alice r.bob 4 6 hb shown :: mid ++
      Move.encrypt r.alice ((runMoves pre (setupTrace r)).1.length + 8) cl
        ((runMoves mid ((Move.aliceStart r.alice r.bob 4 6 hb shown).next
          (runMoves pre (setupTrace r)).1)).1.length + 2) (some (e, c')) :: post)) =
      plaintextTerms vis) :
    let tr₁ := (runMoves pre (setupTrace r)).1; let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
    let tr₂ := (runMoves mid (m₀.next tr₁)).1
    prefixTerms r (runTrace r ss) (runVis r (pre ++ m₀ :: mid ++
      Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4)) :: post)) =
    prefixTerms r (runTrace r ss) vis := by
  let tr₁ := (runMoves pre (setupTrace r)).1; let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
  let tr₂ := (runMoves mid (m₀.next tr₁)).1; let stA := iniAliceStartState tr₁ r.bob o
  have hpt' := (plaintextTerms_split38_swap_eq hNe (some (e, c'))
    (some (tr₁.length + 3, tr₁.length + 4)) hpre hmid hpost).trans hpt_vis
  have hpost' : MovesFrom InvisibleNoEffect
      ((Move.encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
        (some (tr₁.length + 3, tr₁.length + 4))).next tr₂) post := by
    rwa [encrypt_next_eq_wrap _ _ _ _ _ (some (tr₁.length + 3, tr₁.length + 4)) (some (e, c'))]
  obtain ⟨tr_s₁, stateIdx, ek, ct, msg, hle, hppk, hvis_send⟩ :=
    matchesEventsClassical_init_send_sendTerms_gen hmev hcmd0 hexit0 hcmd1 hexit1 hwrap1
  rw [← htr] at hle
  obtain ⟨d, a', b', ikA, ikB, spk, pqpk, opk, keys, hEv⟩ :=
    exists_aliceDone_of_pendingPreKey_gen hle hppk
  obtain ⟨rfl, rfl⟩ := aliceDone_split38_pin_gen hNe ho hpre hmid hpost hm₀ hEv
  have hsend_ms := sendTerms_split38_eq_gen hNe ho hpre hmid hpost hm₀
  have hsend_eq := sendTerms_eq_of_prefixTerms_eq hpre_vis hpt_vis
  have hlist_eq : received tr₂ [e, c'] ++ [encOut tr₂ stA cl (tr₂.length + 2)] = [o.ek, o.ct, msg] := by
    rw [← hsend_ms, hsend_eq, hvis_send]
  have hlast := congrArg List.getLast? hlist_eq; rw [getLast?_append_singleton_gen] at hlast
  change some (encOut tr₂ stA cl (tr₂.length + 2)) = some msg at hlast
  have hmsg : encOut tr₂ stA cl (tr₂.length + 2) = msg := Option.some.inj hlast
  have hsend_ms' := sendTerms_split38_eq_gen hNe ho hpre hmid hpost' hm₀; dsimp only at hsend_ms'
  rw [received_split38_handles_eq_gen hm₀ hmid, hmsg] at hsend_ms'
  exact prefixTerms_eq_of_sendTerms_eq (hsend_ms'.trans hvis_send.symm) hpt'

end Split38SwapGen

/-- Real-primitive spec-half disproof (`cliCompShapeRealSpec.SpecHalf`, carrying `RealSpqrMatch S`)
on `ImplicitRejectMacCli` at `CliSetupMatchesRealPinned`. -/
theorem spec_half_real_pinned :
    cliCompShapeRealSpec.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup)
      Witnesses.ImplicitRejectMacCli.trace := by
  rw [← cliEventsIR_eq]
  intro (iw : cliCompShape.Interp) (r : Records) hfits
  have hwf : ProtocolSetupWF r := hfits.1.1.1
  have hfits_real : CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup (iw.1, realCliHooks) r :=
    ⟨⟨hfits.1.1, hfits.1.2.1, hfits.1.2.2⟩, hfits.2.1, hfits.2.2⟩
  refine ⟨hwf, fun (S : Sem) (hSpqr : RealSpqrMatch S) hdisj => ?_⟩
  change (∃ g ss vis, Explains iw.1 r S g ss vis cliEventsIR) ∨
    CollisionAfterExplainedPrefix iw.1 r S cliEventsIR at hdisj
  rcases hdisj with ⟨g, ss, vis, hex⟩ | hcol
  · exact not_explains_ir_real hfits_real hex
  · have hbf : BreakFree cliEventsIR :=
      breakFree_cons_run _ (breakFree_cons_run _ (breakFree_cons_run _ breakFree_nil))
    refine not_collisionAfterExplainedPrefix_of_splits hbf ?_ hcol
    intro evs₁ ev evs₂ g ss vis hevs hex
    rcases list_eq_three_splits hevs with ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩ | ⟨rfl, hev, _⟩
    · injection hev with hev'; subst hev'
      exact not_nextEventCollidesClassical_init rfl
    · injection hev with hev'; subst hev'
      have hnrc₁ : ¬ ReadCollisionCliClassical iw.1 r S g ss [.run evInit] := by
        refine not_readCollisionCliClassical_of_no_recv ?_
        intro ev' out' hev' ⟨_, hcmd'⟩ _
        simp only [List.mem_singleton] at hev'
        injection hev' with hev''; subst hev''; cases hcmd'
      refine not_nextEventCollidesClassical_send hwf schedFits_evInit hex hnrc₁ rfl ?_
      intro τ ms hex_cli _ hnb hbme hmcol
      obtain ⟨hτ, hex_hw⟩ := CliCoinSplit.init_exit0_cut_eq (by decide) cliCoins0_length hex_cli
      subst hτ
      dsimp only [evInit, evSend] at hex_hw
      rw [init_draws_cliCoins0_eq_hb, trace_take_35_eq] at hex_hw
      have hem : EventMatchesEntry iw.1 r S g (.pt evSend.input)
          (ptEntryOfNextEncrypt r ms) :=
        ⟨rfl, by simpa [EventMatchesEntry, BytesMatchEntry, ptEntryAt,
          ptEntryOfNextEncrypt, eventBytes] using hbme⟩
      have hmcol' : MemoCollisionOn iw.1 r S g (fun u => u.AttackerKnows (runTraceMoves r ms))
          (runTraceMoves r ms) (runVis r ms)
          (ptEntryOfNextEncrypt r ms).terms
          (ptEntryOfNextEncrypt r ms).terms := by
        simpa [MemoCollisionOn, ptEntryAt, ptEntryOfNextEncrypt] using hmcol
      exact Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt.ptDead_call0_of_hooks
        hfits.1.2.1.1 hfits.1.2.2 hwf hnb ptSend_lt_32 hex_hw hem hmcol'
    · injection hev with hev'; subst hev'
      have hnrc₂ : ¬ ReadCollisionCliClassical iw.1 r S g ss
          [.run evInit, .run evSend] := by
        refine not_readCollisionCliClassical_of_no_recv ?_
        intro ev' out' hev' ⟨_, hcmd'⟩ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
        rcases hev' with h1 | h2
        · injection h1 with h1'; subst h1'; cases hcmd'
        · injection h2 with h2'; subst h2'; cases hcmd'
      obtain ⟨hhead38, hq38, _, _⟩ := msg38_ir_props
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hq38
      rcases hmsg : msg38_ir with _ | ⟨tag, body⟩
      · rw [hmsg] at hp; cases hp
      · have htag : tag ≠ DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag := by
          intro h; apply hhead38; rw [hmsg, h]; rfl
        have hbob_nil : bobDoneBaseKeys (runTrace r ss) = [] := by
          refine bobDoneBaseKeys_nil_of_matchesEventsClassical_no_recv hwf.1 hex.2.2.2 ?_
          intro ev' out' hev' ⟨_, hcmd'⟩ _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hev'
          rcases hev' with h1 | h2
          · injection h1 with h1'; subst h1'; cases hcmd'
          · injection h2 with h2'; subst h2'; cases hcmd'
        have hnkb : ¬ KnownBaseKeyOn iw.1 S g (runTrace r ss) p := by
          rintro ⟨ek, hek, _⟩; rw [hbob_nil] at hek; cases hek
        refine not_nextEventCollidesClassical_recv_preKey_scoped hwf schedFits_evInit_evSend hex
          hnrc₂ rfl hmsg htag (hmsg ▸ hp) hnkb ?_
        intro τ ms hex_cli _ hnb htr hsalts hpre_vis hpt_vis
        obtain ⟨blk₁, hτ, hcs₁, _⟩ :=
          CliCoinSplit.explainsCli_init_send_decomp (by decide) cliCoins0_length hex_cli
        rw [initiateDrawsOfCoins_cliCoins0_eq] at hτ
        subst hτ
        obtain ⟨pre, mid, post, hb, shown, cl, e, c', hms_eq, hc, hmr, hvis, hpre, hmid, hpost,
          hm₀, _hnil, _hex_cli', hx_mem⟩ :=
          split38_decomp_swap_rep_ir_real hcs₁ r S g ms p hfits_real hnb hex_cli hp
        have hnbsc := not_bobStartCollision_xIr_real hcs₁ hfits_real hSpqr hp
          pre mid post hb shown cl e c' hc (hms_eq ▸ hmr) (hms_eq ▸ hvis) hpre hmid hpost hm₀
        subst hms_eq
        let tr₁ := (runMoves pre (setupTrace r)).1
        let o := aliceOut tr₁ (setupSecret r 0) (setupPublic r 2) (setupPublic r 4) (setupPublic r 6) none
        let m₀ := Move.aliceStart r.alice r.bob 4 6 hb shown
        let tr₂ := (runMoves mid (m₀.next tr₁)).1
        let ms' := pre ++ m₀ :: mid ++ .encrypt r.alice (tr₁.length + 8) cl (tr₂.length + 2)
          (some (tr₁.length + 3, tr₁.length + 4)) :: post
        have htr' : runTraceMoves r ms' = runTrace r ss :=
          (CompRVariantFree38.runTrace_split38_swap_eq r pre mid post m₀ r.alice
            (tr₁.length + 8) cl (tr₂.length + 2)
            (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))).symm.trans htr
        have hsalts' : honestSalts r ms' = honestSaltsOf r ss :=
          (honestSalts_split38_swap_eq r pre mid post m₀ r.alice
            (tr₁.length + 8) cl (tr₂.length + 2)
            (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))).symm.trans hsalts
        have hpre' : prefixTerms r (runTrace r ss) (runVis r ms') = prefixTerms r (runTrace r ss) vis :=
          prefixTerms_split38_swap_eq_of_init_send_gen hwf.1 hex.2.2.2 rfl rfl rfl rfl
            runWrapped_evSend rfl hpre hmid hpost hm₀ htr hpre_vis hpt_vis
        have hpt' : plaintextTerms (runVis r ms') = plaintextTerms vis :=
          (plaintextTerms_split38_swap_eq hwf.1 (some (e, c')) (some (tr₁.length + 3, tr₁.length + 4))
            hpre hmid hpost).trans hpt_vis
        have hx' : xIr r tr₁ tr₂ cl ∈ preKeyRepresentations iw.1 r S g ms' (tag :: body) := by
          rwa [← hmsg]
        exact ⟨ms', xIr r tr₁ tr₂ cl, htr', hsalts', hpre', hpt', hx', hnbsc⟩

/-- Refutes `SignalSessionSecureLegacy bytes` from a real-primitive direct-ELF `ImplHalf` on
`ImplicitRejectMacCli`. -/
theorem not_signalSessionSecureReal_of_implHalf {bytes : List (BitVec 8)}
    (hi : ∀ (elf : Arm64.Process.ElfImage) (addrs : CryptoVerification.SignalSession.CliElfAddrs),
      Arm64.Process.ElfImage.parse bytes = .ok elf →
      CryptoVerification.SignalSession.resolveCliElfAddrs bytes elf = .ok addrs →
      (cliCompShapeReal addrs).ImplHalf
        (CliSetupMatchesRealPinned Witnesses.ImplicitRejectMacCli.setup) elf
        Witnesses.ImplicitRejectMacCli.trace) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecureLegacy bytes :=
  not_signalSessionSecureReal_of_realSpec_witness spec_half_real_pinned hi
    coinsFresh_realPinned_implicitRejectMacCli

end Symbolic.BugInjection.Proofs.SyntheticImplicitRejectMac.RealTop
