/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute -- proof-setup: allow-public-import
import ProofLib.IPM
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV2Defs

/-!
# Shared V2 Stack-Padding, Rate-XOR, Squeeze, & Single-Buffer Bridges (`KeccakNeon72Pad`)

Pure and `AtomSep.*` separation-logic helpers shared across the three ProofLib V2 NEON sponge
proofs `KeccakNeon72`, `KeccakNeon136_06`, and `KeccakNeon136_1f` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac AbiCallOk SepProp Entails Reaches ptsTo ptsToUninit
  ptsTo_append ptsToUninit_add sepConj_mono_right sepExists_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AbiVal RegLoc CallSig CallSpec FnSpecAt fnSpecAt_of_abiCallOk_conseq readGpr8)
open VDec.IR (AllocaId Val)
open VDec.V2 (CallCfg wpOps wpOps_storeQ_uninit wpOps_storePairQ_uninit)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState packLane64 unpackLane64 keccakExtractRate keccakAbsorb shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 pack2x64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (
  ext_lane64 lane64_xor
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  KeccakNeonLoadedCtx loadBlock136Atom squeeze2_136Atom
  keccak2_136_06Atom keccak2_136_1fAtom keccak2_72_06Atom
  keccakXorBlock dualLane lane64_dualLane dualLane_zero packDualState
  word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes
  keccak2_136_06Spec keccak2_136_06SingleSpec
  keccak2_136_1fSpec keccak2_136_1fSingleSpec
  keccak2_72_06Spec keccak2_72_06SingleSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  ptsTo_dfracHalve umulh_lsr7_eq_div136 keccakLastBlock keccakLastBlock_length
  stackPadBlock_eq_keccakLastBlock shake256List_32_eq_extract4 shake256List_128_eq_extract16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (scratchSlot128)

/-! ## 1. Descriptor Pair Splitting & Stack Pad-Buffer Assembly -/

theorem ptsTo_keccakSlicePairBytes (desc : BitVec 64) (dq : Dfrac)
    (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    ptsTo desc dq (keccakSlicePairBytes p0 len0 p1 len1) =
      (ptsTo desc dq (leBytes64 p0) ∗
        ptsTo (desc + 8#64) dq (leBytes64 (BitVec.ofNat 64 len0)) ∗
        ptsTo (desc + 16#64) dq (leBytes64 p1) ∗
        ptsTo (desc + 24#64) dq (leBytes64 (BitVec.ofNat 64 len1))) := by
  unfold keccakSlicePairBytes
  rw [List.append_assoc, List.append_assoc]
  have h1 : (leBytes64 p0).length +
      (leBytes64 (BitVec.ofNat 64 len0) ++ (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1))).length ≤ 2 ^ 64 := by
    simp
  have h2 : (leBytes64 (BitVec.ofNat 64 len0)).length +
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 len1)).length ≤ 2 ^ 64 := by
    simp
  have h3 : (leBytes64 p1).length + (leBytes64 (BitVec.ofNat 64 len1)).length ≤ 2 ^ 64 := by
    simp
  rw [ptsTo_append h1, AtomSep.Pure.leBytes64_length,
    ptsTo_append h2, AtomSep.Pure.leBytes64_length,
    ptsTo_append h3, AtomSep.Pure.leBytes64_length]
  simp only [AtomSep.atomAddr_add_off_add]

/-- Pre-`0x80` stack pad buffer (`rem ++ [ds] ++ 0^(rateBytes - 1 - rem.length)`). -/
@[expose] def padPreLast (rateBytes : Nat) (ds : BitVec 8) (rem : List (BitVec 8)) : List (BitVec 8) :=
  rem ++ [ds] ++ List.replicate (rateBytes - 1 - rem.length) 0#8

theorem padPreLast_length {rateBytes : Nat} (ds : BitVec 8) (rem : List (BitVec 8))
    (hlt : rem.length < rateBytes) :
    (padPreLast rateBytes ds rem).length = rateBytes := by
  unfold padPreLast; simp; omega

private theorem zero16_append_eq (base : BitVec 64) {n : Nat} (hn : n + 16 ≤ 2 ^ 64) :
    (ptsTo base .full (List.replicate n 0#8) ∗
      ptsTo (base + BitVec.ofNat 64 n) .full (leBytes128 0#128)) =
    ptsTo base .full (List.replicate (n + 16) 0#8) := by
  have hz16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide
  rw [hz16, show base + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (List.replicate n 0#8).length by simp,
    ← ptsTo_append (by simp; omega), ← List.replicate_add]

theorem zero_pad72_merge_v2 (pad : BitVec 64) :
    (ptsTo pad .full (leBytes128 0#128) ∗
      ptsTo (pad + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 32#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 64#64) .full (leBytes64 0#64)) =
    ptsTo pad .full (List.replicate 72 0#8) := by
  have hz16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide
  have hz8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  conv => lhs; arg 1; arg 1; arg 1; arg 1; rw [hz16]
  rw [zero16_append_eq pad (n := 16) (by decide),
    zero16_append_eq pad (n := 32) (by decide),
    zero16_append_eq pad (n := 48) (by decide),
    hz8, show pad + 64#64 = pad + BitVec.ofNat 64 (List.replicate 64 0#8).length by simp,
    ← ptsTo_append (by decide), ← List.replicate_add]

theorem zero_pad136_merge_v2 (pad : BitVec 64) :
    (ptsTo pad .full (leBytes128 0#128) ∗
      ptsTo (pad + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 32#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 64#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 80#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 96#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 112#64) .full (leBytes128 0#128) ∗
      ptsTo (pad + 128#64) .full (leBytes64 0#64)) =
    ptsTo pad .full (List.replicate 136 0#8) := by
  have hz16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide
  have hz8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ← AtomSep.sepConj_assoc]
  conv => lhs; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; arg 1; rw [hz16]
  rw [zero16_append_eq pad (n := 16) (by decide),
    zero16_append_eq pad (n := 32) (by decide),
    zero16_append_eq pad (n := 48) (by decide),
    zero16_append_eq pad (n := 64) (by decide),
    zero16_append_eq pad (n := 80) (by decide),
    zero16_append_eq pad (n := 96) (by decide),
    zero16_append_eq pad (n := 112) (by decide),
    hz8, show pad + 128#64 = pad + BitVec.ofNat 64 (List.replicate 128 0#8).length by simp,
    ← ptsTo_append (by simp), ← List.replicate_add]

theorem replicate_split_at (pad : BitVec 64) {rateBytes remLen : Nat}
    (hle : remLen ≤ rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (List.replicate rateBytes 0#8) =
      (ptsTo pad .full (List.replicate remLen 0#8) ∗
        ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8)) := by
  have heq : rateBytes = remLen + (rateBytes - remLen) := (Nat.add_sub_of_le hle).symm
  conv => lhs; rw [heq, List.replicate_add]
  rw [ptsTo_append (by simp; omega), List.length_replicate]

theorem pad_pre_strb (pad : BitVec 64) {rateBytes remLen : Nat}
    (hlt : remLen < rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo (pad + BitVec.ofNat 64 remLen) .full (List.replicate (rateBytes - remLen) 0#8) =
      (ptsTo (pad + BitVec.ofNat 64 remLen) .full [0#8] ∗
        ptsTo (pad + BitVec.ofNat 64 (remLen + 1)) .full
          (List.replicate (rateBytes - 1 - remLen) 0#8)) := by
  have hsub : rateBytes - remLen = 1 + (rateBytes - 1 - remLen) := by omega
  rw [hsub, List.replicate_add]
  have hrep1 : List.replicate 1 (0#8) = [0#8] := rfl
  rw [hrep1, ptsTo_append (by simp; omega)]
  simp only [List.length_singleton, AtomSep.atomAddr_add_off_add]

theorem pad_after_strb_merge (pad : BitVec 64) {rateBytes : Nat} (ds : BitVec 8)
    (rem : List (BitVec 8)) (hlt : rem.length < rateBytes) (hbnd : rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full rem ∗
      ptsTo (pad + BitVec.ofNat 64 rem.length) .full [ds] ∗
      ptsTo (pad + BitVec.ofNat 64 (rem.length + 1)) .full
        (List.replicate (rateBytes - 1 - rem.length) 0#8)) =
    ptsTo pad .full (padPreLast rateBytes ds rem) := by
  have ha : pad + BitVec.ofNat 64 (rem.length + 1) =
      (pad + BitVec.ofNat 64 rem.length) + BitVec.ofNat 64 ([ds] : List (BitVec 8)).length := by
    simp only [List.length_singleton, AtomSep.atomAddr_add_off_add]
  rw [ha, ← ptsTo_append (by simp; omega), ← ptsTo_append (by simp; omega)]
  unfold padPreLast; rw [List.append_assoc]

private theorem list_split_last_of_len {xs : List (BitVec 8)} {n : Nat}
    (hn : 0 < n) (hlen : xs.length = n) :
    xs = xs.take (n - 1) ++ [xs.getD (n - 1) 0#8] := by
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    by_cases hi : i < n - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
    · have heq : i = n - 1 := by omega
      subst heq
      rw [List.getElem_append_right (by simp [hlen])]
      simp [hlen, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n - 1 < xs.length by omega)]

theorem pad0_split_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    (ds : BitVec 8) (rem : List (BitVec 8)) (hlt : rem.length < rateBytes)
    (hbnd : rateBytes ≤ 2 ^ 64) :
    ptsTo pad .full (padPreLast rateBytes ds rem) =
      (ptsTo pad .full ((padPreLast rateBytes ds rem).take (rateBytes - 1)) ∗
        ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
          [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8]) := by
  have hlen := padPreLast_length ds rem hlt
  conv => lhs; rw [list_split_last_of_len hrate hlen]
  rw [ptsTo_append (by simp [hlen]; omega)]
  have htake_len : ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length = rateBytes - 1 := by
    simp [hlen]
  rw [htake_len]

theorem padPreLast_or_eq_keccakLastBlock {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    keccakLastBlock rateBytes ds msg := by
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes; rw [Nat.mul_comm] at this; exact this
  have hrem_len : rem.length = msg.length % rateBytes := by simp [rem]; omega
  have hrem_lt : rem.length < rateBytes := by rw [hrem_len]; exact Nat.mod_lt _ hrate
  have hpre_eq : padPreLast rateBytes ds rem =
      rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8 := by
    unfold padPreLast; rw [hrem_len]
  rw [← stackPadBlock_eq_keccakLastBlock hrate hds msg]
  change (padPreLast rateBytes ds rem).take (rateBytes - 1) ++
      [(padPreLast rateBytes ds rem).getD (rateBytes - 1) 0#8 ||| 0x80#8] =
    (rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).set (rateBytes - 1)
      ((rem ++ [ds] ++ List.replicate (rateBytes - 1 - msg.length % rateBytes) 0#8).getD (rateBytes - 1) 0#8 ||| 0x80#8)
  rw [← hpre_eq]
  have hlen := padPreLast_length ds rem hrem_lt
  apply List.ext_getElem
  · simp [hlen]; omega
  · intro i hi1 hi2
    by_cases hi : i < rateBytes - 1
    · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take,
        List.getElem_set_ne (by omega)]
    · have heq : i = rateBytes - 1 := by simp [hlen] at hi2; omega
      subst heq
      rw [List.getElem_append_right (by simp [hlen]), List.getElem_set_self (by omega)]
      simp [hlen]

theorem pad0_merge_last (pad : BitVec 64) {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    (hbnd : rateBytes ≤ 2 ^ 64) :
    (ptsTo pad .full ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) ∗
      ptsTo (pad + BitVec.ofNat 64 (rateBytes - 1)) .full
        [(padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo pad .full (keccakLastBlock rateBytes ds msg) := by
  set rem := msg.drop ((msg.length / rateBytes) * rateBytes)
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : rem.length < rateBytes := by
    have : rem.length = msg.length % rateBytes := by simp [rem]; omega
    rw [this]; exact Nat.mod_lt _ hrate
  have hlen := padPreLast_length ds rem hrem_lt
  have htake_len : ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length = rateBytes - 1 := by
    simp [hlen]
  have ha : pad + BitVec.ofNat 64 (rateBytes - 1) =
      pad + BitVec.ofNat 64 ((padPreLast rateBytes ds rem).take (rateBytes - 1)).length := by
    rw [htake_len]
  rw [ha, ← ptsTo_append (by simp [htake_len]; omega)]
  congr 1
  exact padPreLast_or_eq_keccakLastBlock hrate hds msg

theorem truncate8_or32_0x80 (b : BitVec 8) :
    ((b.zeroExtend 32 ||| 0x80#32).truncate 8) = (b ||| 0x80#8) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [hk]

theorem word128OfBytesLE_replicate_zero (n off : Nat) :
    word128OfBytesLE (List.replicate n 0#8) off = 0#128 := by
  have hgd : ∀ k : Nat, (List.replicate n (0#8 : BitVec 8)).getD k 0#8 = 0#8 := by
    intro k
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < n
    · rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  unfold word128OfBytesLE word64OfBytesLE Arm64.word32OfBytesLE
  simp only [hgd]; rfl

theorem word128OfBytesLE_padPreLast_take {rateBytes : Nat} (hrate : 0 < rateBytes)
    {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8))
    {off : Nat} (hoff : off + 16 ≤ rateBytes - 1) :
    word128OfBytesLE ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)) off =
      word128OfBytesLE (keccakLastBlock rateBytes ds msg) off := by
  have hdiv : (msg.length / rateBytes) * rateBytes + msg.length % rateBytes = msg.length := by
    have := Nat.div_add_mod msg.length rateBytes; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : (msg.drop ((msg.length / rateBytes) * rateBytes)).length < rateBytes := by
    have : (msg.drop ((msg.length / rateBytes) * rateBytes)).length = msg.length % rateBytes := by
      simp; omega
    rw [this]; exact Nat.mod_lt _ hrate
  have hlen := padPreLast_length ds (msg.drop ((msg.length / rateBytes) * rateBytes)) hrem_lt
  have hgd : ∀ k, k < rateBytes - 1 →
      ((padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).take (rateBytes - 1)).getD k 0#8 =
      (keccakLastBlock rateBytes ds msg).getD k 0#8 := by
    intro k hk
    rw [← padPreLast_or_eq_keccakLastBlock hrate hds msg]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [hlen]; omega)]
  unfold word128OfBytesLE word64OfBytesLE Arm64.word32OfBytesLE
  simp only [hgd _ (show off < rateBytes - 1 by omega),
    hgd _ (show off + 1 < rateBytes - 1 by omega),
    hgd _ (show off + 2 < rateBytes - 1 by omega),
    hgd _ (show off + 3 < rateBytes - 1 by omega),
    hgd _ (show off + 4 < rateBytes - 1 by omega),
    hgd _ (show off + 4 + 1 < rateBytes - 1 by omega),
    hgd _ (show off + 4 + 2 < rateBytes - 1 by omega),
    hgd _ (show off + 4 + 3 < rateBytes - 1 by omega),
    hgd _ (show off + 8 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 1 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 2 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 3 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 4 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 4 + 1 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 4 + 2 < rateBytes - 1 by omega),
    hgd _ (show off + 8 + 4 + 3 < rateBytes - 1 by omega)]

theorem leBytes128_zero_eq : leBytes128 0#128 = List.replicate 16 0#8 := by decide

theorem leBytes128_zero_pair_eq : leBytes128 0#128 ++ leBytes128 0#128 = List.replicate 32 0#8 := by decide

theorem leBytes64_zero_eq : leBytes64 0#64 = List.replicate 8 0#8 := by decide

theorem wpOps_storePairQ_uninit_merged {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {aIdx v1Idx v2Idx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} :
    (ptsToUninit (VDec.IR.envGet env aIdx).as64 32 ∗
      (ptsTo (VDec.IR.envGet env aIdx).as64 .full
          (leBytes128 (VDec.IR.envGet env v1Idx).as128 ++
           leBytes128 (VDec.IR.envGet env v2Idx).as128) -∗
        wpOps onExit cfg ab ops env K)) ⊢
    wpOps onExit cfg ab (.storePairQ aIdx v1Idx v2Idx :: ops) env K := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  have hmerge :
      (ptsTo (VDec.IR.envGet env aIdx).as64 .full (leBytes128 (VDec.IR.envGet env v1Idx).as128) ∗
       ptsTo ((VDec.IR.envGet env aIdx).as64 + 16#64) .full (leBytes128 (VDec.IR.envGet env v2Idx).as128)) =
      ptsTo (VDec.IR.envGet env aIdx).as64 .full
        (leBytes128 (VDec.IR.envGet env v1Idx).as128 ++ leBytes128 (VDec.IR.envGet env v2Idx).as128) := by
    rw [show (VDec.IR.envGet env aIdx).as64 + 16#64 =
          (VDec.IR.envGet env aIdx).as64 + BitVec.ofNat 64 (leBytes128 (VDec.IR.envGet env v1Idx).as128).length
          by rw [h16],
        ← ptsTo_append (by simp [h16])]
  refine Entails.trans ?_ (wpOps_storePairQ_uninit (addrIdx := aIdx) (val1Idx := v1Idx) (val2Idx := v2Idx))
  rw [hmerge]
  exact Entails.rfl

theorem wpOps_storeZeroPairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {aIdx v1Idx v2Idx : Nat} {ops : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp}
    (hv1 : (VDec.IR.envGet env v1Idx).as128 = 0#128 := by rfl)
    (hv2 : (VDec.IR.envGet env v2Idx).as128 = 0#128 := by rfl) :
    (ptsToUninit (VDec.IR.envGet env aIdx).as64 32 ∗
      (ptsTo (VDec.IR.envGet env aIdx).as64 .full (List.replicate 32 0#8) -∗
        wpOps onExit cfg ab ops env K)) ⊢
    wpOps onExit cfg ab (.storePairQ aIdx v1Idx v2Idx :: ops) env K := by
  refine Entails.trans ?_ (wpOps_storePairQ_uninit_merged (aIdx := aIdx) (v1Idx := v1Idx) (v2Idx := v2Idx))
  rw [hv1, hv2, leBytes128_zero_pair_eq]
  exact Entails.rfl

theorem ptsTo_replicate_zero_merge (base : BitVec 64) {n m : Nat} (hbnd : n + m ≤ 2 ^ 64) :
    (ptsTo base .full (List.replicate n 0#8) ∗
      ptsTo (base + BitVec.ofNat 64 n) .full (List.replicate m 0#8)) =
    ptsTo base .full (List.replicate (n + m) 0#8) := by
  rw [show base + BitVec.ofNat 64 n = base + BitVec.ofNat 64 (List.replicate n 0#8).length by simp,
    ← ptsTo_append (by simp; omega), ← List.replicate_add]

/-! ## 2. Direct `word128OfBytesLE` / `word64OfBytesLE` Rate-XOR into `dualLane` -/

private theorem lane64_word128_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨0, by decide⟩ = packLane64 bs off := by
  rw [← word64OfBytesLE_eq_packLane64]
  unfold lane64 word128OfBytesLE
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [-BitVec.getLsbD_eq_getElem, hk]

private theorem lane64_word128_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) ⟨1, by decide⟩ = packLane64 bs (off + 8) := by
  rw [← word64OfBytesLE_eq_packLane64]
  unfold lane64 word128OfBytesLE
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [-BitVec.getLsbD_eq_getElem, hk, show ¬ (1 * 64 + k < 64) by omega]

private theorem getD_keccakXorBlock_lt {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s : KeccakState) (blk : List (BitVec 8)) {idx : Nat} (hidx : idx < rateLanes) :
    (keccakXorBlock rateLanes s blk).getD idx 0#64 =
      s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  have h25 : idx < 25 := by omega
  unfold keccakXorBlock Array.getD
  simp [h25, hidx]

theorem getD_keccakXorBlock_ge {rateLanes : Nat}
    (s : KeccakState) (blk : List (BitVec 8)) {idx : Nat} (hge : rateLanes ≤ idx) (h25 : idx < 25) :
    (keccakXorBlock rateLanes s blk).getD idx 0#64 = s.getD idx 0#64 := by
  unfold keccakXorBlock Array.getD
  simp [h25, show ¬ (idx < rateLanes) by omega]

theorem dualLane_keccakXorBlock_ge {rateLanes : Nat}
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) {idx : Nat}
    (hge : rateLanes ≤ idx) (h25 : idx < 25) :
    dualLane s0 s1 idx =
      dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  apply ext_lane64 <;> simp [lane64_dualLane, getD_keccakXorBlock_ge _ _ hge h25]

theorem xor_zip1_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off))
      (dualLane s0 s1 idx) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change AtomSep.evalSimdPermuteVal true 3#2 3#3
      (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off) ^^^ dualLane s0 s1 idx = _
  apply ext_lane64
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_0, getD_keccakXorBlock_lt hrate s0 blk0 hidx,
      hoff, BitVec.xor_comm]
  · rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_0,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff, BitVec.xor_comm]

theorem xor_zip1_dualLane_comm {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (dualLane s0 s1 idx)
      (VDec.IR.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off)) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  rw [← xor_zip1_dualLane hrate s0 s1 blk0 blk1 off idx hoff hidx]
  exact BitVec.xor_comm _ _

theorem xor_zip2_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 8) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (dualLane s0 s1 idx)
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off)) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change dualLane s0 s1 idx ^^^
    AtomSep.evalSimdPermuteVal true 3#2 7#3
      (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off) = _
  apply ext_lane64
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, lane64_word128_1, getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff]
  · rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, lane64_word128_1,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff]

theorem xor_zip2_dualLane_comm {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off + 8) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (VDec.IR.evalSimdPermuteVal true 3#2 7#3
        (word128OfBytesLE blk0 off) (word128OfBytesLE blk1 off))
      (dualLane s0 s1 idx) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  rw [← xor_zip2_dualLane hrate s0 s1 blk0 blk1 off idx hoff hidx]
  exact BitVec.xor_comm _ _

theorem xor_ld1_dualLane {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (Arm64.setSimdLane ((word64OfBytesLE blk0 off).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 off).zeroExtend 128))
      (dualLane s0 s1 idx) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  change Arm64.setSimdLane ((word64OfBytesLE blk0 off).zeroExtend 128) 64 1
      ((word64OfBytesLE blk1 off).zeroExtend 128) ^^^ dualLane s0 s1 idx = _
  apply ext_lane64
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock_lt hrate s0 blk0 hidx, hoff, BitVec.xor_comm]
  · rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, word64OfBytesLE_eq_packLane64,
      getD_keccakXorBlock_lt hrate s1 blk1 hidx, hoff, BitVec.xor_comm]

theorem xor_ld1_dualLane_comm {rateLanes : Nat} (hrate : rateLanes ≤ 25)
    (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) (off idx : Nat)
    (hoff : 8 * idx = off) (hidx : idx < rateLanes) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5
      (dualLane s0 s1 idx)
      (Arm64.setSimdLane ((word64OfBytesLE blk0 off).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 off).zeroExtend 128)) 0#128 =
    dualLane (keccakXorBlock rateLanes s0 blk0) (keccakXorBlock rateLanes s1 blk1) idx := by
  rw [← xor_ld1_dualLane hrate s0 s1 blk0 blk1 off idx hoff hidx]
  exact BitVec.xor_comm _ _

/-! ## 3. V2 64-Byte (`SHA3-512`) and 32-Byte (`SHA3-256`) Squeeze Merges -/

private theorem zip1_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s0.getD i 0#64) ++ unpackLane64 (s0.getD j 0#64) := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) = _
  rw [zip1_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD i 0#64 else s0.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem zip2_dualLanes_eq (s0 s1 : KeccakState) (i j : Nat) :
    leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) =
      unpackLane64 (s1.getD i 0#64) ++ unpackLane64 (s1.getD j 0#64) := by
  change leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 i) (dualLane s0 s1 j)) = _
  rw [zip2_2d_pack]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 i) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 j) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD i 0#64 else s1.getD j 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]

private theorem ptsTo_merge4x16 (out : BitVec 64) (a b c d : BitVec 128) :
    (ptsTo out .full (leBytes128 a) ∗
      ptsTo (out + 16#64) .full (leBytes128 b) ∗
      ptsTo (out + 32#64) .full (leBytes128 c) ∗
      ptsTo (out + 48#64) .full (leBytes128 d)) =
    ptsTo out .full (leBytes128 a ++ leBytes128 b ++ leBytes128 c ++ leBytes128 d) := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc]
  rw [show out + 16#64 = out + BitVec.ofNat 64 (leBytes128 a).length by rw [h16],
    ← ptsTo_append (by simp [h16]),
    show out + 32#64 = out + BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b).length by simp [h16],
    ← ptsTo_append (by simp [h16]),
    show out + 48#64 = out + BitVec.ofNat 64 (leBytes128 a ++ leBytes128 b ++ leBytes128 c).length by simp [h16],
    ← ptsTo_append (by simp [h16])]

theorem squeeze64_s0_merge_v2 (out0 : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo out0 .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (out0 + 16#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 2) (dualLane s0 s1 3))) ∗
      ptsTo (out0 + 32#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 4) (dualLane s0 s1 5))) ∗
      ptsTo (out0 + 48#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 6) (dualLane s0 s1 7)))) =
    ptsTo out0 .full ((keccakExtractRate 9 s0).take 64) := by
  rw [ptsTo_merge4x16]
  congr 1
  rw [zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq, zip1_dualLanes_eq]
  unfold keccakExtractRate
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  set pfx := unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
    (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
    (unpackLane64 (s0.getD 4 0#64) ++ (unpackLane64 (s0.getD 5 0#64) ++
    (unpackLane64 (s0.getD 6 0#64) ++ unpackLane64 (s0.getD 7 0#64)))))))
  have hpfx : pfx.length = 64 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
      (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
      (unpackLane64 (s0.getD 4 0#64) ++ (unpackLane64 (s0.getD 5 0#64) ++
      (unpackLane64 (s0.getD 6 0#64) ++ (unpackLane64 (s0.getD 7 0#64) ++
      unpackLane64 (s0.getD 8 0#64))))))))) = pfx ++ unpackLane64 (s0.getD 8 0#64) := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze64_s1_merge_v2 (out1 : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo out1 .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (out1 + 16#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 2) (dualLane s0 s1 3))) ∗
      ptsTo (out1 + 32#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 4) (dualLane s0 s1 5))) ∗
      ptsTo (out1 + 48#64) .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 6) (dualLane s0 s1 7)))) =
    ptsTo out1 .full ((keccakExtractRate 9 s1).take 64) := by
  rw [ptsTo_merge4x16]
  congr 1
  rw [zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq, zip2_dualLanes_eq]
  unfold keccakExtractRate
  rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  set pfx := unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
    (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
    (unpackLane64 (s1.getD 4 0#64) ++ (unpackLane64 (s1.getD 5 0#64) ++
    (unpackLane64 (s1.getD 6 0#64) ++ unpackLane64 (s1.getD 7 0#64)))))))
  have hpfx : pfx.length = 64 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
      (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
      (unpackLane64 (s1.getD 4 0#64) ++ (unpackLane64 (s1.getD 5 0#64) ++
      (unpackLane64 (s1.getD 6 0#64) ++ (unpackLane64 (s1.getD 7 0#64) ++
      unpackLane64 (s1.getD 8 0#64))))))))) = pfx ++ unpackLane64 (s1.getD 8 0#64) := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze32_s0_merge_v2 (out0 : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo out0 .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (out0 + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo out0 .full ((keccakExtractRate 17 s0).take 32) := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  rw [show out0 + 16#64 = out0 + BitVec.ofNat 64
        (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 0) (dualLane s0 s1 1))).length by rw [h16],
    ← ptsTo_append (by simp [h16])]
  congr 1
  rw [zip1_dualLanes_eq, ld2_2d_s0]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 2) ⟨0, by decide⟩
      else lane64 (dualLane s0 s1 3) ⟨0, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s0.getD 2 0#64 else s0.getD 3 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]
  unfold keccakExtractRate
  rw [show List.range 17 = 0 :: 1 :: 2 :: 3 :: (List.range 13).map (· + 4) from rfl]
  simp only [List.map, List.flatten_cons, List.append_assoc]
  set pfx := unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
    (unpackLane64 (s0.getD 2 0#64) ++ unpackLane64 (s0.getD 3 0#64)))
  have hpfx : pfx.length = 32 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s0.getD 0 0#64) ++ (unpackLane64 (s0.getD 1 0#64) ++
      (unpackLane64 (s0.getD 2 0#64) ++ (unpackLane64 (s0.getD 3 0#64) ++
      ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s0.getD idx 0#64)).flatten)))) =
      pfx ++ ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s0.getD idx 0#64)).flatten := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

theorem squeeze32_s1_merge_v2 (out1 : BitVec 64) (s0 s1 : KeccakState) :
    (ptsTo out1 .full (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))) ∗
      ptsTo (out1 + 16#64) .full
        (leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 2) (dualLane s0 s1 3) 0#128 0#128))) =
    ptsTo out1 .full ((keccakExtractRate 17 s1).take 32) := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  rw [show out1 + 16#64 = out1 + BitVec.ofNat 64
        (leBytes128 (VDec.IR.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 0) (dualLane s0 s1 1))).length by rw [h16],
    ← ptsTo_append (by simp [h16])]
  congr 1
  rw [zip2_dualLanes_eq, ld2_2d_s1]
  have h : (pack2x64 fun l => if l.val = 0 then lane64 (dualLane s0 s1 2) ⟨1, by decide⟩
      else lane64 (dualLane s0 s1 3) ⟨1, by decide⟩) =
    (pack2x64 fun l => if l.val = 0 then s1.getD 2 0#64 else s1.getD 3 0#64) := by
    apply ext_lane64 <;> simp [lane64_pack2x64, lane64_dualLane]
  rw [h, leBytes128_pack2x64]
  unfold keccakExtractRate
  rw [show List.range 17 = 0 :: 1 :: 2 :: 3 :: (List.range 13).map (· + 4) from rfl]
  simp only [List.map, List.flatten_cons, List.append_assoc]
  set pfx := unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
    (unpackLane64 (s1.getD 2 0#64) ++ unpackLane64 (s1.getD 3 0#64)))
  have hpfx : pfx.length = 32 := by simp [pfx, unpackLane64]
  have hrhs : (unpackLane64 (s1.getD 0 0#64) ++ (unpackLane64 (s1.getD 1 0#64) ++
      (unpackLane64 (s1.getD 2 0#64) ++ (unpackLane64 (s1.getD 3 0#64) ++
      ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s1.getD idx 0#64)).flatten)))) =
      pfx ++ ((List.range 13).map (· + 4) |>.map fun idx => unpackLane64 (s1.getD idx 0#64)).flatten := by
    simp [pfx, List.append_assoc]
  rw [hrhs, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-! ## 4. Generic Single-Buffer (`p0 = p1`) Corollaries from 2-Buffer `AbiCallOk` -/

theorem single_of_dual_72_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_72_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_72_06SingleSpec dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_72_06Spec, keccak2_72_06SingleSpec] at hcall ⊢
  have hpeq :
      (msg.length < 72 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      (msg.length = msg.length ∧ msg.length < 72 ∧
        p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1, h2, h2⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]; sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]; sep_frame

theorem single_of_dual_136_06 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06Spec dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_06Atom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_06SingleSpec dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_136_06Spec, keccak2_136_06SingleSpec] at hcall ⊢
  have hpeq :
      (msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      (msg.length = msg.length ∧ msg.length < 2 ^ 32 ∧
        p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h1, h2⟩ => ⟨rfl, h1, h2, h2⟩, fun ⟨_, h1, h2, _⟩ => ⟨h1, h2⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]; sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]; sep_frame

theorem single_of_dual_136_1f {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {outLen : Nat} {dqDesc dq : Dfrac} {p : BitVec 64} {msg : List (BitVec 8)}
    (h2 : AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSpec outLen dqDesc (KeccakNeonPermuteBase.dfracHalve dq)
        (KeccakNeonPermuteBase.dfracHalve dq) p p msg msg)) :
    AbiCallOk onExit (pl.atomAddr keccak2_136_1fAtom.id) (KeccakNeonLoadedCtx pl)
      (keccak2_136_1fSingleSpec outLen dqDesc dq p msg) := by
  intro rb cap hsp hcap
  have hcall := h2 rb cap hsp hcap
  dsimp only [keccak2_136_1fSpec, keccak2_136_1fSingleSpec] at hcall ⊢
  have hpeq :
      ((outLen = 32 ∨ outLen = 128) ∧ rb.x2 = BitVec.ofNat 64 outLen ∧
        rb.x4 = BitVec.ofNat 64 outLen ∧ msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64) =
      ((outLen = 32 ∨ outLen = 128) ∧ rb.x2 = BitVec.ofNat 64 outLen ∧
        rb.x4 = BitVec.ofNat 64 outLen ∧ msg.length = msg.length ∧
        msg.length < 2 ^ 32 ∧ p.toNat + msg.length ≤ 2 ^ 64 ∧ p.toNat + msg.length ≤ 2 ^ 64) :=
    propext ⟨fun ⟨h0, h1, h2, h3, h4⟩ => ⟨h0, h1, h2, rfl, h3, h4, h4⟩,
             fun ⟨h0, h1, h2, _, h3, h4, _⟩ => ⟨h0, h1, h2, h3, h4⟩⟩
  refine Reaches.mono_post ?_ (Reaches.mono_pre ?_ hcall)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    rw [ptsTo_dfracHalve p dq msg]; sep_frame
  · rw [hpeq, ptsTo_dfracHalve p dq msg]; sep_frame

/-! ## 5. Shared Rate-`136` State, Frame, Padding, Arithmetic, & Callee-Call Helpers -/

/-- `25` individual `16`-byte lane slots for `packDualState s0 s1` (`400` B). -/
@[expose] def dualSlots25 (base : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo base .full (leBytes128 (dualLane s0 s1 0)) ∗
  ptsTo (base + 16#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (base + 32#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (base + 48#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (base + 64#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (base + 80#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (base + 96#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (base + 112#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (base + 128#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (base + 144#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (base + 160#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (base + 176#64) .full (leBytes128 (dualLane s0 s1 11)) ∗
  ptsTo (base + 192#64) .full (leBytes128 (dualLane s0 s1 12)) ∗
  ptsTo (base + 208#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (base + 224#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
  ptsTo (base + 240#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (base + 256#64) .full (leBytes128 (dualLane s0 s1 16)) ∗
  ptsTo (base + 272#64) .full (leBytes128 (dualLane s0 s1 17)) ∗
  ptsTo (base + 288#64) .full (leBytes128 (dualLane s0 s1 18)) ∗
  ptsTo (base + 304#64) .full (leBytes128 (dualLane s0 s1 19)) ∗
  ptsTo (base + 320#64) .full (leBytes128 (dualLane s0 s1 20)) ∗
  ptsTo (base + 336#64) .full (leBytes128 (dualLane s0 s1 21)) ∗
  ptsTo (base + 352#64) .full (leBytes128 (dualLane s0 s1 22)) ∗
  ptsTo (base + 368#64) .full (leBytes128 (dualLane s0 s1 23)) ∗
  ptsTo (base + 384#64) .full (leBytes128 (dualLane s0 s1 24))

theorem ptsTo_packDualState_eq_dualSlots25 (base : BitVec 64) (s0 s1 : KeccakState) :
    ptsTo base .full (packDualState s0 s1) = dualSlots25 base s0 s1 := by
  have h16 : ∀ x : BitVec 128, (leBytes128 x).length = 16 := AtomSep.Pure.leBytes128_length
  have hstep : ∀ (off : Nat) (a : BitVec 128) (rest : List (BitVec 8)),
      16 + rest.length ≤ 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 a ++ rest) =
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 a) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 16)) .full rest) := fun off a rest h => by
    rw [ptsTo_append (by rw [h16]; exact h), h16, AtomSep.atomAddr_add_off_add]
  have hexpand : packDualState s0 s1 =
      leBytes128 (dualLane s0 s1 0) ++ (leBytes128 (dualLane s0 s1 1) ++
      (leBytes128 (dualLane s0 s1 2) ++ (leBytes128 (dualLane s0 s1 3) ++
      (leBytes128 (dualLane s0 s1 4) ++ (leBytes128 (dualLane s0 s1 5) ++
      (leBytes128 (dualLane s0 s1 6) ++ (leBytes128 (dualLane s0 s1 7) ++
      (leBytes128 (dualLane s0 s1 8) ++ (leBytes128 (dualLane s0 s1 9) ++
      (leBytes128 (dualLane s0 s1 10) ++ (leBytes128 (dualLane s0 s1 11) ++
      (leBytes128 (dualLane s0 s1 12) ++ (leBytes128 (dualLane s0 s1 13) ++
      (leBytes128 (dualLane s0 s1 14) ++ (leBytes128 (dualLane s0 s1 15) ++
      (leBytes128 (dualLane s0 s1 16) ++ (leBytes128 (dualLane s0 s1 17) ++
      (leBytes128 (dualLane s0 s1 18) ++ (leBytes128 (dualLane s0 s1 19) ++
      (leBytes128 (dualLane s0 s1 20) ++ (leBytes128 (dualLane s0 s1 21) ++
      (leBytes128 (dualLane s0 s1 22) ++ (leBytes128 (dualLane s0 s1 23) ++
       leBytes128 (dualLane s0 s1 24)))))))))))))))))))))))) := by
    unfold packDualState
    rw [show List.range 25 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
        13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] from rfl]
    simp only [List.map, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hexpand]; unfold dualSlots25
  rw [show base = base + BitVec.ofNat 64 0 by simp]
  iterate 24 (rw [hstep _ _ _ (by simp only [List.length_append, h16]; decide)])
  simp only [BitVec.add_zero]

theorem merge_zero_state400_16s (base : BitVec 64) :
    (ptsTo base .full (leBytes128 0#128) ∗
     ptsTo (base + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 32#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 64#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 80#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 96#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 112#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 128#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 144#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 160#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 176#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 192#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 208#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 224#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 240#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 256#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 272#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 288#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 304#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 320#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 336#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 352#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 368#64) .full (leBytes128 0#128) ∗
     ptsTo (base + 384#64) .full (leBytes128 0#128)) =
    ptsTo base .full (packDualState keccakZeroState keccakZeroState) := by
  rw [ptsTo_packDualState_eq_dualSlots25]; unfold dualSlots25; simp only [dualLane_zero]

theorem split_uninit_state400 (base : BitVec 64) :
    ptsToUninit base 400 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 32 ∗ ptsToUninit (base + 48#64) 32 ∗
       ptsToUninit (base + 80#64) 32 ∗ ptsToUninit (base + 112#64) 32 ∗
       ptsToUninit (base + 144#64) 32 ∗ ptsToUninit (base + 176#64) 32 ∗
       ptsToUninit (base + 208#64) 32 ∗ ptsToUninit (base + 240#64) 32 ∗
       ptsToUninit (base + 272#64) 32 ∗ ptsToUninit (base + 304#64) 32 ∗
       ptsToUninit (base + 336#64) 32 ∗ ptsToUninit (base + 368#64) 32) := by
  rw [show (400 : Nat) = 16 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + (32 + 32))))))))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

theorem split_uninit_864 (ab0 : BitVec 64) :
    ptsToUninit ab0 864 =
      (ptsToUninit ab0 128 ∗ ptsToUninit (ab0 + 128#64) 48 ∗
       ptsToUninit (ab0 + 176#64) 400 ∗
       ptsToUninit (ab0 + 576#64) 136 ∗ ptsToUninit (ab0 + 712#64) 8 ∗
       ptsToUninit (ab0 + 720#64) 136 ∗ ptsToUninit (ab0 + 856#64) 8) := by
  rw [show (864 : Nat) = 128 + (48 + (400 + (136 + (8 + (136 + 8))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

theorem split_uninit_136_128_8 (pad : BitVec 64) :
    ptsToUninit pad 136 = (ptsToUninit pad 128 ∗ ptsToUninit (pad + 128#64) 8) := by
  rw [show (136 : Nat) = 128 + 8 from rfl, ptsToUninit_add (by decide)]

theorem split_uninit_128_4x32 (pad : BitVec 64) :
    ptsToUninit pad 128 =
      (ptsToUninit pad 32 ∗ ptsToUninit (pad + 32#64) 32 ∗
       ptsToUninit (pad + 64#64) 32 ∗ ptsToUninit (pad + 96#64) 32) := by
  rw [show (128 : Nat) = 32 + (32 + (32 + 32)) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

theorem merge_zero_136_32s (pad : BitVec 64) :
    (ptsTo pad .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 32#64) .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 64#64) .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 96#64) .full (List.replicate 32 0#8) ∗
     ptsTo (pad + 128#64) .full (List.replicate 8 0#8)) =
    ptsTo pad .full (List.replicate 136 0#8) := by
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc,
    ptsTo_replicate_zero_merge pad (n := 32) (m := 32) (by decide),
    ptsTo_replicate_zero_merge pad (n := 64) (m := 32) (by decide),
    ptsTo_replicate_zero_merge pad (n := 96) (m := 32) (by decide),
    ptsTo_replicate_zero_merge pad (n := 128) (m := 8) (by decide)]

theorem split_uninit_48_3x16 (base : BitVec 64) :
    ptsToUninit base 48 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16) := by
  rw [show (48 : Nat) = 16 + (16 + 16) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

theorem split_uninit_128_8x16 (base : BitVec 64) :
    ptsToUninit base 128 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
       ptsToUninit (base + 64#64) 16 ∗ ptsToUninit (base + 80#64) 16 ∗
       ptsToUninit (base + 96#64) 16 ∗ ptsToUninit (base + 112#64) 16) := by
  rw [show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  repeat rw [ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

theorem ptsTo_split_drop (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8)) (k : Nat)
    (hk : k ≤ msg.length) (hbnd : msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (msg.drop k)) := by
  have htake : (msg.take k).length = k := by simp; omega
  have hdrop : (msg.drop k).length = msg.length - k := List.length_drop
  conv => lhs; rw [← List.take_append_drop k msg]
  rw [ptsTo_append (by rw [htake, hdrop]; omega), htake]

theorem ptsTo_split_block136 (p : BitVec 64) (dq : Dfrac) (msg : List (BitVec 8)) (k : Nat)
    (hk : (k + 1) * 136 ≤ msg.length) (hbnd : msg.length ≤ 2 ^ 64) :
    ptsTo p dq msg =
      (ptsTo p dq (msg.take (k * 136)) ∗
       ptsTo (p + BitVec.ofNat 64 (136 * k)) dq ((msg.drop (k * 136)).take 136) ∗
       ptsTo (p + BitVec.ofNat 64 ((k + 1) * 136)) dq (msg.drop ((k + 1) * 136))) := by
  have h1 : k * 136 ≤ msg.length := by omega
  rw [ptsTo_split_drop p dq msg (k * 136) h1 hbnd]
  have h2 : 136 ≤ (msg.drop (k * 136)).length := by simp; omega
  rw [ptsTo_split_drop (p + BitVec.ofNat 64 (k * 136)) dq (msg.drop (k * 136)) 136 h2 (by simp; omega)]
  rw [List.drop_drop, AtomSep.atomAddr_add_off_add, Nat.mul_comm k 136,
    show 136 * k + 136 = (k + 1) * 136 by omega]

/-- Split a `136`-byte `ptsTo` block into `8 × 16`-byte `leBytes128` + `1 × 8`-byte `leBytes64`. -/
@[expose] def blk136Slots (pad : BitVec 64) (blk : List (BitVec 8)) : SepProp :=
  ptsTo pad .full (leBytes128 (word128OfBytesLE blk 0)) ∗
  ptsTo (pad + 16#64) .full (leBytes128 (word128OfBytesLE blk 16)) ∗
  ptsTo (pad + 32#64) .full (leBytes128 (word128OfBytesLE blk 32)) ∗
  ptsTo (pad + 48#64) .full (leBytes128 (word128OfBytesLE blk 48)) ∗
  ptsTo (pad + 64#64) .full (leBytes128 (word128OfBytesLE blk 64)) ∗
  ptsTo (pad + 80#64) .full (leBytes128 (word128OfBytesLE blk 80)) ∗
  ptsTo (pad + 96#64) .full (leBytes128 (word128OfBytesLE blk 96)) ∗
  ptsTo (pad + 112#64) .full (leBytes128 (word128OfBytesLE blk 112)) ∗
  ptsTo (pad + 128#64) .full (leBytes64 (word64OfBytesLE blk 128))

private theorem leBytes128_word128OfBytesLE_slice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  exact AtomSep.Pure.leBytes128_word128OfBytesLE h

private theorem leBytes64_word64OfBytesLE_slice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = (bs.drop off).take 8 := by
  exact AtomSep.Pure.leBytes64_word64OfBytesLE h

theorem ptsTo_blk136_eq_slots (pad : BitVec 64) (blk : List (BitVec 8)) (hlen : blk.length = 136) :
    ptsTo pad .full blk = blk136Slots pad blk := by
  have hstep : ∀ (off : Nat), off + 16 ≤ 136 →
      ptsTo (pad + BitVec.ofNat 64 off) .full (blk.drop off) =
      (ptsTo (pad + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE blk off)) ∗
        ptsTo (pad + BitVec.ofNat 64 (off + 16)) .full (blk.drop (off + 16))) := by
    intro off hoff
    rw [leBytes128_word128OfBytesLE_slice (by omega),
      ptsTo_split_drop (pad + BitVec.ofNat 64 off) .full (blk.drop off) 16 (by simp [hlen]; omega) (by simp [hlen]; omega),
      List.drop_drop, AtomSep.atomAddr_add_off_add]
  unfold blk136Slots
  conv => lhs; rw [show pad = pad + BitVec.ofNat 64 0 by simp, show blk = blk.drop 0 by simp]
  rw [hstep 0 (by decide), hstep 16 (by decide), hstep 32 (by decide), hstep 48 (by decide),
    hstep 64 (by decide), hstep 80 (by decide), hstep 96 (by decide), hstep 112 (by decide)]
  rw [leBytes64_word64OfBytesLE_slice (by omega),
    List.take_of_length_le (by simp [hlen])]
  simp only [BitVec.add_zero]

theorem blk136Slots_bupd_uninit (pad : BitVec 64) (blk : List (BitVec 8)) (hlen : blk.length = 136) :
    blk136Slots pad blk ⊢ |==> ptsToUninit pad 136 := by
  rw [← ptsTo_blk136_eq_slots pad blk hlen]
  exact MlKemV2Defs.ptsTo_to_uninit_exact hlen

theorem pad136_prelast_split_slots (pad : BitVec 64) {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8)
    (msg : List (BitVec 8)) :
    let rem := msg.drop ((msg.length / 136) * 136)
    let pre := padPreLast 136 ds rem
    let blk := keccakLastBlock 136 ds msg
    ptsTo pad .full (pre.take 135) =
      (ptsTo pad .full (leBytes128 (word128OfBytesLE blk 0)) ∗
       ptsTo (pad + 16#64) .full (leBytes128 (word128OfBytesLE blk 16)) ∗
       ptsTo (pad + 32#64) .full (leBytes128 (word128OfBytesLE blk 32)) ∗
       ptsTo (pad + 48#64) .full (leBytes128 (word128OfBytesLE blk 48)) ∗
       ptsTo (pad + 64#64) .full (leBytes128 (word128OfBytesLE blk 64)) ∗
       ptsTo (pad + 80#64) .full (leBytes128 (word128OfBytesLE blk 80)) ∗
       ptsTo (pad + 96#64) .full (leBytes128 (word128OfBytesLE blk 96)) ∗
       ptsTo (pad + 112#64) .full (leBytes128 (word128OfBytesLE blk 112)) ∗
       ptsTo (pad + 128#64) .full ((pre.take 135).drop 128)) := by
  dsimp only
  set rem := msg.drop ((msg.length / 136) * 136)
  set pre := padPreLast 136 ds rem
  set blk := keccakLastBlock 136 ds msg
  have hdiv : (msg.length / 136) * 136 + msg.length % 136 = msg.length := by
    have := Nat.div_add_mod msg.length 136; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : rem.length < 136 := by
    have : rem.length = msg.length % 136 := by simp [rem]; omega
    rw [this]; exact Nat.mod_lt _ (by decide)
  have hpre_len : pre.length = 136 := padPreLast_length ds rem hrem_lt
  have ht_len : (pre.take 135).length = 135 := by simp [hpre_len]
  have hstep : ∀ (off : Nat), off + 16 ≤ 128 →
      ptsTo (pad + BitVec.ofNat 64 off) .full ((pre.take 135).drop off) =
      (ptsTo (pad + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE blk off)) ∗
        ptsTo (pad + BitVec.ofNat 64 (off + 16)) .full ((pre.take 135).drop (off + 16))) := by
    intro off hoff
    have hw : word128OfBytesLE (pre.take 135) off = word128OfBytesLE blk off :=
      word128OfBytesLE_padPreLast_take (rateBytes := 136) (by decide) hds msg (by omega)
    rw [← hw, leBytes128_word128OfBytesLE_slice (by omega),
      ptsTo_split_drop (pad + BitVec.ofNat 64 off) .full ((pre.take 135).drop off) 16 (by simp [ht_len]; omega) (by simp [ht_len]; omega),
      List.drop_drop, AtomSep.atomAddr_add_off_add]
  conv => lhs; rw [show pad = pad + BitVec.ofNat 64 0 by simp,
    show pre.take 135 = (pre.take 135).drop 0 by simp]
  rw [hstep 0 (by decide), hstep 16 (by decide), hstep 32 (by decide), hstep 48 (by decide),
    hstep 64 (by decide), hstep 80 (by decide), hstep 96 (by decide), hstep 112 (by decide)]
  simp only [BitVec.add_zero]

theorem pad136_merge_tail8 (pad : BitVec 64) {ds : BitVec 8} (hds : ds &&& 0x80#8 = 0#8)
    (msg : List (BitVec 8)) :
    let rem := msg.drop ((msg.length / 136) * 136)
    let pre := padPreLast 136 ds rem
    (ptsTo (pad + 128#64) .full ((pre.take 135).drop 128) ∗
     ptsTo (pad + 135#64) .full [pre.getD 135 0#8 ||| 0x80#8]) =
    ptsTo (pad + 128#64) .full (leBytes64 (word64OfBytesLE (keccakLastBlock 136 ds msg) 128)) := by
  dsimp only
  set rem := msg.drop ((msg.length / 136) * 136)
  set pre := padPreLast 136 ds rem
  have hdiv : (msg.length / 136) * 136 + msg.length % 136 = msg.length := by
    have := Nat.div_add_mod msg.length 136; rw [Nat.mul_comm] at this; exact this
  have hrem_lt : rem.length < 136 := by
    have : rem.length = msg.length % 136 := by simp [rem]; omega
    rw [this]; exact Nat.mod_lt _ (by decide)
  have hpre_len : pre.length = 136 := padPreLast_length ds rem hrem_lt
  have h7 : ((pre.take 135).drop 128).length = 7 := by simp [hpre_len]
  rw [show pad + 135#64 = (pad + 128#64) + BitVec.ofNat 64 ((pre.take 135).drop 128).length by
      rw [h7, AtomSep.atomAddr_add_off_add],
    ← ptsTo_append (by simp [h7])]
  congr 1
  have hblk_len : (keccakLastBlock 136 ds msg).length = 136 := keccakLastBlock_length 136 ds msg
  have hfull := padPreLast_or_eq_keccakLastBlock (rateBytes := 136) (by decide) hds msg
  have hle128 : 128 ≤ (List.take (136 - 1) pre).length := by simp [hpre_len]
  conv =>
    rhs
    rw [leBytes64_word64OfBytesLE_slice (by omega),
      List.take_of_length_le (by simp [hblk_len]), ← hfull]
  change (pre.take 135).drop 128 ++ [pre.getD 135 0#8 ||| 0x80#8] =
    (pre.take (136 - 1) ++ [pre.getD (136 - 1) 0#8 ||| 0x80#8]).drop 128
  rw [List.drop_append_of_le_length hle128]

theorem umulh_lsr7_magic_eq_div136 {n : Nat} (hlt : n < 2 ^ 32) :
    (((((BitVec.ofNat 64 n).zeroExtend 128 *
        (((0xf0f0f0f0f0f0f0f0#64 &&& 0xffffffffffff0000#64) ||| 0xf0f1#64) : BitVec 64).zeroExtend 128) >>> 64).truncate 64) >>> 7) =
    BitVec.ofNat 64 (n / 136) := by
  have hc : ((0xf0f0f0f0f0f0f0f0#64 : BitVec 64) &&& 0xffffffffffff0000#64) ||| 0xf0f1#64 =
      0xf0f0f0f0f0f0f0f1#64 := by decide
  rw [hc]; exact umulh_lsr7_eq_div136 hlt

theorem condHolds_CC_lt136_iff {n : Nat} (hlt : n < 2 ^ 32) :
    Arm64.ConditionHolds .CC (AtomSep.subPState (BitVec.ofNat 64 n) 0x88#64) = decide (n < 136) := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_c, BitVec.le_def]
  have h1 : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h2 : (0x88#64 : BitVec 64).toNat = 136 := rfl
  rw [h1, h2]
  by_cases h : n < 136 <;> simp [h]
  omega

theorem condHolds_HI_self_false (x : BitVec 64) :
    Arm64.ConditionHolds .HI (AtomSep.subPState x x) = false := by
  simp [Arm64.ConditionHolds, AtomSep.subPState_z]

theorem condHolds_NE_sub_eq_decide {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Arm64.ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) =
      decide (a ≠ b) := by
  simp only [Arm64.ConditionHolds, AtomSep.subPState_z]
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro heq
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
      exact h htn
    simp [h, hne]

theorem bv64_sub_of_le_nat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt ha
  have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
  have hab' : (a - b) % 2 ^ 64 = a - b := Nat.mod_eq_of_lt (by omega)
  rw [ha', hb', hab', show 2 ^ 64 - b + a = 2 ^ 64 + (a - b) by omega, Nat.add_mod_left, hab']

theorem rem136_src_bound {p : BitVec 64} {len q : Nat}
    (hle : q * 136 ≤ len) (hp_bnd : p.toNat + len ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 (136 * q)).toNat + (len - q * 136) ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h136 : 136 * q < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h136, Nat.mul_comm 136 q]
  have hlt : p.toNat + q * 136 < 2 ^ 64 ∨ p.toNat + q * 136 = 2 ^ 64 := by omega
  rcases hlt with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have : len - q * 136 = 0 := by omega
    rw [this]; omega

/-- Direct V2 `CallSpec` (`3` GPR args, `0` ret regs, `stackNeed = 16`) for `load_block<136>`. -/
@[expose] def loadBlock136CallSpec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : CallSpec where
  sig := CallSig.c 3 0 16
  pre := fun args =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let desc := (args.getD 1 (.gpr 0#64)).as64
    let offv := (args.getD 2 (.gpr 0#64)).as64
    ⌜offv = BitVec.ofNat 64 off ∧
      blk0.length = 136 ∧ blk1.length = 136 ∧
      off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧
      len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
      p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
    ptsTo st .full (packDualState s0 s1) ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
  post := fun args _ =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let desc := (args.getD 1 (.gpr 0#64)).as64
    ptsTo st .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
    ptsTo desc dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1

private theorem gprs3_eq_pad : RegLoc.gprs 3 = [.x 0, .x 1, .x 2] := by
  simp [RegLoc.gprs, List.finRange]

private theorem gprs6_eq_pad : RegLoc.gprs 6 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] := by
  simp [RegLoc.gprs, List.finRange]

theorem fnSpecAt_loadBlock136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {dqDesc dq0 dq1 : Dfrac} {p0 : BitVec 64} {len0 : Nat} {p1 : BitVec 64} {len1 off : Nat}
    {s0 s1 : KeccakState} {blk0 blk1 : List (BitVec 8)} :
    CodeAtomLoaded loadBlock136Atom pl ⊢
      FnSpecAt onExit (pl.atomAddr loadBlock136Atom.id)
        (loadBlock136CallSpec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  have hok := KeccakNeonLoadSqueeze.load_block_136_atom_ok onExit pl dqDesc dq0 dq1
    p0 len0 p1 len1 off s0 s1 blk0 blk1
  unfold KeccakNeonLoadSqueeze.LoadBlock136Ctx at hok
  refine fnSpecAt_of_abiCallOk_conseq (by dsimp [KeccakNeonLoadSqueeze.loadBlock136Spec, loadBlock136CallSpec, CallSig.c]; omega) ?_ ?_ hok
  · intro rb
    dsimp only [loadBlock136CallSpec, KeccakNeonLoadSqueeze.loadBlock136Spec, CallSig.readArgs, CallSig.c]
    rw [gprs3_eq_pad]
    dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
    exact Entails.rfl
  · intro rb _ _
    dsimp only [loadBlock136CallSpec, KeccakNeonLoadSqueeze.loadBlock136Spec, CallSig.readArgs, CallSig.c]
    rw [gprs3_eq_pad]
    dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
    exact Entails.rfl

/-- Direct V2 `CallSpec` (`6` GPR args, `1` ret reg, `stackNeed = 96`) for `squeeze2<136>`. -/
@[expose] def squeeze2_136_CallSpec (outLen : Nat) (dqS : Dfrac)
    (s0 s1 : KeccakState) : CallSpec where
  sig := CallSig.c 6 1 96
  pre := fun args =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let len0 := (args.getD 2 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    let len1 := (args.getD 4 (.gpr 0#64)).as64
    let len2 := (args.getD 5 (.gpr 0#64)).as64
    ⌜len0 = BitVec.ofNat 64 outLen ∧ len1 = BitVec.ofNat 64 outLen ∧ len2 = BitVec.ofNat 64 outLen⌝ ∗
    ptsTo st dqS (packDualState s0 s1) ∗
    ptsToUninit out0 outLen ∗
    ptsToUninit out1 outLen
  post := fun args _ =>
    let st := (args.getD 0 (.gpr 0#64)).as64
    let out0 := (args.getD 1 (.gpr 0#64)).as64
    let out1 := (args.getD 3 (.gpr 0#64)).as64
    ptsTo st dqS (packDualState s0 s1) ∗
    ptsTo out0 .full ((keccakExtractRate 17 s0).take outLen) ∗
    ptsTo out1 .full ((keccakExtractRate 17 s1).take outLen)

private theorem keccakExtractPrefix_eq_take_rate {nLanes : Nat} (hle : nLanes ≤ 17) (s : KeccakState) :
    KeccakNeonLoadSqueeze.keccakExtractPrefix nLanes s =
      (keccakExtractRate 17 s).take (8 * nLanes) := by
  have h1 := KeccakNeonLoadSqueeze.keccakExtractPrefix_eq_spongeOut hle s
  have hrate_len : (keccakExtractRate 17 s).length = 136 := by
    unfold keccakExtractRate
    simp [List.length_flatten, List.map_map, Function.comp_def, KeccakNeonLoadSqueeze.unpackLane64_length]
  rw [h1]
  apply List.ext_getElem
  · simp [hrate_len]; omega
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range, List.getElem_take,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < (keccakExtractRate 17 s).length by simp at hi1; omega),
      Option.getD_some]

theorem fnSpecAt_squeeze2_136 {pl : LinkPlacement} {onExit : ProcessOutcome → Prop}
    {outLen : Nat} {dqS : Dfrac} {s0 s1 : KeccakState}
    (hout : outLen = 32 ∨ outLen = 128) :
    CodeAtomLoaded squeeze2_136Atom pl ⊢
      FnSpecAt onExit (pl.atomAddr squeeze2_136Atom.id)
        (squeeze2_136_CallSpec outLen dqS s0 s1) := by
  rcases hout with rfl | rfl
  · have hok := KeccakNeonLoadSqueeze.squeeze2_136_32_atom_ok onExit pl dqS s0 s1
    unfold KeccakNeonLoadSqueeze.Squeeze2_136Ctx at hok
    refine fnSpecAt_of_abiCallOk_conseq (by dsimp [KeccakNeonLoadSqueeze.squeeze2_136_32Spec, squeeze2_136_CallSpec, CallSig.c]; omega) ?_ ?_ hok
    · intro rb
      dsimp only [squeeze2_136_CallSpec, KeccakNeonLoadSqueeze.squeeze2_136_32Spec, CallSig.readArgs, CallSig.c]
      rw [gprs6_eq_pad]
      dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
      exact Entails.rfl
    · intro rb _ _
      dsimp only [squeeze2_136_CallSpec, KeccakNeonLoadSqueeze.squeeze2_136_32Spec, CallSig.readArgs, CallSig.c]
      rw [gprs6_eq_pad]
      dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
      rw [keccakExtractPrefix_eq_take_rate (nLanes := 4) (by decide) s0,
        keccakExtractPrefix_eq_take_rate (nLanes := 4) (by decide) s1]
      exact Entails.rfl
  · have hok := KeccakNeonLoadSqueeze.squeeze2_136_128_atom_ok onExit pl dqS s0 s1
    unfold KeccakNeonLoadSqueeze.Squeeze2_136Ctx at hok
    refine fnSpecAt_of_abiCallOk_conseq (by dsimp [KeccakNeonLoadSqueeze.squeeze2_136_128Spec, squeeze2_136_CallSpec, CallSig.c]; omega) ?_ ?_ hok
    · intro rb
      dsimp only [squeeze2_136_CallSpec, KeccakNeonLoadSqueeze.squeeze2_136_128Spec, CallSig.readArgs, CallSig.c]
      rw [gprs6_eq_pad]
      dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
      exact Entails.rfl
    · intro rb _ _
      dsimp only [squeeze2_136_CallSpec, KeccakNeonLoadSqueeze.squeeze2_136_128Spec, CallSig.readArgs, CallSig.c]
      rw [gprs6_eq_pad]
      dsimp only [List.map, RegLoc.read, readGpr8, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, AbiVal.as64]
      rw [keccakExtractPrefix_eq_take_rate (nLanes := 16) (by decide) s0,
        keccakExtractPrefix_eq_take_rate (nLanes := 16) (by decide) s1]
      exact Entails.rfl

theorem extract_shake256_eq {outLen : Nat} (hout : outLen = 32 ∨ outLen = 128) (msg : List (BitVec 8)) :
    (keccakExtractRate 17 (keccakAbsorb 17 0x1f#8 msg)).take outLen = shake256List outLen msg := by
  rcases hout with rfl | rfl
  · rw [shake256List_32_eq_extract4, ← keccakExtractPrefix_eq_take_rate (nLanes := 4) (by decide)]
    rfl
  · rw [shake256List_128_eq_extract16, ← keccakExtractPrefix_eq_take_rate (nLanes := 16) (by decide)]
    rfl

/-! ## 12. Shared `scratchSlots11` & Offset-Safe `loadPairQ` / `storePairQ` V2 Steps -/

theorem scratchSlot128_eq (addr : BitVec 64) :
    scratchSlot128 addr = (∃ₛ v : BitVec 128, ptsTo addr .full (leBytes128 v)) := rfl

@[expose] def scratchSlots11 (ab0 : BitVec 64) : SepProp :=
  scratchSlot128 ab0 ∗ scratchSlot128 (ab0 + 16#64) ∗
  scratchSlot128 (ab0 + 32#64) ∗ scratchSlot128 (ab0 + 48#64) ∗
  scratchSlot128 (ab0 + 64#64) ∗ scratchSlot128 (ab0 + 80#64) ∗
  scratchSlot128 (ab0 + 96#64) ∗ scratchSlot128 (ab0 + 112#64) ∗
  scratchSlot128 (ab0 + 128#64) ∗ scratchSlot128 (ab0 + 144#64) ∗
  scratchSlot128 (ab0 + 160#64)

theorem uninit16_elim_scratch {Q : SepProp} [AtomSep.IPM.ElimUninit Q] (addr : BitVec 64) :
    (ptsToUninit addr 16 ∗ (scratchSlot128 addr -∗ Q)) ⊢ Q := by
  refine AtomSep.IPM.ElimUninit.elim_uninit addr 16 (scratchSlot128 addr -∗ Q) fun bs hbs => ?_
  have heq : bs = leBytes128 (word128OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  rw [heq]
  iStart as [hp hk]
  iApply hk; unfold scratchSlot128; iExists (word128OfBytesLE bs 0); iExact hp

theorem uninit176_elim_scratch11 {Q : SepProp} [AtomSep.IPM.ElimUninit Q] (ab0 : BitVec 64) :
    (ptsToUninit ab0 128 ∗ ptsToUninit (ab0 + 128#64) 48 ∗ (scratchSlots11 ab0 -∗ Q)) ⊢ Q := by
  iStart as [u128 u48 hk]
  iDestruct (Entails.of_eq (split_uninit_128_8x16 ab0)) with [u128] as [u0 u1 u2 u3 u4 u5 u6 u7]
  have hsp48 := split_uninit_48_3x16 (ab0 + 128#64)
  simp only [AtomSep.atomAddr_add_off_add] at hsp48
  iDestruct (Entails.of_eq hsp48) with [u48] as [u8 u9 u10]
  iApply (uninit16_elim_scratch ab0); iSplitL [u0]; · iExact u0
  iIntros s0
  iApply (uninit16_elim_scratch (ab0 + 16#64)); iSplitL [u1]; · iExact u1
  iIntros s1
  iApply (uninit16_elim_scratch (ab0 + 32#64)); iSplitL [u2]; · iExact u2
  iIntros s2
  iApply (uninit16_elim_scratch (ab0 + 48#64)); iSplitL [u3]; · iExact u3
  iIntros s3
  iApply (uninit16_elim_scratch (ab0 + 64#64)); iSplitL [u4]; · iExact u4
  iIntros s4
  iApply (uninit16_elim_scratch (ab0 + 80#64)); iSplitL [u5]; · iExact u5
  iIntros s5
  iApply (uninit16_elim_scratch (ab0 + 96#64)); iSplitL [u6]; · iExact u6
  iIntros s6
  iApply (uninit16_elim_scratch (ab0 + 112#64)); iSplitL [u7]; · iExact u7
  iIntros s7
  iApply (uninit16_elim_scratch (ab0 + 128#64)); iSplitL [u8]; · iExact u8
  iIntros s8
  iApply (uninit16_elim_scratch (ab0 + 144#64)); iSplitL [u9]; · iExact u9
  iIntros s9
  iApply (uninit16_elim_scratch (ab0 + 160#64)); iSplitL [u10]; · iExact u10
  iIntros s10
  iApply hk; unfold scratchSlots11; iFrame

/-- Offset-safe `loadPairQ` step for two 16-byte `leBytes128` slots, working around
`Tactics.lean:1805-1824` where `bvNorm` folds `(base + c) + 16` into `base + (c + 16)`. -/
theorem wpOps_loadPairQ_128 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {a1 a2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 128}
    (ha1 : a1 = VDec.IR.Val.as64 (VDec.IR.envGet env addrIdx))
    (ha2 : a2 = a1 + 16#64) :
    (ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) ∗
      (ptsTo a1 dq (leBytes128 v1) ∗ ptsTo a2 dq (leBytes128 v2) -∗
        wpOps onExit cfg ab rest (.v128 v2 :: .v128 v1 :: env) K)) ⊢
    wpOps onExit cfg ab (.loadPairQ addrIdx :: rest) env K := by
  subst ha1 ha2
  have h := VDec.V2.wpOps_loadPairQ (onExit := onExit) (cfg := cfg) (allocaBase := ab)
    (addrIdx := addrIdx) (rest := rest) (env := env) (K := K) (dq := dq)
    (bs1 := leBytes128 v1) (bs2 := leBytes128 v2)
    (AtomSep.Pure.leBytes128_length v1) (AtomSep.Pure.leBytes128_length v2)
  simpa only [AtomSep.Pure.word128OfBytesLE_leBytes128] using h

/-- Offset-safe `storePairQ` step overwriting two 16-byte `leBytes128` slots, working around
`Tactics.lean:1992-2010` where `bvNorm` folds `(base + c) + 16` into `base + (c + 16)`. -/
theorem wpOps_storePairQ_128 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {a1 a2 : BitVec 64} {old1 old2 : BitVec 128}
    (ha1 : a1 = VDec.IR.Val.as64 (VDec.IR.envGet env addrIdx))
    (ha2 : a2 = a1 + 16#64) :
    (ptsTo a1 .full (leBytes128 old1) ∗ ptsTo a2 .full (leBytes128 old2) ∗
      (ptsTo a1 .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v1Idx))) ∗
       ptsTo a2 .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v2Idx))) -∗
        wpOps onExit cfg ab rest env K)) ⊢
    wpOps onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  subst ha1 ha2
  exact VDec.V2.wpOps_storePairQ_full (AtomSep.Pure.leBytes128_length old1)
    (AtomSep.Pure.leBytes128_length old2)

/-- Offset-safe `loadPairQ` step indexed by byte offset `off` from `base`. -/
theorem wpOps_loadPairQ_off {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op} {env : List Val}
    {K : List Val → SepProp} {base : BitVec 64} (off : Nat) {dq : Dfrac} {v1 v2 : BitVec 128}
    (ha1 : base + BitVec.ofNat 64 off = VDec.IR.Val.as64 (VDec.IR.envGet env addrIdx)) :
    (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 v1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 v2) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 v1) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 v2) -∗
        wpOps onExit cfg ab rest (.v128 v2 :: .v128 v1 :: env) K)) ⊢
    wpOps onExit cfg ab (.loadPairQ addrIdx :: rest) env K :=
  wpOps_loadPairQ_128 ha1 (AtomSep.atomAddr_add_off_add base off 16).symm

/-- Offset-safe `storePairQ` step indexed by byte offset `off` from `base`. -/
theorem wpOps_storePairQ_off {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {base : BitVec 64} (off : Nat) {old1 old2 : BitVec 128}
    (ha1 : base + BitVec.ofNat 64 off = VDec.IR.Val.as64 (VDec.IR.envGet env addrIdx)) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 old1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 old2) ∗
      (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v1Idx))) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v2Idx))) -∗
        wpOps onExit cfg ab rest env K)) ⊢
    wpOps onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env K :=
  wpOps_storePairQ_128 ha1 (AtomSep.atomAddr_add_off_add base off 16).symm

/-- Zero-metavariable `iDestruct`/`iApply` form of `wpOps_loadPairQ_off` for `addrIdx = 0`. -/
theorem wpOps_loadPairQ_off_k {base : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 128}
    (off : Nat) :
    (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 v1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 v2)) ⊢
    (∀ₛ (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
        (rest : List VDec.IR.Op) (envTail : List Val) (K : List Val → SepProp),
      (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 v1) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) dq (leBytes128 v2) -∗
         wpOps onExit cfg ab rest (.v128 v2 :: .v128 v1 :: .i64 (base + BitVec.ofNat 64 off) :: envTail) K) -∗
       wpOps onExit cfg ab (.loadPairQ 0 :: rest) (.i64 (base + BitVec.ofNat 64 off) :: envTail) K) := by
  iStart as [h1 h2]
  iIntros onExit cfg ab rest envTail K hk
  iApply (wpOps_loadPairQ_off off rfl (dq := dq) (v1 := v1) (v2 := v2))
  iSplitL [h1]; · iExact h1
  iSplitL [h2]; · iExact h2
  iExact hk

/-- Zero-metavariable `iDestruct`/`iApply` form of `wpOps_storePairQ_off` for `addrIdx = 0`. -/
theorem wpOps_storePairQ_off_k {base : BitVec 64} {old1 old2 : BitVec 128}
    (off : Nat) :
    (ptsTo (base + BitVec.ofNat 64 off) .full (leBytes128 old1) ∗
     ptsTo (base + BitVec.ofNat 64 (off + 16)) .full (leBytes128 old2)) ⊢
    (∀ₛ (onExit : ProcessOutcome → Prop) (cfg : CallCfg) (ab : AllocaId → BitVec 64)
        (v1Idx v2Idx : Nat) (rest : List VDec.IR.Op) (envTail : List Val) (K : List Val → SepProp),
      (ptsTo (base + BitVec.ofNat 64 off) .full
         (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet (.i64 (base + BitVec.ofNat 64 off) :: envTail) v1Idx))) ∗
       ptsTo (base + BitVec.ofNat 64 (off + 16)) .full
         (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet (.i64 (base + BitVec.ofNat 64 off) :: envTail) v2Idx))) -∗
         wpOps onExit cfg ab rest (.i64 (base + BitVec.ofNat 64 off) :: envTail) K) -∗
       wpOps onExit cfg ab (.storePairQ 0 v1Idx v2Idx :: rest) (.i64 (base + BitVec.ofNat 64 off) :: envTail) K) := by
  iStart as [h1 h2]
  iIntros onExit cfg ab v1Idx v2Idx rest envTail K hk
  iApply (wpOps_storePairQ_off off rfl (old1 := old1) (old2 := old2))
  iSplitL [h1]; · iExact h1
  iSplitL [h2]; · iExact h2
  iExact hk

/-- Hygiene-safe `storePairQ` step initializing a 32-byte `ptsToUninit` buffer. -/
theorem wpOps_storePairQ_uninit32 {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx v1Idx v2Idx : Nat} {rest : List VDec.IR.Op}
    {env : List Val} {K : List Val → SepProp} {a : BitVec 64}
    (ha : a = VDec.IR.Val.as64 (VDec.IR.envGet env addrIdx)) :
    (ptsToUninit a 32 ∗
      (ptsTo a .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v1Idx))) ∗
       ptsTo (a + 16#64) .full (leBytes128 (VDec.IR.Val.as128 (VDec.IR.envGet env v2Idx))) -∗
        wpOps onExit cfg ab rest env K)) ⊢
    wpOps onExit cfg ab (.storePairQ addrIdx v1Idx v2Idx :: rest) env K := by
  subst ha
  exact wpOps_storePairQ_uninit

/-- Sequential composition of `wpOps` over concatenated op lists. -/
theorem wpOps_append {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ops1 ops2 : List VDec.IR.Op) (env : List Val)
    (K : List Val → SepProp) :
    wpOps onExit cfg ab ops1 env (fun env' => wpOps onExit cfg ab ops2 env' K) ⊢
    wpOps onExit cfg ab (ops1 ++ ops2) env K := by
  induction ops1 generalizing env with
  | nil =>
    cases ops2 with
    | nil => exact VDec.V2.wpModalG_idem (L := VDec.V2.arm64V2Arch.logic) _
    | cons _ _ => exact VDec.V2.wpModalG_idem (L := VDec.V2.arm64V2Arch.logic) _
  | cons op rest ih =>
    simp only [List.cons_append]
    exact VDec.V2.wpOp_mono (fun env' => ih env')

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
