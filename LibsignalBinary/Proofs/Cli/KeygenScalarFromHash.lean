/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5KeygenScalarFromHashDecomp

/-!
# `Scalar::from_hash::<sha2::Sha512>` Proof (`LibsignalBinary.Proofs.Cli.KeygenScalarFromHash`)

Proves `scalar_from_hash_sha512_atom_ok` and `scalar_from_hash_sha512_sym_ok` (`97` insns,
`4` `bl` sites) via ProofLib V5 (`GeneratedLean.VDec.CliV5KeygenScalarFromHashDecomp`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenScalarFromHash

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac Entails MachineRegs SepProp SepPersistent emp
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full ptsTo_va_bound
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AtomVeneersLoaded atomVeneersLoaded_of_relocs)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open VerifiedLibraries.MuslRust (memsetAtom memsetUninitSpec memset_uninit_sym_ok)
open CryptoGames.HMAC (toBEBytes)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Compress512Ctx Sha512HwStorageInv sha512StateBytes sha512StateAt
  compress512Spec compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.ScalarWide (
  scalarFromBytesModOrderWideSym scalarFromBytesModOrderWideStackSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519LoadedCtx_scalar
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Scalar (
  scalar_from_bytes_mod_order_wide_stack_ok
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512BitLen128BE sha512BitLen128BE_length sha512FinalizeState sha512StateBytes_length
)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  scalarFromHashSha512Sym scalarFromHashSha512Atom scalarFromHashCallOffs
  KeygenCryptoPlacement KeygenCryptoPrimaryCtx KeygenCryptoLoadedCtx
  Sha512HasherAt scalarFromSha512State scalarFromHashSha512Spec
)
open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm wpOps envGetList)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx aapcs64CallConv aapcs64Sret arm64V4Arch
  arm64RawSimdEval evalSimdTwoRegMiscVal
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked aapcs64GprVals mkV4SretSpec
  arm64NoTpidr_to_with
  arm64ExtSound_empty arm64ExtSound_withCall_abiCallOk_gpr
  arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_gpr fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret
  wpProgOps_call_ext_gpr0 wpProgOps_call_ext_gpr1 wpProgOps_call_ext_sret
  wpOps_isaRaw_arm64_simd_eval1 midAllocaRes_arm64_eq
  instElimBupdArm64WpOpsStore instElimBupdArm64WpOpsPure
)
open GeneratedLean.VDec.CliV5KeygenScalarFromHashDecomp (
  cliKeygenScalarFromHash_ccTable cliKeygenScalarFromHash_hints
  cliKeygenScalarFromHash_l2 cliKeygenScalarFromHash_lowerSoundWith
)

/-! ## 1. Pure & Memory Helpers -/

private theorem zeroExtend_ofNat8_lt128 {n : Nat} (hn : n < 128) :
    BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : n < 256)]

private theorem xor_127_eq_sub {n : Nat} (hn : n < 128) :
    BitVec.ofNat 64 n ^^^ 127#64 = BitVec.ofNat 64 (127 - n) := by
  have h : ∀ k : Fin 128, BitVec.ofNat 64 k.val ^^^ 127#64 = BitVec.ofNat 64 (127 - k.val) := by
    decide +kernel
  exact h ⟨n, hn⟩

private theorem chunks128_e2e_one {bs : List (BitVec 8)} (h : bs.length = 128) :
    CryptoVerification.E2E.chunks128 bs = [bs] := by
  unfold CryptoVerification.E2E.chunks128
  rw [h, show (128 : Nat) / 128 = 1 from rfl]
  simp [List.take_of_length_le (by omega : bs.length ≤ 128)]

private theorem ptsTo_split_n (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64 := by try simp only [List.length_drop]; omega) :
    ptsTo p dq bs = (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hlen : (bs.take k).length = k := List.length_take_of_le hk
  have h := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take k) (bs2 := bs.drop k) (by simp; omega)
  rw [List.take_append_drop, hlen] at h
  exact h

private theorem ptsToUninit_split_16x8 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗
       ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗
       ptsToUninit (p + 64#64) 16 ∗ ptsToUninit (p + 80#64) 16 ∗
       ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 112) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 96) (by decide)
  have h3 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 80) (by decide)
  have h4 := ptsToUninit_add (addr := p + 48#64) (m := 16) (n := 64) (by decide)
  have h5 := ptsToUninit_add (addr := p + 64#64) (m := 16) (n := 48) (by decide)
  have h6 := ptsToUninit_add (addr := p + 80#64) (m := 16) (n := 32) (by decide)
  have h7 := ptsToUninit_add (addr := p + 96#64) (m := 16) (n := 16) (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7]

private theorem ptsTo_split_16x8 (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full ((bs.drop 96).take 16) ∗
       ptsTo (p + 112#64) .full (bs.drop 112)) := by
  rw [ptsTo_split_n p .full bs 16 (by omega) (by omega)]
  rw [ptsTo_split_n (p + 16#64) .full (bs.drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64) .full ((bs.drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64) .full (((bs.drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64) .full ((((bs.drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) .full (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) .full ((((((bs.drop 16).drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem ptsTo_split_16x7 (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 112) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗
       ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
       ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗
       ptsTo (p + 48#64) .full ((bs.drop 48).take 16) ∗
       ptsTo (p + 64#64) .full ((bs.drop 64).take 16) ∗
       ptsTo (p + 80#64) .full ((bs.drop 80).take 16) ∗
       ptsTo (p + 96#64) .full (bs.drop 96)) := by
  rw [ptsTo_split_n p .full bs 16 (by omega) (by omega)]
  rw [ptsTo_split_n (p + 16#64) .full (bs.drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64) .full ((bs.drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64) .full (((bs.drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64) .full ((((bs.drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  rw [ptsTo_split_n (p + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) .full (((((bs.drop 16).drop 16).drop 16).drop 16).drop 16) 16 (by simp [hbs])]
  simp only [List.drop_drop, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (AsmCore.word128OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  simp only [AsmCore.word128OfBytesLE, AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    AsmCore.leBytes128, AsmCore.leBytes64, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  repeat' (first | refine And.intro ?_ ?_ | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp))

private theorem leBytes64_word64OfBytesLE {bs : List (BitVec 8)} (h : bs.length = 8) :
    leBytes64 (AsmCore.word64OfBytesLE bs 0) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at h; done)
  simp only [AsmCore.word64OfBytesLE, AsmCore.word32OfBytesLE,
    AsmCore.leBytes64, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some, List.cons.injEq, and_true]
  repeat' (first | refine And.intro ?_ ?_ | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp))

private theorem ptsTo_split_16x7_v128 (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 112) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (AsmCore.word128OfBytesLE (bs.drop 96) 0))) := by
  rw [leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs])]
  exact ptsTo_split_16x7 p hbs

private theorem ptsTo_split_16x8_v128 (p : BitVec 64) {bs : List (BitVec 8)} (hbs : bs.length = 128) :
    ptsTo p .full bs =
      (ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE (bs.take 16) 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 48).take 16) 0)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 64).take 16) 0)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 80).take 16) 0)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((bs.drop 96).take 16) 0)) ∗
       ptsTo (p + 112#64) .full (leBytes128 (AsmCore.word128OfBytesLE (bs.drop 112) 0))) := by
  rw [leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs]),
      leBytes128_word128OfBytesLE (by simp [hbs])]
  exact ptsTo_split_16x8 p hbs

private theorem pair64_to_128_ptsTo (p : BitVec 64) (a b : BitVec 64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) =
      ptsTo p .full (leBytes128 (b ++ a)) := by
  have h := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)).symm
  simp only [AtomSep.length_leBytes64] at h
  rw [h, ← AtomSep.Pure.leBytes128_append]

private theorem leBytes64_bvBswap_eq_toBEBytes (w : BitVec 64) :
    leBytes64 (ProofLib.V4.bvBswap ProofLib.V4.W.w64 w) = toBEBytes 8 w := by
  unfold ProofLib.V4.bvBswap AsmCore.leBytes64 toBEBytes
  simp only [ProofLib.V4.W.bits, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.cons.injEq, and_true]
  repeat' (first | refine And.intro ?_ ?_ | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp))

private theorem leBytes64_rev64_eq_toBEBytes (w : BitVec 64) :
    leBytes64 (Arm64.rev64 w) = toBEBytes 8 w := by
  unfold Arm64.rev64 AsmCore.leBytes64 toBEBytes
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ,
    List.cons.injEq, and_true]
  repeat' (first | refine And.intro ?_ ?_ | (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']; interval_cases i <;> simp))

private theorem bitlen512_lo_eq (blockLen pos : Nat) (hpos : pos < 128) :
    (BitVec.ofNat 64 blockLen <<< 10 |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pos)) <<< 3) =
      BitVec.ofNat 64 (8 * (blockLen * 128 + pos)) := by
  have hze : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pos)) = BitVec.ofNat 64 pos := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
    omega
  rw [hze]
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 blockLen <<< 10).toNat = (blockLen % 2 ^ 54) * 1024 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have : blockLen % 2 ^ 64 = (blockLen % 2 ^ 64 / 2 ^ 54) * 2 ^ 54 + blockLen % 2 ^ 54 := by
      have hdiv := Nat.div_add_mod (blockLen % 2 ^ 64) (2 ^ 54)
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 54 ∣ 2 ^ 64)] at hdiv
      omega
    omega
  have h2 : (BitVec.ofNat 64 pos <<< 3).toNat = 8 * pos := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hand : (BitVec.ofNat 64 blockLen <<< 10) &&& (BitVec.ofNat 64 pos <<< 3) = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero, BitVec.getElem_shiftLeft]
    by_cases h10 : i < 10
    · simp [show ¬(10 ≤ i) by omega]
    · have hp : (BitVec.ofNat 64 pos)[i - 3]'(by omega) = false := by
        rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact Nat.testBit_lt_two_pow (by have : 2 ^ 7 ≤ 2 ^ (i - 3) := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [hp]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat]
  have : 8 * (blockLen * 128 + pos) = (blockLen / 2 ^ 54) * 2 ^ 64 + ((blockLen % 2 ^ 54) * 1024 + 8 * pos) := by
    have := Nat.div_add_mod blockLen (2 ^ 54); omega
  omega

private theorem bitlen512_hi_eq (blockLen pos : Nat) (hblk : blockLen < 2 ^ 118) (hpos : pos < 128) :
    (BitVec.ofNat 64 blockLen >>> 54 ||| BitVec.ofNat 64 (blockLen / 2 ^ 64) <<< 10) =
      BitVec.ofNat 64 ((8 * (blockLen * 128 + pos)) / 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (BitVec.ofNat 64 blockLen >>> 54).toNat = (blockLen % 2 ^ 64) / 2 ^ 54 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    exact Nat.shiftRight_eq_div_pow _ 54
  have h2 : (BitVec.ofNat 64 (blockLen / 2 ^ 64) <<< 10).toNat = (blockLen / 2 ^ 64) * 1024 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hd : blockLen / 2 ^ 64 < 2 ^ 54 := by omega
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hand : (BitVec.ofNat 64 blockLen >>> 54) &&& (BitVec.ofNat 64 (blockLen / 2 ^ 64) <<< 10) = 0#64 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.getElem_and, BitVec.getElem_zero, BitVec.getElem_shiftLeft]
    by_cases h10 : i < 10
    · simp [show ¬(10 ≤ i) by omega]
    · have hr : (BitVec.ofNat 64 blockLen >>> 54)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat, h1]
        have : (blockLen % 2 ^ 64) / 2 ^ 54 < 2 ^ 10 := by omega
        exact Nat.testBit_lt_two_pow (by have : 2 ^ 10 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
      simp [hr]
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ hand, BitVec.toNat_add, h1, h2, BitVec.toNat_ofNat]
  have hdiv : (8 * (blockLen * 128 + pos)) / 2 ^ 64 = (blockLen / 2 ^ 64) * 1024 + (blockLen % 2 ^ 64) / 2 ^ 54 := by
    have := Nat.div_add_mod blockLen (2 ^ 64)
    have := Nat.div_add_mod (blockLen % 2 ^ 64) (2 ^ 54)
    omega
  rw [hdiv]
  have : (blockLen / 2 ^ 64) * 1024 + (blockLen % 2 ^ 64) / 2 ^ 54 < 2 ^ 64 := by omega
  omega

private theorem eval_rev64_16b_eq (w0 w1 : BitVec 64) :
    evalSimdTwoRegMiscVal true false 0#2 0#5 0#128 (w1 ++ w0) =
      some (Arm64.rev64 w1 ++ Arm64.rev64 w0) := by
  have hrev (d : BitVec 64) :
      (Id.run do
        let mut acc : BitVec 64 := 0#64
        let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
        for i in [0:8] do
          let elem := (d >>> (i * 8)) &&& m64
          acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
        return acc) = Arm64.rev64 d := by
    have hunroll :
        (Id.run do
          let mut acc : BitVec 64 := 0#64
          let m64 : BitVec 64 := (1#64 <<< 8) - 1#64
          for i in [0:8] do
            let elem := (d >>> (i * 8)) &&& m64
            acc := acc ||| (elem <<< ((8 - 1 - i) * 8))
          return acc) =
        ((((((((0#64 ||| ((d >>> 0 &&& 255#64) <<< 56)) ||| ((d >>> 8 &&& 255#64) <<< 48)) |||
          ((d >>> 16 &&& 255#64) <<< 40)) ||| ((d >>> 24 &&& 255#64) <<< 32)) |||
          ((d >>> 32 &&& 255#64) <<< 24)) ||| ((d >>> 40 &&& 255#64) <<< 16)) |||
          ((d >>> 48 &&& 255#64) <<< 8)) ||| ((d >>> 56 &&& 255#64) <<< 0)) := by
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
      rfl
    rw [hunroll]
    unfold Arm64.rev64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_zero]
    interval_cases i <;> simp
  unfold evalSimdTwoRegMiscVal
  have htr : (w1 ++ w0).truncate 64 = w0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi,
      decide_true, Bool.true_and, ↓reduceIte]
  have hex : (w1 ++ w0).extractLsb' 64 64 = w1 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and,
      show ¬(64 + i < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  simp only [Bool.not_false, beq_self_eq_true, Bool.and_true,
    ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftLeft_zero,
    Nat.reduceDiv, htr, hex]
  exact congrArg some (by rw [hrev w0, hrev w1])

private theorem wpOps_isaRaw_rev64_16b_pair {A : ProofLib.V4.V4Arch SepProp}
    [ProofLib.Arm64.V5.HasArm64Raw A]
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    {w0 w1 : BitVec 64}
    (hIns : envGetList env argVars = [.v128 (w1 ++ w0)])
    (hCont : P ⊢ wpOps A .erased envCtx cfg ab onExit rest
      (.v128 (Arm64.rev64 w1 ++ Arm64.rev64 w0) :: env) k) :
    P ⊢ wpOps A .erased envCtx cfg ab onExit (.isaRaw 0x500 argVars :: rest) env k := by
  refine wpOps_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl hIns ?_ hCont
  dsimp only [arm64RawSimdEval]
  change (evalSimdTwoRegMiscVal true false 0#2 0#5 0#128 (w1 ++ w0)).map (fun r => [Val.v128 r]) = _
  rw [eval_rev64_16b_eq]; rfl

private theorem sha512StateBytes_split_w128 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    ptsTo p .full (sha512StateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], rfl⟩) =
      (ptsTo p .full (leBytes128 (w1 ++ w0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (w3 ++ w2)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (w5 ++ w4)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (w7 ++ w6))) := by
  have hbytes :
      sha512StateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], rfl⟩ =
        leBytes128 (w1 ++ w0) ++ leBytes128 (w3 ++ w2) ++ leBytes128 (w5 ++ w4) ++ leBytes128 (w7 ++ w6) := by
    simp only [sha512StateBytes, List.Vector.toList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, AtomSep.Pure.leBytes128_append, List.append_assoc]
  rw [hbytes]
  have h1 := ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (w1 ++ w0))
    (bs2 := leBytes128 (w3 ++ w2) ++ (leBytes128 (w5 ++ w4) ++ leBytes128 (w7 ++ w6))) (by simp)
  have h2 := ptsTo_append (addr := p + 16#64) (dq := .full)
    (bs1 := leBytes128 (w3 ++ w2))
    (bs2 := leBytes128 (w5 ++ w4) ++ leBytes128 (w7 ++ w6)) (by simp)
  have h3 := ptsTo_append (addr := p + 32#64) (dq := .full)
    (bs1 := leBytes128 (w5 ++ w4))
    (bs2 := leBytes128 (w7 ++ w6)) (by simp)
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    List.append_assoc] at h1 h2 h3 ⊢
  rw [h1, h2, h3]

private theorem rev64_quad_merge_be (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    (ptsTo p .full (leBytes128 (Arm64.rev64 w1 ++ Arm64.rev64 w0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (Arm64.rev64 w3 ++ Arm64.rev64 w2)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6))) =
    ptsTo p .full ([w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 8)) := by
  have h1 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes128 (Arm64.rev64 w1 ++ Arm64.rev64 w0))
    (bs2 := leBytes128 (Arm64.rev64 w3 ++ Arm64.rev64 w2) ++
      (leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4) ++ leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6)))
    (by simp)).symm
  have h2 := (ptsTo_append (addr := p + 16#64) (dq := .full)
    (bs1 := leBytes128 (Arm64.rev64 w3 ++ Arm64.rev64 w2))
    (bs2 := leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4) ++ leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6))
    (by simp)).symm
  have h3 := (ptsTo_append (addr := p + 32#64) (dq := .full)
    (bs1 := leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4))
    (bs2 := leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6)) (by simp)).symm
  simp only [AtomSep.length_leBytes128, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1 h2 h3
  rw [h3, h2, h1]
  simp only [AtomSep.Pure.leBytes128_append, leBytes64_rev64_eq_toBEBytes,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem hasher_buf_split_for_pad (p : BitVec 64) {n : Nat} (hn : n < 128) :
    (ptsToUninit (p + BitVec.ofNat 64 n) (127 - n) ∗
      ptsToU8 (p + 127#64) .full (BitVec.ofNat 8 n)) ⊢
    |==> (ptsToUninit (p + BitVec.ofNat 64 n) 1 ∗
      ptsToUninit (p + BitVec.ofNat 64 n + 1#64) (127 - n)) := by
  have hu : ptsToU8 (p + 127#64) .full (BitVec.ofNat 8 n) ⊢ |==> ptsToUninit (p + 127#64) 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full (p + 127#64) [BitVec.ofNat 8 n]
  refine Entails.trans (sepConj_mono_right _ hu) (Entails.trans (AtomSep.bupd_frame_l _ _) (AtomSep.bupd_mono ?_))
  have hm := (ptsToUninit_add (addr := p + BitVec.ofNat 64 n) (m := 127 - n) (n := 1) (by omega)).symm
  have haddr : p + BitVec.ofNat 64 n + BitVec.ofNat 64 (127 - n) = p + 127#64 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
  rw [haddr] at hm
  rw [hm, show (127 - n) + 1 = 1 + (127 - n) by omega, ptsToUninit_add (by omega)]
  exact Entails.rfl

private theorem pad128_merge (x1 : BitVec 64) {rem : List (BitVec 8)} (hrem_lt : rem.length < 128) :
    (ptsTo x1 .full rem ∗
      ptsTo (x1 + BitVec.ofNat 64 rem.length) .full [0x80#8] ∗
      ptsTo (x1 + BitVec.ofNat 64 rem.length + 1#64) .full (List.replicate (127 - rem.length) 0#8)) =
    ptsTo x1 .full (rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8) := by
  have h1 := (ptsTo_append (addr := x1) (dq := .full) (bs1 := rem) (bs2 := [0x80#8]) (by simp; omega)).symm
  have h2 := (ptsTo_append (addr := x1) (dq := .full)
    (bs1 := rem ++ [0x80#8]) (bs2 := List.replicate (127 - rem.length) 0#8) (by simp; omega)).symm
  have haddr : x1 + BitVec.ofNat 64 (rem ++ [0x80#8]).length = x1 + BitVec.ofNat 64 rem.length + 1#64 := by
    simp only [List.length_append, List.length_singleton, BitVec.ofNat_add, BitVec.add_assoc]
  rw [haddr] at h2
  rw [← sepConj_assoc, h1, h2]

private theorem merge_16x8_to_block128 (p : BitVec 64) {pref112 : List (BitVec 8)}
    (hpref : pref112.length = 112) (wHi wLo : BitVec 64) :
    (ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE (pref112.take 16) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 16).take 16) 0)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 32).take 16) 0)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 48).take 16) 0)) ∗
     ptsTo (p + 64#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 64).take 16) 0)) ∗
     ptsTo (p + 80#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 80).take 16) 0)) ∗
     ptsTo (p + 96#64) .full (leBytes128 (AsmCore.word128OfBytesLE (pref112.drop 96) 0)) ∗
     ptsTo (p + 112#64) .full (leBytes128 (wLo ++ wHi))) =
    ptsTo p .full (pref112 ++ (leBytes64 wHi ++ leBytes64 wLo)) := by
  have h1 := (ptsTo_split_16x7_v128 p hpref).symm
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := pref112)
    (bs2 := leBytes64 wHi ++ leBytes64 wLo) (by simp [hpref])).symm
  rw [hpref] at h2
  have hassoc :
      (ptsTo p .full (leBytes128 (AsmCore.word128OfBytesLE (pref112.take 16) 0)) ∗
       ptsTo (p + 16#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 16).take 16) 0)) ∗
       ptsTo (p + 32#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 32).take 16) 0)) ∗
       ptsTo (p + 48#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 48).take 16) 0)) ∗
       ptsTo (p + 64#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 64).take 16) 0)) ∗
       ptsTo (p + 80#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((pref112.drop 80).take 16) 0)) ∗
       ptsTo (p + 96#64) .full (leBytes128 (AsmCore.word128OfBytesLE (pref112.drop 96) 0))) ∗
      ptsTo (p + 112#64) .full (leBytes128 (wLo ++ wHi)) =
      ptsTo p .full (pref112 ++ (leBytes64 wHi ++ leBytes64 wLo)) := by
    rw [h1, AtomSep.Pure.leBytes128_append, h2]
  rw [← hassoc]; sep_perm

private theorem list_eq_singleton_of_len1 {bs : List (BitVec 8)} (h : bs.length = 1) :
    bs = [bs.getD 0 0#8] := by
  rcases bs with _ | ⟨b, _ | _⟩ <;> simp at h ⊢

private theorem bupd_join2 {A B : SepProp} : ((|==> A) ∗ (|==> B)) ⊢ |==> (A ∗ B) :=
  Entails.trans (AtomSep.bupd_frame_r _ _)
    (Entails.trans (AtomSep.bupd_mono (AtomSep.bupd_frame_l _ _))
      (by rw [AtomSep.bupd_trans]; exact Entails.rfl))

private theorem uninit_of_ptsTo_16x4 (p : BitVec 64) (a b c d : List (BitVec 8))
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) (hd : d.length = 16) :
    (ptsTo p .full a ∗ ptsTo (p + 16#64) .full b ∗ ptsTo (p + 32#64) .full c ∗ ptsTo (p + 48#64) .full d) ⊢
      |==> ptsToUninit p 64 := by
  have h1 : ptsTo p .full a ⊢ |==> ptsToUninit p 16 := by simpa [ha] using ptsTo_uninit_of_full p a
  have h2 : ptsTo (p + 16#64) .full b ⊢ |==> ptsToUninit (p + 16#64) 16 := by simpa [hb] using ptsTo_uninit_of_full (p + 16#64) b
  have h3 : ptsTo (p + 32#64) .full c ⊢ |==> ptsToUninit (p + 32#64) 16 := by simpa [hc] using ptsTo_uninit_of_full (p + 32#64) c
  have h4 : ptsTo (p + 48#64) .full d ⊢ |==> ptsToUninit (p + 48#64) 16 := by simpa [hd] using ptsTo_uninit_of_full (p + 48#64) d
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 h4))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)) ?_
  refine Entails.trans (sepConj_mono_right _ bupd_join2) ?_
  refine Entails.trans bupd_join2 (AtomSep.bupd_mono ?_)
  have u1 := ptsToUninit_add (addr := p) (m := 16) (n := 48) (by decide)
  have u2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 32) (by decide)
  have u3 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 16) (by decide)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at u1 u2 u3
  rw [u1, u2, u3]
  exact Entails.rfl

private theorem zero128_7_merge (p : BitVec 64) :
    (ptsTo p .full (leBytes128 0#128) ∗ ptsTo (p + 16#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 32#64) .full (leBytes128 0#128) ∗ ptsTo (p + 48#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 64#64) .full (leBytes128 0#128) ∗ ptsTo (p + 80#64) .full (leBytes128 0#128) ∗
     ptsTo (p + 96#64) .full (leBytes128 0#128)) =
    ptsTo p .full (List.replicate 112 0#8) := by
  have hz : leBytes128 0#128 = List.replicate 16 0#8 := by decide +kernel
  rw [hz]
  have h1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 96 0#8) (by decide)).symm
  have h2 := (ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 80 0#8) (by decide)).symm
  have h3 := (ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 64 0#8) (by decide)).symm
  have h4 := (ptsTo_append (addr := p + 48#64) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 48 0#8) (by decide)).symm
  have h5 := (ptsTo_append (addr := p + 64#64) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 32 0#8) (by decide)).symm
  have h6 := (ptsTo_append (addr := p + 80#64) (dq := .full) (bs1 := List.replicate 16 0#8) (bs2 := List.replicate 16 0#8) (by decide)).symm
  simp only [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd,
    ← List.replicate_add] at h1 h2 h3 h4 h5 h6
  rw [h6, h5, h4, h3, h2, h1]

/-! ## 2. V5 Program Linking & Callee Environment -/

private abbrev sfhSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "memset"
  | 1 => pl.symAddr compress512Sym
  | 2 => pl.symAddr scalarFromBytesModOrderWideSym
  | _ => pl.atomAddr scalarFromHashSha512Atom.id

private theorem resolveTarget_sym_zero (pl : LinkPlacement) (name : String) :
    pl.resolveTarget (.sym name false) 0 = pl.symAddr name := by
  simp only [AtomSep.ObjLink.LinkPlacement.resolveTarget,
    AtomSep.ObjLink.LinkPlacement.targetBase]
  exact BitVec.add_zero _

private theorem sfh_veneers_loaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : KeygenCryptoPlacement pl) :
    ctx ⊢ AtomVeneersLoaded scalarFromHashSha512Atom pl := by
  refine Entails.trans (by sep_cancel : ctx ⊢ emp) ?_
  refine atomVeneersLoaded_of_relocs fun r hr _ => ?_
  have hmem : r.offset ∈ scalarFromHashCallOffs :=
    (by decide +kernel : ∀ r ∈ scalarFromHashSha512Atom.relocs,
      r.offset ∈ scalarFromHashCallOffs) r hr
  exact hpl.ven_from_hash_none hmem

private abbrev memsetPre (xs : List (BitVec 64)) : SepProp :=
  match xs with
  | [dst, _, n] => ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
  | _ => ⌜False⌝

private abbrev memsetPost (xs rs : List (BitVec 64)) : SepProp :=
  match xs, rs with
  | [dst, c, n], [r0] => ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜r0 = dst⌝
  | _, _ => ⌜False⌝

private abbrev compress512Pre (pl : LinkPlacement) (statePtr blocksPtr : BitVec 64)
    (dqBlk : Dfrac) (initState : List.Vector (BitVec 64) 8)
    (blocksBytes : List (BitVec 8)) (nBlocks : Nat) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [statePtr, blocksPtr, BitVec.ofNat 64 nBlocks] ∧ blocksBytes.length = 128 * nBlocks⌝ ∗
  (Sha512HwStorageInv pl ∗ sha512StateAt statePtr .full initState ∗ ptsTo blocksPtr dqBlk blocksBytes)

private abbrev compress512Post (pl : LinkPlacement) (statePtr blocksPtr : BitVec 64)
    (dqBlk : Dfrac) (initState : List.Vector (BitVec 64) 8)
    (blocksBytes : List (BitVec 8)) (_ _ : List (BitVec 64)) : SepProp :=
  Sha512HwStorageInv pl ∗
  sha512StateAt statePtr .full ((CryptoVerification.E2E.chunks128 blocksBytes).foldl CryptoGames.SHA512.sha512CompressState initState) ∗
  ptsTo blocksPtr dqBlk blocksBytes

private abbrev widePre (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (sret : BitVec 64) (xs : List (BitVec 64)) : SepProp :=
  ⌜xs = [inPtr] ∧ sret = sretPtr ∧ bs.length = 64 ∧
    inPtr.toNat + 64 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
  ptsTo inPtr dq bs ∗ ptsToUninit sretPtr 32

private abbrev widePost (inPtr sretPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (_ : BitVec 64) (_ : List (BitVec 64)) : SepProp :=
  ptsTo inPtr dq bs ∗ ptsTo sretPtr .full (natToLeBytes 32 (leBytesToNat bs % edOrderL))

private abbrev sfhStackOf : SymId → Nat
  | 0 => 0
  | 1 => 304
  | 2 => 448
  | _ => 208 + 448

private abbrev sfhExt (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := sfhSymAddr pl
    callConvs := cliKeygenScalarFromHash_ccTable
    calls := fun s cId sp =>
      (s = 0 ∧ cId = 1 ∧ sp = mkV4GprSpec 1 3 1 memsetPre memsetPost) ∨
      (s = 1 ∧ cId = 2 ∧ ∃ stPtr blkPtr dqBlk initSt blkBs nBlks,
        sp = mkV4GprSpec 2 3 0
          (compress512Pre pl stPtr blkPtr dqBlk initSt blkBs nBlks)
          (compress512Post pl stPtr blkPtr dqBlk initSt blkBs)) ∨
      (s = 2 ∧ cId = 3 ∧ ∃ inPtr sretPtr dq bs,
        sp = mkV4SretSpec 3 1 (widePre inPtr sretPtr dq bs) (widePost inPtr sretPtr dq bs))
    callsInd := fun _ _ _ => False }

private theorem sfhExt_calls_memset (pl : LinkPlacement) :
    (sfhExt pl).calls 0 1 (mkV4GprSpec 1 3 1 memsetPre memsetPost) :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem sfhExt_calls_compress512 (pl : LinkPlacement) (stPtr blkPtr : BitVec 64)
    (dqBlk : Dfrac) (initSt : List.Vector (BitVec 64) 8) (blkBs : List (BitVec 8)) (nBlks : Nat) :
    (sfhExt pl).calls 1 2 (mkV4GprSpec 2 3 0
      (compress512Pre pl stPtr blkPtr dqBlk initSt blkBs nBlks)
      (compress512Post pl stPtr blkPtr dqBlk initSt blkBs)) :=
  Or.inr (Or.inl ⟨rfl, rfl, stPtr, blkPtr, dqBlk, initSt, blkBs, nBlks, rfl⟩)

private theorem sfhExt_calls_wide (pl : LinkPlacement) (inPtr sretPtr : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    (sfhExt pl).calls 2 3 (mkV4SretSpec 3 1 (widePre inPtr sretPtr dq bs) (widePost inPtr sretPtr dq bs)) :=
  Or.inr (Or.inr ⟨rfl, rfl, inPtr, sretPtr, dq, bs, rfl⟩)

private abbrev sfhProg : MidProg :=
  MidProg.add MidProg.empty 3
    { fn := cliKeygenScalarFromHash_l2, cc := 0, abPred := fun _ => True }

private theorem sfh_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    Arm64ProgLinked onExit ctx sfhProg (sfhExt pl) sfhStackOf .sysv := by
  have hExtSound : Arm64ExtSound onExit ctx (sfhExt pl) sfhStackOf .sysv := by
    intro s cId cc sig sp hCall hLook hSig
    rcases hCall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, stPtr, blkPtr, dqBlk, initSt, blkBs, nBlks, rfl⟩ |
      ⟨rfl, rfl, inPtr, sretPtr, dq, bs, rfl⟩
    · have hcc : cc = aapcs64CallConv 3 1 0 0 false := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := Option.some.inj hSig.symm
      subst hsig
      have hMem : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
        AbiCallOk.mono_ctx
          (Entails.trans hctx (by unfold KeygenCryptoLoadedCtx LibsignalBinary.Proofs.Cli.Coins.CoinsCodeCtx; sep_cancel))
          (memset_uninit_sym_ok hpl.coins.sym_memset)
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (Nat.le_refl 0)
        (fun rb => by dsimp only [aapcs64GprVals, memsetUninitSpec]; exact Entails.rfl)
        (fun rb rb' => by dsimp only [aapcs64GprVals, memsetUninitSpec]; exact Entails.rfl)
        hMem
    · have hcc : cc = aapcs64CallConv 3 0 0 0 false := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = AtomSep.ABI.V2.CallSig.c 3 0 304 .sysv := Option.some.inj hSig.symm
      subst hsig
      have hComp : AbiCallOk onExit (pl.symAddr compress512Sym) ctx
          (compress512Spec pl stPtr blkPtr dqBlk initSt blkBs nBlks) :=
        compress512_sym_ok hpl.compress512
          (Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel))
          hhw_bit hhwcap stPtr blkPtr dqBlk initSt blkBs nBlks
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 0) (Nat.le_refl 304)
        (fun rb => by
          dsimp only [aapcs64GprVals, compress512Spec]
          refine pure_sepConj_elim_left fun ⟨hxs, hlen⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs.1, hxs.2.1, hxs.2.2, hlen⟩ Entails.rfl)
        (fun _ _ => by dsimp only [compress512Spec]; exact Entails.rfl)
        hComp
    · have hcc : cc = aapcs64Sret 1 := Option.some.inj hLook.symm
      subst hcc
      have hsig : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 1 448 .sysv := Option.some.inj hSig.symm
      subst hsig
      have hWide : AbiCallOk onExit (pl.symAddr scalarFromBytesModOrderWideSym) ctx
          (scalarFromBytesModOrderWideStackSpec 448 inPtr sretPtr dq bs) :=
        scalar_from_bytes_mod_order_wide_stack_ok hpl.curve25519.scalar
          (Entails.trans hctx (Entails.trans (by unfold KeygenCryptoLoadedCtx; sep_cancel)
            (curve25519LoadedCtx_scalar hpl.curve25519)))
          (Nat.le_refl 448) inPtr sretPtr dq bs
      exact fnSpecAt_of_abiCallOk_sret (nArgs := 1) (Nat.le_refl 448)
        (fun rb => by
          dsimp only [aapcs64GprVals, scalarFromBytesModOrderWideStackSpec]
          refine pure_sepConj_elim_left fun ⟨hxs, hsret, hlen, hin, hout⟩ => ?_
          simp only [List.cons.injEq, and_true] at hxs
          exact pure_sepConj_intro_left ⟨hxs, hsret, hlen, hin, hout⟩ Entails.rfl)
        (fun _ _ => by dsimp only [scalarFromBytesModOrderWideStackSpec]; exact Entails.rfl)
        hWide
  have hCode : ctx ⊢ CodeAtomLoaded scalarFromHashSha512Atom pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hVen : ctx ⊢ AtomVeneersLoaded scalarFromHashSha512Atom pl := sfh_veneers_loaded hpl
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExtSound) rfl ?_
  intro envCtx _ _ _ hCalls
  refine arm64NoTpidr_to_with ?_
  refine (cliKeygenScalarFromHash_lowerSoundWith onExit pl ctx envCtx 448
    (fun d => sfhStackOf d.sym) hCode hVen ?_ ?_).forget
  · intro d hd
    simp only [cliKeygenScalarFromHash_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> decide
  · intro desc calleeCc sig spec hmem hLook hSig hCall
    simp only [cliKeygenScalarFromHash_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 0 1 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 1 2 calleeCc sig spec hLook hSig hCall⟩
    · dsimp only at hLook hSig hCall ⊢
      rw [resolveTarget_sym_zero]
      exact ⟨rfl, hCalls 2 3 calleeCc sig spec hLook hSig hCall⟩

/-! ## 3. Join Block 2 (`+0x98 → ret`) & Top-Level Contracts -/

private theorem sfh_midAllocaRes_eq (ab : ProofLib.V4.AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenScalarFromHash_l2.allocas ab =
      (⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128) := by
  have hall : cliKeygenScalarFromHash_l2.allocas.map ProofLib.V4.AllocaSlot.size = [128] := by decide +kernel
  rcases h : cliKeygenScalarFromHash_l2.allocas with _ | ⟨d, _ | _⟩ <;> simp [h] at hall
  change ProofLib.Core.V5.midAllocaRes ProofLib.Arm64.V4.arm64V4Arch.logic _ ab = _
  rw [midAllocaRes_arm64_eq, ProofLib.Arm64.V4.allocaRes_singleton, hall, AtomSep.sepConj_emp]

private theorem sfh_block2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (x0 x1 : BitVec 64) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (stPre : List.Vector (BitVec 64) 8) (pref112 tail16 : List (BitVec 8))
    (blockLen pos : Nat)
    (hout_bnd : x0.toNat + 32 ≤ 2 ^ 64) (hab0_bnd : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hpref : pref112.length = 112) (htail : tail16.length = 16)
    (hpos : pos < 128) (hblk : blockLen < 2 ^ 118) :
    let finalSt := CryptoGames.SHA512.sha512CompressState stPre
      (pref112 ++ sha512BitLen128BE (blockLen * 128 + pos))
    let resScalar := natToLeBytes 32 (leBytesToNat (finalSt.toList.flatMap (toBEBytes 8)) % edOrderL)
    let postFn : List Val → SepProp := fun rets =>
      |==> (ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenScalarFromHash_l2.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ptsTo x0 .full resScalar ∗ ptsToUninit x1 208 ∗ Sha512HwStorageInv pl)
    (ptsTo x1 .full pref112 ∗ ptsTo (x1 + 112#64) .full tail16 ∗
      ptsToUninit x0 32 ∗ ptsTo (x1 + 128#64) .full (sha512StateBytes stPre) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ∗
      Sha512HwStorageInv pl ∗ ptsToUninit (ab 0) 128) ⊢
    wpBlockTerm
      (progArch arm64V4Arch .erased sfhProg (sfhExt pl) { } (fun o _ => onExit o))
      .erased (sfhExt pl) { } cliKeygenScalarFromHash_l2 ab postFn postFn (fun o _ => onExit o) 2
      [.int .w64 x0, .int .w64 x1, .int .w64 (BitVec.ofNat 64 pos),
       .int .w64 (BitVec.ofNat 64 (blockLen / 2 ^ 64)), .int .w64 (BitVec.ofNat 64 blockLen)] := by
  dsimp only
  rw [ptsTo_split_16x7_v128 x1 hpref, ptsToUninit_split_16x8 (ab 0),
    ptsTo_split_n (x1 + 112#64) .full tail16 8 (by omega) (by omega)]
  have h120 : (x1 + 112#64) + BitVec.ofNat 64 8 = x1 + 120#64 := by bv_omega
  rw [h120, ← leBytes64_word64OfBytesLE (bs := tail16.take 8) (by simp [htail]),
    ← leBytes64_word64OfBytesLE (bs := tail16.drop 8) (by simp [htail])]
  prog_enter
  prog_steps_block
  rw [bitlen512_lo_eq blockLen pos hpos, bitlen512_hi_eq blockLen pos hblk hpos]
  set wHi := ProofLib.V4.bvBswap ProofLib.V4.W.w64 (BitVec.ofNat 64 ((8 * (blockLen * 128 + pos)) / 2 ^ 64))
  set wLo := ProofLib.V4.bvBswap ProofLib.V4.W.w64 (BitVec.ofNat 64 (8 * (blockLen * 128 + pos)))
  have hbitlen_eq : leBytes64 wHi ++ leBytes64 wLo = sha512BitLen128BE (blockLen * 128 + pos) := by
    simp only [wHi, wLo, leBytes64_bvBswap_eq_toBEBytes, sha512BitLen128BE]
  have h120' : x1 + 120#64 = (x1 + 112#64) + 8#64 := by bv_omega
  rw [h120']
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (x1 + 112#64) .full (leBytes64 wHi) ∗ ptsTo ((x1 + 112#64) + 8#64) .full (leBytes64 wLo)) ∗ _) ?_
  rw [pair64_to_128_ptsTo]
  prog_steps_block
  set blk := pref112 ++ sha512BitLen128BE (blockLen * 128 + pos)
  have hblk_len : blk.length = 128 := by simp [blk, hpref, sha512BitLen128BE_length]
  refine wpProgOps_call_ext_gpr0 (nArgs := 3)
    (preFn := compress512Pre pl (x1 + 128#64) (ab 0) .full stPre blk 1)
    (postFn := compress512Post pl (x1 + 128#64) (ab 0) .full stPre blk)
    (xs := [x1 + 128#64, ab 0, 1#64])
    (F := ptsTo x1 .full blk ∗ ptsToUninit x0 32 ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)))
    rfl (sfhExt_calls_compress512 pl (x1 + 128#64) (ab 0) .full stPre blk 1) rfl rfl
    (by
      dsimp only [compress512Pre, sha512StateAt]
      have hmerge_ab := merge_16x8_to_block128 (ab 0) hpref wHi wLo
      have hmerge_x1 := merge_16x8_to_block128 x1 hpref wHi wLo
      rw [hbitlen_eq] at hmerge_ab hmerge_x1
      rw [← hmerge_ab, ← hmerge_x1]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega⟩ Entails.rfl))
      sep_perm)
    ?_
  dsimp only [compress512Post, sha512StateAt]
  rw [chunks128_e2e_one hblk_len, List.foldl_cons, List.foldl_nil]
  rcases hfst : CryptoGames.SHA512.sha512CompressState stPre blk with ⟨stList, hstLen⟩
  rcases stList with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (exfalso; simp at hstLen; done)
  rw [ptsTo_split_16x8_v128 (ab 0) hblk_len, ptsTo_split_n x1 .full blk 127 (by omega) (by omega),
    show x1 + BitVec.ofNat 64 127 = x1 + 127#64 from rfl,
    list_eq_singleton_of_len1 (bs := blk.drop 127) (by simp [hblk_len])]
  prog_steps_block
  have hzero_x1 : (ptsTo x1 .full (blk.take 127) ∗ ptsTo (x1 + 127#64) .full [0#8]) ⊢
      |==> ptsToUninit x1 128 := by
    have h1 := ptsTo_uninit_of_full x1 (blk.take 127)
    have h2 := ptsTo_uninit_of_full (x1 + 127#64) [0#8]
    rw [List.length_take_of_le (by omega)] at h1
    simp only [List.length_singleton] at h2
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans bupd_join2 (AtomSep.bupd_mono ?_))
    rw [show (128 : Nat) = 127 + 1 from rfl, ptsToUninit_add (by decide)]
    exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo x1 .full (blk.take 127) ∗ ptsTo (x1 + 127#64) .full [0#8]) ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hzero_x1) (Entails.trans (AtomSep.bupd_frame_r _ _)
    (Entails.trans (AtomSep.bupd_mono ?_)
      (instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _ |>.elim_bupd)))
  have hst_split := sha512StateBytes_split_w128 (x1 + 128#64) w0 w1 w2 w3 w4 w5 w6 w7
  have h144 : x1 + 128#64 + 16#64 = x1 + 144#64 := by bv_omega
  have h160 : x1 + 128#64 + 32#64 = x1 + 160#64 := by bv_omega
  have h176 : x1 + 128#64 + 48#64 = x1 + 176#64 := by bv_omega
  rw [h144, h160, h176] at hst_split
  refine Entails.trans (by rw [ptsToUninit_split_16x8 x1, hst_split]; exact Entails.rfl) ?_
  prog_steps_block
  refine wpOps_isaRaw_rev64_16b_pair rfl ?_
  refine wpOps_isaRaw_rev64_16b_pair rfl ?_
  refine wpOps_isaRaw_rev64_16b_pair rfl ?_
  refine wpOps_isaRaw_rev64_16b_pair rfl ?_
  prog_steps_block
  set dig64 := [w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 8)
  have hdig_len : dig64.length = 64 := by
    simp [dig64, CryptoGames.HMAC.toBEBytes, List.flatMap_cons, List.flatMap_nil]
  have hab_merge :
      (ptsTo (ab 0) .full (leBytes128 (Arm64.rev64 w1 ++ Arm64.rev64 w0)) ∗
       ptsTo (ab 0 + 16#64) .full (leBytes128 (Arm64.rev64 w3 ++ Arm64.rev64 w2)) ∗
       ptsTo (ab 0 + 32#64) .full (leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4)) ∗
       ptsTo (ab 0 + 48#64) .full (leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6))) =
      ptsTo (ab 0) .full dig64 :=
    rev64_quad_merge_be (ab 0) w0 w1 w2 w3 w4 w5 w6 w7
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0) .full (leBytes128 (Arm64.rev64 w1 ++ Arm64.rev64 w0)) ∗
     ptsTo (ab 0 + 16#64) .full (leBytes128 (Arm64.rev64 w3 ++ Arm64.rev64 w2)) ∗
     ptsTo (ab 0 + 32#64) .full (leBytes128 (Arm64.rev64 w5 ++ Arm64.rev64 w4)) ∗
     ptsTo (ab 0 + 48#64) .full (leBytes128 (Arm64.rev64 w7 ++ Arm64.rev64 w6))) ∗ _) ?_
  rw [hab_merge]
  refine Entails.trans (sepConj_mono_left _ (AtomSep.assert_pure_left (ptsTo_va_bound (by intro h; simp [h] at hdig_len)))) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hab_va => ?_
  have hab_bnd : (ab 0).toNat + 64 ≤ 2 ^ 64 := by
    rw [hdig_len] at hab_va; unfold Arm64.USER_VA_LIMIT at hab_va; omega
  have hdec0 :
      Val.encodeLE ProofLib.V4.MemW.w128
        (Val.decodeLE ProofLib.V4.MemW.w128 (List.take 16 (List.drop 0 (leBytes128 0#128)))) =
      leBytes128 0#128 := by decide +kernel
  simp only [hdec0]
  refine wpProgOps_call_ext_sret (nArgs := 1)
    (preFn := widePre (ab 0) x0 .full dig64)
    (postFn := widePost (ab 0) x0 .full dig64)
    (sretPtr := x0) (xs := [ab 0])
    (F := ptsTo (x1 + 80#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 96#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 112#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 64#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 32#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 48#64) .full (leBytes128 0#128) ∗
      ptsTo x1 .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗
      Sha512HwStorageInv pl ∗
      ptsTo (x1 + 128#64) .full (leBytes128 (w1 ++ w0)) ∗
      ptsTo (x1 + 144#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (x1 + 160#64) .full (leBytes128 (w5 ++ w4)) ∗
      ptsTo (x1 + 176#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)))
    rfl (sfhExt_calls_wide pl (ab 0) x0 .full dig64) rfl rfl
    (by
      dsimp only [widePre]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hdig_len, hab_bnd, hout_bnd⟩ Entails.rfl))
      sep_perm)
    ?_
  dsimp only [widePost]
  prog_steps_block
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  rw [sfh_midAllocaRes_eq]
  have hab_uninit_bnd : ptsToUninit (ab 0) 128 ⊢ ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 128 :=
    pure_sepConj_intro_left hab0_bnd Entails.rfl
  have hfree_ab :
      (ptsTo (ab 0) .full dig64 ∗
       ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes128 0#128)) ⊢
      |==> ptsToUninit (ab 0) 128 := by
    have ha : ptsTo (ab 0) .full dig64 ⊢ |==> ptsToUninit (ab 0) 64 := by
      simpa [hdig_len] using ptsTo_uninit_of_full (ab 0) dig64
    have hb := uninit_of_ptsTo_16x4 (ab 0 + 64#64) (leBytes128 0#128) (leBytes128 0#128)
      (leBytes128 0#128) (leBytes128 0#128) (by simp) (by simp) (by simp) (by simp)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hb
    refine Entails.trans (sepConj_mono ha hb) (Entails.trans bupd_join2 (AtomSep.bupd_mono ?_))
    rw [show (128 : Nat) = 64 + 64 from rfl, ptsToUninit_add (by decide)]
    exact Entails.rfl
  have hfree_x1 :
      (ptsTo x1 .full (leBytes128 0#128) ∗
       ptsTo (x1 + 16#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 32#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 48#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 64#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 80#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 96#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 112#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 128#64) .full (leBytes128 (w1 ++ w0)) ∗
       ptsTo (x1 + 144#64) .full (leBytes128 (w3 ++ w2)) ∗
       ptsTo (x1 + 160#64) .full (leBytes128 (w5 ++ w4)) ∗
       ptsTo (x1 + 176#64) .full (leBytes128 (w7 ++ w6)) ∗
       ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) ⊢
      |==> ptsToUninit x1 208 := by
    have h0len : (leBytes128 0#128).length = 16 := by simp
    have hq1 := uninit_of_ptsTo_16x4 x1 _ _ _ _ h0len h0len h0len h0len
    have hq2 := uninit_of_ptsTo_16x4 (x1 + 64#64) _ _ _ _ h0len h0len h0len h0len
    have hq3 := uninit_of_ptsTo_16x4 (x1 + 128#64) (leBytes128 (w1 ++ w0)) (leBytes128 (w3 ++ w2))
      (leBytes128 (w5 ++ w4)) (leBytes128 (w7 ++ w6)) (by simp) (by simp) (by simp) (by simp)
    have hq4a : ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ⊢ |==> ptsToUninit (x1 + 192#64) 8 := by
      rw [ptsToU64]
      simpa only [AtomSep.length_leBytes64] using ptsTo_uninit_of_full (x1 + 192#64) (leBytes64 (BitVec.ofNat 64 blockLen))
    have hq4b : ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ⊢ |==> ptsToUninit (x1 + 200#64) 8 := by
      rw [ptsToU64]
      simpa only [AtomSep.length_leBytes64] using ptsTo_uninit_of_full (x1 + 200#64) (leBytes64 (BitVec.ofNat 64 (blockLen / 2 ^ 64)))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq2 hq3
    have hq4 : (ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
        ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64))) ⊢
        |==> ptsToUninit (x1 + 192#64) 16 := by
      refine Entails.trans (sepConj_mono hq4a hq4b) (Entails.trans bupd_join2 (AtomSep.bupd_mono ?_))
      have u := ptsToUninit_add (addr := x1 + 192#64) (m := 8) (n := 8) (by decide)
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at u
      rw [u]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo x1 .full (leBytes128 0#128) ∗ ptsTo (x1 + 16#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 48#64) .full (leBytes128 0#128)) ∗
      (ptsTo (x1 + 64#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 80#64) .full (leBytes128 0#128) ∗
       ptsTo (x1 + 96#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 112#64) .full (leBytes128 0#128)) ∗
      (ptsTo (x1 + 128#64) .full (leBytes128 (w1 ++ w0)) ∗ ptsTo (x1 + 144#64) .full (leBytes128 (w3 ++ w2)) ∗
       ptsTo (x1 + 160#64) .full (leBytes128 (w5 ++ w4)) ∗ ptsTo (x1 + 176#64) .full (leBytes128 (w7 ++ w6))) ∗
      (ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
       ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)))) ?_
    refine Entails.trans (sepConj_mono hq1 (sepConj_mono hq2 (sepConj_mono hq3 hq4))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ bupd_join2)) ?_
    refine Entails.trans (sepConj_mono_right _ bupd_join2) ?_
    refine Entails.trans bupd_join2 (AtomSep.bupd_mono ?_)
    have u1 := ptsToUninit_add (addr := x1) (m := 64) (n := 144) (by decide)
    have u2 := ptsToUninit_add (addr := x1 + 64#64) (m := 64) (n := 80) (by decide)
    have u3 := ptsToUninit_add (addr := x1 + 128#64) (m := 64) (n := 16) (by decide)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at u1 u2 u3
    rw [u1, u2, u3]; exact Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ((ptsTo (ab 0) .full dig64 ∗ ptsTo (ab 0 + 64#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes128 0#128)) ∗
     (ptsTo x1 .full (leBytes128 0#128) ∗ ptsTo (x1 + 16#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 32#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 48#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 64#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 80#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 96#64) .full (leBytes128 0#128) ∗ ptsTo (x1 + 112#64) .full (leBytes128 0#128) ∗
      ptsTo (x1 + 128#64) .full (leBytes128 (w1 ++ w0)) ∗ ptsTo (x1 + 144#64) .full (leBytes128 (w3 ++ w2)) ∗
      ptsTo (x1 + 160#64) .full (leBytes128 (w5 ++ w4)) ∗ ptsTo (x1 + 176#64) .full (leBytes128 (w7 ++ w6)) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)))) ∗
    (ptsTo x0 .full (natToLeBytes 32 (leBytesToNat dig64 % edOrderL)) ∗ Sha512HwStorageInv pl)) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono hfree_ab hfree_x1) bupd_join2)) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ hab_uninit_bnd)) ?_
  sep_perm

theorem scalar_from_hash_sha512_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    {stackNeed : Nat} (hstack : 4608 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.atomAddr scalarFromHashSha512Atom.id) ctx
      (scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen stackNeed) := by
  have hLinked := sfh_prog_linked hpl hctx hhw_bit hhwcap
  refine abiCallOk_of_wpProgCall_gpr (sym := 3) (ccId := 0) (nArgs := 2) (nRets := 0) (tp := 0#64)
    hLinked rfl (Nat.le_trans (by decide) hstack)
    (fun xs =>
      ⌜xs = [outPtr, hasherPtr] ∧ outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit outPtr 32 ∗ Sha512HasherAt hasherPtr rem st blockLen ∗ Sha512HwStorageInv pl)
    (fun _ _ =>
      ptsTo outPtr .full (scalarFromSha512State st rem blockLen) ∗
      ptsToUninit hasherPtr 208 ∗ Sha512HwStorageInv pl)
    (fun rb => by
      dsimp only [aapcs64GprVals, scalarFromHashSha512Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hbnd⟩ => ?_
      exact pure_sepConj_intro_left ⟨show [rb.x0, rb.x1] = [outPtr, hasherPtr] by rw [hx0, hx1], hbnd⟩ Entails.rfl)
    (fun _ _ => by dsimp only [scalarFromHashSha512Spec]; exact Entails.rfl)
    ?_
  intro xs hlen
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp at hlen
  refine Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
  refine pure_sepConj_elim_left fun ⟨hxs, hout_bnd⟩ => ?_
  simp only [List.cons.injEq, and_true] at hxs
  rcases hxs with ⟨rfl, rfl⟩
  unfold Sha512HasherAt
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜x1.toNat + 208 ≤ 2 ^ 64 ∧ rem.length < 128 ∧ blockLen < 2 ^ 118⌝ ∗
    (ptsToUninit x0 32 ∗ ptsTo x1 .full rem ∗
      ptsToUninit (x1 + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
      ptsToU8 (x1 + 0x7f#64) .full (BitVec.ofNat 8 rem.length) ∗
      ptsTo (x1 + 0x80#64) .full (sha512StateBytes st) ∗
      ptsToU64 (x1 + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ∗
      Sha512HwStorageInv pl)) ?_
  refine pure_sepConj_elim_left fun ⟨hhash_bnd, hrem_lt, hblk_lt⟩ => ?_
  prog_inline; intro ab _; dsimp only [List.map]; prog_enter
  prog_steps_block
  rw [zeroExtend_ofNat8_lt128 hrem_lt, xor_127_eq_sub hrem_lt]
  refine Entails.trans (sepConj_mono_left _ (by sep_perm : _ ⊢
    (ptsToUninit (x1 + BitVec.ofNat 64 rem.length) (127 - rem.length) ∗
      ptsToU8 (x1 + 127#64) .full (BitVec.ofNat 8 rem.length)) ∗
    (ptsToUninit x0 32 ∗ ptsTo x1 .full rem ∗
      ptsTo (x1 + 128#64) .full (sha512StateBytes st) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ∗
      Sha512HwStorageInv pl))) ?_
  refine Entails.trans (sepConj_mono_left _ (Entails.trans (sepConj_mono_left _ (hasher_buf_split_for_pad x1 hrem_lt)) (AtomSep.bupd_frame_r _ _))) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _)
    (Entails.trans (AtomSep.bupd_mono ?_)
      (instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _ |>.elim_bupd))
  prog_steps_block
  refine wpProgOps_call_ext_gpr1 (nArgs := 3) (preFn := memsetPre) (postFn := memsetPost)
    (xs := [x1 + BitVec.ofNat 64 rem.length + 1#64, 0#64, BitVec.ofNat 64 (127 - rem.length)])
    (F := ptsTo x1 .full rem ∗ ptsTo (x1 + BitVec.ofNat 64 rem.length) .full [0x80#8] ∗
      ptsToUninit x0 32 ∗ ptsTo (x1 + 128#64) .full (sha512StateBytes st) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ∗
      Sha512HwStorageInv pl ∗
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenScalarFromHash_l2.allocas ab)
    rfl (sfhExt_calls_memset pl) rfl rfl
    (by
      have hn : (BitVec.ofNat 64 (127 - rem.length)).toNat = 127 - rem.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      dsimp only [memsetPre]
      rw [hn]
      change _ ⊢ (⌜_⌝ ∗ ptsToUninit (x1 + BitVec.ofNat 64 rem.length + 1#64) (127 - rem.length)) ∗ _
      sep_cancel
      bv_omega)
    ?_
  intro r0
  have hn : (BitVec.ofNat 64 (127 - rem.length)).toNat = 127 - rem.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  dsimp only [memsetPost]
  rw [hn]
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜r0 = x1 + BitVec.ofNat 64 rem.length + 1#64⌝ ∗
    ((ptsTo x1 .full rem ∗
      ptsTo (x1 + BitVec.ofNat 64 rem.length) .full [0x80#8] ∗
      ptsTo (x1 + BitVec.ofNat 64 rem.length + 1#64) .full (List.replicate (127 - rem.length) 0#8)) ∗
      ptsToUninit x0 32 ∗ ptsTo (x1 + 128#64) .full (sha512StateBytes st) ∗
      ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
      ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ∗
      Sha512HwStorageInv pl ∗
      ProofLib.Core.V5.midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliKeygenScalarFromHash_l2.allocas ab)) ?_
  refine pure_sepConj_elim_left fun _ => ?_
  rw [pad128_merge x1 hrem_lt]
  conv_lhs => rw [sfh_midAllocaRes_eq]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 128 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hab0_bnd => ?_
  prog_steps_block
  set blk1 := rem ++ [0x80#8] ++ List.replicate (127 - rem.length) 0#8
  have hblk1_len : blk1.length = 128 := by simp [blk1]; omega
  by_cases hlt112 : rem.length < 112
  · have hgt : (15#64 : BitVec 64).ult (BitVec.ofNat 64 (127 - rem.length)) = true := by
      simp [BitVec.ult]; omega
    prog_branch_true
    have hblk1_split : blk1 = (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++ List.replicate 16 0#8 := by
      dsimp only [blk1]
      rw [show 127 - rem.length = (111 - rem.length) + 16 by omega, List.replicate_add]
      simp only [List.append_assoc]
    have hpref_len : (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8).length = 112 := by simp; omega
    have hfin_eq : scalarFromSha512State st rem blockLen =
        natToLeBytes 32 (leBytesToNat ((CryptoGames.SHA512.sha512CompressState st
          ((rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) ++
            sha512BitLen128BE (blockLen * 128 + rem.length))).toList.flatMap (toBEBytes 8)) % edOrderL) := by
      unfold scalarFromSha512State sha512FinalizeState
      simp only [hlt112, ↓reduceIte]
    rw [hfin_eq]
    refine Entails.trans ?_
      (sfh_block2_ok (onExit := onExit) (pl := pl) x0 x1 ab st
        (rem ++ [0x80#8] ++ List.replicate (111 - rem.length) 0#8) (List.replicate 16 0#8)
        blockLen rem.length hout_bnd hab0_bnd hpref_len (by simp) hrem_lt hblk_lt)
    rw [hblk1_split, ptsTo_append (by simp; omega), hpref_len]
    sep_perm
  · have hnotgt : ¬((15#64 : BitVec 64).ult (BitVec.ofNat 64 (127 - rem.length)) = true) := by
      simp [BitVec.ult]; omega
    prog_branch_false
    refine Entails.trans (by rw [ptsTo_split_16x8_v128 x1 hblk1_len, ptsToUninit_split_16x8 (ab 0)]; exact Entails.rfl) ?_
    prog_enter; prog_steps_block
    refine wpProgOps_call_ext_gpr0 (nArgs := 3)
      (preFn := compress512Pre pl (x1 + 128#64) (ab 0) .full st blk1 1)
      (postFn := compress512Post pl (x1 + 128#64) (ab 0) .full st blk1)
      (xs := [x1 + 128#64, ab 0, 1#64])
      (F := ptsTo x1 .full (leBytes128 (AsmCore.word128OfBytesLE (blk1.take 16) 0)) ∗
        ptsTo (x1 + 16#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 16).take 16) 0)) ∗
        ptsTo (x1 + 32#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 32).take 16) 0)) ∗
        ptsTo (x1 + 48#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 48).take 16) 0)) ∗
        ptsTo (x1 + 64#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 64).take 16) 0)) ∗
        ptsTo (x1 + 80#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 80).take 16) 0)) ∗
        ptsTo (x1 + 96#64) .full (leBytes128 (AsmCore.word128OfBytesLE ((blk1.drop 96).take 16) 0)) ∗
        ptsTo (x1 + 112#64) .full (leBytes128 (AsmCore.word128OfBytesLE (blk1.drop 112) 0)) ∗
        ptsToUninit x0 32 ∗
        ptsToU64 (x1 + 192#64) .full (BitVec.ofNat 64 blockLen) ∗
        ptsToU64 (x1 + 200#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)))
      rfl (sfhExt_calls_compress512 pl (x1 + 128#64) (ab 0) .full st blk1 1) rfl rfl
      (by
        dsimp only [compress512Pre, sha512StateAt]
        rw [ptsTo_split_16x8_v128 (ab 0) hblk1_len]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, by omega⟩ Entails.rfl))
        sep_perm)
      ?_
    dsimp only [compress512Post, sha512StateAt]
    rw [chunks128_e2e_one hblk1_len, List.foldl_cons, List.foldl_nil]
    set st1 := CryptoGames.SHA512.sha512CompressState st blk1
    have hab_uninit : ptsTo (ab 0) .full blk1 ⊢ |==> ptsToUninit (ab 0) 128 := by
      simpa [hblk1_len] using ptsTo_uninit_of_full (ab 0) blk1
    prog_pure_n 3
    refine Entails.trans (by sep_perm : _ ⊢ ptsTo (ab 0) .full blk1 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hab_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _)
      (Entails.trans (AtomSep.bupd_mono ?_)
        (instElimBupdArm64WpOpsStore _ _ _ _ _ _ _ _ _ _ _ |>.elim_bupd)))
    prog_steps_block
    have hfin_eq : scalarFromSha512State st rem blockLen =
        natToLeBytes 32 (leBytesToNat ((CryptoGames.SHA512.sha512CompressState st1
          (List.replicate 112 0#8 ++ sha512BitLen128BE (blockLen * 128 + rem.length))).toList.flatMap (toBEBytes 8)) % edOrderL) := by
      unfold scalarFromSha512State sha512FinalizeState
      simp only [hlt112, ↓reduceIte, st1, blk1]
    rw [hfin_eq]
    refine Entails.trans ?_
      (sfh_block2_ok (onExit := onExit) (pl := pl) x0 x1 ab st1
        (List.replicate 112 0#8) (blk1.drop 112) blockLen rem.length
        hout_bnd hab0_bnd (by simp) (by simp [hblk1_len]) hrem_lt hblk_lt)
    dsimp only [ProofLib.V4.Val.encodeLE]
    rw [← zero128_7_merge x1, leBytes128_word128OfBytesLE (bs := blk1.drop 112) (by simp [hblk1_len])]
    sep_perm

theorem scalar_from_hash_sha512_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    {stackNeed : Nat} (hstack : 4608 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.symAddr scalarFromHashSha512Sym) ctx
      (scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen stackNeed) := by
  rw [hpl.sym_scalar_from_hash]
  exact scalar_from_hash_sha512_atom_ok hpl outPtr hasherPtr rem st blockLen hstack hctx hhw_bit hhwcap

end LibsignalBinary.Proofs.Cli.KeygenScalarFromHash
