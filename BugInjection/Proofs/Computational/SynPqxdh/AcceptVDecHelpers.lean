/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Protocol.Pqxdh2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CryptoHkdf1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Image-Free VDec Packing & Memory Helpers for `Pqxdh::accept` (`SynPqxdh.AcceptVDecHelpers`)

Shared pure bitvector, separation-logic packing, and `.rodata` projection lemmas used by both
`SynPqxdh.Bug09Accept` and `SynPqxdh.Bug10Accept`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.AcceptVDecHelpers

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU32 ptsToUninit pers_dup sepConj_assoc emp_sepConj
  sepConj_mono sepConj_mono_right pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open CryptoGames.HKDF (hkdf hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Pure.CipherEquiv (
  keyToBytes32_bytesToKey32
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ChainKeyAt)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (bytes144_chunks9)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (hkdfExtractRawBytes)
open LibsignalBinary.Proofs.Protocol.Pqxdh1a (
  HandshakeKeysAt pqxdhInfoBytes pqxdhInfoBytes_eq_rodata pqxdhDeriveKeys hkdfExpand_96_length
)
open LibsignalBinary.Proofs.Protocol.Pqxdh2 (
  PqxdhAcceptResultOwn leBytes128_pair_of_len32 split_bytes96
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp)

theorem orr_one_of_align16 (p : BitVec 64) (h : p.toNat % 16 = 0) :
    (p ||| 1#64) = p + 1#64 := by
  have hp_lt := p.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rcases i with _ | i
  · rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have h1 : (p.toNat + 1) % 2 = 1 := by omega
    simp [h1]
  · rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (p.toNat + 1) / 2 = p.toNat / 2 := by omega
    simp [hdiv]

theorem ff32_eq_qpair :
    leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
      leBytes128 0xffffffffffffffffffffffffffffffff#128 = List.replicate 32 0xff#8 := by
  decide

theorem split_hmac144_9_single (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 144) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE bs 32)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE bs 48)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE bs 64)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE bs 80)) ∗
        ptsTo (addr + 96#64) .full (leBytes128 (word128OfBytesLE bs 96)) ∗
        ptsTo (addr + 112#64) .full (leBytes128 (word128OfBytesLE bs 112)) ∗
        ptsTo (addr + 128#64) .full (leBytes128 (word128OfBytesLE bs 128))) := by
  conv_lhs => rw [bytes144_chunks9 bs hlen]
  have hl16 : ∀ k, (leBytes128 k).length = 16 := fun _ => AtomSep.Pure.leBytes128_length _
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := addr) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16,
      ptsTo_append (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (by simp [hl16]), hl16]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_uninit144_9 (addr : BitVec 64) :
    ptsToUninit addr 144 =
      (ptsToUninit addr 16 ∗ ptsToUninit (addr + 16#64) 16 ∗ ptsToUninit (addr + 32#64) 16 ∗
        ptsToUninit (addr + 48#64) 16 ∗ ptsToUninit (addr + 64#64) 16 ∗
        ptsToUninit (addr + 80#64) 16 ∗ ptsToUninit (addr + 96#64) 16 ∗
        ptsToUninit (addr + 112#64) 16 ∗ ptsToUninit (addr + 128#64) 16) := by
  rw [ptsToUninit_add (addr := addr) (m := 16) (n := 128) (by decide),
      ptsToUninit_add (addr := addr + 16#64) (m := 16) (n := 112) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64) (m := 16) (n := 96) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64) (m := 16) (n := 80) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 64)
        (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 48)
        (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := addr + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_sret104 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 104 =
      (ptsToUninit sretPtr 4 ∗ ptsToUninit (sretPtr + 4#64) 16 ∗
        ptsToUninit (sretPtr + 20#64) 16 ∗ ptsToUninit (sretPtr + 36#64) 16 ∗
        ptsToUninit (sretPtr + 52#64) 16 ∗ ptsToUninit (sretPtr + 68#64) 16 ∗
        ptsToUninit (sretPtr + 84#64) 16 ∗ ptsToUninit (sretPtr + 100#64) 4) := by
  rw [ptsToUninit_add (addr := sretPtr) (m := 4) (n := 100) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64) (m := 16) (n := 84) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64) (m := 16) (n := 68) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64) (m := 16) (n := 52) (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 36)
        (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64) (m := 16) (n := 20)
        (by decide),
      ptsToUninit_add (addr := sretPtr + 4#64 + 16#64 + 16#64 + 16#64 + 16#64 + 16#64)
        (m := 16) (n := 4) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem split_okm96 (addr : BitVec 64) (okm : List (BitVec 8)) (hokm96 : okm.length = 96) :
    ptsTo addr .full okm =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
        ptsTo (addr + 32#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
        ptsTo (addr + 48#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
        ptsTo (addr + 64#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
        ptsTo (addr + 80#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16))) := by
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  conv_lhs =>
    rw [split_bytes96 okm hokm96, List.append_assoc,
        ptsTo_append (bs1 := okm.take 32)
          (by rw [hrk32, List.length_append, hck32, hpqr32]; decide), hrk32,
        ptsTo_append (bs1 := (okm.drop 32).take 32) (by rw [hck32, hpqr32]; decide), hck32,
        ← leBytes128_pair_of_len32 hrk32, ← leBytes128_pair_of_len32 hck32,
        ← leBytes128_pair_of_len32 hpqr32,
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE (okm.take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length]),
        ptsTo_append (bs1 := leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0))
          (by simp [AtomSep.Pure.leBytes128_length])]
    simp only [AtomSep.Pure.leBytes128_length, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem split_bytes32_qpair (addr : BitVec 64) (bs : List (BitVec 8)) (h32 : bs.length = 32) :
    ptsTo addr .full bs =
      (ptsTo addr .full (leBytes128 (word128OfBytesLE bs 0)) ∗
        ptsTo (addr + 16#64) .full (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs =>
    rw [← leBytes128_pair_of_len32 h32,
        ptsTo_append (addr := addr) (by simp [AtomSep.Pure.leBytes128_length]),
        show (leBytes128 (word128OfBytesLE bs 0)).length = 16
          by simp [AtomSep.Pure.leBytes128_length]]

theorem pack_sret_ok (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (F : ShaCompress) (secrets okm : List (BitVec 8))
    (hokm : okm = hkdfExpand F (hkdfExtractRawBytes F none secrets) pqxdhInfoBytes 96)
    (hsret104 : sretPtr.toNat + 104 ≤ 2 ^ 64) :
    (ptsToU32 sretPtr .full 0#32 ∗
      ptsTo (sretPtr + 4#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
      ptsTo (sretPtr + 20#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
      ptsTo (sretPtr + 36#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 0)) ∗
      ptsTo (sretPtr + 52#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 64).take 32) 16)) ∗
      ptsTo (sretPtr + 68#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
      ptsTo (sretPtr + 84#64) .full (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
      ptsToU32 (sretPtr + 100#64) .full 0#32) ⊢
    PqxdhAcceptResultOwn block sretPtr .full (.ok (pqxdhDeriveKeys F secrets)) := by
  subst hokm
  set okm := hkdfExpand F (hkdfExtractRawBytes F none secrets) pqxdhInfoBytes 96
  have hokm96 : okm.length = 96 := hkdfExpand_96_length F _ pqxdhInfoBytes
  have hrk32 : (okm.take 32).length = 32 := by rw [List.length_take, hokm96]; omega
  have hck32 : ((okm.drop 32).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  have hpqr32 : ((okm.drop 64).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, hokm96]; omega
  dsimp only [PqxdhAcceptResultOwn, pqxdhDeriveKeys, hkdf, HandshakeKeysAt, ChainKeyAt]
  change _ ⊢ ⌜sretPtr.toNat + 104 ≤ 2 ^ 64⌝ ∗ ptsToU32 sretPtr .full 0#32 ∗
    (⌜(sretPtr + 4#64).toNat + 100 ≤ 2 ^ 64 ∧ (okm.take 32).length = 32 ∧
        ((okm.drop 64).take 32).length = 32⌝ ∗
      ptsTo (sretPtr + 4#64) .full (okm.take 32) ∗
      ptsTo ((sretPtr + 4#64) + 0x20#64) .full ((okm.drop 64).take 32) ∗
      (⌜((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64⌝ ∗
        ptsTo ((sretPtr + 4#64) + 0x40#64) .full
          (CryptoGames.HMAC.keyToBytes32 (CryptoGames.HKDF.bytesToKey32 ((okm.drop 32).take 32))) ∗
        ptsToU32 (((sretPtr + 4#64) + 0x40#64) + 0x20#64) .full 0#32))
  rw [keyToBytes32_bytesToKey32 hck32,
      pure_eq_emp hsret104, emp_sepConj,
      pure_eq_emp ⟨by bv_omega, hrk32, hpqr32⟩, emp_sepConj,
      pure_eq_emp (by bv_omega : ((sretPtr + 4#64) + 0x40#64).toNat + 36 ≤ 2 ^ 64), emp_sepConj,
      show (sretPtr + 4#64) + 0x20#64 = sretPtr + 36#64 by bv_omega,
      show (sretPtr + 4#64) + 0x40#64 = sretPtr + 68#64 by bv_omega,
      show (sretPtr + 68#64) + 0x20#64 = sretPtr + 100#64 by bv_omega,
      split_bytes32_qpair (sretPtr + 4#64) (okm.take 32) hrk32,
      split_bytes32_qpair (sretPtr + 36#64) ((okm.drop 64).take 32) hpqr32,
      split_bytes32_qpair (sretPtr + 68#64) ((okm.drop 32).take 32) hck32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sep_cancel

theorem intro_ro_pqxdhInfo_atom {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl) :
    ctx ⊢ ctx ∗
      ⌜(pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id).toNat +
          pqxdhInfoBytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr
        LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom.id)
        .discarded pqxdhInfoBytes := by
  refine Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl ?_)
  refine Entails.trans hro ?_
  have hb := roDataAtomLoaded_bounds
    LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom pl
  have hp := roDataAtomLoaded_noRelocs
    (atom := LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_362Atom)
    (pl := pl) rfl
  rw [pqxdhInfoBytes_eq_rodata]
  refine Entails.trans (Entails.of_eq (pers_dup _)) ?_
  refine Entails.trans (sepConj_mono hb hp) ?_
  exact pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left (Nat.le_trans h.2 (by decide)) (by sep_cancel)

theorem abiCallOk_absorb_ctx {onExit : ProcessOutcome → Prop} {addr : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (h : AbiCallOk onExit addr ctx
      { stackNeed := spec.stackNeed, pre := fun rb => ctx ∗ spec.pre rb, post := spec.post }) :
    AbiCallOk onExit addr ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine AtomSep.Reaches.mono_pre ?_ (h rb spec.stackNeed hsp (Nat.le_refl _))
  refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) Entails.rfl)
    (by dsimp only; sep_perm)

end BugInjection.Proofs.Computational.SynPqxdh.AcceptVDecHelpers
