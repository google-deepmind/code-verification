/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17

/-!
# Hardware ARMv8 AES-256-CBC Decryption Loop Phases (`LibsignalBinary.Proofs.Crypto.Aes.CbcDecLoops`)

Proves the 17-block parallel (`decrypt_par`) and 1-block remainder (`decrypt`) hardware CBC loop
phases (`+0x01f0 .. +0x05d0`) for `signal_crypto::aes_cbc::aes_256_cbc_decrypt`
(`aes256CbcDecryptAtom`) in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Aes.CbcDecLoops

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac MachineRegs AbiCallOk Reaches Entails
  CodeAtomLoaded regsOwn StackBelow CalleeSavedPreserved
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (bytesToBlock blockToBytesLE)
open CryptoGames.HKDF (bytesToKey32)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Armv8.Defs (
  armv8ExpandKey armv8InvExpandedKeys roundKeys15At blocks17At bytesToU128LE u128ToBytesLE)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8Block (armv8Decrypt15Atom)
open LibsignalBinary.Proofs.Crypto.Aes.Armv8ExpandBase (
  sp_sub_mod16 leBytes128_eq_u128ToBytesLE u128ToBytesLE_length)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (
  aes256CbcDecryptAtom AesCbcPlacement AesCbcHwCtx
  u128ToBytesLE_eq_blockToBytesLE bytesToU128LE_eq_bytesToBlock
  cbcChainAt cbcChainAt_zero cbcChainAt_succ cbcChainAt_length
  cbcPrefixBytes cbcPrefixBytes_zero cbcPrefixBytes_length cbcPrefixBytes_step1)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDecPar17 (
  aesDec15InPlaceSpec aesDec15InPlaceSpec_frameX16 aesDec15InPlaceSpec_frameX30
  aesDec15InPlace_atom_ok bytesToBlocks17 blocks17Bytes blocks16InitAt
  ptsTo_272_eq_blocks17At ptsTo_split_chunk272 ptsTo_split_block16 cbcPar17PlainVec
  ctx_dec15_code reaches_bind_regs reaches_apply_bupd
  par17Iter_partA par17Iter_partB1 par17Iter_partB2)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  aesDec15InPlaceSpec_frameX16 aesDec15InPlaceSpec_frameX30

attribute [local irreducible] aes256Dec

/-- 17-block hardware CBC decrypt loop (`+0x0200 .. +0x0344`) over `rem ≥ 1` remaining chunks. -/
theorem cbcDecPar17Loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hct_lt : ct.length < 2 ^ 63) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
    (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64) :
    ∀ (rem : Nat) (k : Nat),
      1 ≤ rem → k + rem = (ct.length / 16) / 17 →
      ∀ (rb0 rbL : MachineRegs),
        rbL.sp = sp0 - 4016#64 →
        rbL.x21 = outPtr + BitVec.ofNat 64 (272 * k) →
        rbL.x22 = BitVec.ofNat 64 rem →
        rbL.x23 = (sp0 - 4016#64) + 1248#64 →
        rbL.x24 = (sp0 - 4016#64) + 2928#64 →
        rbL.x25 = ctPtr →
        rbL.x26 = (ctPtr + BitVec.ofNat 64 (272 * k)) + 128#64 →
        CalleeSavedPreserved { rb0 with
          sp := rbL.sp, x21 := rbL.x21, x22 := rbL.x22,
          x23 := rbL.x23, x24 := rbL.x24, x25 := rbL.x25, x26 := rbL.x26 } rbL →
        (∀ rbE : MachineRegs,
          rbE.sp = sp0 - 4016#64 →
          rbE.x23 = (sp0 - 4016#64) + 1248#64 →
          rbE.x24 = (sp0 - 4016#64) + 2928#64 →
          rbE.x25 = ctPtr →
          CalleeSavedPreserved { rb0 with
            sp := rbE.sp, x21 := rbE.x21, x22 := rbE.x22,
            x23 := rbE.x23, x24 := rbE.x24, x25 := rbE.x25, x26 := rbE.x26 } rbE →
          let fp := sp0 - 4016#64
          let baseBlocks := 17 * ((ct.length / 16) / 17)
          Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x344#64)
            (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbE ∗ StackBelow fp subCap ∗
              ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
              ptsTo ctPtr dqCt ct ∗
              roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
              ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct baseBlocks) ∗
              ptsToUninit (outPtr + BitVec.ofNat 64 (16 * baseBlocks)) (ct.length - 16 * baseBlocks) ∗
              ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct baseBlocks)) ∗ R) post) →
        let fp := sp0 - 4016#64
        Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x200#64)
          (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbL ∗ StackBelow fp subCap ∗
            ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
            ptsTo ctPtr dqCt ct ∗
            roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) ∗
            ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * k))) ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro k _ hk_sum rb0 rbL hsp hx21 hx22 hx23 hx24 hx25 hx26 hcs0 hdone fp
    have hk_blk : 17 * (k + 1) ≤ ct.length / 16 := by omega
    have hk_len : 272 * (k + 1) ≤ ct.length := by omega
    have hsplit_ct := (ptsTo_split_chunk272 (k := k) (ctPtr := ctPtr) (dqCt := dqCt) hk_len hct_lt).trans
      (by rw [ptsTo_272_eq_blocks17At (ptr := ctPtr + BitVec.ofNat 64 (272 * k)) (by simp; omega)] : _ = _)
    rw [hsplit_ct]
    refine Reaches.mono_pre (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbL ∗
        StackBelow fp subCap ∗ ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
        blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt (bytesToBlocks17 ((ct.drop (272 * k)).take 272)) ∗
        roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
        (ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) ∗
         ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * k))) ∗
         ptsTo ctPtr dqCt (ct.take (272 * k)) ∗
         ptsTo (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) dqCt (ct.drop (272 * (k + 1))) ∗ R))
      (by sep_perm) ?_
    refine par17Iter_partA hpl hc hmemcpy sp0 ctPtr outPtr dqCt ct keyBytes k (rem' + 1) subCap _ post
      hsp0 hsp_bound hkey hk_len hct_bnd rbL hsp hx21 hx22 hx23 hx24 hx25 hx26
      fun rbM hm_sp hm_x21 hm_x22 hm_x23 hm_x24 hm_x25 hm_x26 hcsM => ?_
    refine Reaches.mono_pre (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ regsOwn rbM ∗
        blocks16InitAt (fp + 16#64) (bytesToBlocks17 ((ct.drop (272 * k)).take 272)) ∗
        blocks17At (fp + 1248#64) .full ((bytesToBlocks17 ((ct.drop (272 * k)).take 272)).map (aes256Dec (bytesToKey32 keyBytes))) ∗
        ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * k))) ∗
        (ctx ∗ StackBelow fp subCap ∗
         blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt (bytesToBlocks17 ((ct.drop (272 * k)).take 272)) ∗
         roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
         ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
         ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) ∗
         ptsTo ctPtr dqCt (ct.take (272 * k)) ∗
         ptsTo (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) dqCt (ct.drop (272 * (k + 1))) ∗ R))
      (by sep_perm) ?_
    refine par17Iter_partB1 sp0 ctPtr outPtr ct keyBytes ivBytes k (rem' + 1) _ post
      hsp0 hsp_bound rbM hm_sp hm_x21 hm_x22 hm_x23 hm_x24 hm_x25 hm_x26
      fun rbC hc_sp hc_x0 hc_x1 hc_x2 hc_x21 hc_x22 hc_x23 hc_x24 hc_x25 hc_x26 hcsC => ?_
    refine Reaches.mono_pre (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbC ∗
        StackBelow fp subCap ∗
        blocks16InitAt (fp + 16#64) (bytesToBlocks17 ((ct.drop (272 * k)).take 272)) ∗
        ptsTo (fp + 1248#64) .full (blocks17Bytes (cbcPar17PlainVec keyBytes (bytesToU128LE (cbcChainAt ivBytes ct (17 * k))) (bytesToBlocks17 ((ct.drop (272 * k)).take 272)))) ∗
        blocks17At (ctPtr + BitVec.ofNat 64 (272 * k)) dqCt (bytesToBlocks17 ((ct.drop (272 * k)).take 272)) ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (17 * k)) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (272 * k)) (ct.length - 272 * k) ∗
        ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (17 * k))) ∗
        (roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
         ptsTo ctPtr dqCt (ct.take (272 * k)) ∗
         ptsTo (ctPtr + BitVec.ofNat 64 (272 * (k + 1))) dqCt (ct.drop (272 * (k + 1))) ∗ R))
      (by sep_perm) ?_
    refine par17Iter_partB2 hpl hmemcpy sp0 ctPtr outPtr dqCt ct keyBytes ivBytes k (rem' + 1) subCap _ post
      hsp0 hsp_bound hiv hk_blk hct_lt hout_bnd (by omega) (by omega)
      rbC hc_sp hc_x0 hc_x1 hc_x2 hc_x21 hc_x22 hc_x24 hc_x25 hc_x26
      fun rbN hn_sp hn_x21 hn_x22 hn_x24 hn_x25 hn_x26 hcsN => ?_
    have hn_x23 : rbN.x23 = (sp0 - 4016#64) + 1248#64 := hcsN.x23_eq.trans hc_x23
    have hcs_tot : CalleeSavedPreserved { rb0 with
        sp := rbN.sp, x21 := rbN.x21, x22 := rbN.x22,
        x23 := rbN.x23, x24 := rbN.x24, x25 := rbN.x25, x26 := rbN.x26 } rbN := by
      prove_cs_preserved
    by_cases hr0 : rem' = 0
    · subst hr0
      simp only [↓reduceIte]
      have hk_eq : k + 1 = (ct.length / 16) / 17 := by omega
      have h16 : 272 * (k + 1) = 16 * (17 * ((ct.length / 16) / 17)) := by omega
      have h17 : 17 * (k + 1) = 17 * ((ct.length / 16) / 17) := by omega
      refine Reaches.mono_pre ?_ (hdone rbN hn_sp hn_x23 hn_x24 hn_x25 hcs_tot)
      sep_rw [Entails.of_eq hsplit_ct.symm]
      rw [h16, h17]; sep_perm
    · have hr_ne1 : rem' + 1 ≠ 1 := by omega
      simp only [hr_ne1, ↓reduceIte]
      refine Reaches.mono_pre ?_
        (ih (k + 1) (by omega) (by omega) rb0 rbN hn_sp hn_x21 hn_x22 hn_x23 hn_x24 hn_x25 hn_x26 hcs_tot hdone)
      sep_rw [Entails.of_eq hsplit_ct.symm]
      sep_perm

/-- Full 17-block phase (`+0x01f0 .. +0x0344`) handling both `< 272`B and `≥ 272`B ciphertexts. -/
theorem cbcDecPar17Phase_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hct_lt : ct.length < 2 ^ 63) (hct_bnd : ctPtr.toNat + ct.length < 2 ^ 64)
    (hout_bnd : outPtr.toNat + ct.length ≤ 2 ^ 64)
    (rb0 rbI : MachineRegs)
    (hsp : rbI.sp = sp0 - 4016#64)
    (hx19 : rbI.x19 = BitVec.ofNat 64 ct.length)
    (hx20 : rbI.x20 = outPtr)
    (hx22 : rbI.x22 = BitVec.ofNat 64 ((ct.length / 16) / 17))
    (hx23 : rbI.x23 = (sp0 - 4016#64) + 1248#64)
    (hx24 : rbI.x24 = (sp0 - 4016#64) + 2928#64)
    (hx25 : rbI.x25 = ctPtr)
    (hcs0 : CalleeSavedPreserved { rb0 with
      sp := rbI.sp, x19 := rbI.x19, x20 := rbI.x20,
      x21 := rbI.x21, x22 := rbI.x22, x23 := rbI.x23, x24 := rbI.x24, x25 := rbI.x25,
      x26 := rbI.x26, x27 := rbI.x27, x28 := rbI.x28, x29 := rbI.x29 } rbI)
    (hdone : ∀ rbE : MachineRegs,
      rbE.sp = sp0 - 4016#64 →
      rbE.x19 = BitVec.ofNat 64 ct.length →
      rbE.x20 = outPtr →
      rbE.x23 = (sp0 - 4016#64) + 1248#64 →
      rbE.x24 = (sp0 - 4016#64) + 2928#64 →
      rbE.x25 = ctPtr →
      rbE.x27 = rbI.x27 →
      rbE.x28 = rbI.x28 →
      rbE.x29 = rbI.x29 →
      CalleeSavedPreserved { rb0 with
        sp := rbE.sp, x19 := rbE.x19, x20 := rbE.x20,
        x21 := rbE.x21, x22 := rbE.x22, x23 := rbE.x23, x24 := rbE.x24, x25 := rbE.x25,
        x26 := rbE.x26, x27 := rbE.x27, x28 := rbE.x28, x29 := rbE.x29 } rbE →
      let fp := sp0 - 4016#64
      let baseBlocks := 17 * ((ct.length / 16) / 17)
      Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x344#64)
        (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbE ∗ StackBelow fp subCap ∗
          ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
          ptsTo ctPtr dqCt ct ∗
          roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct baseBlocks) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (16 * baseBlocks)) (ct.length - 16 * baseBlocks) ∗
          ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct baseBlocks)) ∗ R) post) :
    let fp := sp0 - 4016#64
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x1f0#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbI ∗ StackBelow fp subCap ∗
        ptsToUninit (fp + 16#64) 256 ∗ ptsToUninit (fp + 1248#64) 272 ∗
        ptsTo ctPtr dqCt ct ∗
        roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
        ptsToUninit outPtr ct.length ∗
        ptsToU128 (fp + 3888#64) .full (bytesToU128LE ivBytes) ∗ R) post := by
  intro fp
  have hrbI : rbI = { rbI with
      sp := fp, x19 := BitVec.ofNat 64 ct.length, x20 := outPtr,
      x22 := BitVec.ofNat 64 ((ct.length / 16) / 17), x23 := fp + 1248#64,
      x24 := fp + 2928#64, x25 := ctPtr } := by
    cases rbI; dsimp only at hsp hx19 hx20 hx22 hx23 hx24 hx25 ⊢
    subst hsp hx19 hx20 hx22 hx23 hx24 hx25; rfl
  rw [hrbI]; clear hrbI
  sym_steps to 0x1f4
  sym_branch hblo
  · -- `ct.length < 272` (`(ct.length / 16) / 17 = 0`): jumps directly to `+0x0344`!
    have hlt272 : ct.length < 272 := by
      have h : (BitVec.ofNat 64 ct.length).toNat < (272#64 : BitVec 64).toNat := by
        simpa [BitVec.lt_def] using hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      exact h
    have hdiv0 : (ct.length / 16) / 17 = 0 := by omega
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbE hrbE => ?_
    have hd := hdone rbE (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
      (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE]) (by rw [hrbE])
      (by subst hrbE; cases hcs0; dsimp only at *; constructor <;> simp only [*])
    simp only [hdiv0, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero,
        cbcPrefixBytes_zero, Carbon.ptsTo_nil, cbcChainAt_zero] at hd
    refine Reaches.mono_pre ?_ hd; sep_cancel
  · -- `272 ≤ ct.length` (`1 ≤ (ct.length / 16) / 17`): enters `cbcDecPar17Loop_reaches`!
    have hge272 : 272 ≤ ct.length := by
      have h : ¬ ((BitVec.ofNat 64 ct.length).toNat < 272) := by
        simpa [BitVec.lt_def] using hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      omega
    sym_steps to 0x200
    refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbL hrbL => ?_
    refine Reaches.mono_pre ?_
      (cbcDecPar17Loop_reaches hpl hc hmemcpy sp0 ctPtr outPtr dqCt ct keyBytes ivBytes subCap R post
        hsp0 hsp_bound hkey hiv hct_lt hct_bnd hout_bnd
        ((ct.length / 16) / 17) 0 (by omega) (by omega)
        { rb0 with
          x19 := BitVec.ofNat 64 ct.length, x20 := outPtr,
          x27 := rbI.x27, x28 := rbI.x28, x29 := rbI.x29 } rbL
        (by rw [hrbL]) (by rw [hrbL]; exact (BitVec.add_zero outPtr).symm)
        (by rw [hrbL]) (by rw [hrbL]) (by rw [hrbL]) (by rw [hrbL])
        (by rw [hrbL]; exact congrArg (· + 128#64) (BitVec.add_zero ctPtr).symm)
        (by subst hrbL; cases hcs0; dsimp only at *; constructor <;> simp only [fp, *])
        fun rbE he_sp he_x23 he_x24 he_x25 hcsE =>
          hdone rbE he_sp hcsE.x19_eq hcsE.x20_eq he_x23 he_x24 he_x25
            hcsE.x27_eq hcsE.x28_eq hcsE.x29_eq
            (by cases hcsE; dsimp only at *; constructor <;> simp only [*]))
    rw [Nat.sub_zero, BitVec.add_zero, cbcPrefixBytes_zero, Carbon.ptsTo_nil, cbcChainAt_zero]
    sep_cancel

/-! ## 4. 1-Block Hardware Remainder Loop (`+0x0344 .. +0x05d0`) -/

private theorem rem1_cbnz_iff {rem1 : Nat} (hpos : 1 ≤ rem1) (hle : rem1 ≤ 16) :
    ((BitVec.ofNat 64 rem1 - 1#64) != 0#64) = decide (rem1 ≠ 1) := by
  interval_cases rem1 <;> decide

set_option maxHeartbeats 400000 in
/-- 1-block hardware CBC remainder loop (`+0x0368 .. +0x05d0`) over `1 ≤ rem1 ≤ 16` blocks. -/
theorem cbcDecRem1Loop_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (numBlocks subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hct_eq : ct.length = 16 * numBlocks) (hct_lt : ct.length < 2 ^ 63) :
    ∀ (rem1 m idx : Nat),
      1 ≤ rem1 → rem1 ≤ 16 → m + rem1 = numBlocks → idx + rem1 ≤ 16 →
      ∀ (rb0 rbL : MachineRegs),
        rbL.sp = sp0 - 4016#64 →
        rbL.x21 = ctPtr + BitVec.ofNat 64 (16 * m) →
        rbL.x22 = outPtr + BitVec.ofNat 64 (16 * m) →
        rbL.x23 = (sp0 - 4016#64) + 1248#64 →
        rbL.x24 = (sp0 - 4016#64) + 2928#64 →
        rbL.x25 = BitVec.ofNat 64 (2 ^ 64 - 1 - idx) →
        rbL.x27 = BitVec.ofNat 64 rem1 →
        CalleeSavedPreserved { rb0 with
          sp := rbL.sp, x21 := rbL.x21, x22 := rbL.x22,
          x23 := rbL.x23, x24 := rbL.x24, x25 := rbL.x25, x27 := rbL.x27 } rbL →
        (∀ rbF : MachineRegs,
          rbF.sp = sp0 - 4016#64 →
          rbF.x24 = (sp0 - 4016#64) + 2928#64 →
          CalleeSavedPreserved { rb0 with
            sp := rbF.sp, x21 := rbF.x21, x22 := rbF.x22,
            x23 := rbF.x23, x24 := rbF.x24, x25 := rbF.x25, x27 := rbF.x27 } rbF →
          let fp := sp0 - 4016#64
          Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x5d0#64)
            (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbF ∗ StackBelow fp subCap ∗
              ptsToUninit (fp + 2688#64) 16 ∗ ptsTo ctPtr dqCt ct ∗
              roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
              ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct numBlocks) ∗
              ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct numBlocks)) ∗ R) post) →
        let fp := sp0 - 4016#64
        Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x368#64)
          (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbL ∗ StackBelow fp subCap ∗
            ptsToUninit (fp + 2688#64) 16 ∗ ptsTo ctPtr dqCt ct ∗
            roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
            ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct m) ∗
            ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (ct.length - 16 * m) ∗
            ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct m)) ∗ R) post := by
  intro rem1
  induction rem1 with
  | zero => intro _ _ hpos; omega
  | succ rem1' ih =>
    intro m idx _ hrem_le hm_sum hidx_le rb0 rbL hsp hx21 hx22 hx23 hx24 hx25 hx27 hcs0 hdone fp
    have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
    have hven380 := hpl.ven_dec_380
    have hcode_dec15 := ctx_dec15_code hc
    have hrbL : rbL = { rbL with
        sp := fp, x21 := ctPtr + BitVec.ofNat 64 (16 * m),
        x22 := outPtr + BitVec.ofNat 64 (16 * m), x23 := fp + 1248#64, x24 := fp + 2928#64,
        x25 := BitVec.ofNat 64 (2 ^ 64 - 1 - idx), x27 := BitVec.ofNat 64 (rem1' + 1) } := by
      cases rbL; dsimp only at hsp hx21 hx22 hx23 hx24 hx25 hx27 ⊢
      subst hsp hx21 hx22 hx23 hx24 hx25 hx27; rfl
    rw [hrbL]; clear hrbL
    -- `+0x0368: cbz x25` is not taken since `2 ^ 64 - 1 - idx ≠ 0` (`idx < 16`):
    sym_branch hcbz
    · exfalso
      have hz : (BitVec.ofNat 64 (2 ^ 64 - 1 - idx)).toNat = 0 := by
        have h : BitVec.ofNat 64 (2 ^ 64 - 1 - idx) = 0#64 := by simpa using hcbz
        exact congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hz
      omega
    · have hm_len : 16 * (m + 1) ≤ ct.length := by omega
      have hsplit_ct := ptsTo_split_block16 (ctPtr := ctPtr) (dqCt := dqCt) hm_len hct_lt
      let cm := bytesToU128LE ((ct.drop (16 * m)).take 16)
      let prevm := bytesToU128LE (cbcChainAt ivBytes ct m)
      have hout_split :
          ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) (ct.length - 16 * m) =
            (ptsToUninit (outPtr + BitVec.ofNat 64 (16 * m)) 16 ∗
             ptsToUninit (outPtr + BitVec.ofNat 64 (16 * (m + 1))) (ct.length - 16 * (m + 1))) := by
        rw [show ct.length - 16 * m = 16 + (ct.length - 16 * (m + 1)) by omega,
            ptsToUninit_add (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
            show 16 * m + 16 = 16 * (m + 1) by omega]
      rw [hsplit_ct, hout_split]
      dsimp only [ptsToU128]
      sym_steps to 0x380
      -- Wrap `fp + 2688` as `ptsToU128` for `aesDec15InPlaceSpec`:
      have hu2688 : ptsTo (fp + 2688#64) .full
          (Arm64.leBytes128 (bytesToU128LE ((ct.drop (16 * m)).take 16))) =
          ptsToU128 (fp + 2688#64) .full cm := rfl
      sep_rw [Entails.of_eq hu2688]
      have hdec15 : AbiCallOk onExit (pl.atomAddr armv8Decrypt15Atom.id) ctx
          (aesDec15InPlaceSpec (fp + 3168#64) (fp + 2688#64) .full keyBytes cm) :=
        AbiCallOk.mono_ctx hcode_dec15
          (aesDec15InPlace_atom_ok onExit pl (fp + 3168#64) (fp + 2688#64) .full keyBytes hkey cm)
      sym_call hdec15
      dsimp only [ptsToU128]
      sym_steps to 0x3ac
      -- Merge decrypted block into `cbcPrefixBytes ... (m + 1)`, restore `ct` & `fp + 2688`:
      have hmerge_out :
          (ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct m) ∗
           ptsTo (outPtr + BitVec.ofNat 64 (16 * m)) .full
             (Arm64.leBytes128 (aes256Dec (bytesToKey32 keyBytes) cm ^^^ prevm))) =
          ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct (m + 1)) := by
        have hplen : (cbcPrefixBytes keyBytes ivBytes ct m).length = 16 * m :=
          cbcPrefixBytes_length (by omega)
        have hcm_blk : cm = bytesToBlock ((ct.drop (16 * m)).take 16) :=
          bytesToU128LE_eq_bytesToBlock (by rw [List.length_take, List.length_drop]; omega)
        have hprev_blk : prevm = bytesToBlock (cbcChainAt ivBytes ct m) :=
          bytesToU128LE_eq_bytesToBlock (cbcChainAt_length hiv (by omega))
        rw [leBytes128_eq_u128ToBytesLE, u128ToBytesLE_eq_blockToBytesLE, hcm_blk, hprev_blk,
            ← cbcPrefixBytes_step1 keyBytes ivBytes ct (m := m) (by omega),
            ptsTo_append (by rw [hplen, CbcDefs.length_blockToBytesLE]; omega), hplen]
      sep_rw [Entails.of_eq hmerge_out]
      have hfold_ct :
          (ptsTo ctPtr dqCt (ct.take (16 * m)) ∗
           ptsTo (ctPtr + BitVec.ofNat 64 (16 * m)) dqCt (Arm64.leBytes128 cm) ∗
           ptsTo (ctPtr + BitVec.ofNat 64 (16 * (m + 1))) dqCt (ct.drop (16 * (m + 1)))) =
          ptsTo ctPtr dqCt ct := hsplit_ct.symm
      sep_rw [Entails.of_eq hfold_ct]
      have hu2688_uninit :
          ptsTo (fp + 2688#64) .full
            (Arm64.leBytes128 (aes256Dec (bytesToKey32 keyBytes) cm ^^^ prevm)) ⊢
            |==> ptsToUninit (fp + 2688#64) 16 := by
        rw [leBytes128_eq_u128ToBytesLE]
        have h := ptsTo_uninit_of_full (fp + 2688#64)
          (u128ToBytesLE (aes256Dec (bytesToKey32 keyBytes) cm ^^^ prevm))
        rwa [u128ToBytesLE_length] at h
      refine reaches_apply_bupd hu2688_uninit (by sep_cancel; exact Entails.rfl) ?_
      have hchain_next : ptsTo (fp + 3888#64) .full (Arm64.leBytes128 cm) =
          ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct (m + 1))) := by
        dsimp only [ptsToU128, cm]; rw [cbcChainAt_succ]
      rw [hchain_next]
      have hx25_next : BitVec.ofNat 64 (2 ^ 64 - 1 - idx) - 1#64 =
          BitVec.ofNat 64 (2 ^ 64 - 1 - (idx + 1)) := by
        conv => lhs; rw [show 2 ^ 64 - 1 - idx = (2 ^ 64 - 1 - (idx + 1)) + 1 by omega, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ 1#64
      have hx27_next : BitVec.ofNat 64 (rem1' + 1) - 1#64 = BitVec.ofNat 64 rem1' := by
        rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ 1#64
      sym_branch hcbnz
      · rw [rem1_cbnz_iff (by omega) hrem_le, decide_eq_true_eq] at hcbnz
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbN hrbN => ?_
        refine Reaches.mono_pre ?_
          (ih (m + 1) (idx + 1) (by omega) (by omega) (by omega) (by omega) rb0 rbN
            (by rw [hrbN])
            (by rw [hrbN]; apply congrArg (ctPtr + BitVec.ofNat 64 ·); omega)
            (by rw [hrbN]; apply congrArg (outPtr + BitVec.ofNat 64 ·); omega)
            (by rw [hrbN])
            (by rw [hrbN]) (by rw [hrbN]; simpa using hx25_next) (by rw [hrbN, hx27_next])
            (by subst hrbN; prove_cs_preserved)
            hdone)
        sep_cancel
      · rw [rem1_cbnz_iff (by omega) hrem_le, decide_eq_false_iff_not] at hcbnz
        have hr0 : rem1' = 0 := by omega
        subst hr0
        have hm_eq : m + 1 = numBlocks := by omega
        have hlen_zero : ct.length - 16 * (m + 1) = 0 := by omega
        sym_steps to 0x5d0
        refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbF hrbF => ?_
        refine Reaches.mono_pre ?_
          (hdone rbF (by rw [hrbF]) (by rw [hrbF])
            (by subst hrbF; prove_cs_preserved))
        rw [hlen_zero, hm_eq, Carbon.ptsToUninit_zero]
        sep_cancel

/-- Full 1-block remainder phase (`+0x0344 .. +0x05d0`) handling both `0` and `1..16` remainder blocks. -/
theorem cbcDecRem1Phase_reaches {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : AesCbcPlacement pl) (hc : ctx ⊢ AesCbcHwCtx pl)
    (sp0 ctPtr outPtr : BitVec 64) (dqCt : Dfrac)
    (ct keyBytes ivBytes : List (BitVec 8)) (numBlocks subCap : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 4016 ≤ sp0.toNat)
    (hkey : keyBytes.length = 32) (hiv : ivBytes.length = 16)
    (hct_eq : ct.length = 16 * numBlocks) (hct_lt : ct.length < 2 ^ 63)
    (rb0 rbE : MachineRegs)
    (hsp : rbE.sp = sp0 - 4016#64)
    (hx19 : rbE.x19 = BitVec.ofNat 64 ct.length)
    (hx20 : rbE.x20 = outPtr)
    (hx23 : rbE.x23 = (sp0 - 4016#64) + 1248#64)
    (hx24 : rbE.x24 = (sp0 - 4016#64) + 2928#64)
    (hx25 : rbE.x25 = ctPtr)
    (hx27 : rbE.x27 = BitVec.ofNat 64 (numBlocks % 17))
    (hx28 : rbE.x28 = BitVec.ofNat 64 (17 * (numBlocks / 17)))
    (hcs0 : CalleeSavedPreserved { rb0 with
      sp := rbE.sp, x19 := rbE.x19, x20 := rbE.x20,
      x21 := rbE.x21, x22 := rbE.x22, x23 := rbE.x23, x24 := rbE.x24, x25 := rbE.x25,
      x26 := rbE.x26, x27 := rbE.x27, x28 := rbE.x28, x29 := rbE.x29 } rbE)
    (hdone : ∀ rbF : MachineRegs,
      rbF.sp = sp0 - 4016#64 →
      rbF.x19 = BitVec.ofNat 64 ct.length →
      rbF.x20 = outPtr →
      rbF.x24 = (sp0 - 4016#64) + 2928#64 →
      rbF.x26 = BitVec.ofNat 64 numBlocks →
      rbF.x29 = rbE.x29 →
      CalleeSavedPreserved { rb0 with
        sp := rbF.sp, x19 := rbF.x19, x20 := rbF.x20,
        x21 := rbF.x21, x22 := rbF.x22, x23 := rbF.x23, x24 := rbF.x24, x25 := rbF.x25,
        x26 := rbF.x26, x27 := rbF.x27, x28 := rbF.x28, x29 := rbF.x29 } rbF →
      let fp := sp0 - 4016#64
      Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x5d0#64)
        (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbF ∗ StackBelow fp subCap ∗
          ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗
          ptsToUninit (fp + 2688#64) 16 ∗ ptsTo ctPtr dqCt ct ∗
          roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct numBlocks) ∗
          ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct numBlocks)) ∗ R) post) :
    let fp := sp0 - 4016#64
    let baseBlocks := 17 * (numBlocks / 17)
    Reaches onExit (pl.atomAddr aes256CbcDecryptAtom.id + 0x344#64)
      (CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbE ∗ StackBelow fp subCap ∗
        ptsToU64 fp .full (BitVec.ofNat 64 numBlocks) ∗
        ptsToUninit (fp + 2688#64) 16 ∗ ptsTo ctPtr dqCt ct ∗
        roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
        ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct baseBlocks) ∗
        ptsToUninit (outPtr + BitVec.ofNat 64 (16 * baseBlocks)) (ct.length - 16 * baseBlocks) ∗
        ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct baseBlocks)) ∗ R) post := by
  intro fp baseBlocks
  have hfp_align : fp.toNat % 16 = 0 := sp_sub_mod16 hsp0 hsp_bound (by decide) (by decide)
  have hrbE : rbE = { rbE with
      sp := fp, x19 := BitVec.ofNat 64 ct.length, x20 := outPtr,
      x23 := fp + 1248#64, x24 := fp + 2928#64, x25 := ctPtr,
      x27 := BitVec.ofNat 64 (numBlocks % 17), x28 := BitVec.ofNat 64 baseBlocks } := by
    cases rbE; dsimp only at hsp hx19 hx20 hx23 hx24 hx25 hx27 hx28 ⊢
    subst hsp hx19 hx20 hx23 hx24 hx25 hx27 hx28; rfl
  rw [hrbE]; clear hrbE
  dsimp only [ptsToU64]
  sym_steps to 0x348
  sym_branch hbhi
  · -- Impossible: `numBlocks % 17 ≤ 16`, so `16 < numBlocks % 17` is false!
    exfalso
    have hgt : 16 < (BitVec.ofNat 64 (numBlocks % 17)).toNat := by
      simpa [BitVec.lt_def] using hbhi
    have hmod_lt : numBlocks % 17 < 17 := Nat.mod_lt _ (by decide)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hgt
    omega
  · sym_steps to 0x354
    sym_branch hbeq
    · -- `numBlocks = baseBlocks` (`numBlocks % 17 = 0`): jumps directly to `+0x05d0`!
      have heq_nb : numBlocks = baseBlocks := by
        have h : BitVec.ofNat 64 numBlocks = BitVec.ofNat 64 baseBlocks := by simpa using hbeq
        have hto := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
        exact hto
      refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbF hrbF => ?_
      have hd := hdone rbF (by rw [hrbF]) (by rw [hrbF]) (by rw [hrbF]) (by rw [hrbF])
        (by rw [hrbF]) (by rw [hrbF])
        (by subst hrbF; cases hcs0; dsimp only at *; constructor <;> simp only [*])
      dsimp only [ptsToU64] at hd
      have hlen0 : ct.length - 16 * baseBlocks = 0 := by omega
      rw [← heq_nb] at hlen0 ⊢
      rw [hlen0, Carbon.ptsToUninit_zero]
      refine Reaches.mono_pre ?_ hd; sep_cancel
    · -- `numBlocks ≠ baseBlocks` (`1 ≤ numBlocks % 17`): runs `cbcDecRem1Loop_reaches`!
      have hne_nb : numBlocks ≠ baseBlocks := by
        intro heq; rw [heq] at hbeq; simp at hbeq
      have hrem_pos : 1 ≤ numBlocks % 17 := by
        have : numBlocks ≠ 17 * (numBlocks / 17) := hne_nb
        omega
      have hrem_le16 : numBlocks % 17 ≤ 16 := by have := Nat.mod_lt numBlocks (by decide : 0 < 17); omega
      sym_steps to 0x368
      refine reaches_bind_regs (by sep_cancel; exact Entails.rfl) fun rbL hrbL => ?_
      have hx8_lsl : BitVec.ofNat 64 baseBlocks <<< 4 = BitVec.ofNat 64 (16 * baseBlocks) := by
        have hb : baseBlocks < 2 ^ 59 := by
          have : baseBlocks ≤ numBlocks := Nat.mul_div_le numBlocks 17; omega
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        rw [Nat.mod_eq_of_lt (by omega : baseBlocks < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : baseBlocks * 2 ^ 4 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : 16 * baseBlocks < 2 ^ 64)]
        omega
      have hx25_init : (0xffffffffffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1 - 0) := by decide
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded aes256CbcDecryptAtom pl ∗ ctx ∗ regsOwn rbL ∗ StackBelow fp subCap ∗
          ptsToUninit (fp + 2688#64) 16 ∗ ptsTo ctPtr dqCt ct ∗
          roundKeys15At (fp + 3168#64) .full (armv8InvExpandedKeys (armv8ExpandKey keyBytes)) ∗
          ptsTo outPtr .full (cbcPrefixBytes keyBytes ivBytes ct baseBlocks) ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 (16 * baseBlocks)) (ct.length - 16 * baseBlocks) ∗
          ptsToU128 (fp + 3888#64) .full (bytesToU128LE (cbcChainAt ivBytes ct baseBlocks)) ∗
          (ptsTo fp .full (Arm64.leBytes64 (BitVec.ofNat 64 numBlocks)) ∗ R))
        (by sep_perm) ?_
      refine cbcDecRem1Loop_reaches hpl hc sp0 ctPtr outPtr dqCt ct keyBytes ivBytes numBlocks subCap _ post
        hsp0 hsp_bound hkey hiv hct_eq hct_lt
        (numBlocks % 17) baseBlocks 0 hrem_pos hrem_le16 (by dsimp [baseBlocks]; omega) (by omega)
        { rb0 with
          x19 := BitVec.ofNat 64 ct.length, x20 := outPtr,
          x26 := BitVec.ofNat 64 numBlocks, x28 := BitVec.ofNat 64 baseBlocks, x29 := rbE.x29 } rbL
        (by rw [hrbL]) (by rw [hrbL, hx8_lsl]) (by rw [hrbL, hx8_lsl])
        (by rw [hrbL]) (by rw [hrbL]) (by rw [hrbL, hx25_init]) (by rw [hrbL])
        (by subst hrbL; cases hcs0; dsimp only at *; constructor <;> simp only [fp, *])
        fun rbF hf_sp hf_x24 hcsF => ?_
      have hd := hdone rbF hf_sp hcsF.x19_eq hcsF.x20_eq hf_x24 hcsF.x26_eq hcsF.x29_eq
        (by cases hcsF; dsimp only at *; constructor <;> simp only [*])
      dsimp only [ptsToU64] at hd
      refine Reaches.mono_pre ?_ hd; sep_perm

end LibsignalBinary.Proofs.Crypto.Aes.CbcDecLoops
