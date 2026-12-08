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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys3 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.SessionClone0

/-!
# Ratchet Key Derivation Top-Level (`Protocol.RatchetKeys`)

Re-exports `Protocol.RatchetKeys1` (`P114`, `P115`), `Protocol.RatchetKeys2` (`P110`), and
`Protocol.RatchetKeys3` (`P111` `.seed`), and proves the general `MessageKeyGenVal` contract
`mkgGenerateKeysSpec` (`P111`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RatchetKeys

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac StackBelow SepProp SepPersistent
  Entails Reaches regsOwn emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_assoc emp_sepConj
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (ShaCompress MessageKeys)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open VerifiedLibraries.RustStd (divergeSpec)
open LibsignalBinary.Proofs.Runtime.Defs (panicSym)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolCryptoCtx ProtocolRatchetPqxdhCtx
)
open LibsignalBinary.Proofs.Protocol.RatchetCoreCtx (
  ProtocolMkgGenCtx protocolRatchetPqxdhCtx_to_mkgGen
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own OptVecU8Own
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (
  EdPointRep ProtocolExtCrypto
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp reaches_pure_4th reaches_forget_ptsTo reaches_merge_uninit
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
  createChainEval createChainEval_eq_rootCreateChain
  chainKeyMessageKeysCallSpec chainKeyMessageKeysCallSpec_frameX16 chainKeyMessageKeysCallSpec_frameX30
  chain_key_message_keys_atom_ok chain_key_message_keys_sym_ok
  chainKeyNextChainKeyCallSpec chainKeyNextChainKeyCallSpec_frameX16 chainKeyNextChainKeyCallSpec_frameX30
  chain_key_next_chain_key_atom_ok chain_key_next_chain_key_sym_ok
  leBytes128_pair_of_len32
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  rootKeyCreateChainSpec rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  root_key_create_chain_atom_ok root_key_create_chain_sym_ok
  ptsTo_bytes32_split16
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
  message_key_gen_generate_keys_atom_ok message_key_gen_generate_keys_sym_ok
)

export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysAtom chainKeyNextChainKeyAtom rootKeyCreateChainAtom mkgGenerateKeysAtom
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chainKeyMessageKeysSym chainKeyNextChainKeySym rootKeyCreateChainSym
  mkgGenerateKeysSym messageKeyGenGenerateKeysSym
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  MessageKeyGeneratorOwn MessageKeysAt MessageKeyGenVal MessageKeyGenValOwn CreateChainResultOwn
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  createChainEval createChainEval_eq_rootCreateChain
  chainKeyMessageKeysCallSpec chainKeyMessageKeysCallSpec_frameX16 chainKeyMessageKeysCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chain_key_message_keys_atom_ok chain_key_message_keys_sym_ok
  chainKeyNextChainKeyCallSpec chainKeyNextChainKeyCallSpec_frameX16 chainKeyNextChainKeyCallSpec_frameX30
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  chain_key_next_chain_key_atom_ok chain_key_next_chain_key_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  rootKeyCreateChainSpec rootKeyCreateChainSpec_frameX16 rootKeyCreateChainSpec_frameX30
  root_key_create_chain_atom_ok root_key_create_chain_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysCallSpec messageKeyGenGenerateKeysCallSpec_frameX16
  messageKeyGenGenerateKeysCallSpec_frameX30
  message_key_gen_generate_keys_atom_ok message_key_gen_generate_keys_sym_ok
)
export LibsignalBinary.Proofs.Protocol.RatchetKeys3 (
  messageKeyGenGenerateKeysSomeNilCallSpec message_key_gen_generate_keys_some_nil_sym_ok
)

/-- Pure `MessageKeyGenerator::generate_keys` across both `Keys` and `Seed` variants
(`rfl`-aligned with `Cli.ExtDepsProtocol3.evalMkgGenerateKeys`). -/
@[expose] def evalMkgGenerateKeys (F : ShaCompress) (v : MessageKeyGenVal)
    (salt : Salt) : MessageKeys :=
  match v with
  | .keys mk => mk
  | .seed g => g.generateKeys F salt

/-- `MessageKeyGenerator::generate_keys(self @ x0 : 88 B, pqKeyOpt @ x1 : 24 B, sret @ x8 : 84 B)`
(`rfl`-identical to `Cli.ExtDepsProtocol3.mkgGenerateKeysSpec`). -/
@[expose] def mkgGenerateKeysSpec (F : ShaCompress)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = pqOptPtr ∧ rb.x8 = sretPtr ∧
      selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x58 ≤ 2 ^ 64 ∧
      pqOptPtr.toNat % 8 = 0 ∧ pqOptPtr.toNat + 24 ≤ 2 ^ 64 ∧
      sretPtr.toNat + 0x54 ≤ 2 ^ 64 ∧
      (∀ g, v = .seed g → g.seed.length < 2 ^ 61)⌝ ∗
    ptsToUninit sretPtr 0x54 ∗
    MessageKeyGenValOwn block selfPtr .full v ∗
    OptVecU8Own block pqOptPtr .full (salt.map List.Vector.toList) ∗
    heap physAvail slotsAvail
  post := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail ≤ pa ∧ slotsAvail ≤ sa⌝ ∗
      MessageKeysAt sretPtr .full (evalMkgGenerateKeys F v salt) ∗
      ptsToUninit selfPtr 0x58 ∗
      ptsToUninit pqOptPtr 24 ∗
      heap pa sa

#derive_abi_frames mkgGenerateKeysSpec

set_option maxHeartbeats 400000 in
/-- General `MessageKeyGenVal` proof for `mkgGenerateKeysSpec` (`P111`; note that `hpanic` is
vacuous whenever `v = .seed g` or `salt = none`). -/
theorem mkg_generate_keys_atom_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) := by
  cases v with
  | seed g =>
    refine AbiCallOk.conseq
      (spec := messageKeyGenGenerateKeysCallSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr
        g salt physAvail slotsAvail stackNeed)
      (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl)
      (RatchetKeys3.message_key_gen_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr g salt
        physAvail slotsAvail stackNeed (by omega) hpl hmkg hcrypto hrt hm hextCrypto hmemset)
    dsimp only [mkgGenerateKeysSpec, messageKeyGenGenerateKeysCallSpec,
      MessageKeyGenValOwn, MessageKeyGeneratorOwn]
    refine pure_sepConj_elim_left fun ⟨h0, h1, h8, _, _, hoAl, ho24, hs84, _⟩ => ?_
    exact pure_sepConj_intro_left ⟨h0, h1, h8, hoAl, ho24, hs84⟩ Entails.rfl
  | keys mk =>
    let minStack := 496 + panicStack
    refine AbiCallOk.conseq
      (spec := mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr (.keys mk) salt
        physAvail slotsAvail minStack)
      (by dsimp only [mkgGenerateKeysSpec, minStack]; omega)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    have hcode : ctx ⊢ CodeAtomLoaded mkgGenerateKeysAtom pl :=
      Entails.trans hmkg (by unfold ProtocolMkgGenCtx; sep_cancel)
    have v1b8 := hpl.no_veneers mkgGenerateKeysAtom.id 0x1b8
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp0
    dsimp only [mkgGenerateKeysSpec, MessageKeyGenValOwn, MessageKeysAt]
    refine reaches_pure_4th fun ⟨hx0, hx1, hx8, hselfAl, hself88, hoptAl, hopt24, hsret84, _⟩ => ?_
    subst hx0 hx1 hx8
    have hperm_mk :
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp minStack ∗ ptsToUninit rb0.x8 0x54 ∗
          (⌜rb0.x0.toNat % 8 = 0 ∧ rb0.x0.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
            ptsToU32 rb0.x0 .full 0#32 ∗
            (⌜(rb0.x0 + 4#64).toNat + 0x54 ≤ 2 ^ 64⌝ ∗
              ptsTo (rb0.x0 + 4#64) .full (keyToBytes32 mk.cipherKey) ∗
              ptsTo ((rb0.x0 + 4#64) + 0x20#64) .full (keyToBytes32 mk.macKey) ∗
              ptsTo ((rb0.x0 + 4#64) + 0x40#64) .full (blockToBytesLE mk.iv) ∗
              ptsToU32 ((rb0.x0 + 4#64) + 0x50#64) .full mk.counter)) ∗
          OptVecU8Own m.Block rb0.x1 .full (salt.map List.Vector.toList) ∗
          m.Heap physAvail slotsAvail) =
        (⌜rb0.x0.toNat % 8 = 0 ∧ rb0.x0.toNat + 0x58 ≤ 2 ^ 64⌝ ∗
          ⌜(rb0.x0 + 4#64).toNat + 0x54 ≤ 2 ^ 64⌝ ∗
          ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp minStack ∗ ptsToUninit rb0.x8 0x54 ∗
          ptsToU32 rb0.x0 .full 0#32 ∗
          ptsTo (rb0.x0 + 4#64) .full (keyToBytes32 mk.cipherKey) ∗
          ptsTo (rb0.x0 + 0x24#64) .full (keyToBytes32 mk.macKey) ∗
          ptsTo (rb0.x0 + 0x44#64) .full (blockToBytesLE mk.iv) ∗
          ptsToU32 (rb0.x0 + 0x54#64) .full mk.counter ∗
          OptVecU8Own m.Block rb0.x1 .full (salt.map List.Vector.toList) ∗
          m.Heap physAvail slotsAvail) := by
      rw [show (rb0.x0 + 4#64) + 0x20#64 = rb0.x0 + 0x24#64 by bv_omega,
          show (rb0.x0 + 4#64) + 0x40#64 = rb0.x0 + 0x44#64 by bv_omega,
          show (rb0.x0 + 4#64) + 0x50#64 = rb0.x0 + 0x54#64 by bv_omega]
      sep_perm
    rw [hperm_mk]
    refine Reaches.pure_left fun _ => Reaches.pure_left fun _ => ?_
    have hc32 : (keyToBytes32 mk.cipherKey).length = 32 := by simp [keyToBytes32]
    have hm32 : (keyToBytes32 mk.macKey).length = 32 := by simp [keyToBytes32]
    have hiv16 : (blockToBytesLE mk.iv).length = 16 := by simp [blockToBytesLE]
    have hiv_chunks :
        blockToBytesLE mk.iv = leBytes128 (word128OfBytesLE (blockToBytesLE mk.iv) 0) := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (xs := blockToBytesLE mk.iv) (off := 0)
            (by rw [hiv16]),
          List.drop_zero, List.take_of_length_le (Nat.le_of_eq hiv16)]
    rw [ptsTo_bytes32_split16 (rb0.x0 + 4#64) (keyToBytes32 mk.cipherKey) hc32,
        ptsTo_bytes32_split16 (rb0.x0 + 0x24#64) (keyToBytes32 mk.macKey) hm32]
    conv in ptsTo (rb0.x0 + 0x44#64) .full _ => rw [hiv_chunks]
    repeat rw [BitVec.add_assoc]
    rw [show (4#64 : BitVec 64) + 16#64 = 0x14#64 from rfl,
        show (0x24#64 : BitVec 64) + 16#64 = 0x34#64 from rfl]
    sym_stack_alloc 496
    cases salt with
    | none =>
      dsimp only [Option.map, OptVecU8Own]
      sym_open_inv as ⟨tail16, hoptBnd, ht16⟩
      sym_steps
      refine reaches_forget_ptsTo rb0.x0 4 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes32_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 4#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0x14#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0x24#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0x34#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0x44#64) 16 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes128_length _) ?_
      refine reaches_forget_ptsTo (rb0.x0 + 0x54#64) 4 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes32_length _) ?_
      refine reaches_forget_ptsTo rb0.x1 8 (by sep_frame; exact Entails.rfl) (AtomSep.Pure.leBytes64_length _) ?_
      refine reaches_forget_ptsTo (rb0.x1 + 8#64) 16 (by sep_frame; exact Entails.rfl) ht16 ?_
      refine reaches_merge_uninit rb0.x0 4 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 20 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 36 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 52 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 68 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x0 84 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit rb0.x1 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sym_stack_free
      rw [leBytes128_pair_of_len32 hc32, leBytes128_pair_of_len32 hm32, ← hiv_chunks]
      sym_ret
      refine Entails.trans ?_ (AtomSep.bupd_intro _)
      refine Entails.trans ?_ (sepExists_intro _ physAvail)
      refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
      rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩, emp_sepConj,
          pure_eq_emp (by omega : rb0.x8.toNat ≤ 18446744073709551532), emp_sepConj,
          show (8 : Nat) + 16 = 24 from rfl,
          show (84 : Nat) + 4 = 88 from rfl,
          show (rb0.x8 + 64#64) + 16#64 = rb0.x8 + 80#64 by bv_omega]
      dsimp only [evalMkgGenerateKeys, ptsToU32]
      sep_frame
    | some s32 =>
      dsimp only [Option.map, OptVecU8Own, RustVecU8Own]
      sym_open_inv as ⟨cap, bp, _, _, hc63, _, _⟩
      sym_steps
      sym_branch hbr_pq
      · sym_steps
        have hpan := hpanic mk s32 rfl rfl
        dsimp only [divergeSpec] at hpan
        sym_call hpan
        exact Reaches.assert_pure (φ := False) (by sep_frame) False.elim
      · exfalso
        simp only [bne_eq_false_iff_eq] at hbr_pq
        have ht := congrArg BitVec.toNat hbr_pq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            show (0#64 : BitVec 64).toNat = 0 from rfl,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
        omega

theorem mkg_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.atomAddr mkgGenerateKeysAtom.id) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset hpanic

theorem mkg_generate_keys_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) := by
  unfold mkgGenerateKeysSym
  rw [hpl.sym_45]
  exact mkg_generate_keys_atom_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl hmkg hcrypto hrt hm
    hextCrypto hmemset hpanic

theorem mkg_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail panicStack stackNeed : Nat)
    (hstack : 496 + max 5120 (max m.freeStackNeed panicStack) ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (hpanic : ∀ mk s, v = .keys mk → salt = some s →
      AbiCallOk onExit (pl.symAddr panicSym) ctx (divergeSpec panicStack emp)) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt
    physAvail slotsAvail panicStack stackNeed hstack hpl
    (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset hpanic

/-- Zero-panic-hypothesis corollary from `ProtocolMkgGenCtx` whenever `v = .keys mk → salt = none`. -/
theorem mkg_generate_keys_valid_sym_of_ctx_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hvalid : ∀ mk, v = .keys mk → salt = none)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hmkg : ctx ⊢ ProtocolMkgGenCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt physAvail slotsAvail 0
    stackNeed (by simpa using hstack) hpl hmkg hcrypto hrt hm hextCrypto hmemset
    (fun mk s hv hs => absurd hs (by rw [hvalid mk hv]; simp))

/-- Zero-panic-hypothesis corollary for `mkgGenerateKeysSpec` whenever `v = .keys mk → salt = none`
(in particular for all `.seed g` values and all `salt = none` calls). -/
theorem mkg_generate_keys_valid_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (selfPtr pqOptPtr sretPtr : BitVec 64)
    (v : MessageKeyGenVal) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat)
    (hvalid : ∀ mk, v = .keys mk → salt = none)
    (hstack : 496 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hrat : ctx ⊢ ProtocolRatchetPqxdhCtx pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr mkgGenerateKeysSym) ctx
      (mkgGenerateKeysSpec F m.Heap m.Block selfPtr pqOptPtr sretPtr v salt
        physAvail slotsAvail stackNeed) :=
  mkg_generate_keys_valid_sym_of_ctx_ok m F selfPtr pqOptPtr sretPtr v salt physAvail slotsAvail
    stackNeed hvalid hstack hpl (Entails.trans hrat protocolRatchetPqxdhCtx_to_mkgGen)
    hcrypto hrt hm hextCrypto hmemset

end LibsignalBinary.Proofs.Protocol.RatchetKeys
