/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RatchetKeys1 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.BugInjectionMutantAtoms -- proof-setup: allow-public-import
public import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs
import ProofLib.Arm64.VDec
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf
import LibsignalBinary.Proofs.Protocol.CryptoHmac
import LibsignalBinary.Proofs.Protocol.CryptoHkdf1
import LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.RatchetKeys2
import BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp

/-!
# Mutated `MessageKeyGenerator::generate_keys` VDec Proof for `Natural/Bug16`

Proves the layout-generic `0-sorry` `AbiCallOk` contract `natBug16_mkg_generate_keys_sym_ok`
for `Natural/Bug16`'s patched `MessageKeyGenerator::generate_keys` atom (`BugInjectionMutantAtoms`)
compiled under `natural-16-spqr-message-key-salt-omitted`. Matches
`NaturalBug16Defs.messageKeyGenGenerateKeysCallSpecWith` with `mkgGen := natBug16MkgGen F`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16GenKeys

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac SepProp SepPersistent
  Entails Reaches Reaches_ptsTo_va_bound emp ptsTo ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append ptsToUninit_add pers_dup sepExists_intro pure_sepConj_elim_left sepConj_mono_right
)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs
)
open CryptoGames.HKDF (Salt hkdf hkdfExtract hkdfExpand whisperMessageKeys deriveMessageKeys)
open CryptoGames.LibsignalSession (ShaCompress MessageKeyGenerator)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memsetUninitSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolCryptoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own OptVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsCrypto (EdPointRep ProtocolExtCrypto)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (hkdfExpandMultiInfoSpec)
open LibsignalBinary.Proofs.Protocol.CryptoHmac (
  hmacSha256Bytes hmacSha256Bytes_length HmacSha256At HmacSha256Own
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdf1 (
  hkdfExtractRawBytes hkdfExtractRawBytes_length hkdfExtractRawBytes_eq_hkdfExtract
  hkdfExtractSpec hkdf_extract_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CryptoHkdfExpand (hkdf_expand_multi_info_atom_ok)
open LibsignalBinary.Proofs.Protocol.DropGlue (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.RatchetKeys1 (
  messageKeyGenGenerateKeysSym MessageKeyGeneratorOwn MessageKeysAt
  keyToBytes32_bytesToKey32_of_len32 blockToBytesLE_bytesToBlock_of_len16
)
open LibsignalBinary.Proofs.Protocol.RatchetKeys2 (
  dealloc_no_refund_ok ptsTo_bytes32_split16 ptsTo_split144_u128
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Defs (
  natBug16MkgGen messageKeyGenGenerateKeysCallSpecWith
)
open BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16Decomp (
  natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR
  natBug16MkgGen_decompiled natBug16MkgGen_all64
)
open VDec.IR (IRReaches)
open VDec.Lift (
  abiCallSpec abiCallOk_conseq_ctx calleeEnvOfList calleeAbiEnv_ofList
  calleeEntryOk_abi calleeEntryOk_abi_atom calleeEntryOk_data
  liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
)

/-- Patched `MessageKeyGenerator::generate_keys` atom from `BugInjectionMutantAtoms`. -/
abbrev natBug16MkgGenAtom :=
  CryptoVerification.BugInjection.MutantAtoms.rNvMs_NtNtCsaH01afIOROt_18libsignal_protocol7ratchet4keysNtB4_19MessageKeyGenerator13generate_keysAtom

private theorem whisperMessageKeys_ro_bytes :
    lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.bytes = whisperMessageKeys := by decide

private theorem intro_ro_whisperMessageKeys {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hro : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom pl) :
    ctx ⊢ ctx ∗ (⌜(pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id).toNat + 18 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id) .discarded
        whisperMessageKeys) := by
  let a := lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom
  have hpure : RODataAtomLoaded a pl ⊢ ⌜(pl.atomAddr a.id).toNat + 18 ≤ 2 ^ 64⌝ :=
    Entails.trans (roDataAtomLoaded_bounds a pl)
      (by rw [← AtomSep.sepConj_emp ⌜_⌝]
          exact pure_sepConj_elim_left fun ⟨_, hb⟩ => by
            rw [pure_eq_emp (by have : a.size = 18 := rfl; omega)]; exact Entails.rfl)
  have hpts : RODataAtomLoaded a pl ⊢ ptsTo (pl.atomAddr a.id) .discarded whisperMessageKeys := by
    rw [← whisperMessageKeys_ro_bytes]
    exact roDataAtomLoaded_noRelocs (atom := a) (pl := pl) rfl rfl
  exact Entails.trans (Entails.of_eq (pers_dup ctx))
    (sepConj_mono_right ctx (Entails.trans hro
      (Entails.trans (AtomSep.assert_pure_left hpure) (sepConj_mono_right _ hpts))))

private theorem hkdfExpand_length_80 (F : ShaCompress) (prk info : List (BitVec 8)) :
    (hkdfExpand F prk info 80).length = 80 := by
  unfold hkdfExpand
  have hfl : (CryptoGames.HKDF.hkdfBlocks F prk info 3).flatten.length = 96 := by
    simp [CryptoGames.HKDF.hkdfBlocks]
  rw [show (80 + 31) / 32 = 3 by decide, List.length_take, hfl]; omega

private theorem ptsTo_okm80_split (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 80) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE (bs.take 32) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.take 32) 16) ∗
       ptsToU128 (p + 32#64) .full (word128OfBytesLE ((bs.drop 32).take 32) 0) ∗
       ptsToU128 (p + 48#64) .full (word128OfBytesLE ((bs.drop 32).take 32) 16) ∗
       ptsToU128 (p + 64#64) .full (word128OfBytesLE ((bs.drop 64).take 16) 0)) := by
  have hc32 : (bs.take 32).length = 32 := by simp [h]
  have hm32 : ((bs.drop 32).take 32).length = 32 := by simp [h]
  have hiv16 : ((bs.drop 64).take 16).length = 16 := by simp [h]
  have h64 : (bs.drop 64).take 16 = bs.drop 64 := List.take_of_length_le (by simp [h])
  have hspl : bs = bs.take 32 ++ ((bs.drop 32).take 32 ++ (bs.drop 64).take 16) := by
    rw [h64, show (bs.drop 32).take 32 ++ bs.drop 64 = bs.drop 32 by
      conv_rhs => rw [← List.take_append_drop 32 (bs.drop 32), List.drop_drop]]
    exact (List.take_append_drop 32 bs).symm
  have hiv : (bs.drop 64).take 16 = leBytes128 (word128OfBytesLE ((bs.drop 64).take 16) 0) := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega : ((bs.drop 64).take 16).length ≤ 16)]
  conv_lhs =>
    rw [hspl, ptsTo_append (by simp [hc32, hm32, hiv16]), hc32,
      ptsTo_append (by simp [hm32, hiv16]), hm32]
  rw [ptsTo_bytes32_split16 p _ hc32, ptsTo_bytes32_split16 (p + 32#64) _ hm32]
  conv_lhs => rw [hiv]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; sep_perm

private theorem ptsTo_u128_4_bupd (a : BitVec 64) (w0 w1 w2 w3 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2) ∗ ptsTo (a + 48#64) .full (leBytes128 w3)) ⊢
    |==> ptsToUninit a 64 := by
  sep_rw [AtomSep.ptsTo_uninit_of_full a (leBytes128 w0),
    AtomSep.ptsTo_uninit_of_full (a + 16#64) (leBytes128 w1),
    AtomSep.ptsTo_uninit_of_full (a + 32#64) (leBytes128 w2),
    AtomSep.ptsTo_uninit_of_full (a + 48#64) (leBytes128 w3)]
  simp only [AtomSep.Pure.leBytes128_length]
  rw [ptsToUninit_add (addr := a) (m := 16) (n := 48) (by decide),
    ptsToUninit_add (addr := a + 16#64) (m := 16) (n := 32) (by decide),
    ptsToUninit_add (addr := a + 16#64 + 16#64) (m := 16) (n := 16) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

private theorem ptsTo_u128_5_bupd (a : BitVec 64) (w0 w1 w2 w3 w4 : BitVec 128) :
    (ptsTo a .full (leBytes128 w0) ∗ ptsTo (a + 16#64) .full (leBytes128 w1) ∗
     ptsTo (a + 32#64) .full (leBytes128 w2) ∗ ptsTo (a + 48#64) .full (leBytes128 w3) ∗
     ptsTo (a + 64#64) .full (leBytes128 w4)) ⊢ |==> ptsToUninit a 80 := by
  sep_rw [ptsTo_u128_4_bupd a w0 w1 w2 w3,
    AtomSep.ptsTo_uninit_of_full (a + 64#64) (leBytes128 w4)]
  simp only [AtomSep.Pure.leBytes128_length]
  rw [ptsToUninit_add (addr := a) (m := 64) (n := 16) (by decide)]
  exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)

attribute [local irreducible] hmacSha256Bytes hkdfExtractRawBytes hkdfExpand

set_option maxHeartbeats 800000 in
/-- Atom-addressed `AbiCallOk` contract for `Natural/Bug16`'s mutated
`MessageKeyGenerator::generate_keys` (`0-sorry`). -/
theorem natBug16_mkg_generate_keys_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 480 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hcode : ctx ⊢ CodeAtomLoaded natBug16MkgGenAtom pl)
    (hro175 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_ro175 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.atomAddr natBug16MkgGenAtom.id) ctx
      (messageKeyGenGenerateKeysCallSpecWith F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt
        physAvail slotsAvail stackNeed (natBug16MkgGen F)) := by
  by_cases hseed59 : mkg.seed.length < 2 ^ 59
  · let mcs := max 5120 m.freeStackNeed
    let roAddr := pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom.id
    let roMem : SepProp :=
      ⌜roAddr.toNat + 18 ≤ 2 ^ 64⌝ ∗ ptsTo roAddr .discarded whisperMessageKeys
    let baseSpec := messageKeyGenGenerateKeysCallSpecWith F m.Heap m.Block mkgPtr optKeyPtr sretPtr
      mkg salt physAvail slotsAvail (480 + mcs) (natBug16MkgGen F)
    let spec0 : AbiSpec :=
      { stackNeed := 480 + mcs, pre := fun rb => roMem ∗ baseSpec.pre rb, post := baseSpec.post }
    refine abiCallOk_conseq_ctx (spec := spec0) hstack
      (fun rb => Entails.trans (AtomSep.sepConj_mono_left _ (intro_ro_whisperMessageKeys hro175))
        (by dsimp only [spec0, roMem, baseSpec]; sep_cancel))
      (fun _ _ => Entails.rfl) ?_
    have hmemcpy := fun dq srcBs => memcpy_in_rt (onExit := onExit) dq srcBs hpl hrt
    let callees := calleeEnvOfList pl natBug16MkgGenMachCFG.symSigs [
      fun s => ∃ ptr sz,
        s = abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr sz physAvail slotsAvail
          m.freeStackNeed),
      fun s => ∃ hp icp op prk,
        s = abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail) hp icp roAddr
          op .full .full .discarded prk whisperMessageKeys 80),
      fun s => ∃ dp ikp,
        s = abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap physAvail slotsAvail) dp 0#64 ikp
          .full .full none mkg.seed),
      fun _ => False ]
    have hsym3 : callees.symAddr 3 = roAddr := by
      simp only [callees, roAddr, calleeEnvOfList, natBug16MkgGenMachCFG, VDec.Lift.symAddrOfSigs,
        List.getElem?_cons_succ, List.getElem?_cons_zero, AtomSep.ObjLink.LinkPlacement.targetBase,
        BitVec.add_zero]
      exact haddr_ro175
    refine liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
      natBug16MkgGenAtom natBug16MkgGenMachCFG natBug16MkgGenHints natBug16MkgGenIR
      callees spec0 3 0 mcs hcode natBug16MkgGen_decompiled natBug16MkgGen_all64 rfl rfl rfl
      (hstack := rfl) ⟨fun _ => rfl, fun _ _ => rfl⟩
      (calleeAbiEnv_ofList fun i _ h => match i with
        | 0 => by
          cases h
          exact calleeEntryOk_abi rfl (fun r _ _ _ => hpl.no_veneers natBug16MkgGenAtom.id r.offset)
            fun _ ⟨ptr, sz, hs⟩ =>
              ⟨_, hs, {}, by dsimp [freeBlockNoRefundSpec, mcs]; omega,
                dealloc_no_refund_ok m ptr sz physAvail slotsAvail hpl hrt hm⟩
        | 1 => by
          cases h
          exact calleeEntryOk_abi_atom rfl
            (fun r _ _ _ => hpl.no_veneers natBug16MkgGenAtom.id r.offset)
            fun _ ⟨hp, icp, op, prk, hs⟩ =>
              ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [hkdfExpandMultiInfoSpec, mcs]; omega,
                by rw [haddr_exp]
                   exact hkdf_expand_multi_info_atom_ok F (m.Heap physAvail slotsAvail) hp icp
                     roAddr op .full .full .discarded prk whisperMessageKeys 80 hcrypto
                     hpl.no_veneers (hextCrypto.sha256_compress_ok physAvail slotsAvail)
                     hmemcpy hmemset⟩
        | 2 => by
          cases h
          exact calleeEntryOk_abi_atom rfl
            (fun r _ _ _ => hpl.no_veneers natBug16MkgGenAtom.id r.offset)
            fun _ ⟨dp, ikp, hs⟩ =>
              ⟨_, hs, ⟨fun _ => rfl, fun _ _ => rfl⟩,
                by dsimp [hkdfExtractSpec, mcs]; omega,
                by rw [haddr_ext]
                   exact hkdf_extract_atom_ok F (m.Heap physAvail slotsAvail) dp 0#64 ikp
                     .full .full none mkg.seed hcrypto hpl.no_veneers
                     (hextCrypto.sha256_compress_ok physAvail slotsAvail) hmemcpy hmemset⟩
        | 3 => by cases h; exact calleeEntryOk_data
        | _ + 4 => by cases h)
      ?_ (hnonnull := VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack _
        (by dsimp [mcs]; omega))
    intro ab args hab
    have hmain : ∀ sret a1 a2 a3 : BitVec 64,
        IRReaches natBug16MkgGenIR callees ab
          (fun rv => VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0 rv ∗
            VDec.IR.allocasUninit ab natBug16MkgGenIR.allocas 0)
          0 [.i64 sret, .i64 a1, .i64 a2, .i64 a3]
          (spec0.pre { x8 := sret, x0 := a1, x1 := a2, x2 := a3 } ∗
            VDec.IR.allocasUninit ab natBug16MkgGenIR.allocas 0)
          (tailPost := VDec.Lift.abiCallPostSret spec0
            [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0) := by
      intro sret a1 a2 a3
      rw [show natBug16MkgGenIR.allocas = [400] from rfl]
      dsimp only [spec0, roMem, baseSpec, messageKeyGenGenerateKeysCallSpecWith, natBug16MkgGen,
        VDec.IR.allocasUninit, MessageKeyGeneratorOwn, RustVecU8Own]
      have ⟨_, hab0_bnd⟩ := hab.1 0 400 rfl
      have hab0_m16 : (ab 0).toNat % 16 = 0 := by have := hab.2 0 0 (by decide); omega
      have hUSER : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hab0_400 : (ab 0).toNat + 400 ≤ 2 ^ 64 := by omega
      ir_pure_left hroBnd; ir_pure_left ⟨h0, h1, h8, hoptAl, hopt24, hsret84⟩; subst h0 h1 h8
      ir_exists pad4; ir_exists tail52; ir_pure_left ⟨hmAl, hm88, hp4, ht52⟩
      ir_exists seedCap; ir_exists seedPtr; ir_pure_left ⟨_, hsLe, hs63, hsNe, hsBnd⟩
      simp only [↓reduceIte, show (a1 + 8#64) + 16#64 = a1 + 24#64 by bv_omega]
      have hseed_pts :
          (if seedCap = 0 then emp else ptsTo seedPtr .full mkg.seed ∗
             ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
               (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) =
          (ptsTo seedPtr .full mkg.seed ∗ if seedCap = 0 then emp else
             ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
               (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) := by
        by_cases h0 : seedCap = 0
        · subst h0
          have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
          simp [hnil, AtomSep.ptsTo_nil]
        · simp [h0]
      rw [hseed_pts]
      have hsp400 : ptsToUninit (ab 0) 400 =
          (ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 144 ∗
           ptsToUninit (ab 0 + 224#64) 176) := by
        rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 320) (by omega),
          ptsToUninit_add (addr := ab 0 + 80#64) (m := 144) (n := 176) (by bv_omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      ir_sep_apply (Entails.of_eq hsp400)
      let post := fun rv =>
        VDec.Lift.abiCallPostSret spec0 [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0 rv ∗
          (ptsToUninit (ab 0) 400 ∗ emp)
      have hrun : ∀ (optW0 optW1 optW2 : BitVec 64) (saltDropRest : SepProp),
          ((optW0 = vecNoneNicheWord ∧ saltDropRest = emp) ∨
            (∃ saltBs : List (BitVec 8), ∃ saltCap : Nat,
              1 ≤ saltCap ∧ saltBs.length ≤ saltCap ∧ saltCap < 2 ^ 63 ∧
              optW1 ≠ 0#64 ∧ optW0 = BitVec.ofNat 64 saltCap ∧
              saltDropRest =
                (ptsTo optW1 .full saltBs ∗
                 ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length) (saltCap - saltBs.length) ∗
                 m.Block optW1 saltCap))) →
          IRReaches natBug16MkgGenIR callees ab post 0 [.i64 sret, .i64 a1, .i64 a2, .i64 a3]
            (ptsToUninit sret 0x54 ∗ ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗
             ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
             ptsToU64 (a1 + 16#64) .full seedPtr ∗
             ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
             ptsTo seedPtr .full mkg.seed ∗
             (if seedCap = 0 then emp else
               ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
                 (seedCap - mkg.seed.length) ∗ m.Block seedPtr seedCap) ∗
             ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗ ptsTo (a1 + 0x24#64) .full tail52 ∗
             ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
             ptsToU64 (a2 + 16#64) .full optW2 ∗
             saltDropRest ∗ m.Heap physAvail slotsAvail ∗
             ptsTo roAddr .discarded whisperMessageKeys ∗
             ptsToUninit (ab 0) 80 ∗ ptsToUninit (ab 0 + 80#64) 144 ∗
             ptsToUninit (ab 0 + 224#64) 176)
            (tailPost := VDec.Lift.abiCallPostSret spec0
              [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0) := by
        intro optW0 optW1 optW2 saltDropRest hsaltDrop
        ir_enter; ir_steps
        ir_branch htag; · exfalso; revert htag; decide
        ir_enter; ir_steps
        ir_sep_apply (show emp ⊢ LibsignalBinary.Proofs.Protocol.CryptoHkdf1.HkdfSaltMem 0#64 .full none from Entails.rfl)
        ir_call (abiCallSpec 5 1 (hkdfExtractSpec F (m.Heap physAvail slotsAvail)
          (ab 0 + 224#64) 0#64 seedPtr .full .full none mkg.seed))
        · set prk := hkdfExtractRawBytes F none mkg.seed
          dsimp only [HmacSha256Own, HmacSha256At]
          ir_exists bufPad1; ir_pure_left ⟨_, _, hbp1⟩
          have hbp1_144 : (hmacSha256Bytes F prk [] bufPad1).length = 144 :=
            hmacSha256Bytes_length F prk [] bufPad1 hbp1
          have hprk32 : prk.length = 32 := hkdfExtractRawBytes_length F _ mkg.seed
          ir_sep_rw [AtomSep.ptsTo_uninit_of_full (ab 0 + 224#64) prk]
          rw [hprk32]
          ir_sep_apply (Entails.of_eq
            (ptsToUninit_add (addr := ab 0 + 224#64) (m := 16) (n := 16) (by decide)))
          have hhmac_in : ptsTo (ab 0 + 224#64 + 32#64) .full (hmacSha256Bytes F prk [] bufPad1) ⊢
              (ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
               ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
               ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
               ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
               ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
               ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
               ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
               ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
               ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) := by
            rw [show ab 0 + 224#64 + 32#64 = ab 0 + 256#64 by bv_omega,
              ptsTo_split144_u128 (ab 0 + 256#64) _ hbp1_144]
            simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
          ir_sep_apply hhmac_in
          ir_steps; rw [hsym3]
          have hhmac_dst :
              (ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0)) ∗
               ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16)) ∗
               ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32)) ∗
               ptsTo (ab 0 + 128#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48)) ∗
               ptsTo (ab 0 + 144#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64)) ∗
               ptsTo (ab 0 + 160#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80)) ∗
               ptsTo (ab 0 + 176#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96)) ∗
               ptsTo (ab 0 + 192#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112)) ∗
               ptsTo (ab 0 + 208#64) .full (leBytes128 (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128))) ⊢
              HmacSha256At F (ab 0 + 80#64) .full prk [] := by
            dsimp only [HmacSha256At]
            refine Entails.trans ?_ (sepExists_intro _ bufPad1)
            rw [pure_eq_emp ⟨by bv_omega, by bv_omega, hbp1⟩, AtomSep.emp_sepConj,
              ptsTo_split144_u128 (ab 0 + 80#64) _ hbp1_144]
            simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU128]; sep_perm
          ir_sep_apply hhmac_dst
          ir_sep_rw [ptsTo_u128_5_bupd (ab 0) 0#128 0#128 0#128 0#128 0#128]
          rw [show BitVec.zeroExtend 64 18#32 =
              BitVec.ofNat 64 whisperMessageKeys.length from rfl]
          ir_call (abiCallSpec 4 1 (hkdfExpandMultiInfoSpec F (m.Heap physAvail slotsAvail)
            (ab 0 + 80#64) (ab 0 + 224#64) roAddr (ab 0) .full .full .discarded
            prk whisperMessageKeys 80))
          · dsimp only [HmacSha256At]; ir_exists bufPad2; ir_pure_left ⟨_, _, hbp2⟩
            have hbp2_144 : (hmacSha256Bytes F prk [] bufPad2).length = 144 :=
              hmacSha256Bytes_length F prk [] bufPad2 hbp2
            have hforget_224 :
                (ptsTo (ab 0 + 224#64) .full (leBytes64 roAddr) ∗
                 ptsTo (ab 0 + 232#64) .full (leBytes64 18#64) ∗
                 ptsToUninit (ab 0 + 240#64) 16 ∗
                 ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
                 ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
                 ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
                 ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
                 ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
                 ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
                 ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
                 ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
                 ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) ⊢
                |==> ptsToUninit (ab 0 + 224#64) 176 := by
              have h144 :
                  (ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 0) ∗
                   ptsToU128 (ab 0 + 272#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 16) ∗
                   ptsToU128 (ab 0 + 288#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 32) ∗
                   ptsToU128 (ab 0 + 304#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 48) ∗
                   ptsToU128 (ab 0 + 320#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 64) ∗
                   ptsToU128 (ab 0 + 336#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 80) ∗
                   ptsToU128 (ab 0 + 352#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 96) ∗
                   ptsToU128 (ab 0 + 368#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 112) ∗
                   ptsToU128 (ab 0 + 384#64) .full (word128OfBytesLE (hmacSha256Bytes F prk [] bufPad1) 128)) ⊢
                  |==> ptsToUninit (ab 0 + 256#64) 144 := by
                have heq := ptsTo_split144_u128 (ab 0 + 256#64) _ hbp1_144
                simp only [BitVec.add_assoc, BitVec.reduceAdd] at heq
                rw [← heq]
                exact Entails.trans (AtomSep.ptsTo_uninit_of_full _ _)
                  (by rw [hbp1_144]; exact Entails.rfl)
              sep_rw [h144, AtomSep.ptsTo_uninit_of_full (ab 0 + 224#64) (leBytes64 roAddr),
                AtomSep.ptsTo_uninit_of_full (ab 0 + 232#64) (leBytes64 18#64)]
              simp only [AtomSep.Pure.leBytes64_length]
              rw [ptsToUninit_add (addr := ab 0 + 224#64) (m := 8) (n := 168) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 224#64 + 8#64) (m := 8) (n := 160) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 224#64 + 8#64 + 8#64) (m := 16) (n := 144)
                  (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            ir_sep_rw [hforget_224,
              AtomSep.ptsTo_uninit_of_full (ab 0 + 80#64) (hmacSha256Bytes F prk [] bufPad2)]
            rw [hbp2_144]
            set okm := hkdfExpand F prk whisperMessageKeys 80
            have hokm80 : okm.length = 80 := hkdfExpand_length_80 F prk whisperMessageKeys
            have hc32 : (okm.take 32).length = 32 := by simp [hokm80]
            have hm32 : ((okm.drop 32).take 32).length = 32 := by simp [hokm80]
            have hiv16 : ((okm.drop 64).take 16).length = 16 := by simp [hokm80]
            rw [ptsTo_okm80_split (ab 0) okm hokm80]
            ir_steps
            have hsret_pack :
                (ptsTo (sret + 80#64) .full (leBytes32 mkg.counter) ∗
                 ptsTo sret .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
                 ptsTo (sret + 16#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
                 ptsTo (sret + 32#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
                 ptsTo (sret + 48#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
                 ptsTo (sret + 64#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0))) ⊢
                MessageKeysAt sret .full (mkg.generateKeys F none) := by
              dsimp only [MessageKeysAt, MessageKeyGenerator.generateKeys, deriveMessageKeys, hkdf]
              have hprk_rfl : prk = hkdfExtract F none mkg.seed :=
                hkdfExtractRawBytes_eq_hkdfExtract F none (by intro s hs; cases hs) mkg.seed
              rw [← hprk_rfl, keyToBytes32_bytesToKey32_of_len32 hc32,
                keyToBytes32_bytesToKey32_of_len32 hm32,
                blockToBytesLE_bytesToBlock_of_len16 hiv16,
                ptsTo_bytes32_split16 sret _ hc32,
                ptsTo_bytes32_split16 (sret + 0x20#64) _ hm32,
                show (okm.drop 64).take 16 =
                    leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0) by
                  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
                    List.take_of_length_le (by omega : ((okm.drop 64).take 16).length ≤ 16)],
                pure_eq_emp hsret84]
              simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc,
                BitVec.reduceAdd, ptsToU32]
              sep_perm
            have hclean_a1 :
                (ptsToU32 a1 .full 1#32 ∗ ptsTo (a1 + 4#64) .full pad4 ∗
                 ptsToU64 (a1 + 8#64) .full (BitVec.ofNat 64 seedCap) ∗
                 ptsToU64 (a1 + 16#64) .full seedPtr ∗
                 ptsToU64 (a1 + 24#64) .full (BitVec.ofNat 64 mkg.seed.length) ∗
                 ptsToU32 (a1 + 0x20#64) .full mkg.counter ∗
                 ptsTo (a1 + 0x24#64) .full tail52) ⊢ |==> ptsToUninit a1 0x58 := by
              dsimp only [ptsToU32, ptsToU64]
              sep_rw [AtomSep.ptsTo_uninit_of_full a1 (leBytes32 1#32),
                AtomSep.ptsTo_uninit_of_full (a1 + 4#64) pad4,
                AtomSep.ptsTo_uninit_of_full (a1 + 8#64) (leBytes64 (BitVec.ofNat 64 seedCap)),
                AtomSep.ptsTo_uninit_of_full (a1 + 16#64) (leBytes64 seedPtr),
                AtomSep.ptsTo_uninit_of_full (a1 + 24#64)
                  (leBytes64 (BitVec.ofNat 64 mkg.seed.length)),
                AtomSep.ptsTo_uninit_of_full (a1 + 0x20#64) (leBytes32 mkg.counter),
                AtomSep.ptsTo_uninit_of_full (a1 + 0x24#64) tail52]
              simp only [AtomSep.Pure.leBytes32_length, AtomSep.Pure.leBytes64_length, hp4, ht52]
              rw [ptsToUninit_add (addr := a1) (m := 4) (n := 84) (by decide),
                ptsToUninit_add (addr := a1 + 4#64) (m := 4) (n := 80) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64) (m := 8) (n := 72) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64) (m := 8) (n := 64) (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64) (m := 8) (n := 56)
                  (by decide),
                ptsToUninit_add (addr := a1 + 4#64 + 4#64 + 8#64 + 8#64 + 8#64) (m := 4) (n := 52)
                  (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            have hclean_a2 :
                (ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
                 ptsToU64 (a2 + 16#64) .full optW2) ⊢ |==> ptsToUninit a2 24 := by
              dsimp only [ptsToU64]
              sep_rw [AtomSep.ptsTo_uninit_of_full a2 (leBytes64 optW0),
                AtomSep.ptsTo_uninit_of_full (a2 + 8#64) (leBytes64 optW1),
                AtomSep.ptsTo_uninit_of_full (a2 + 16#64) (leBytes64 optW2)]
              simp only [AtomSep.Pure.leBytes64_length]
              rw [ptsToUninit_add (addr := a2) (m := 8) (n := 16) (by decide),
                ptsToUninit_add (addr := a2 + 8#64) (m := 8) (n := 8) (by decide)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            have hclean_ab :
                (ptsToU128 (ab 0) .full (word128OfBytesLE (okm.take 32) 0) ∗
                 ptsToU128 (ab 0 + 16#64) .full (word128OfBytesLE (okm.take 32) 16) ∗
                 ptsToU128 (ab 0 + 32#64) .full (word128OfBytesLE ((okm.drop 32).take 32) 0) ∗
                 ptsToU128 (ab 0 + 48#64) .full (word128OfBytesLE ((okm.drop 32).take 32) 16) ∗
                 ptsToU128 (ab 0 + 64#64) .full (word128OfBytesLE ((okm.drop 64).take 16) 0) ∗
                 ptsTo (ab 0 + 80#64) .full (leBytes128 0#128) ∗
                 ptsTo (ab 0 + 96#64) .full (leBytes128 0#128) ∗
                 ptsTo (ab 0 + 112#64) .full (leBytes128 0#128) ∗
                 ptsTo (ab 0 + 128#64) .full (leBytes128 0#128) ∗
                 ptsToUninit (ab 0 + 144#64) 80 ∗
                 ptsTo (ab 0 + 224#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 0)) ∗
                 ptsTo (ab 0 + 240#64) .full (leBytes128 (word128OfBytesLE (okm.take 32) 16)) ∗
                 ptsTo (ab 0 + 256#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 0)) ∗
                 ptsTo (ab 0 + 272#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 32).take 32) 16)) ∗
                 ptsTo (ab 0 + 288#64) .full
                   (leBytes128 (word128OfBytesLE ((okm.drop 64).take 16) 0)) ∗
                 ptsToUninit (ab 0 + 304#64) 96) ⊢ |==> ptsToUninit (ab 0) 400 := by
              dsimp only [ptsToU128]
              have h1 := ptsTo_u128_5_bupd (ab 0) (word128OfBytesLE (okm.take 32) 0)
                (word128OfBytesLE (okm.take 32) 16)
                (word128OfBytesLE ((okm.drop 32).take 32) 0)
                (word128OfBytesLE ((okm.drop 32).take 32) 16)
                (word128OfBytesLE ((okm.drop 64).take 16) 0)
              have h2 := ptsTo_u128_4_bupd (ab 0 + 80#64) 0#128 0#128 0#128 0#128
              have h3 := ptsTo_u128_5_bupd (ab 0 + 224#64) (word128OfBytesLE (okm.take 32) 0)
                (word128OfBytesLE (okm.take 32) 16)
                (word128OfBytesLE ((okm.drop 32).take 32) 0)
                (word128OfBytesLE ((okm.drop 32).take 32) 16)
                (word128OfBytesLE ((okm.drop 64).take 16) 0)
              simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2 h3
              sep_rw [h1, h2, h3]
              rw [ptsToUninit_add (addr := ab 0) (m := 80) (n := 320) (by omega),
                ptsToUninit_add (addr := ab 0 + 80#64) (m := 64) (n := 256) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 80#64 + 64#64) (m := 80) (n := 176) (by bv_omega),
                ptsToUninit_add (addr := ab 0 + 80#64 + 64#64 + 80#64) (m := 80) (n := 96)
                  (by bv_omega)]
              simp only [BitVec.add_assoc, BitVec.reduceAdd]
              exact Entails.trans (by sep_perm) (AtomSep.bupd_intro _)
            let DoneMem : SepProp :=
              MessageKeysAt sret .full (mkg.generateKeys F none) ∗ ptsToUninit a1 0x58 ∗
              ptsToUninit (ab 0) 400 ∗ ptsTo roAddr .discarded whisperMessageKeys
            have hblk6 : IRReaches natBug16MkgGenIR callees ab post 6 []
                (DoneMem ∗ ptsToUninit a2 24 ∗ m.Heap physAvail slotsAvail)
                (tailPost := VDec.Lift.abiCallPostSret spec0
                  [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0) := by
              refine IRReaches.bupd_post ?_; ir_enter
              simp only [post, VDec.Lift.abiCallPostSret, spec0, baseSpec,
                messageKeyGenGenerateKeysCallSpecWith, natBug16MkgGen, DoneMem]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ physAvail))
              refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ slotsAvail))
              rw [pure_eq_emp ⟨Nat.le_refl _, Nat.le_refl _⟩]; sep_cancel
            have hblk3 : IRReaches natBug16MkgGenIR callees ab post 3 [.i64 a2]
                (DoneMem ∗ ptsToU64 a2 .full optW0 ∗ ptsToU64 (a2 + 8#64) .full optW1 ∗
                 ptsToU64 (a2 + 16#64) .full optW2 ∗ saltDropRest ∗
                 m.Heap physAvail slotsAvail)
                (tailPost := VDec.Lift.abiCallPostSret spec0
                  [.i64 sret, .i64 a1, .i64 a2, .i64 a3] 0) := by
              rcases hsaltDrop with ⟨rfl, hsd⟩ |
                  ⟨saltBs, saltCap, hsc1, hscLen, hsc63, hw1Ne, hw0, hsd⟩
              · ir_sep_apply (Entails.of_eq hsd)
                ir_enter; ir_steps; ir_branch hlt
                · ir_sep_rw [hclean_a2]
                  exact IRReaches.conseq (by sep_perm) hblk6
                · exfalso; revert hlt; decide
              · subst hw0
                ir_sep_apply (Entails.of_eq hsd)
                ir_enter; ir_steps; ir_branch hlt
                · exfalso
                  have hlt_eq : ((AtomSep.subPState (BitVec.ofNat 64 saltCap) 1#64).n !=
                      (AtomSep.subPState (BitVec.ofNat 64 saltCap) 1#64).v) = false := by
                    have hgen : ∀ x : BitVec 64, 1#64 ≤ x → x < 0x8000000000000000#64 →
                        ((AtomSep.subPState x 1#64).n != (AtomSep.subPState x 1#64).v) = false := by
                      intro x h1 h2
                      simp only [AtomSep.subPState, AtomSep.AddWithCarry, ↓reduceIte]; bv_solve
                    exact hgen _ (by simp [BitVec.le_def]; omega) (by simp [BitVec.lt_def]; omega)
                  rw [hlt_eq] at hlt; exact Bool.noConfusion hlt
                · ir_enter; ir_steps
                  ir_sep_rw [AtomSep.ptsTo_uninit_of_full optW1 saltBs]
                  have hms : (ptsToUninit optW1 saltBs.length ∗
                      ptsToUninit (optW1 + BitVec.ofNat 64 saltBs.length)
                        (saltCap - saltBs.length)) ⊢ ptsToUninit optW1 saltCap := by
                    conv_rhs =>
                      rw [show saltCap = saltBs.length + (saltCap - saltBs.length) by omega,
                        ptsToUninit_add (by omega)]
                    exact Entails.rfl
                  ir_sep_apply hms
                  ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block optW1 saltCap
                    physAvail slotsAvail m.freeStackNeed))
                  · ir_steps; ir_sep_rw [hclean_a2]
                    exact IRReaches.conseq (by sep_perm) hblk6
                  · exact ⟨optW1, saltCap, rfl⟩
            ir_branch hsc0_br
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc,
                BitVec.reduceAdd, ptsToU32]
              ir_sep_apply hsret_pack; ir_sep_rw [hclean_a1, hclean_ab]
              have hsc0 : seedCap = 0 := by
                simp only [beq_iff_eq] at hsc0_br
                have := congrArg BitVec.toNat hsc0_br; bv_omega
              subst hsc0
              have hnil : mkg.seed = [] := List.eq_nil_of_length_eq_zero (by omega)
              simp only [↓reduceIte, hnil, AtomSep.ptsTo_nil]
              exact IRReaches.conseq (by dsimp only [DoneMem]; sep_cancel) hblk3
            · simp only [AtomSep.Pure.word128OfBytesLE_leBytes128, BitVec.add_assoc,
                BitVec.reduceAdd, ptsToU32]
              ir_sep_apply hsret_pack; ir_sep_rw [hclean_a1, hclean_ab]
              have hscNe : seedCap ≠ 0 := by intro h; subst h; simp at hsc0_br
              simp only [hscNe, ↓reduceIte]; ir_enter
              ir_sep_rw [AtomSep.ptsTo_uninit_of_full seedPtr mkg.seed]
              have hms : (ptsToUninit seedPtr mkg.seed.length ∗
                  ptsToUninit (seedPtr + BitVec.ofNat 64 mkg.seed.length)
                    (seedCap - mkg.seed.length)) ⊢ ptsToUninit seedPtr seedCap := by
                conv_rhs =>
                  rw [show seedCap = mkg.seed.length + (seedCap - mkg.seed.length) by omega,
                    ptsToUninit_add (by omega)]
                exact Entails.rfl
              ir_sep_apply hms
              ir_call (abiCallSpec 3 0 (freeBlockNoRefundSpec m.Heap m.Block seedPtr seedCap
                physAvail slotsAvail m.freeStackNeed))
              · ir_steps; exact IRReaches.conseq (by dsimp only [DoneMem]; sep_cancel) hblk3
              · exact ⟨seedPtr, seedCap, rfl⟩
          · exact ⟨ab 0 + 80#64, ab 0 + 224#64, ab 0, prk, rfl⟩
          · exact ⟨rfl, rfl, rfl, by decide, by decide, by decide, by bv_omega, by bv_omega,
              by bv_omega, hroBnd, by decide, by omega⟩
        · exact ⟨ab 0 + 224#64, seedPtr, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, by bv_omega, by bv_omega, by omega, hseed59⟩
      cases salt with
      | none =>
        dsimp only [Option.map, OptVecU8Own]; ir_exists optTail16; ir_pure_left ⟨_, ht16⟩
        have hsplit16 : optTail16 =
            leBytes64 (word64OfBytesLE optTail16 0) ++
            leBytes64 (word64OfBytesLE optTail16 8) := by
          have h0 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 0) (by omega)
          have h8 := AtomSep.Pure.leBytes64_word64OfBytesLE (xs := optTail16) (off := 8) (by omega)
          simp only [List.drop_zero] at h0
          rw [h0, h8, List.take_of_length_le (by simp [ht16] : (optTail16.drop 8).length ≤ 8),
            List.take_append_drop]
        conv in ptsTo (a2 + 8#64) .full optTail16 =>
          rw [hsplit16, ptsTo_append (by simp), AtomSep.Pure.leBytes64_length,
            show (a2 + 8#64) + 8#64 = a2 + 16#64 by bv_omega]
        exact IRReaches.conseq (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc]; sep_perm)
          (hrun vecNoneNicheWord (word64OfBytesLE optTail16 0) (word64OfBytesLE optTail16 8) emp
            (Or.inl ⟨rfl, rfl⟩))
      | some s32 =>
        dsimp only [Option.map, OptVecU8Own, RustVecU8Own]
        have hs32_len : s32.toList.length = 32 := s32.2
        ir_exists saltCap; ir_exists saltPtr; ir_pure_left ⟨_, hsalt32, hsalt63, hsaltNe, hsaltBnd⟩
        rw [hs32_len] at hsalt32 ⊢; have hne0 : saltCap ≠ 0 := by omega
        exact IRReaches.conseq (by simp only [hne0, ↓reduceIte, BitVec.add_assoc]; sep_perm)
          (hrun (BitVec.ofNat 64 saltCap) saltPtr 32#64
            (ptsTo saltPtr .full s32.toList ∗
             ptsToUninit (saltPtr + 32#64) (saltCap - 32) ∗ m.Block saltPtr saltCap)
            (Or.inr ⟨s32.toList, saltCap, by omega, by rw [hs32_len]; exact hsalt32,
              hsalt63, hsaltNe, rfl, by rw [hs32_len]⟩))
    cases hpack : VDec.Lift.packArgsSret 3 args with
    | none =>
      change IRReaches _ _ _ _ _ _ (Option.elim (VDec.Lift.packArgsSret 3 args) ⌜False⌝ _ ∗ _) _
      rw [hpack]; dsimp only [Option.elim]; ir_pure_left h; exact h.elim
    | some _ =>
      rcases args with _ | ⟨v0, r0⟩; · simp [VDec.Lift.packArgsSret] at hpack
      cases v0 <;> try simp [VDec.Lift.packArgsSret] at hpack
      rcases r0 with _ | ⟨v1, r1⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v1 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r1 with _ | ⟨v2, r2⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v2 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r2 with _ | ⟨v3, r3⟩; · simp [VDec.Lift.packArgsAux] at hpack
      cases v3 <;> try simp [VDec.Lift.packArgsAux] at hpack
      rcases r3 with _ | _ <;> try simp [VDec.Lift.packArgsAux] at hpack
      exact hmain _ _ _ _
  · apply AbiCallOk.of_exact_stack; intro rb0 _
    dsimp only [messageKeyGenGenerateKeysCallSpecWith, MessageKeyGeneratorOwn, RustVecU8Own]
    refine LibsignalBinary.Proofs.Protocol.SessionClone0.reaches_pure_4th fun _ => ?_
    sym_open_inv as ⟨_, _, seedCap, seedPtr, _, _, _, _, _, hsLe, _, _, _⟩
    have hne : mkg.seed ≠ [] := fun h => hseed59 (by simp [h])
    have hsc0 : seedCap ≠ 0 := by
      intro h; subst h; exact hne (List.eq_nil_of_length_eq_zero (by omega))
    simp only [hsc0, ↓reduceIte]
    refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.rfl)
      (Reaches_ptsTo_va_bound hne fun hva => ?_)
    exfalso; have : USER_VA_LIMIT = 2 ^ 48 := rfl; omega

/-- Symbol-addressed `AbiCallOk` contract for `Natural/Bug16`'s mutated
`MessageKeyGenerator::generate_keys` (`0-sorry`). -/
theorem natBug16_mkg_generate_keys_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {Rep : EdPointRep} {kyberDecaps : List (BitVec 8) → List (BitVec 8) → List (BitVec 8)}
    (m : MallocngIface onExit pl) (F : ShaCompress)
    (mkgPtr optKeyPtr sretPtr : BitVec 64) (mkg : MessageKeyGenerator) (salt : Salt)
    (physAvail slotsAvail stackNeed : Nat) (hstack : 480 + max 5120 m.freeStackNeed ≤ stackNeed)
    (hpl : ProtocolPlacementCore pl)
    (hsym : pl.symAddr messageKeyGenGenerateKeysSym = pl.atomAddr natBug16MkgGenAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded natBug16MkgGenAtom pl)
    (hro175 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_175Atom pl)
    (hcrypto : ctx ⊢ ProtocolCryptoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (haddr_ext : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE7extractCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_exp : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.rNvMs_CscZC1wktDlRY_4hkdfINtB4_11GenericHkdfINtCs4IFXlIJsW72_4hmac4HmacNtCsdxtPBhYKizk_4sha26Sha256EE17expand_multi_infoCsaH01afIOROt_18libsignal_protocolAtomId)
    (haddr_ro175 : pl.atomAddr
      CryptoVerification.BugInjection.MutantAtoms.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId =
      pl.atomAddr
      LibsignalBinary.Generated.Protocol.lanon_c518ed943afc4d1f65a73b0e5cb56628_175AtomId)
    (hextCrypto : ProtocolExtCrypto onExit pl ctx m.Heap F Rep kyberDecaps)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec) :
    AbiCallOk onExit (pl.symAddr messageKeyGenGenerateKeysSym) ctx
      (messageKeyGenGenerateKeysCallSpecWith F m.Heap m.Block mkgPtr optKeyPtr sretPtr mkg salt
        physAvail slotsAvail stackNeed (natBug16MkgGen F)) := by
  rw [hsym]
  exact natBug16_mkg_generate_keys_atom_ok m F mkgPtr optKeyPtr sretPtr mkg salt
    physAvail slotsAvail stackNeed hstack hpl hcode hro175 hcrypto hrt hm
    haddr_ext haddr_exp haddr_ro175 hextCrypto hmemset

end BugInjection.Proofs.Computational.SynPqxdh.NaturalBug16GenKeys
