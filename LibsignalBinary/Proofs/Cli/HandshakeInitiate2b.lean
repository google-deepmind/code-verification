/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Step 1b–1c (`+0x043c..+0x075c`) (`Cli.HandshakeInitiate2b`)

Completes `get_identity_key_pair` store poll (`+0x043c..+0x05e8`), `1568`-byte Kyber pre-key clone,
`is_same_account`, `InitiateParams75c` staging (`+0x05e8..+0x075c`), and `initiate_step_3b4_to_75c` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero ptsTo_uninit_of_full bupd_frame_l bupd_frame_r bupd_mono)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ProtocolAddressOwn ProtoSessionData SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identityStoreVtAtom getIdentityKeyPairFutVtAtom cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DynFutureVtableLoaded DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate hrm_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (initKeyPairFromRaw32 InitiateLocals InitiateWakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap split_ptsTo_word128_dq)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2a (vt_slot_get_id_kp InitiateParams75c reaches_forget_optPreKeyId reaches_forget_keyPair reaches_forget_pubKey)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b1 (preKeyBundle_ik_kpk preKeyBundle_opk rustBoxSlice_1568_lens split_ptsTo_32_opk join_ptsTo_32_opk initiate_base_kp_3b4_to_43c initiate_poll_id_kp_err_460 initiate_poll_id_kp_ok_460)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30 boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30 readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    Carbon.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl

@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp

@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp

set_option maxHeartbeats 400000 in
theorem initiate_poll_id_kp_43c_to_5e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep Out : SepProp} {rb0 r2 : MachineRegs} {rem pa1 sa1 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp2 : r2.sp = rb0.sp - 7408#64) (hx0_2 : r2.x0 = idPtr)
    (hx8_2 : r2.x8 = pl.atomAddr identityStoreVtAtom.id) (hx19_2 : r2.x19 = sretPtr)
    (hx20_2 : r2.x20 = (rb0.sp - 7408#64) + 0x8b0#64) (hx21_2 : r2.x21 = (rb0.sp - 7408#64) + 0x298#64)
    (hx29_2 : r2.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd2 : SimdCsEq rb0 r2)
    (herr : evalGetIdentityKeyPair entries chIdOwn = none → ∀ pa' sa',
      pa1 - (132608 + sops.keyPollPhys) ≤ pa' → sa1 - (32 + sops.keyPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Keep ⊢ Out)
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) pa2 sa2 (r3 : MachineRegs),
      let spF := rb0.sp - 7408#64
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x298#64 → r3.x9 = spF + 0x2d8#64 →
      r3.x10 = spF + 0x308#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x30f#64 → r3.x29 = spF + 0x1c90#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 →
      SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗
          PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
          ptsToUninit (spF + 0x348#64) 0x290 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
          m.Heap pa2 sa2 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x43c#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗
        PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x308#64) 0x2d0 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h1600_al : (spF + 0x1600#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h1600_72 : (spF + 0x1600#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa16 : mallocPhysCost 16 ≤ pa1 := Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132608) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa1 := Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (vt_slot_get_id_kp hctx) ?_; sym_open_inv
  have h308_sp : ptsToUninit (spF + 0x308#64) 0x2d0 =
      (ptsToUninit (spF + 0x308#64) 0x2b8 ∗ ptsToUninit (spF + 0x5c0#64) 8 ∗ ptsToUninit (spF + 0x5c8#64) 8 ∗ ptsToUninit (spF + 0x5d0#64) 8) := by
    rw [ptsToUninit_add (m := 0x2b8) (n := 24) (by decide), show (spF + 0x308#64) + 0x2b8#64 = spF + 0x5c0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5c0#64) (m := 8) (n := 16) (by decide), show (spF + 0x5c0#64) + 8#64 = spF + 0x5c8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5c8#64) (m := 8) (n := 8) (by decide), show (spF + 0x5c8#64) + 8#64 = spF + 0x5d0#64 by bv_omega]
  have h5f0_sp : ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x1010 ∗ ptsToUninit (spF + 0x1600#64) 72 ∗ ptsToUninit (spF + 0x1648#64) 0x648) := by
    rw [ptsToUninit_add (m := 0x1010) (n := 0x690) (by decide), show (spF + 0x5f0#64) + 0x1010#64 = spF + 0x1600#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x1600#64) (m := 72) (n := 0x648) (by decide), show (spF + 0x1600#64) + 72#64 = spF + 0x1648#64 by bv_omega]
  sep_rw [Entails.of_eq h308_sp]; sep_rw [Entails.of_eq h5f0_sp]
  let r2' : MachineRegs := { r2 with sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id, x19 := sretPtr, x20 := spF + 0x8b0#64, x21 := spF + 0x298#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r2 r2' (h0 := hx0_2) (h8 := hx8_2) (h19 := hx19_2) (h20 := hx20_2) (h21 := hx21_2) (h29 := hx29_2) (hsp := hsp2)]
  dsimp only [r2', spF]; sym_steps to 0x440; sym_step; sym_bind_regs rC
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rC) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x444#64)
    (hs.get_id_kp_ok idPtr pa1 sa1) hspF_al rfl (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; rw [show rC.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rF hcsF => ?_
  rw [show rC.sp = rb0.sp - 7408#64 from rfl]; dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  let rF' : MachineRegs := { rF with sp := rb0.sp - 7408#64, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := sretPtr, x20 := (rb0.sp - 7408#64) + 0x8b0#64, x21 := (rb0.sp - 7408#64) + 0x298#64, x29 := (rb0.sp - 7408#64) + 0x1c90#64 }
  rw [regs_eq_of_fields rF rF' (h1 := hvt) (h19 := hcsF.x19_eq) (h20 := hcsF.x20_eq) (h21 := hcsF.x21_eq) (h29 := hcsF.x29_eq) (hsp := hcsF.sp_eq)]
  dsimp only [rF']; sym_steps to 0x45c; sym_step; sym_bind_regs rPoll
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsaP : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  refine reaches_blr_call (rb := rPoll) (cap := rem) (nextPc := pl.atomAddr handshakeInitiateAtom.id + 0x460#64)
    (hs.poll_get_id_kp_ok ((rb0.sp - 7408#64) + 0x1600#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]; rw [show rPoll.sp = rb0.sp - 7408#64 from rfl, pure_eq_emp ⟨rfl, rfl, h1600_al, h1600_72, hv_idkp, hpaP, hsaP⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rP hcsP => ?_
  rw [show rPoll.sp = rb0.sp - 7408#64 from rfl]; dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  have hpa_bound : pa1 - (132608 + sops.keyPollPhys) ≤ paP := by (have : mallocPhysCost 16 ≤ 132608 := by decide); omega
  have hsa_bound : sa1 - (32 + sops.keyPollSlots) ≤ saP := by (have : mallocSlotsCost 16 ≤ 32 := by decide); omega
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsF) hcsP
  cases hidkp : evalGetIdentityKeyPair entries chIdOwn with
  | none =>
    refine reaches_forget_keyPair ((rb0.sp - 7408#64) + 0x298#64) baseKp (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_pubKey ((rb0.sp - 7408#64) + 0x2d8#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_optPreKeyId ((rb0.sp - 7408#64) + 0x300#64) bundle.preKeyId (by sep_frame; exact Entails.rfl) ?_
    have h298_m : (ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 64 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x2d8#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x2f8#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x300#64) 8 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x308#64) 0x2b8) ⊢ ptsToUninit ((rb0.sp - 7408#64) + 0x298#64) 0x328 := by
      rw [ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x298#64) (m := 64) (n := 0x2e8) (by decide),
        ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x298#64) + 64#64) (m := 32) (n := 0x2c8) (by decide),
        ptsToUninit_add (addr := (((rb0.sp - 7408#64) + 0x298#64) + 64#64) + 32#64) (m := 8) (n := 0x2c0) (by decide),
        ptsToUninit_add (addr := ((((rb0.sp - 7408#64) + 0x298#64) + 64#64) + 32#64) + 8#64) (m := 8) (n := 0x2b8) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub h298_m (by sep_frame; exact Entails.rfl) ?_
    refine Reaches.mono_pre ?_
      (initiate_poll_id_kp_err_460 (rb0 := rb0) (rP := rP) (rem := rem) (paP := paP) (saP := saP)
        (Frame := DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Keep)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr rF.x0 prev curr hpl hctx hm hs hsp0 hf_le
        (by omega) hsret_al hsret_48 hcsP.sp_eq hcsP.x19_eq hcsP.x20_eq hcsP.x29_eq hsimdP
        (Entails.trans (by sep_perm) (herr hidkp paP saP hpa_bound hsa_bound)))
    sep_perm
  | some p =>
    rcases p with ⟨ourIk, ourIdSk⟩
    refine Reaches.mono_pre ?_
      (initiate_poll_id_kp_ok_460 (rb0 := rb0) (rP := rP) (rem := rem) (paP := paP) (saP := saP)
        (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block ((rb0.sp - 7408#64) + 0x128#64) .full prev curr ∗
          InitiateWakerSlots pl (rb0.sp - 7408#64) ∗ SavedRegs96 ((rb0.sp - 7408#64) + 0x1c90#64) rb0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Keep)
        sretPtr remotePtr localPtr sessPtr idPtr bundlePtr rF.x0 baseKp bundle ourIk ourIdSk
        hpl hctx hm hs hsp0 hf_le (by omega) hcsP.sp_eq hcsP.x19_eq hcsP.x20_eq hcsP.x21_eq hcsP.x29_eq hsimdP
        fun r3 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
          Reaches.mono_pre (by sep_perm)
            (hok ourIk ourIdSk paP saP r3 hidkp hpa_bound hsa_bound h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13))
    sep_perm

/-! ## 4. Step 1c: `1568`-B Kyber Clone, `is_same_account`, & `InitiateParams75c` (`+0x05e8..+0x075c`) -/

private theorem spF_5f0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5f0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToUninit (spF + 0x770#64) 16 ∗ ptsToUninit (spF + 0x780#64) 16 ∗
        ptsToUninit (spF + 0x790#64) 0x190 ∗ ptsToUninit (spF + 0x920#64) 16 ∗ ptsToUninit (spF + 0x930#64) 16 ∗
        ptsToUninit (spF + 0x940#64) 0x80 ∗ ptsToUninit (spF + 0x9c0#64) 16 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗
        ptsToUninit (spF + 0x9e0#64) 0x600 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗ ptsToUninit (spF + 0xff0#64) 16 ∗
        ptsToUninit (spF + 0x1000#64) 16 ∗ ptsToUninit (spF + 0x1010#64) 16 ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
        ptsToUninit (spF + 0x1600#64) 16 ∗ ptsToUninit (spF + 0x1610#64) 16 ∗ ptsToUninit (spF + 0x1620#64) 16 ∗
        ptsToUninit (spF + 0x1630#64) 16 ∗ ptsToUninit (spF + 0x1640#64) 0x650) := by
  rw [ptsToUninit_add (m := 0x180) (n := 0x1520) (by decide), ptsToUninit_add (addr := (spF + 0x5f0#64) + 0x180#64) (m := 16) (n := 0x1510) (by decide), ptsToUninit_add (addr := ((spF + 0x5f0#64) + 0x180#64) + 16#64) (m := 16) (n := 0x1500) (by decide),
    ptsToUninit_add (addr := (((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) (m := 0x190) (n := 0x1370) (by decide), ptsToUninit_add (addr := ((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) (m := 16) (n := 0x1360) (by decide),
    ptsToUninit_add (addr := (((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) (m := 16) (n := 0x1350) (by decide), ptsToUninit_add (addr := ((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) (m := 0x80) (n := 0x12d0) (by decide),
    ptsToUninit_add (addr := (((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) (m := 16) (n := 0x12c0) (by decide), ptsToUninit_add (addr := ((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) (m := 16) (n := 0x12b0) (by decide),
    ptsToUninit_add (addr := (((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) (m := 0x600) (n := 0xcb0) (by decide), ptsToUninit_add (addr := ((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) (m := 16) (n := 0xca0) (by decide),
    ptsToUninit_add (addr := (((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) (m := 16) (n := 0xc90) (by decide), ptsToUninit_add (addr := ((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) (m := 16) (n := 0xc80) (by decide),
    ptsToUninit_add (addr := (((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0xc70) (by decide), ptsToUninit_add (addr := ((((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) + 16#64) (m := 0x5e0) (n := 0x690) (by decide),
    ptsToUninit_add (addr := (((((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) + 16#64) + 0x5e0#64) (m := 16) (n := 0x680) (by decide), ptsToUninit_add (addr := ((((((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) + 16#64) + 0x5e0#64) + 16#64) (m := 16) (n := 0x670) (by decide),
    ptsToUninit_add (addr := (((((((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) + 16#64) + 0x5e0#64) + 16#64) + 16#64) (m := 16) (n := 0x660) (by decide), ptsToUninit_add (addr := ((((((((((((((((((spF + 0x5f0#64) + 0x180#64) + 16#64) + 16#64) + 0x190#64) + 16#64) + 16#64) + 0x80#64) + 16#64) + 16#64) + 0x600#64) + 16#64) + 16#64) + 16#64) + 16#64) + 0x5e0#64) + 16#64) + 16#64) + 16#64) (m := 16) (n := 0x650) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs = (ptsToU128 p d (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0), Carbon.ptsTo_nil, sepConj_emp]

private theorem reaches_cleanup_684 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (baseKp : KeyPair) (spk : PublicKey) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (w2f8 : BitVec 64)
    (h298_64 : (spF + 0x298#64).toNat + 64 ≤ 2 ^ 64) (h298_pub : (spF + 0x298#64).toNat + 32 ≤ 2 ^ 64)
    (h298_priv : ((spF + 0x298#64) + 32#64).toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToU128 (spF + 0x298#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2a8#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2b8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE spk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2e8#64) .full (word128OfBytesLE (spk.bytes.toList.drop 16) 0) ∗
      ptsToU64 (spF + 0x2f8#64) .full w2f8 ∗
      IdentityKeyAt (spF + 0x308#64) .full ourIk ∗
      ptsToU128 (spF + 0x328#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x338#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
      ptsToUninit (spF + 0x348#64) 0x290) ∗ R)
    (hk : Reaches onExit pc (KeyPairAt (spF + 0x298#64) .full baseKp ∗
      ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x308#64) 0x2d0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x2b8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x2d8#64) .full spk.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (spF + 0x328#64) .full ourIdSk.bytes.toList (by simp)).symm)]
  have hfold_bkp : (ptsTo (spF + 0x298#64) .full baseKp.publicKey.bytes.toList ∗
      ptsTo (spF + 0x2b8#64) .full baseKp.privateKey.bytes.toList) ⊢ KeyPairAt (spF + 0x298#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    rw [pure_eq_emp h298_64, pure_eq_emp h298_pub, pure_eq_emp h298_priv]; simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := spk.bytes.toList) (spF + 0x2d8#64) 32 (by simp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2d8#64) 32 8 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pubKey (spF + 0x308#64) ourIk.publicKey (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := ourIdSk.bytes.toList) (spF + 0x328#64) 32 (by simp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x308#64) 32 32 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x308#64) 64 0x290 (by decide)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5f0_16a0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5f0#64) 0x180 ∗
      ptsToU128 (spF + 0x770#64) .full v1 ∗ ptsToU128 (spF + 0x780#64) .full v2 ∗
      ptsToUninit (spF + 0x790#64) 0x190 ∗
      ptsToU128 (spF + 0x920#64) .full v3 ∗ ptsToU128 (spF + 0x930#64) .full v4 ∗
      ptsToUninit (spF + 0x940#64) 0x80 ∗
      ptsToU128 (spF + 0x9c0#64) .full v5 ∗ ptsToU128 (spF + 0x9d0#64) .full v6 ∗
      ptsToUninit (spF + 0x9e0#64) 0x600 ∗
      ptsToU128 (spF + 0xfe0#64) .full v7 ∗ ptsToU128 (spF + 0xff0#64) .full v8 ∗
      ptsToU128 (spF + 0x1000#64) .full v9 ∗ ptsToU128 (spF + 0x1010#64) .full v10 ∗
      ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
      ptsToU128 (spF + 0x1600#64) .full v11 ∗ ptsToU128 (spF + 0x1610#64) .full v12 ∗
      ptsToU128 (spF + 0x1620#64) .full v13 ∗ ptsToU128 (spF + 0x1630#64) .full v14 ∗
      ptsToUninit (spF + 0x1640#64) 0x650) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [ptsToU128]
  refine reaches_forget_ptsTo_len (bs := leBytes128 v1) (spF + 0x770#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v2) (spF + 0x780#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v3) (spF + 0x920#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v4) (spF + 0x930#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v5) (spF + 0x9c0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v6) (spF + 0x9d0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v7) (spF + 0xfe0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v8) (spF + 0xff0#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v9) (spF + 0x1000#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v10) (spF + 0x1010#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v11) (spF + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v12) (spF + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v13) (spF + 0x1620#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (bs := leBytes128 v14) (spF + 0x1630#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by rw [spF_5f0_split spF]; sep_perm) hk

set_option maxHeartbeats 400000 in
private theorem initiate_clone_same_5e8_to_688 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep : SepProp} {rb0 r3 : MachineRegs} {rem pa2 sa2 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed ≤ rem) (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7408#64) (hx2 : r3.x2 = bundlePtr + 0x78#64)
    (hx8 : r3.x8 = (rb0.sp - 7408#64) + 0x298#64) (hx9 : r3.x9 = (rb0.sp - 7408#64) + 0x2d8#64)
    (hx10 : r3.x10 = (rb0.sp - 7408#64) + 0x308#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7408#64) + 0x80#64) (hx23 : r3.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx27 : r3.x27 = (rb0.sp - 7408#64) + 0x30f#64) (hx29 : r3.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)
    (hsimd : SimdCsEq rb0 r3)
    (hk : ∀ (kpkClonePtr : BitVec 64) (r4 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      kpkClonePtr ≠ 0#64 → kpkClonePtr.toNat + 1568 ≤ 2 ^ 64 →
      r4.sp = spF → r4.x0 = (if selfS then 1#64 else 0#64) → r4.x19 = sretPtr →
      r4.x22 = spF + 0x80#64 → r4.x23 = spF + 0x80#64 → r4.x25 = 1568#64 →
      r4.x26 = kpkClonePtr → r4.x27 = spF + 0x30f#64 → r4.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r4 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x688#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗
          InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x298#64) .full baseKp ∗
          ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x308#64) 0x2d0 ∗ ptsToUninit (spF + 0x5f0#64) 0x180 ∗
          ptsToU128 (spF + 0x770#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU128 (spF + 0x780#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x790#64) 0x190 ∗
          ptsToU128 (spF + 0x920#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x930#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x940#64) 0x80 ∗
          ptsToU128 (spF + 0x9c0#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x9e0#64) 0x600 ∗
          ptsToU128 (spF + 0xfe0#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0xff0#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
          ptsToU128 (spF + 0x1000#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1010#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
          ptsToU128 (spF + 0x1600#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1610#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
          ptsToU128 (spF + 0x1620#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
          ptsToU128 (spF + 0x1630#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1640#64) 0x650 ∗
          ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x5e8#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗
        PublicKeyAt (spF + 0x2d8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2f8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spF + 0x308#64) .full ourIk ourIdSk ∗
        ptsToUninit (spF + 0x348#64) 0x290 ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx
  have hv1 := hpl.no_veneers handshakeInitiateAtom.id 0x64c
  have hv2 := hpl.no_veneers handshakeInitiateAtom.id 0x658
  have hv3 := hpl.no_veneers handshakeInitiateAtom.id 0x66c
  have hv4 := hpl.no_veneers handshakeInitiateAtom.id 0x684
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; have _ := hv4
  intro spF
  have hc1568 : mallocPhysCost 1568 ≤ 207872 ∧ mallocSlotsCost 1568 ≤ 32 := ⟨by decide, by decide⟩
  sep_rw [Entails.of_eq (spF_5f0_split spF)]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h298_64, h298_pub, h298_priv, h2d8_32, h308_64, h308_pub, h308_priv⟩
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x298#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x298#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x2d8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x308#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
      ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
        ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]
    exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨hik_bnd⟩
  let r3' : MachineRegs := { r3 with sp := spF, x2 := bundlePtr + 0x78#64, x8 := spF + 0x298#64, x9 := spF + 0x2d8#64, x10 := spF + 0x308#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64, x27 := spF + 0x30f#64, x29 := spF + 0x1c90#64, simd := { r3.simd with v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0, v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by cases r3 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd => cases simd; dsimp only [r3'] at *; subst_vars; rfl
  rw [hr3]; dsimp only [r3', spF, InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x64c
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hs.runtimeCtx)
  have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x658
  have hpure_al : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (1568#64 : BitVec 64).toNat ∧
      mallocPhysCost (1568#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide,
      Nat.le_trans (by decide : mallocPhysCost 1568 ≤ 207872) hpa2,
      Nat.le_trans (by decide : mallocSlotsCost 1568 ≤ 32) hsa2⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (rust_alloc_in_runtime_ctx m pa2 sa2 hpl.runtime hs.runtimeCtx hm)
  have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  · sym_steps to 0x66c; sym_bind_regs rMc
    have hl_bv : (1568#64 : BitVec 64) = BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length := by simp [hkpk_len]
    have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by simp [hkpk_len]; omega
    have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by dsimp only [rMc]; simp [hkpk_len]; omega
    have hlen_mc : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by simp [hkpk_len]
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length } (h2 := hl_bv)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hrm_memcpy_uninit_ok dqB bundle.kyberPreKeyPublicRaw hpl hctx)
    have hcsM := ‹CalleeSavedPreserved _ _›
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm)]
    have hfold_ik_src : ptsTo (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList ⊢
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]; exact Entails.rfl
    have hfold_ourIk : ptsTo ((rb0.sp - 7408#64) + 0x308#64) .full ourIk.publicKey.bytes.toList ⊢
        IdentityKeyAt ((rb0.sp - 7408#64) + 0x308#64) .full ourIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h308_pub, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗ ptsToU64 ((bundlePtr + 0x58#64) + 8#64) dqB 1568#64 ∗ ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw) (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨lDev32, hlDev32⟩
    refine reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨rDev32, hrDev32⟩
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x684
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (hproto.identity_key_same_account_ok ((rb0.sp - 7408#64) + 0x308#64) localPtr (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32 bundle.identityKey rName rDev32)
    have hcsI := ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨hsame_x0⟩
    refine reaches_apply_sub (hlDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (hrDev32 ▸ protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗ IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey) (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
      (by sep_frame; exact Entails.rfl) ?_
    refine reaches_cleanup_684 (rb0.sp - 7408#64) baseKp bundle.signedPreKeyPublic ourIk ourIdSk (bundlePtr + 0x58#64)
      h298_64 h298_pub h298_priv (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rOut
    have hsimd_out : SimdCsEq rb0 rOut := by
      dsimp only [rOut]
      exact simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs hsimd hcsS) hcsA) hcsM) hcsI
    refine Reaches.mono_pre ?_
      (hk rMc.x0 rOut hkpk_cne (by dsimp only [rMc]; omega) rfl hsame_x0 rfl rfl rfl rfl rfl rfl rfl hsimd_out)
    dsimp only [InitiateLocals]; sep_perm

private theorem spF_308_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x308#64) 0x2d0 =
      (ptsToUninit (spF + 0x308#64) 0x40 ∗ ptsToUninit (spF + 0x348#64) 32 ∗ ptsToUninit (spF + 0x368#64) 32 ∗
        ptsToUninit (spF + 0x388#64) 32 ∗ ptsToUninit (spF + 0x3a8#64) 32 ∗ ptsToUninit (spF + 0x3c8#64) 32 ∗
        ptsToUninit (spF + 0x3e8#64) 32 ∗ ptsToUninit (spF + 0x408#64) 32 ∗ ptsToUninit (spF + 0x428#64) 8 ∗
        ptsToUninit (spF + 0x430#64) 8 ∗ ptsToUninit (spF + 0x438#64) 1 ∗ ptsToUninit (spF + 0x439#64) 32 ∗
        ptsToUninit (spF + 0x459#64) 1 ∗ ptsToUninit (spF + 0x45a#64) 0x17e) := by
  rw [ptsToUninit_add (m := 0x40) (n := 0x290) (by decide), ptsToUninit_add (addr := (spF + 0x308#64) + 0x40#64) (m := 32) (n := 0x270) (by decide), ptsToUninit_add (addr := ((spF + 0x308#64) + 0x40#64) + 32#64) (m := 32) (n := 0x250) (by decide),
    ptsToUninit_add (addr := (((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) (m := 32) (n := 0x230) (by decide), ptsToUninit_add (addr := ((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) (m := 32) (n := 0x210) (by decide),
    ptsToUninit_add (addr := (((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) (m := 32) (n := 0x1f0) (by decide), ptsToUninit_add (addr := ((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) (m := 32) (n := 0x1d0) (by decide),
    ptsToUninit_add (addr := (((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) (m := 32) (n := 0x1b0) (by decide), ptsToUninit_add (addr := ((((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) (m := 8) (n := 0x1a8) (by decide),
    ptsToUninit_add (addr := (((((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 8#64) (m := 8) (n := 0x1a0) (by decide), ptsToUninit_add (addr := ((((((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 8#64) + 8#64) (m := 1) (n := 0x19f) (by decide),
    ptsToUninit_add (addr := (((((((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 8#64) + 8#64) + 1#64) (m := 32) (n := 0x17f) (by decide), ptsToUninit_add (addr := ((((((((((((spF + 0x308#64) + 0x40#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 32#64) + 8#64) + 8#64) + 1#64) + 32#64) (m := 1) (n := 0x17e) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem fold_params75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (selfS : Bool)
    (hf_le : 7408 ≤ spF.toNat + 7408 ∧ spF.toNat + 0x5d8 ≤ 2 ^ 64) (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
      ptsToUninit (spF + 0x308#64) 0x40 ∗
      ptsTo (spF + 0x348#64) .full (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x368#64) .full (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x388#64) .full (leBytes128 (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3a8#64) .full (leBytes128 (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3c8#64) .full (leBytes128 (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x3e8#64) .full (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsTo (spF + 0x408#64) .full (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++ leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ∗
      ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
      OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
      ptsToUninit (spF + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ⊢
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS := by
  have _ := hf_le
  simp only [← ptsToU128_pair_eq, (split32_qpair _ .full ourIk.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full ourIdSk.bytes.toList (by simp)).symm,
    (split32_qpair _ .full baseKp.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full baseKp.privateKey.bytes.toList (by simp)).symm,
    (split32_qpair _ .full bundle.identityKey.publicKey.bytes.toList (by simp)).symm, (split32_qpair _ .full bundle.signedPreKeyPublic.bytes.toList (by simp)).symm]
  dsimp only [InitiateParams75c]
  rw [show KeyPairAt (spF + 0x388#64) .full baseKp = (⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗ PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey) from rfl]
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
private theorem initiate_copy_opk_70c_to_75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 r : MachineRegs} {rem : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (bundlePtr : BitVec 64) {dqB : Dfrac} (optPk : Option PublicKey)
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hsp : r.sp = rb0.sp - 7408#64) (hx8 : r.x8 = bundlePtr)
    (hx27 : r.x27 = (rb0.sp - 7408#64) + 0x30f#64) (hsimd : SimdCsEq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = rb0.sp - 7408#64 → rOut.x19 = r.x19 → rOut.x20 = r.x20 → rOut.x21 = r.x21 →
      rOut.x22 = r.x22 → rOut.x23 = r.x23 → rOut.x24 = r.x24 → rOut.x29 = r.x29 → SimdCsEq rb0 rOut →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 7408#64) rem ∗
          OptPublicKeyAt (bundlePtr + 0x9c#64) dqB optPk ∗
          OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full optPk ∗ R) post) :
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x70c#64)
      (ctx ∗ regsOwn r ∗ StackBelow (rb0.sp - 7408#64) rem ∗
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB optPk ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x439#64) 32 ∗ R) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le
  let r' : MachineRegs := { r with sp := rb0.sp - 7408#64, x8 := bundlePtr, x27 := (rb0.sp - 7408#64) + 0x30f#64 }
  rw [regs_eq_of_fields r r' (h8 := hx8) (h27 := hx27) (hsp := hsp)]; dsimp only [r']
  cases optPk with
  | none =>
    dsimp only [OptPublicKeyAt]; sym_open_inv as ⟨tail32, hopk_bnd, hl32⟩
    refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x439#64) 32 (by sep_frame; exact Entails.rfl) fun dst32 hdst32 => ?_
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0x75c; sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 0#8 ∗ ptsTo ((rb0.sp - 7408#64) + 0x439#64) .full dst32) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full none := by
      dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ dst32)
      rw [pure_eq_emp ⟨by bv_omega, hdst32⟩, emp_sepConj, show ((rb0.sp - 7408#64) + 0x438#64) + 1#64 = (rb0.sp - 7408#64) + 0x439#64 by bv_omega]; exact Entails.rfl
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo (bundlePtr + 0x9d#64) dqB tail32) ⊢
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB none := by
      dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ tail32)
      rw [pure_eq_emp ⟨hopk_bnd, hl32⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    refine reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  | some opkPk =>
    dsimp only [OptPublicKeyAt, PublicKeyAt]; sym_open_inv as ⟨hopk_bnd, hopk_pk_bnd⟩
    sep_rw [Entails.of_eq (split_ptsTo_32_opk ((bundlePtr + 0x9c#64) + 1#64) dqB (bs := opkPk.bytes.toList) (by simp))]
    have h439_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x439#64) 32 =
        (ptsToUninit ((rb0.sp - 7408#64) + 0x439#64) 4 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x43d#64) 2 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x43f#64) 1 ∗
          ptsToUninit ((rb0.sp - 7408#64) + 0x440#64) 8 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x448#64) 16 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x458#64) 1) := by
      rw [ptsToUninit_add (m := 4) (n := 28) (by decide), ptsToUninit_add (addr := ((rb0.sp - 7408#64) + 0x439#64) + 4#64) (m := 2) (n := 26) (by decide),
        ptsToUninit_add (addr := (((rb0.sp - 7408#64) + 0x439#64) + 4#64) + 2#64) (m := 1) (n := 25) (by decide),
        ptsToUninit_add (addr := ((((rb0.sp - 7408#64) + 0x439#64) + 4#64) + 2#64) + 1#64) (m := 8) (n := 17) (by decide),
        ptsToUninit_add (addr := (((((rb0.sp - 7408#64) + 0x439#64) + 4#64) + 2#64) + 1#64) + 8#64) (m := 16) (n := 1) (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_rw [Entails.of_eq h439_sp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x75c; sym_bind_regs rOut
    have hopk_dst : (ptsToU8 ((rb0.sp - 7408#64) + 0x438#64) .full 1#8 ∗
        ptsToU32 ((rb0.sp - 7408#64) + 0x439#64) .full (word32OfBytesLE opkPk.bytes.toList 0) ∗
        ptsToU16 ((rb0.sp - 7408#64) + 0x43d#64) .full (word16OfBytesLE (opkPk.bytes.toList.drop 4) 0) ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x43f#64) .full (opkPk.bytes.toList.getD 6 0#8) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x440#64) .full (word64OfBytesLE (opkPk.bytes.toList.drop 7) 0) ∗
        ptsToU128 ((rb0.sp - 7408#64) + 0x448#64) .full (word128OfBytesLE (opkPk.bytes.toList.drop 15) 0) ∗
        ptsToU8 ((rb0.sp - 7408#64) + 0x458#64) .full (opkPk.bytes.toList.getD 31 0#8)) ⊢
        OptPublicKeyAt ((rb0.sp - 7408#64) + 0x438#64) .full (some opkPk) := by
      simpa only [show ((rb0.sp - 7408#64) + 0x439#64) - 1#64 = (rb0.sp - 7408#64) + 0x438#64 by bv_omega,
        BitVec.add_assoc, BitVec.reduceAdd] using
        join_ptsTo_32_opk ((rb0.sp - 7408#64) + 0x439#64) opkPk (by bv_omega)
    have hopk_src : (ptsToU8 (bundlePtr + 0x9c#64) dqB 1#8 ∗
        ptsToU32 (bundlePtr + 0x9d#64) dqB (word32OfBytesLE opkPk.bytes.toList 0) ∗
        ptsToU16 (bundlePtr + 0xa1#64) dqB (word16OfBytesLE (opkPk.bytes.toList.drop 4) 0) ∗ ptsToU8 (bundlePtr + 0xa3#64) dqB (opkPk.bytes.toList.getD 6 0#8) ∗
        ptsToU64 (bundlePtr + 0xa4#64) dqB (word64OfBytesLE (opkPk.bytes.toList.drop 7) 0) ∗
        ptsToU128 (bundlePtr + 0xac#64) dqB (word128OfBytesLE (opkPk.bytes.toList.drop 15) 0) ∗ ptsToU8 (bundlePtr + 0xbc#64) dqB (opkPk.bytes.toList.getD 31 0#8)) ⊢
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB (some opkPk) := by
      dsimp only [OptPublicKeyAt, PublicKeyAt]
      rw [pure_eq_emp hopk_bnd, emp_sepConj, pure_eq_emp hopk_pk_bnd, emp_sepConj,
        split_ptsTo_32_opk ((bundlePtr + 0x9c#64) + 1#64) dqB (bs := opkPk.bytes.toList) (by simp)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hopk_dst (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub hopk_src (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by sep_perm) (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))

set_option maxHeartbeats 400000 in
private theorem initiate_stage_params_688_to_75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rb0 r4 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    {dqB : Dfrac} (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (selfS : Bool) {Keep : SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64)
    (hsp : r4.sp = rb0.sp - 7408#64) (hx0 : r4.x0 = (if selfS then 1#64 else 0#64))
    (hx19 : r4.x19 = sretPtr) (hx22 : r4.x22 = (rb0.sp - 7408#64) + 0x80#64)
    (hx23 : r4.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx25 : r4.x25 = 1568#64) (hx26 : r4.x26 = kpkClonePtr)
    (hx27 : r4.x27 = (rb0.sp - 7408#64) + 0x30f#64) (hx29 : r4.x29 = (rb0.sp - 7408#64) + 0x1c90#64)
    (hsimd : SimdCsEq rb0 r4)
    (hk : ∀ (r5 : MachineRegs),
      let spF := rb0.sp - 7408#64
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 →
      r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 →
      r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep) post) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x688#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
        OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x2d0 ∗
        ptsToUninit (spF + 0x5f0#64) 0x180 ∗ ptsToU128 (spF + 0x770#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU128 (spF + 0x780#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x790#64) 0x190 ∗
        ptsToU128 (spF + 0x920#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x930#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x940#64) 0x80 ∗
        ptsToU128 (spF + 0x9c0#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
        ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x9e0#64) 0x600 ∗
        ptsToU128 (spF + 0xfe0#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0xff0#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x1000#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1010#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1020#64) 0x5e0 ∗
        ptsToU128 (spF + 0x1600#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1610#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
        ptsToU128 (spF + 0x1620#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
        ptsToU128 (spF + 0x1630#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗ ptsToUninit (spF + 0x1640#64) 0x650 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568 ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ Keep) post := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; intro spF
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) :=
    ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq (spF_308_split spF)]
  refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  let r4' : MachineRegs := { r4 with sp := spF, x0 := if selfS then 1#64 else 0#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64, x25 := 1568#64, x26 := kpkClonePtr, x27 := spF + 0x30f#64, x29 := spF + 0x1c90#64 }
  rw [regs_eq_of_fields r4 r4' (h0 := hx0) (h19 := hx19) (h22 := hx22) (h23 := hx23) (h25 := hx25) (h26 := hx26) (h27 := hx27) (h29 := hx29) (hsp := hsp)]
  have htr_self : BitVec.truncate 8 (if selfS then 1#64 else 0#64 : BitVec 64) = if selfS then 1#8 else 0#8 := by cases selfS <;> rfl
  dsimp only [r4', spF, InitiateLocals]
  sym_steps to 0x70c; rw [htr_self]; sym_bind_regs rMid
  refine reaches_reset_5f0_16a0 (rb0.sp - 7408#64) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (initiate_copy_opk_70c_to_75c (rb0 := rb0) (r := rMid) (rem := rem) (R := _)
      bundlePtr bundle.preKeyPublic hctx hsp0 hf_le rfl rfl rfl (simdCsEq_v8_15 hsimd)
      fun rOut hspO h19O h20O h21O h22O h23O h24O h29O hsimdO => ?_)
  refine reaches_apply_sub (sepImp_mp_swap (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic) (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (fold_params75c m (rb0.sp - 7408#64) kpkClonePtr baseKp bundle ourIk ourIdSk selfS ⟨by omega, by bv_omega⟩ hkpk_ne hkpk_bnd)
    (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_
    (hk rOut hspO h19O h20O h21O h22O h23O h24O h29O hsimdO)
  dsimp only [InitiateLocals]; sep_perm

/-- Combined Step 1 (`+0x03b4..+0x075c`): generates `baseKp`, polls `get_identity_key_pair`, clones
`bundle.kyberPreKeyPublicRaw`, computes `selfSession`, and stages `InitiateParams75c`. -/
theorem initiate_step_3b4_to_75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortP abortPre Keep Out : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac}
    {entries : FsPath → Option FsEntry} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn : DirChanges} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortP)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hpa1 : 340480 + sops.keyPollPhys ≤ pa1) (hsa1 : 64 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7408#64) (hx0 : r1.x0 = (rb0.sp - 7408#64) + 0x1600#64)
    (hx1 : r1.x1 = 32#64) (hx19 : r1.x19 = sretPtr)
    (hx21 : r1.x21 = (rb0.sp - 7408#64) + 0x298#64) (hx23 : r1.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx29 : r1.x29 = (rb0.sp - 7408#64) + 0x1c90#64) (hsimd : SimdCsEq rb0 r1)
    (herr : evalGetIdentityKeyPair entries chIdOwn = none → ∀ pa' sa' np' tp',
      pa1 - (340480 + sops.keyPollPhys) ≤ pa' → sa1 - (64 + sops.keyPollSlots) ≤ sa' →
      PollReadyUnitResultOwn m.Block sretPtr false ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape np' tp' ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa' sa' ∗ Keep ⊢ Out)
    (hok : ∀ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (kpkClonePtr : BitVec 64) pa2 sa2 (r5 : MachineRegs),
      let spF := rb0.sp - 7408#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk) →
      pa1 - (340480 + sops.keyPollPhys) ≤ pa2 → sa1 - (64 + sops.keyPollSlots) ≤ sa2 →
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x348#64 → r5.x21 = spF + 0x388#64 →
      r5.x22 = spF + 0x408#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3e8#64 →
      r5.x29 = spF + 0x1c90#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x75c#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
          ptsToUninit spF 0x78 ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3c8#64) ∗ InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
          InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
          SavedRegs96 (spF + 0x1c90#64) rb0 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
          m.Heap pa2 sa2 ∗ Keep)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out)) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗ InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape nextPtr tape0 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap pa1 sa1 ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  intro spF
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_base_kp_3b4_to_43c (rb0 := rb0) (r1 := r1) (rem := rem) (dqB := dqB) (dqTape := dqTape)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape0
      hpl hctx hproto hsp0 hf_le (by omega) hsp hx0 hx1 hx19 hx21 hx23 hx29 hsimd
      fun r2 h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 _ h2_29 h2_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_poll_id_kp_43c_to_5e8 (rb0 := rb0) (r2 := r2) (rem := rem) (pa1 := pa1) (sa1 := sa1)
      (dqOwn := dqOwn) (dqFs := dqFs) (entries := entries) (chIdOwn := chIdOwn)
      (Keep := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle prev curr
      hpl hctx hm hs hsp0 hf_le (by omega) hsret_al hsret_48 hv_idkp (by omega) (by omega)
      h2_sp h2_0 h2_8 h2_19 h2_20 h2_21 h2_29 h2_simd
      (fun hn pa' sa' hpa' hsa' => Entails.trans (by sep_perm)
        (herr hn pa' sa' (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) (by omega) (by omega)))
      fun ourIk ourIdSk pa2 sa2 r3 hidkp hpa2 hsa2 h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29 hv0 hv1 h3_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_clone_same_5e8_to_688 (rb0 := rb0) (r3 := r3) (rem := rem) (pa2 := pa2) (sa2 := sa2)
      (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
      (Keep := ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle ourIk ourIdSk
      hpl hctx hm hproto hs hsp0 hf_le (by omega) hkpk_len (by omega) (by omega)
      h3_sp h3_2 h3_8 h3_9 h3_10 h3_19 h3_22 h3_23 h3_27 h3_29 hv0 hv1 h3_simd
      fun kpkClonePtr r4 hk_ne hk_bnd h4_sp h4_0 h4_19 h4_22 h4_23 h4_25 h4_26 h4_27 h4_29 h4_simd => ?_)
  refine Reaches.mono_pre (by dsimp only [spF]; sep_perm)
    (initiate_stage_params_688_to_75c (m := m) (rb0 := rb0) (r4 := r4) (rem := rem) (dqB := dqB)
      (Keep := ptsToUninit sretPtr 48 ∗ SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateWakerSlots pl spF ∗ SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗
        m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr
      (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)) bundle ourIk ourIdSk
      (isSameAccountBool ourIk lName bundle.identityKey rName) hctx hsp0 hf_le hk_ne hk_bnd
      h4_sp h4_0 h4_19 h4_22 h4_23 h4_25 h4_26 h4_27 h4_29 h4_simd
      fun r5 h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd =>
        Reaches.mono_pre (by dsimp only [spF]; sep_perm)
          (hok ourIk ourIdSk kpkClonePtr (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) r5 hidkp
            (by (have : mallocPhysCost 1568 ≤ 207872 := by decide); omega)
            (by (have : mallocSlotsCost 1568 ≤ 32 := by decide); omega)
            h5_sp h5_19 h5_20 h5_21 h5_22 h5_23 h5_24 h5_29 h5_simd))

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
