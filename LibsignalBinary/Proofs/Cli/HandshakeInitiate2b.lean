/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
import ProofLib.Arm64.IPM
import ProofLib.Arm64.V5.Arm64Bridge
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Common.IpmBalance

/-!
# `libsignal_cli_handshake::initiate` Stage 2b (`b39..b68`) (`Cli.HandshakeInitiate2b`)

Proves store vtable extractors, scalar clamping helpers, `InitiateParams75c`, IPM reclamation
lemmas, ephemeral `baseKp` generation (`b39`), `get_identity_key_pair` poll (`b40..b60`), `1568`-byte
Kyber pre-key clone, `is_same_account`, `InitiateParams75c` staging (`b61..b68`), and
`hs_stage2b_setup` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2b

open Arm64
open scoped LibsignalBinary.Proofs.Common.IpmBalance
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (SepProp SepPersistent Dfrac Entails MachineRegs AbiSpec AbiCallOk
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fsTreeOwn
  emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left
  sepConj_mono_right sepExists sepExists_intro sepExists_elim pure_sepConj_intro_left
  pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add)
open AtomSep.IPM (ptsTo_reclaim ptsTo_reclaim_len)
open AtomSep.ObjLink (LinkPlacement)
open ProofLib.V4 ProofLib.Core.V5 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5HsInitiateDecomp (cliHsInitiate_hints cliHsInitiate_l1)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt
  IdentityKeyAt IdentityKeyPairAt ProtocolAddressOwn SignalProtocolErrorAnyOwn ProtoSessionData
  SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptPreKeyIdAt OptPublicKeyAt
  PreKeyBundleData PreKeyBundleOwn PollReadyUnitResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (isSameAccountBool privateKeyDerivePubBytesSpec
  identityKeyIsSameAccountSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (x25519Drop32CallSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  getIdentityKeyPairFutVtAtom getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym
  storeSessionSym StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DynFutureVtableLoaded
  noopRetSpec DirValidRead idKeyPairFileBytes evalGetIdentityKeyPair
  PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (boxed16SelfTraitSpec boxed24AddrTraitSpec
  boxed32Ptr3TraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (ptsToU128_pair_eq)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (CliHandshakeInitLoadedCtx hsInit_ctx_hrm
  initKeyPairFromRaw32 coinsFillUninitDropSpec clampScalar_toList_eq InitiateLocals
  InitiateWakerSlots reclaim_initiateLocals reclaim_wakerSlots)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (HsHab HsEnv hsMcs hsSymAddr hsWpBlock hsWpOps
  hsRegsOfGprs hsRegsOfSret hs_envs_rhs hs_wp_abi_0 hs_wp_abi_1 hs_wp_abi_2 hs_wp_abi_sret
  hs_wp_ind_0 hs_wp_ind_1 hs_wp_ind_2 hs_wp_ind_sret SessionRecordPendingOwn
  ab_add ab0_bound ab0_mod8 u_split u_split_ab u_merge u_merge_ab u_reclaim1 u_reclaim4
  u_reclaim8 u_reclaim16 u_reclaim_enc hs_materialize_post hs_pack_sep hs_reclaim_ptsTo_post
  ctx_to_spatial reclaim_alloca_from_stage1 sepForall1_elim sepForall2_elim split_ptsTo_40_5x64
  pack_leBytes64_5 split_ptsTo_48_6x64 split_ptsTo_word64_dq split_ptsTo_word128_dq
  hsAllocSpec hs_blk169_drop_sr)

/-! ## 1. Vtable Extractors, Clamping Helpers, `InitiateParams75c`, & IPM Reclaimers -/

theorem vt_slot_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_save_identity {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHandshakeInitLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx (hsInit_ctx_hrm hctx))
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem drop_min_length_eq {α : Type} (xs : List α) (n : Nat) : xs.drop (min xs.length n) = xs.drop n := by
  by_cases h : xs.length ≤ n
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (by omega)]

theorem clampScalarBytes_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧ raw = [b0] ++ mid30 ++ [b31] ∧
      clampScalarBytes raw = [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

/-- Staged `InitiatorParameters` + `baseKp` + `preKeyId` + `1568`-byte `kpkClone` ownership across
`spF + 0x298 .. spF + 0x5d8` (`0x340 = 832` B) established at `b69`. -/
@[expose] def OptPublicKeyUninitAt (ptr : BitVec 64) (opt : Option PublicKey) : SepProp :=
  match opt with
  | none => ⌜ptr.toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToU8 ptr .full 0#8 ∗ ptsToUninit (ptr + 1#64) 32
  | some pk => ⌜ptr.toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsToU8 ptr .full 1#8 ∗ PublicKeyAt (ptr + 1#64) .full pk

@[expose] def InitiateParams75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

theorem reclaim_boxed16Self (block : BitVec 64 → Nat → SepProp) (futPtr selfPtr : BitVec 64) (st : BitVec 8) :
    BoxedFuture16SelfOwn block futPtr selfPtr st ⊢
      |==> (⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToUninit futPtr 16 ∗ block futPtr 16) := by
  ipm enter as [h]
  dsimp only [BoxedFuture16SelfOwn] at *
  ipm have [pure hP, h0, h1, h2, hblk] from hyp h
  ipm update hu0 consuming [h0] by u_reclaim8 futPtr selfPtr
  ipm update hu1 consuming [h1] by u_reclaim1 (futPtr + 8#64) st
  ipm have hu01 consuming [hu0, hu1] by u_merge (p := futPtr) (m := 8) (n := 1) (k := 9) rfl rfl
  ipm have huall consuming [hu01, h2] by u_merge (p := futPtr) (m := 9) (n := 7) (k := 16) rfl rfl
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hP
  ipm frame

theorem reclaim_boxed32Ptr3 (block : BitVec 64 → Nat → SepProp) (futPtr selfPtr a b : BitVec 64) (st : BitVec 8) :
    BoxedFuture32Ptr3Own block futPtr selfPtr a b st ⊢
      |==> (⌜futPtr ≠ 0#64 ∧ futPtr.toNat % 8 = 0 ∧ futPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
        ptsToUninit futPtr 32 ∗ block futPtr 32) := by
  ipm enter as [h]
  dsimp only [BoxedFuture32Ptr3Own] at *
  ipm have [pure hP, h0, h1, h2, h3, h4, hblk] from hyp h
  ipm update hu0 consuming [h0] by u_reclaim8 futPtr selfPtr
  ipm update hu1 consuming [h1] by u_reclaim8 (futPtr + 8#64) a
  ipm update hu2 consuming [h2] by u_reclaim8 (futPtr + 16#64) b
  ipm update hu3 consuming [h3] by u_reclaim1 (futPtr + 24#64) st
  ipm have hu01 consuming [hu0, hu1] by u_merge (p := futPtr) (m := 8) (n := 8) (k := 16) rfl rfl
  ipm have hu02 consuming [hu01, hu2] by u_merge (p := futPtr) (m := 16) (n := 8) (k := 24) rfl rfl
  ipm have hu03 consuming [hu02, hu3] by u_merge (p := futPtr) (m := 24) (n := 1) (k := 25) rfl rfl
  ipm have huall consuming [hu03, h4] by u_merge (p := futPtr) (m := 25) (n := 7) (k := 32) rfl rfl
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hP
  ipm frame

theorem reclaim_optPreKeyId (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢ |==> ptsToUninit p 8 := by
  cases opt with
  | none =>
    ipm enter as [h]; dsimp only [OptPreKeyIdAt] at *
    ipm have ⟨pure t4, pure hP, h0, h1⟩ from hyp h
    ipm update hu0 consuming [h0] by u_reclaim4 p 0#32
    ipm update hu1 consuming [h1] by ptsTo_reclaim_len (bs := t4) 4 hP.2
    ipm have huall consuming [hu0, hu1] by u_merge (p := p) (m := 4) (n := 4) (k := 8) rfl rfl
    ipm update intro; ipm frame
  | some id =>
    ipm enter as [h]; dsimp only [OptPreKeyIdAt] at *
    ipm have [pure _hP, h0, h1] from hyp h
    ipm update hu0 consuming [h0] by u_reclaim4 p 1#32
    ipm update hu1 consuming [h1] by u_reclaim4 (p + 4#64) id
    ipm have huall consuming [hu0, hu1] by u_merge (p := p) (m := 4) (n := 4) (k := 8) rfl rfl
    ipm update intro; ipm frame

theorem reclaim_optPublicKeyUninit (p : BitVec 64) (opt : Option PublicKey) :
    OptPublicKeyUninitAt p opt ⊢ |==> ptsToUninit p 33 := by
  cases opt with
  | none =>
    ipm enter as [h]; dsimp only [OptPublicKeyUninitAt] at *
    ipm have [pure _hP, h0, h1] from hyp h
    ipm update hu0 consuming [h0] by u_reclaim1 p 0#8
    ipm have huall consuming [hu0, h1] by u_merge (p := p) (m := 1) (n := 32) (k := 33) rfl rfl
    ipm update intro; ipm frame
  | some pk =>
    ipm enter as [h]; dsimp only [OptPublicKeyUninitAt, PublicKeyAt] at *
    ipm have [pure _hP, h0, h1] from hyp h
    ipm have [pure _h1, h1b] from hyp h1
    ipm update hu0 consuming [h0] by u_reclaim1 p 1#8
    ipm update hu1 consuming [h1b] by ptsTo_reclaim_len (bs := pk.bytes.toList) 32 pk.bytes.2
    ipm have huall consuming [hu0, hu1] by u_merge (p := p) (m := 1) (n := 32) (k := 33) rfl rfl
    ipm update intro; ipm frame

theorem reclaim_pubKey (p : BitVec 64) (pk : PublicKey) :
    PublicKeyAt p .full pk ⊢ |==> ptsToUninit p 32 := by
  ipm enter as [h]; dsimp only [PublicKeyAt] at *
  ipm have [pure _hP, hb] from hyp h
  ipm update hu consuming [hb] by ptsTo_reclaim_len (bs := pk.bytes.toList) 32 pk.bytes.2
  ipm update intro; ipm frame

theorem reclaim_keyPair (p : BitVec 64) (kp : KeyPair) :
    KeyPairAt p .full kp ⊢ |==> ptsToUninit p 64 := by
  ipm enter as [h]; dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt] at *
  ipm have [pure _h0, hpub, hpriv] from hyp h
  ipm have [pure _h1, hpb] from hyp hpub
  ipm have [pure _h2, hsb] from hyp hpriv
  ipm update hu0 consuming [hpb] by ptsTo_reclaim_len (bs := kp.publicKey.bytes.toList) 32 kp.publicKey.bytes.2
  ipm update hu1 consuming [hsb] by ptsTo_reclaim_len (bs := kp.privateKey.bytes.toList) 32 kp.privateKey.bytes.2
  ipm have huall consuming [hu0, hu1] by u_merge (p := p) (m := 32) (n := 32) (k := 64) rfl rfl
  ipm update intro; ipm frame

theorem reclaim_identityKeyPair (p : BitVec 64) (ik : IdentityKey) (sk : PrivateKey) :
    IdentityKeyPairAt p .full ik sk ⊢ |==> ptsToUninit p 64 :=
  reclaim_keyPair p ⟨ik.publicKey, sk⟩

theorem reclaim_params75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) :
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      |==> (⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
        ptsToUninit (spF + 0x298#64) 832 ∗
        ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) := by
  ipm enter as [h]; dsimp only [InitiateParams75c] at *
  ipm have [pure hk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hkbs, hkblk] from hyp h
  ipm update u0 consuming [h0] by reclaim_keyPair _ _
  ipm update u2 consuming [h2] by reclaim_optPreKeyId _ _
  ipm update u4 consuming [h4] by reclaim_identityKeyPair _ _ _
  ipm update u5 consuming [h5] by reclaim_keyPair _ _
  ipm update u6 consuming [h6] by reclaim_pubKey _ _
  ipm update u7 consuming [h7] by reclaim_pubKey _ _
  ipm update u8 consuming [h8] by reclaim_pubKey _ _
  ipm update u9 consuming [h9] by u_reclaim8 _ _
  ipm update u10 consuming [h10] by u_reclaim8 _ _
  ipm update u11 consuming [h11] by reclaim_optPublicKeyUninit _ _
  ipm update u12 consuming [h12] by u_reclaim1 (spF + 0x459#64) (if selfS then 1#8 else 0#8)
  ipm have m01 consuming [u0, h1] by u_merge_ab spF 0x298 64 0x28 0x2d8
  ipm have m02 consuming [m01, u2] by u_merge_ab spF 0x298 104 8 0x300
  ipm have m03 consuming [m02, h3] by u_merge_ab spF 0x298 112 0x40 0x308
  ipm have m04 consuming [m03, u4] by u_merge_ab spF 0x298 176 64 0x348
  ipm have m05 consuming [m04, u5] by u_merge_ab spF 0x298 240 64 0x388
  ipm have m06 consuming [m05, u6] by u_merge_ab spF 0x298 304 32 0x3c8
  ipm have m07 consuming [m06, u7] by u_merge_ab spF 0x298 336 32 0x3e8
  ipm have m08 consuming [m07, u8] by u_merge_ab spF 0x298 368 32 0x408
  ipm have m09 consuming [m08, u9] by u_merge_ab spF 0x298 400 8 0x428
  ipm have m10 consuming [m09, u10] by u_merge_ab spF 0x298 408 8 0x430
  ipm have m11 consuming [m10, u11] by u_merge_ab spF 0x298 416 33 0x438
  ipm have m12 consuming [m11, u12] by u_merge_ab spF 0x298 449 1 0x459
  ipm have m13 consuming [m12, h13] by u_merge_ab spF 0x298 450 0x17e 0x45a
  ipm update intro
  ipm goal split left []; · ipm goal pure; exact hk
  ipm frame

/-! ## 2. Private Layout Splitters & Lenses -/

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8}
    (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

private theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs = (ptsToU128 p d (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

private theorem split32_qpair_ab (ab0 : BitVec 64) (a c : Nat)
    (hc : BitVec.ofNat 64 (a + 16) = BitVec.ofNat 64 c) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo (ab0 + BitVec.ofNat 64 a) d bs ⊢
      ptsToU128 (ab0 + BitVec.ofNat 64 a) d (word128OfBytesLE bs 0) ∗
      ptsToU128 (ab0 + BitVec.ofNat 64 c) d (word128OfBytesLE (bs.drop 16) 0) :=
  Entails.of_eq (by rw [split32_qpair (ab0 + BitVec.ofNat 64 a) d bs h, ab_add ab0 (a := a) (b := 16) (c := c) hc])

private theorem split32_u64_u64_u128 (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs =
      (ptsToU64 p d (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) d (word64OfBytesLE (bs.drop 8) 0) ∗
       ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word64_dq p d (n := 24) h,
    split_ptsTo_word64_dq (p + 8#64) d (n := 16) (by simp [h]),
    show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
    show (bs.drop 8).drop 8 = bs.drop 16 by simp [List.drop_drop],
    split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0),
    AtomSep.ptsTo_nil, sepConj_emp]

private theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32)) (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗ (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗ (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    let bs8 := leBytes32 0#32 ++ t4
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac), (ptsToU32 p d 0#32 ∗ ptsTo (p + 4#64) d t4) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 0#32) (bs2 := t4) (by simp [hl4])).symm
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) (by simp [hl4]),
        List.eq_nil_of_length_eq_zero (by simp [bs8, hl4] : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq]; exact Entails.trans (by rw [pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
    · rw [emp_sepConj, ← hjoin dst .full]; exact Entails.trans (by rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    let bs8 := leBytes32 1#32 ++ leBytes32 id
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac), (ptsToU32 p d 1#32 ∗ ptsToU32 (p + 4#64) d id) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) rfl, List.eq_nil_of_length_eq_zero (rfl : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl

private theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)} (h32 : raw.length = 32) (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗ ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

private theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗ OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗ IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢ OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗ (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn; refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1); refine Entails.trans ?_ (sepExists_intro _ p2); refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64, ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗ RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn; refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans (by dsimp only [Extra]; sep_perm : _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

private theorem split_ptsTo_32_opk (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hl : bs.length = 32) :
    ptsTo p dq bs = (ptsToU32 p dq (word32OfBytesLE bs 0) ∗ ptsToU16 (p + 4#64) dq (word16OfBytesLE (bs.drop 4) 0) ∗
        ptsToU8 (p + 6#64) dq (bs.getD 6 0#8) ∗ ptsToU64 (p + 7#64) dq (word64OfBytesLE (bs.drop 7) 0) ∗
        ptsToU128 (p + 15#64) dq (word128OfBytesLE (bs.drop 15) 0) ∗ ptsToU8 (p + 31#64) dq (bs.getD 31 0#8)) := by
  have e4 : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes32_word32OfBytesLE (xs := bs) (off := 0) (by omega)
  have e2 : leBytes16 (word16OfBytesLE (bs.drop 4) 0) = (bs.drop 4).take 2 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes16_word16OfBytesLE (xs := bs.drop 4) (off := 0) (by simp [hl])
  have e8 : leBytes64 (word64OfBytesLE (bs.drop 7) 0) = (bs.drop 7).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs.drop 7) (off := 0) (by simp [hl])
  have e16 : leBytes128 (word128OfBytesLE (bs.drop 15) 0) = (bs.drop 15).take 16 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs.drop 15) (off := 0) (by simp [hl])
  have e1a : [bs.getD 6 0#8] = (bs.drop 6).take 1 := by
    rcases h6 : bs.drop 6 with _ | ⟨b6, _⟩
    · exfalso; simpa [hl] using congrArg List.length h6
    · rw [getD_of_drop_cons h6]; rfl
  have e1b : [bs.getD 31 0#8] = bs.drop 31 := by
    rcases h31 : bs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [hl] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [hl] using congrArg List.length h31
    rw [getD_of_drop_cons h31, hr0]
  dsimp only [ptsToU32, ptsToU16, ptsToU8, ptsToU64, ptsToU128]; rw [e4, e2, e1a, e8, e16, e1b]
  have a5 := (ptsTo_append (addr := p + 15#64) (dq := dq) (bs1 := (bs.drop 15).take 16) (bs2 := bs.drop 31) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 15).take 16).length = 16#64 by simp [hl], show (p + 15#64) + 16#64 = p + 31#64 by bv_omega, show (bs.drop 15).take 16 ++ bs.drop 31 = bs.drop 15 by simpa [List.drop_drop] using List.take_append_drop 16 (bs.drop 15)] at a5
  have a4 := (ptsTo_append (addr := p + 7#64) (dq := dq) (bs1 := (bs.drop 7).take 8) (bs2 := bs.drop 15) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 7).take 8).length = 8#64 by simp [hl], show (p + 7#64) + 8#64 = p + 15#64 by bv_omega, show (bs.drop 7).take 8 ++ bs.drop 15 = bs.drop 7 by simpa [List.drop_drop] using List.take_append_drop 8 (bs.drop 7)] at a4
  have a3 := (ptsTo_append (addr := p + 6#64) (dq := dq) (bs1 := (bs.drop 6).take 1) (bs2 := bs.drop 7) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 6).take 1).length = 1#64 by simp [hl], show (p + 6#64) + 1#64 = p + 7#64 by bv_omega, show (bs.drop 6).take 1 ++ bs.drop 7 = bs.drop 6 by simpa [List.drop_drop] using List.take_append_drop 1 (bs.drop 6)] at a3
  have a2 := (ptsTo_append (addr := p + 4#64) (dq := dq) (bs1 := (bs.drop 4).take 2) (bs2 := bs.drop 6) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 ((bs.drop 4).take 2).length = 2#64 by simp [hl], show (p + 4#64) + 2#64 = p + 6#64 by bv_omega, show (bs.drop 4).take 2 ++ bs.drop 6 = bs.drop 4 by simpa [List.drop_drop] using List.take_append_drop 2 (bs.drop 4)] at a2
  have a1 := (ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl])).symm
  rw [show BitVec.ofNat 64 (bs.take 4).length = 4#64 by simp [hl], List.take_append_drop] at a1; rw [a5, a4, a3, a2, a1]

private theorem join_ptsTo_32_opk (p : BitVec 64) (pk : PublicKey) (hp0 : (p - 1#64).toNat + 33 ≤ 2 ^ 64) :
    (ptsToU8 (p - 1#64) .full 1#8 ∗ ptsToU32 p .full (word32OfBytesLE pk.bytes.toList 0) ∗
      ptsToU16 (p + 4#64) .full (word16OfBytesLE (pk.bytes.toList.drop 4) 0) ∗ ptsToU8 (p + 6#64) .full (pk.bytes.toList.getD 6 0#8) ∗
      ptsToU64 (p + 7#64) .full (word64OfBytesLE (pk.bytes.toList.drop 7) 0) ∗ ptsToU128 (p + 15#64) .full (word128OfBytesLE (pk.bytes.toList.drop 15) 0) ∗
      ptsToU8 (p + 31#64) .full (pk.bytes.toList.getD 31 0#8)) ⊢ OptPublicKeyUninitAt (p - 1#64) (some pk) := by
  dsimp only [OptPublicKeyUninitAt, PublicKeyAt]; have hp : p.toNat + 32 ≤ 2 ^ 64 := by bv_omega
  rw [show (p - 1#64) + 1#64 = p by bv_omega, pure_eq_emp hp0, emp_sepConj, pure_eq_emp hp, emp_sepConj, split_ptsTo_32_opk p .full (bs := pk.bytes.toList) pk.bytes.2]; sep_perm

private theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)} (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have w0 : leBytes64 (word64OfBytesLE bs48 0) = bs32.take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.take_append_of_le_length (by omega)]
  have w1 : leBytes64 (word64OfBytesLE (bs48.drop 8) 0) = (bs32.drop 8).take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w2 : leBytes64 (word64OfBytesLE (bs48.drop 16) 0) = (bs32.drop 16).take 8 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w3 : leBytes64 (word64OfBytesLE (bs48.drop 24) 0) = bs32.drop 24 := by rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]), List.take_of_length_le (by simp [h32])]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have w4 : leBytes64 (word64OfBytesLE (bs48.drop 32) 0) = bs16.take 8 := by rw [hdrop32, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have w5 : leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16.drop 8 := by
    rw [show bs48.drop 40 = bs16.drop 8 by rw [show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, hdrop32], AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h16]), List.drop_zero, List.take_of_length_le (by simp [h16])]
  refine ⟨?_, by rw [w4, w5, List.take_append_drop]⟩; rw [w0, w1, w2, w3]
  have t2 : (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16)
  have t1 : (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 := by simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8)
  rw [t2, List.append_assoc, t1, List.take_append_drop]

private theorem split_idKp_poll_some (sret dst : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8), ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗ ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList; let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by simpa only [List.drop_zero] using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗ ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_ik, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25) = [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8]) (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (bs2 := ((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full) (bs1 := (ikTail25 ++ skHead7) ++ mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ((ikTail25 ++ skHead7) ++ mid16).length = 48#64 by simp [hl25, hl7, hl16], show (sret + 8#64) + 48#64 = sret + 0x38#64 by bv_omega] at s2
    have s3 := ptsTo_append (addr := sret + 0x38#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (sret + 0x38#64) + 8#64 = sret + 0x40#64 by bv_omega] at s3
    dsimp only [ptsToU64, ptsToU8]
    rw [j1, j0, show [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) = [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) by simp [List.append_assoc], s1, s2, s3]; sep_perm
  · dsimp only [PublicKeyAt]; rw [pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), emp_sepConj, h_ik]
    have j := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6]) (bs2 := ikTail25 ++ skHead7) (by simp [hl25, hl7])).symm
    have s := ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at j
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at s
    rw [j, ← List.append_assoc, s]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]; rw [pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    change _ ⊢ ptsTo (dst + 32#64) .full skBs; rw [← hsk_eq]
    have j3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl, show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at j3
    have j2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16], show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at j2
    have j1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7) (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7], show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at j1
    rw [j3, j2, j1]; simp only [List.append_assoc]; exact Entails.rfl

private theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem split_bytes7_4_3 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] =
      (ptsToU32 p .full (word32OfBytesLE [b0, b1, b2, b3] 0) ∗
       ptsTo (p + 4#64) .full [b4, b5, b6]) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2, b3]) (bs2 := [b4, b5, b6]) (by simp)
  rw [show BitVec.ofNat 64 ([b0, b1, b2, b3] : List (BitVec 8)).length = 4#64 from rfl] at h1
  dsimp only [ptsToU32]
  rw [show leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) = [b0, b1, b2, b3] from
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b0, b1, b2, b3]) (off := 0) (by simp)]
  exact h1

private theorem split_bytes7_3_4 (p : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [b0, b1, b2, b3, b4, b5, b6] =
      (ptsTo p .full [b0, b1, b2] ∗
       ptsToU32 (p + 3#64) .full (word32OfBytesLE [b3, b4, b5, b6] 0)) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0, b1, b2]) (bs2 := [b3, b4, b5, b6]) (by simp)
  rw [show BitVec.ofNat 64 ([b0, b1, b2] : List (BitVec 8)).length = 3#64 from rfl] at h1
  dsimp only [ptsToU32]
  rw [show leBytes32 (word32OfBytesLE [b3, b4, b5, b6] 0) = [b3, b4, b5, b6] from
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [b3, b4, b5, b6]) (off := 0) (by simp)]
  exact h1

private theorem split_bytes8_1_7 (p : BitVec 64) (t b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    ptsTo p .full [t, b0, b1, b2, b3, b4, b5, b6] =
      (ptsToU8 p .full t ∗ ptsTo (p + 1#64) .full [b0, b1, b2, b3, b4, b5, b6]) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [t]) (bs2 := [b0, b1, b2, b3, b4, b5, b6]) (by simp)
  rw [show BitVec.ofNat 64 ([t] : List (BitVec 8)).length = 1#64 from rfl] at h1
  exact h1

private theorem fold_bytes7_overlap (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) :
    (ptsTo p .full [a0, a1, a2] ∗ ptsTo (p + 3#64) .full (leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0))) ⊢
      ptsTo p .full [a0, a1, a2, a3, a4, a5, a6] := by
  rw [show leBytes32 (word32OfBytesLE [a3, a4, a5, a6] 0) = [a3, a4, a5, a6] from
    AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a3, a4, a5, a6]) (off := 0) (by simp)]
  have h1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := [a0, a1, a2]) (bs2 := [a3, a4, a5, a6]) (by simp)).symm
  rw [show BitVec.ofNat 64 ([a0, a1, a2] : List (BitVec 8)).length = 3#64 from rfl] at h1
  rw [h1]; exact Entails.rfl

private theorem fold_params75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (selfS : Bool)
    (hf_le : spF.toNat + 0x5d8 ≤ 2 ^ 64) (hkpk_ne : kpkClonePtr ≠ 0#64) (hkpk_bnd : kpkClonePtr.toNat + 1568 ≤ 2 ^ 64) :
    (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗
      ptsToUninit (spF + 0x308#64) 0x40 ∗
      ptsToU128 (spF + 0x348#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x358#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x368#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x378#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x388#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x398#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x3a8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x3b8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x3c8#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x3d8#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x3e8#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
      ptsToU128 (spF + 0x3f8#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x408#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
      ptsToU128 (spF + 0x418#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
      ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x430#64) .full 1568#64 ∗
      OptPublicKeyUninitAt (spF + 0x438#64) bundle.preKeyPublic ∗ ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗
      ptsToUninit (spF + 0x45a#64) 0x17e ∗ ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568) ⊢
    InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS := by
  have hq : ∀ (off : BitVec 64) (bs : List (BitVec 8)), bs.length = 32 →
      (ptsToU128 (spF + off) .full (word128OfBytesLE bs 0) ∗
       ptsToU128 (spF + (off + 16#64)) .full (word128OfBytesLE (bs.drop 16) 0)) =
      ptsTo (spF + off) .full bs := fun off bs hlen => by
    rw [← BitVec.add_assoc, split32_qpair (spF + off) .full bs hlen]
  dsimp only [InitiateParams75c]
  rw [show KeyPairAt (spF + 0x388#64) .full baseKp =
    (⌜(spF + 0x388#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ PublicKeyAt (spF + 0x388#64) .full baseKp.publicKey ∗
      PrivateKeyAt ((spF + 0x388#64) + 32#64) .full baseKp.privateKey) from rfl]
  dsimp only [IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega),
    pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hq 0x348#64 ourIk.publicKey.bytes.toList ourIk.publicKey.bytes.2,
      ← hq 0x368#64 ourIdSk.bytes.toList ourIdSk.bytes.2,
      ← hq 0x388#64 baseKp.publicKey.bytes.toList baseKp.publicKey.bytes.2,
      ← hq 0x3a8#64 baseKp.privateKey.bytes.toList baseKp.privateKey.bytes.2,
      ← hq 0x3c8#64 bundle.identityKey.publicKey.bytes.toList bundle.identityKey.publicKey.bytes.2,
      ← hq 0x3e8#64 bundle.signedPreKeyPublic.bytes.toList bundle.signedPreKeyPublic.bytes.2,
      ← hq 0x408#64 bundle.signedPreKeyPublic.bytes.toList bundle.signedPreKeyPublic.bytes.2]
  simp only [BitVec.reduceAdd]; sep_perm

private theorem clamp_lo_eq (b0 : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b0) &&& 248#32)) =
      b0 &&& 0xf8#8 := by revert b0; decide

private theorem clamp_hi_eq (b31 : BitVec 8) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (bvInsertBits 0 6 (64#32) (BitVec.truncate 32 (BitVec.zeroExtend 64 b31)))) =
      (b31 &&& 0x7f#8) ||| 0x40#8 := by
  revert b31; decide

private theorem locals_borrow_idvt_bundle {pl : LinkPlacement} (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      (ptsToU64 (spF + 248#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗ ptsToU64 (spF + 256#64) .full b) ∗
      ((ptsToU64 (spF + 248#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗ ptsToU64 (spF + 256#64) .full b) -∗
        InitiateLocals pl spF r l s i b) := by
  dsimp only [InitiateLocals]
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem locals_borrow_idptr {pl : LinkPlacement} (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      ptsToU64 (spF + 240#64) .full i ∗ (ptsToU64 (spF + 240#64) .full i -∗ InitiateLocals pl spF r l s i b) := by
  dsimp only [InitiateLocals]
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem locals_borrow_b61 {pl : LinkPlacement} (spF r l s i b : BitVec 64) :
    InitiateLocals pl spF r l s i b ⊢
      (ptsToU64 (spF + 208#64) .full r ∗ ptsToU64 (spF + 216#64) .full l ∗
       ptsToU64 (spF + 256#64) .full b ∗ ptsToU64 (spF + 288#64) .full (b + 0x78#64)) ∗
      ((ptsToU64 (spF + 208#64) .full r ∗ ptsToU64 (spF + 216#64) .full l ∗
        ptsToU64 (spF + 256#64) .full b ∗ ptsToU64 (spF + 288#64) .full (b + 0x78#64)) -∗
        InitiateLocals pl spF r l s i b) := by
  dsimp only [InitiateLocals]
  refine Entails.trans (by sep_perm) (sepConj_mono_right _ (sepImp_intro (by sep_perm)))

private theorem split32_1_30_1 (p : BitVec 64) (b0 : BitVec 8) (mid30 : List (BitVec 8)) (b31 : BitVec 8)
    (h30 : mid30.length = 30) :
    ptsTo p .full ([b0] ++ mid30 ++ [b31]) =
      (ptsToU8 p .full b0 ∗ ptsTo (p + 1#64) .full mid30 ∗ ptsToU8 (p + 31#64) .full b31) := by
  have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [h30])
  rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl] at h1
  have h2 := ptsTo_append (addr := p + 1#64) (dq := .full) (bs1 := mid30) (bs2 := [b31]) (by simp [h30])
  rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [h30], show (p + 1#64) + 30#64 = p + 31#64 by bv_omega] at h2
  rw [List.append_assoc, h1, h2]; rfl

private theorem enc128_to_u128 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (Val.encodeLE .w128 (.v128 w)) = ptsToU128 p .full w := rfl

private theorem enc64_to_u64 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (Val.encodeLE .w64 (.int .w64 w)) = ptsToU64 p .full w := rfl

private theorem enc32_to_u32 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (Val.encodeLE .w32 (.int .w32 w)) = ptsToU32 p .full w := rfl

private theorem enc16_to_u16 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (Val.encodeLE .w16 (.int .w16 w)) = ptsToU16 p .full w := rfl

private theorem enc8_to_u8 (p : BitVec 64) (w : BitVec 8) :
    ptsTo p .full (Val.encodeLE .w8 (.int .w8 w)) = ptsToU8 p .full w := rfl

/-! ## 3. Stage 2b Block Proofs (`b39`, `b40..b60`, `b61..b68`) -/

local instance instHsBlockAbsorbs69 : BlockAbsorbsBupd cliHsInitiate_l1 69 true := ⟨by decide +kernel⟩

local instance instHsElimBupdStore {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    (ab : AllocaId → BitVec 64) (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased MidProg.empty (HandshakeInitiate1.hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (HandshakeInitiate1.hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.store w addrVar valVar :: rest) env k) :=
  ProofLib.Arm64.V5.instElimBupdArm64WpOpsStore MidProg.empty (HandshakeInitiate1.hsEnvCtx pl ctx m pops sops) { tlsBase := 0#64 } ab
    (fun o _ => onExit o) w addrVar valVar rest env k

/-- `b39 → b40`: completes `SessionRecordPendingOwn`, draws 32 random bytes, clamps, derives
`baseKp` (`KeyPairAt (ab 0 + 664#64) .full baseKp`), and clears the temporary scalar at `4064`. -/
private theorem hs_blk39_basekp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr prevBuf prevCap currWord0 prevLen : BitVec 64)
    {dqTape : Dfrac} (tape0 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
    let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
    let tape1 := tape0.drop 32
    (InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0 prev curr ∗
      ptsToUninit (ab 0 + 664#64) 832 ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      CoinsState pl dqTape nextPtr tape0 ∗
      ((InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
        KeyPairAt (ab 0 + 664#64) .full baseKp ∗
        ptsToUninit (ab 0 + 728#64) 768 ∗
        ptsToUninit (ab 0 + 1520#64) 5792 ∗
        CoinsState pl dqTape np1 tape1) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 40
          [.int .w64 (pl.atomAddr identityStoreVtAtom.id), .int .w64 bundlePtr,
           .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
           .int .w64 (ab 0 + 2224#64), .int .w64 (ab 0 + 664#64),
           .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 39
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf, .int .w64 prevCap,
       .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)] := by
  intro baseKp np1 tape1
  ipm enter as [hloc, hsrp, hu664, hu1520, hcoins, hcont]
  dsimp only [SessionRecordPendingOwn] at *
  ipm have [hu296, hsrwand] from hyp hsrp
  -- Split uninit 296..328 (4 × 8B)
  ipm have [h296, hu304] consuming [hu296] by u_split_ab (ab 0) 296 8 24 304
  ipm have [h304, hu312] consuming [hu304] by u_split_ab (ab 0) 304 8 16 312
  ipm have [h312, h320] consuming [hu312] by u_split_ab (ab 0) 312 8 8 320
  -- Split uninit 664..1496 into 32 (pub), 16+16 (priv), 768 (rest)
  ipm have [hu664_32, hu696] consuming [hu664] by u_split_ab (ab 0) 664 32 800 696
  ipm have [hu696_16, hu712] consuming [hu696] by u_split_ab (ab 0) 696 16 784 712
  ipm have [hu712_16, hu728] consuming [hu712] by u_split_ab (ab 0) 712 16 768 728
  -- Split uninit 1520..7312 around 4064..4096 (16+16) and 5632..5664 (16+16)
  ipm have [hu1520_a, hu4064] consuming [hu1520] by u_split_ab (ab 0) 1520 2544 3248 4064
  ipm have [hu4064_16, hu4080] consuming [hu4064] by u_split_ab (ab 0) 4064 16 3232 4080
  ipm have [hu4080_16, hu4096] consuming [hu4080] by u_split_ab (ab 0) 4080 16 3216 4096
  ipm have [hu4096_a, hu5632] consuming [hu4096] by u_split_ab (ab 0) 4096 1536 1680 5632
  ipm have [hu5632_16, hu5648] consuming [hu5632] by u_split_ab (ab 0) 5632 16 1664 5648
  ipm have [hu5648_16, hu5664] consuming [hu5648] by u_split_ab (ab 0) 5648 16 1648 5664
  -- Step b39 up to Op.call 7 11 (coins_fill)
  v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 200)
  -- Apply SessionRecordPendingOwn wand (H11111=296, H1111=304, H111=312, H11=320, H1=5648, H=5632)
  ipm have h296' consuming [H11111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h304' consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h312' consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h320' consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have hsr32 consuming [h296', h304', h312', h320'] by
    (show (ptsToU64 (ab 0 + 296#64) .full prevCap ∗ ptsToU64 (ab 0 + 304#64) .full prevBuf ∗
           ptsToU64 (ab 0 + 312#64) .full prevLen ∗ ptsToU64 (ab 0 + 320#64) .full currWord0) ⊢
          (ptsToU64 (ab 0 + 296#64) .full prevCap ∗ ptsToU64 (ab 0 + 296#64 + 8#64) .full prevBuf ∗
           ptsToU64 (ab 0 + 296#64 + 16#64) .full prevLen ∗ ptsToU64 (ab 0 + 296#64 + 24#64) .full currWord0) by
      rw [ab_add (ab 0) (a := 296) (b := 8) (c := 304) rfl,
          ab_add (ab 0) (a := 296) (b := 16) (c := 312) rfl,
          ab_add (ab 0) (a := 296) (b := 24) (c := 320) rfl]; exact Entails.rfl)
  ipm have hsr consuming [hsrwand, hsr32] by sepImp_mp _ _
  -- Reclaim 5632..5664 zeros back to uninit 32 for coins_fill
  ipm update hu5632_a consuming [H] by u_reclaim_enc _ _ _
  ipm update hu5648_a consuming [H1] by u_reclaim_enc _ _ _
  ipm have hu5632_32 consuming [hu5632_a, hu5648_a] by u_merge_ab (ab 0) 5632 16 16 5648
  -- Call coins_fill(ab 0 + 5632, 32)
  have h5632_32 : (ab 0 + 5632#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  hs_exec 7, 11, 2, 1, (E.coinsFillOk dqTape (ab 0 + 5632#64) nextPtr 32 tape0),
    coinsFillUninitDropSpec, [hu5632_32, hcoins] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h5632_32⟩
    ipm frame
  ipm intro _cfRet; ipm intro [hraw32, hcoins1]
  -- Split raw32 into [b0] ++ mid30 ++ [b31] for in-place clamping
  obtain ⟨b0, mid30, b31, hmid30, hraw_eq, hclamp_eq⟩ := clampScalarBytes_split32 (coinsDraw_fst_length tape0 32)
  ipm have [hb0, hmid, hb31] consuming [hraw32] by
    Entails.of_eq (show ptsTo (ab 0 + 5632#64) .full (coinsDraw tape0 32).1 =
        (ptsToU8 (ab 0 + 5632#64) .full b0 ∗ ptsTo (ab 0 + 5633#64) .full mid30 ∗ ptsToU8 (ab 0 + 5663#64) .full b31) by
      rw [hraw_eq, split32_1_30_1 (ab 0 + 5632#64) b0 mid30 b31 hmid30,
          ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl,
          ab_add (ab 0) (a := 5632) (b := 31) (c := 5663) rfl])
  -- Step clamping ops (4 memory ops = 8 prog_steps_block batches) stopping right before w128 load at 5632
  v5_ipm_do (prog_steps_block 8)
  -- Recombine clamped [b0 &&& 0xf8] ++ mid30 ++ [(b31 &&& 0x7f) ||| 0x40] into two w128s at 5632 & 5648
  have hcl_len : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by
    rw [hclamp_eq]; simp [hmid30]
  ipm have hb0_u8 consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have hb31_u8 consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have hb0_cl consuming [hb0_u8] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 5632#64) .full) (clamp_lo_eq b0))
  ipm have hb31_cl consuming [hb31_u8] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 5663#64) .full) (clamp_hi_eq b31))
  ipm have [hc5632, hc5648] consuming [hb0_cl, hmid, hb31_cl] by
    Entails.of_eq (show (ptsToU8 (ab 0 + 5632#64) .full (b0 &&& 0xf8#8) ∗ ptsTo (ab 0 + 5633#64) .full mid30 ∗ ptsToU8 (ab 0 + 5663#64) .full ((b31 &&& 0x7f#8) ||| 0x40#8)) =
        (ptsToU128 (ab 0 + 5632#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗
         ptsToU128 (ab 0 + 5648#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) by
      rw [← ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl,
          ← ab_add (ab 0) (a := 5632) (b := 31) (c := 5663) rfl,
          ← split32_1_30_1 (ab 0 + 5632#64) (b0 &&& 0xf8#8) mid30 ((b31 &&& 0x7f#8) ||| 0x40#8) hmid30,
          ← hclamp_eq, split32_qpair (ab 0 + 5632#64) .full _ hcl_len,
          ab_add (ab 0) (a := 5632) (b := 16) (c := 5648) rfl])
  -- Step w128 loads from 5632, 5648 and stores to 4064, 4080 up to derive_pub (sym 8 cc 9)
  hs_step_ops
  -- Recombine 4064 + 4080 into ptsTo (ab 0 + 4064) .full (clampScalarBytes ...)
  ipm have h4064_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h4080_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hsk4064 consuming [h4064_u, h4080_u] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 4064#64) .full _ ∗ ptsToU128 (ab 0 + 4080#64) .full _) =
        ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
      rw [← ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl,
          ← split32_qpair (ab 0 + 4064#64) .full _ hcl_len])
  -- Call derive_pub(sret := ab 0 + 664, skPtr := ab 0 + 4064)
  have h664_32 : (ab 0 + 664#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have h4064_32 : (ab 0 + 4064#64).toNat + 32 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  hs_sret 8, 9, 1, (E.hproto.private_key_derive_pub_ok (ab 0 + 664#64) (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape0 32).1)),
    privateKeyDerivePubBytesSpec, [hu664_32, hsk4064] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, by bv_omega, hcl_len, h664_32, h4064_32⟩
    ipm frame
  ipm intro [hpub664, hsk4064']
  -- Split hsk4064' into two w128s for loads at 4064, 4080 → stores at 696, 712
  ipm have [h4064_lo, h4080_hi] consuming [hsk4064'] by
    Entails.of_eq (show ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape0 32).1) =
        (ptsToU128 (ab 0 + 4064#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗
         ptsToU128 (ab 0 + 4080#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) by
      rw [split32_qpair (ab 0 + 4064#64) .full _ hcl_len,
          ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl])
  hs_step_ops
  -- Reclaim 5632..5664 before x25519_drop (whose Op.call absorbs |==>!)
  ipm update hu5632_r consuming [hc5632] by u_reclaim16 _ _
  ipm update hu5648_r consuming [hc5648] by u_reclaim16 _ _
  ipm have hu5632_r32 consuming [hu5632_r, hu5648_r] by u_merge_ab (ab 0) 5632 16 16 5648
  -- Recombine 4064 + 4080 for x25519_drop (sym 9 cc 12)
  ipm have hsk4064_drop consuming [h4064_lo, h4080_hi] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 4064#64) .full _ ∗ ptsToU128 (ab 0 + 4080#64) .full _) =
        ptsTo (ab 0 + 4064#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
      rw [← ab_add (ab 0) (a := 4064) (b := 16) (c := 4080) rfl,
          ← split32_qpair (ab 0 + 4064#64) .full _ hcl_len])
  hs_exec 9, 12, 1, 0, (E.hproto.x25519_static_drop_ok (ab 0 + 4064#64) (clampScalarBytes (coinsDraw tape0 32).1)),
    x25519Drop32CallSpec, [hsk4064_drop] by
    ipm goal split left []; · ipm goal pure; exact ⟨by bv_omega, hcl_len, h4064_32⟩
    ipm frame
  ipm intro hu4064_32
  -- Fold KeyPairAt at ab 0 + 664
  ipm have h696_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h712_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have hpriv696 consuming [h696_u, h712_u] by
    Entails.of_eq (show (ptsToU128 (ab 0 + 696#64) .full _ ∗ ptsToU128 (ab 0 + 712#64) .full _) =
        ptsTo ((ab 0 + 664#64) + 32#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
      rw [← ab_add (ab 0) (a := 696) (b := 16) (c := 712) rfl,
          ← split32_qpair (ab 0 + 696#64) .full _ hcl_len,
          ← ab_add (ab 0) (a := 664) (b := 32) (c := 696) rfl])
  ipm have hkp664 consuming [hpub664, hpriv696] by
    fold_initKeyPairFromRaw32 (ab 0 + 664#64) (coinsDraw_fst_length tape0 32) (ab0_bound hab (by omega))
  -- Borrow idVt & bundlePtr from InitiateLocals, step tail loads + br 40
  ipm have [[hidVt, hbunP], hlocW] consuming [hloc] by locals_borrow_idvt_bundle (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  hs_step_ops
  ipm have hloc_rest consuming [hlocW, hidVt, hbunP] by sepImp_mp _ _
  -- Merge 1520..7312 back into ptsToUninit (ab 0 + 1520) 5792
  ipm have hm1 consuming [hu1520_a, hu4064_32] by u_merge_ab (ab 0) 1520 2544 32 4064
  ipm have hm2 consuming [hm1, hu4096_a] by u_merge_ab (ab 0) 1520 2576 1536 4096
  ipm have hm3 consuming [hm2, hu5632_r32] by u_merge_ab (ab 0) 1520 4112 32 5632
  ipm have hu1520_all consuming [hm3, hu5664] by u_merge_ab (ab 0) 1520 4144 1648 5664
  ipm have hcoins1' consuming [hcoins1] by
    Entails.of_eq (show CoinsState pl dqTape np1 (tape0.drop (min tape0.length 32)) = CoinsState pl dqTape np1 tape1 by
      rw [drop_min_length_eq])
  ipm goal apply hyp hcont
  ipm frame


private structure SplitIdKp (ab0 : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey) where
  a0 : BitVec 8
  a1 : BitVec 8
  a2 : BitVec 8
  a3 : BitVec 8
  a4 : BitVec 8
  a5 : BitVec 8
  a6 : BitVec 8
  ikTail25 : List (BitVec 8)
  skHead7 : List (BitVec 8)
  mid16 : List (BitVec 8)
  w55 : BitVec 64
  a63 : BitVec 8
  hl25 : ikTail25.length = 25
  hl7 : skHead7.length = 7
  hl16 : mid16.length = 16
  hjoinPub : (ptsTo (ab0 + 776#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
      ptsTo (ab0 + 783#64) .full (ikTail25 ++ skHead7)) ⊢
    PublicKeyAt (ab0 + 776#64) .full ourIk.publicKey ∗ ptsTo (ab0 + 808#64) .full skHead7
  hjoinPriv : (ptsTo (ab0 + 808#64) .full skHead7 ∗ ptsTo (ab0 + 815#64) .full mid16 ∗
      ptsToU64 (ab0 + 831#64) .full w55 ∗ ptsToU8 (ab0 + 839#64) .full a63) ⊢
    PrivateKeyAt (ab0 + 808#64) .full ourIdSk

private theorem prep_overlap_store_lo_hi (p : BitVec 64) (a0 a1 a2 a3 : BitVec 8) :
    (ptsTo p .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a0, a1, a2, a3] 0))) ∗
      ptsToUninit (p + 4#64) 3) ⊢
      |==> (ptsTo p .full [a0, a1, a2] ∗ ptsToUninit (p + 3#64) 4) := by
  ipm enter as [h0, hu]
  ipm have [h02, h3] consuming [h0] by
    Entails.of_eq (show ptsTo p .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a0, a1, a2, a3] 0))) =
        (ptsTo p .full [a0, a1, a2] ∗ ptsToU8 (p + 3#64) .full a3) by
      rw [show Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a0, a1, a2, a3] 0)) = [a0, a1, a2] ++ [a3] from
            AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a0, a1, a2, a3]) (off := 0) (by simp)]
      have hs := ptsTo_append (addr := p) (dq := .full) (bs1 := [a0, a1, a2]) (bs2 := [a3]) (by simp)
      rw [show BitVec.ofNat 64 ([a0, a1, a2] : List (BitVec 8)).length = 3#64 from rfl] at hs
      exact hs)
  ipm update hu3 consuming [h3] by u_reclaim1 (p + 3#64) a3
  ipm have hu34 consuming [hu3, hu] by
    Entails.of_eq (show (ptsToUninit (p + 3#64) 1 ∗ ptsToUninit (p + 4#64) 3) = ptsToUninit (p + 3#64) 4 by
      have hm := (ptsToUninit_add (addr := p + 3#64) (m := 1) (n := 3) (by omega)).symm
      rw [show (p + 3#64) + 1#64 = p + 4#64 by bv_omega] at hm
      exact hm)
  ipm update intro; ipm frame

private theorem prep_overlap_store_hi_lo (p : BitVec 64) (a3 a4 a5 a6 : BitVec 8) :
    (ptsToUninit p 3 ∗
      ptsTo (p + 3#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a3, a4, a5, a6] 0)))) ⊢
      |==> (ptsToUninit p 4 ∗ ptsTo (p + 4#64) .full [a4, a5, a6]) := by
  ipm enter as [hu, h3]
  ipm have [h3a, h46] consuming [h3] by
    Entails.of_eq (show ptsTo (p + 3#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a3, a4, a5, a6] 0))) =
        (ptsToU8 (p + 3#64) .full a3 ∗ ptsTo (p + 4#64) .full [a4, a5, a6]) by
      rw [show Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [a3, a4, a5, a6] 0)) = [a3] ++ [a4, a5, a6] from
            AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [a3, a4, a5, a6]) (off := 0) (by simp)]
      have hs := ptsTo_append (addr := p + 3#64) (dq := .full) (bs1 := [a3]) (bs2 := [a4, a5, a6]) (by simp)
      rw [show BitVec.ofNat 64 ([a3] : List (BitVec 8)).length = 1#64 from rfl,
          show (p + 3#64) + 1#64 = p + 4#64 by bv_omega] at hs
      exact hs)
  ipm update hu3 consuming [h3a] by u_reclaim1 (p + 3#64) a3
  ipm have hu04 consuming [hu, hu3] by u_merge (p := p) (m := 3) (n := 1) (k := 4) rfl rfl
  ipm update intro; ipm frame

private theorem hs_blk56_drop_noop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr futPtr a0 a1 tag a2 a3 a4 a5 : BitVec 64) :
    hsWpBlock pl ctx m pops sops ab retPost tailPost 57
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 a0, .int .w64 futPtr,
       .int .w64 a1, .int .w64 tag, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5,
       .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id)] ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 56
      [.int .w64 (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id),
       .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 a0, .int .w64 futPtr,
       .int .w64 a1, .int .w64 tag, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5,
       .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id)] := by
  ipm enter as [hcont]
  v5_ipm_do prog_enter; hs_step_ops
  hs_ind 3, 1, 1, E.hs.fut_drop_noop_ok, noopRetSpec, [] by ipm frame
  ipm intro _; ipm intro _
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  ipm goal apply hyp hcont

private theorem hs_blk57_dealloc16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {ab : AllocaId → BitVec 64}
    (retPost tailPost : List Val → SepProp)
    (sretPtr idPtr futPtr a0 a1 tag a2 a3 a4 a5 : BitVec 64) (pa2 sa2 : Nat)
    (Extra : SepProp) :
    (ptsToU64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id + 8#64) .discarded 16#64 ∗
      ptsToU64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id + 16#64) .discarded 8#64 ∗
      BoxedFuture16SelfOwn m.Block futPtr idPtr 1#8 ∗ m.Heap pa2 sa2 ∗ (|==> Extra) ∗
      ((Extra ∗ m.Heap pa2 sa2) -∗
        hsWpBlock pl ctx m pops sops ab retPost tailPost 59
          [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 a0, .int .w64 a1,
           .int .w64 tag, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 57
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 a0, .int .w64 futPtr,
       .int .w64 a1, .int .w64 tag, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5,
       .int .w64 (pl.atomAddr getIdentityKeyPairFutVtAtom.id)] := by
  ipm enter as [hv8, hv16, hbf16, hheap, hextra, hcont]
  -- b57 checks size == 0 (16 ≠ 0) → b58 (dealloc 16) → b59
  v5_ipm_do prog_enter; hs_step_ops
  v5_ipm_do prog_enter; hs_step_ops
  ipm update hextra' from hyp hextra
  ipm update [pure hbfP, hbfU, hbfBlk] consuming [hbf16] by reclaim_boxed16Self m.Block futPtr idPtr 1#8
  hs_exec 1, 4, 3, 0, (E.deallocOk futPtr 16 pa2 sa2), freeBlockNoRefundSpec, [hbfU, hbfBlk, hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hbfP.1⟩
    ipm frame
  ipm intro hheap3
  v5_ipm_do (dsimp only [wpOps]; prog_term)
  ipm goal apply hyp hcont
  ipm frame

/-- `b40..b60`: copies `bundle.signedPreKeyPublic` (`728..760`), `bundlePtr + 88` (`760`), and
`bundle.preKeyId` (`768`), calls `get_identity_key_pair` + `Future::poll` + future drop/dealloc,
then branches on `evalGetIdentityKeyPair`:
- `none` → `b60 → b169` (`hs_blk169_drop_sr`) → `retPost []`;
- `some (ourIk, ourIdSk)` → `b61`. -/
private theorem hs_blk40_idkp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqB dqOwn dqFs : Dfrac} {tree : FsTree} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa1 sa1 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hv_idkp : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (hpa1 : 140000 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
      KeyPairAt (ab 0 + 664#64) .full baseKp ∗
      ptsToUninit (ab 0 + 728#64) 768 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      ptsToUninit sretPtr 48 ∗
      DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜evalGetIdentityKeyPair tree.entries chIdOwn = none ∧
          pa1 - (140000 + sops.keyPollPhys) ≤ pa' ∧ sa1 - (32 + sops.keyPollSlots) ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap pa' sa') -∗ retPost []) ∗
      (∀ₛ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (sp : SplitIdKp (ab 0) ourIk ourIdSk) (pa2 sa2 : Nat),
        let bs48 := (sp.ikTail25 ++ sp.skHead7) ++ sp.mid16
        (⌜evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) ∧
          pa1 - (140000 + sops.keyPollPhys) ≤ pa2 ∧ sa1 - (32 + sops.keyPollSlots) ≤ sa2⌝ ∗
          ctx ∗
          ptsToUninit (ab 0) 120 ∗
          ptsToU64 (ab 0 + 120#64) .full (ab 0 + 664#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          KeyPairAt (ab 0 + 664#64) .full baseKp ∗
          ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
          ptsToU128 (ab 0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
          ptsToU64 (ab 0 + 760#64) .full (bundlePtr + 88#64) ∗
          OptPreKeyIdAt (ab 0 + 768#64) .full bundle.preKeyId ∗
          ptsToUninit (ab 0 + 776#64) 720 ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 344 ∗
          ptsToU64 (ab 0 + 1864#64) .full sp.w55 ∗
          ptsToU8 (ab 0 + 1872#64) .full sp.a63 ∗
          ptsToUninit (ab 0 + 1873#64) 7 ∗
          ptsTo (ab 0 + 1880#64) .full [sp.a0, sp.a1, sp.a2, sp.a3, sp.a4, sp.a5, sp.a6] ∗
          ptsToUninit (ab 0 + 1887#64) 5425 ∗
          ptsToUninit sretPtr 48 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap pa2 sa2) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 61
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
             .int .w64 (word64OfBytesLE bs48 0),
             .int .w64 (word64OfBytesLE (bs48.drop 40) 0),
             .int .w64 (word64OfBytesLE (bs48.drop 32) 0),
             .int .w64 (word64OfBytesLE (bs48.drop 16) 0),
             .int .w64 (word64OfBytesLE (bs48.drop 8) 0),
             .int .w64 (word64OfBytesLE (bs48.drop 24) 0)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 40
      [.int .w64 (pl.atomAddr identityStoreVtAtom.id), .int .w64 bundlePtr,
       .int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
       .int .w64 (ab 0 + 2224#64), .int .w64 (ab 0 + 664#64),
       .int .w64 (ab 0 + 128#64)] := by
  ipm enter as [hctx, hu0, hloc, hsr, hkp, hu728, hwaker, hu1520, hsret, hdir, hbun, hoa, hfs, hheap, herr, hok]
  -- Extract vtable slots from persistent ctx
  ipm have [hctx, [pure _hvtId, hslotId], hu0] consuming [hctx, hu0] by ctx_to_spatial (vt_slot_get_id_kp E.hctx)
  ipm have [hctx, [pure _hvtFut, hvt0, hvt8, hvt16, hvt24], hu0] consuming [hctx, hu0] by
    ctx_to_spatial (Entails.trans E.hs.vt_get_id_kp (by dsimp only [DynFutureVtableLoaded]; exact Entails.rfl))
  -- Borrow idPtr from InitiateLocals, spk + preKeyId from PreKeyBundleOwn
  ipm have [hidP, hlocW] consuming [hloc] by locals_borrow_idptr (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  ipm have [[hspk, hpkid], hbunW] consuming [hbun] by preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle
  dsimp only [PublicKeyAt] at *
  ipm have [pure hspkB, hspkBs] from hyp hspk
  ipm have [hspk0, hspk8, hspk16] consuming [hspkBs] by
    Entails.of_eq (show ptsTo (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic.bytes.toList =
        (ptsToU64 (bundlePtr + 24#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
         ptsToU64 ((bundlePtr + 24#64) + 8#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
         ptsToU128 (bundlePtr + 40#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) by
      rw [split32_u64_u64_u128 (bundlePtr + 24#64) dqB bundle.signedPreKeyPublic.bytes.toList bundle.signedPreKeyPublic.bytes.2,
          show (bundlePtr + 24#64) + 16#64 = bundlePtr + 40#64 by bv_omega])
  ipm have ⟨pure wPkid, hpkid64, hpkidSrcW, hpkidDstW⟩ consuming [hpkid] by
    optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) (ab 0 + 768#64) dqB bundle.preKeyId (ab0_bound hab (by omega))
  -- Split uninit 728..1496 into 728(8), 736(8), 744(16), 760(8), 768(8), 776(696), 1472(8), 1480(8), 1488(8)
  ipm have [hu728_8, hu736] consuming [hu728] by u_split_ab (ab 0) 728 8 760 736
  ipm have [hu736_8, hu744] consuming [hu736] by u_split_ab (ab 0) 736 8 752 744
  ipm have [hu744_16, hu760] consuming [hu744] by u_split_ab (ab 0) 744 16 736 760
  ipm have [hu760_8, hu768] consuming [hu760] by u_split_ab (ab 0) 760 8 728 768
  ipm have [hu768_8, hu776] consuming [hu768] by u_split_ab (ab 0) 768 8 720 776
  ipm have [hu776_696, hu1472] consuming [hu776] by u_split_ab (ab 0) 776 696 24 1472
  ipm have [hu1472_8, hu1480] consuming [hu1472] by u_split_ab (ab 0) 1472 8 16 1480
  ipm have [hu1480_8, hu1488_8] consuming [hu1480] by u_split_ab (ab 0) 1480 8 8 1488
  -- Step b40 up to Op.callInd 0 13 (get_identity_key_pair)
  v5_ipm_do (prog_enter; dsimp +zetaHave only)
  hs_step_ops
  -- H=768, H1=760, H11=744, H111=736, H1111=728
  ipm have h728_u consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h736_u consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h744_u consuming [H11] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h760_u consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h768_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h768_u' consuming [h768_u] by
    Entails.of_eq (congrArg (ptsToU64 (ab 0 + 768#64) .full) (by bv_omega : BitVec.truncate 64 (BitVec.zeroExtend 128 wPkid) = wPkid))
  -- Restore PreKeyBundleOwn and InitiateLocals
  ipm have hspk_rest consuming [hspk0, hspk8, hspk16] by
    (show (ptsToU64 (bundlePtr + 24#64) dqB _ ∗ ptsToU64 ((bundlePtr + 24#64) + 8#64) dqB _ ∗
           ptsToU128 (bundlePtr + 40#64) dqB _) ⊢ PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic by
      dsimp only [PublicKeyAt]; rw [pure_eq_emp hspkB, emp_sepConj,
        split32_u64_u64_u128 (bundlePtr + 24#64) dqB bundle.signedPreKeyPublic.bytes.toList bundle.signedPreKeyPublic.bytes.2,
        show (bundlePtr + 24#64) + 16#64 = bundlePtr + 40#64 by bv_omega]; exact Entails.rfl)
  ipm have hpkid_rest consuming [hpkidSrcW, hpkid64] by sepImp_mp _ _
  ipm have hbun_rest consuming [hbunW, hspk_rest, hpkid_rest] by sepImp_mp _ _
  ipm have hloc_rest consuming [hlocW, hidP] by sepImp_mp _ _
  ipm have hpkid_dst consuming [hpkidDstW, h768_u'] by sepImp_mp _ _
  -- Call get_identity_key_pair via callInd cc=13
  have hm16p : mallocPhysCost 16 ≤ pa1 := by
    have : mallocPhysCost 16 ≤ 140000 := by decide
    omega
  have hm16s : mallocSlotsCost 16 ≤ sa1 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  hs_ind 13, 1, 2, (E.hs.get_id_kp_ok idPtr pa1 sa1), getIdentityKeyPairSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, hm16p, hm16s⟩
    ipm frame
  ipm intro futPtr; ipm intro futVt; ipm intro [pure hfutVt, hfut16, hheap1]
  subst hfutVt
  -- Split uninit 1520..7312 around 5632..5704 (72B poll sret)
  ipm have [hu1520_a, hu5632] consuming [hu1520] by u_split_ab (ab 0) 1520 4112 1680 5632
  ipm have [hu5632_72, hu5704] consuming [hu5632] by u_split_ab (ab 0) 5632 72 1608 5704
  -- Step to Op.callInd 1 2 (poll)
  hs_step_ops
  -- H=1480 (futVt), H1=1472 (futPtr)
  ipm have h1472_u consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h1480_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  have h5632_al : (ab 0 + 5632#64).toNat % 8 = 0 := ab0_mod8 hab (by decide) (by decide)
  have h5632_72 : (ab 0 + 5632#64).toNat + 72 ≤ 2 ^ 64 := ab0_bound hab (by omega)
  have hp1_le : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by
    have : mallocPhysCost 16 ≤ 140000 := by decide
    omega
  have hs1_le : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  hs_ind_sret 2, 2, (E.hs.poll_get_id_kp_ok (ab 0 + 5632#64) futPtr idPtr dqOwn dqFs tree chIdOwn
      (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16)),
    getIdentityKeyPairPollSpec, [hu5632_72, hfut16, hdir, hoa, hfs, hheap1] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, h5632_al, h5632_72, hv_idkp, hp1_le, hs1_le⟩
    ipm frame
  ipm intro ⟨pure pa2, pure sa2, pure hpa2, hpoll, hfut16', hdir', hoa', hfs', hheap2⟩
  have hpa2_ge : pa1 - (140000 + sops.keyPollPhys) ≤ pa2 := by
    have : mallocPhysCost 16 ≤ 140000 := by decide
    omega
  have hsa2_ge : sa1 - (32 + sops.keyPollSlots) ≤ sa2 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  -- Split uninit 0..128 into 0..120 and 120..128 (b55 stores ab 0 + 5632 at ab 0 + 120)
  ipm have [hu0_120, hu120_8] consuming [hu0] by u_split (p := ab 0) (m := 120) (n := 8) rfl
  -- Split uninit 1520..5632 around 1864..1888
  ipm have [hu1520_344, hu1864] consuming [hu1520_a] by u_split_ab (ab 0) 1520 344 3768 1864
  ipm have [hu1864_8, hu1872] consuming [hu1864] by u_split_ab (ab 0) 1864 8 3760 1872
  ipm have [hu1872_1, hu1873] consuming [hu1872] by u_split_ab (ab 0) 1872 1 3759 1873
  ipm have [hu1873_7, hu1880] consuming [hu1873] by u_split_ab (ab 0) 1873 7 3752 1880
  ipm have [hu1880_7, hu1887] consuming [hu1880] by u_split_ab (ab 0) 1880 7 3745 1887
  -- Case split on evalGetIdentityKeyPair BEFORE consuming linear herr / hok
  cases hidkp : evalGetIdentityKeyPair tree.entries chIdOwn with
  | none =>
    ipm ctx clear [hok]
    dsimp only [PollReadyIdentityKeyPairResultOwn] at *
    ipm have ⟨pure pad7, pure tail16, pure hpP, htag, hpad7, hspe, htail16⟩ from hyp hpoll
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, hpad_eq⟩ := obtain_bytes7 hpP.2.1
    subst hpad_eq
    -- Step b40 tag load (1#8 ≠ 2#8 → b55)
    hs_step_ops
    -- Relocate SignalProtocolErrorAnyOwn from ab 0 + 5640 to sretPtr via relocHead_speAny!
    ipm have hpad7' consuming [hpad7] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full [p0, p1, p2, p3, p4, p5, p6]) (ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl))
    ipm have hspe' consuming [hspe] by
      Entails.of_eq (congrArg (fun p => SignalProtocolErrorAnyOwn m.Block p .full) (ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl))
    ipm have htail16' consuming [htail16] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full tail16) (ab_add (ab 0) (a := 5632) (b := 56) (c := 5688) rfl))
    ipm have ⟨pure w0, pure bs40, pure hw0P, hs0, hspe40, hspeW⟩ consuming [hspe'] by
      relocHead_speAny m.Block (ab 0 + 5640#64) sretPtr hsret48
    ipm have [hs1, hs2, hs3, hs4, hs5] consuming [hspe40] by
      Entails.of_eq (show ptsTo ((ab 0 + 5640#64) + 8#64) .full bs40 =
          (ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE bs40 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5680#64) .full (word64OfBytesLE (bs40.drop 32) 0)) by
        rw [ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            split_ptsTo_40_5x64 (ab 0 + 5648#64) hw0P.2,
            ab_add (ab 0) (a := 5648) (b := 8) (c := 5656) rfl,
            ab_add (ab 0) (a := 5648) (b := 16) (c := 5664) rfl,
            ab_add (ab 0) (a := 5648) (b := 24) (c := 5672) rfl,
            ab_add (ab 0) (a := 5648) (b := 32) (c := 5680) rfl])
    ipm have [ht8, ht9] consuming [htail16'] by
      Entails.of_eq (show ptsTo (ab 0 + 5688#64) .full tail16 =
          (ptsToU64 (ab 0 + 5688#64) .full (word64OfBytesLE tail16 0) ∗
           ptsTo (ab 0 + 5696#64) .full (tail16.drop 8)) by
        rw [split_ptsTo_word64_dq (ab 0 + 5688#64) .full (n := 8) hpP.2.2,
            ab_add (ab 0) (a := 5688) (b := 8) (c := 5696) rfl])
    rcases ht9_eq : tail16.drop 8 with _ | ⟨t8, t9_rest⟩
    · exfalso; simpa [hpP.2.2] using congrArg List.length ht9_eq
    have ht9_len : t9_rest.length = 7 := by
      have := congrArg List.length ht9_eq; simp [hpP.2.2] at this; omega
    ipm have [ht8b, ht9b] consuming [ht9] by
      Entails.of_eq (show ptsTo (ab 0 + 5696#64) .full (t8 :: t9_rest) =
          (ptsToU8 (ab 0 + 5696#64) .full t8 ∗ ptsTo (ab 0 + 5697#64) .full t9_rest) by
        have h1 := ptsTo_append (addr := ab 0 + 5696#64) (dq := .full) (bs1 := [t8]) (bs2 := t9_rest) (by simp [ht9_len])
        rw [show BitVec.ofNat 64 ([t8] : List (BitVec 8)).length = 1#64 from rfl,
            ab_add (ab 0) (a := 5696) (b := 1) (c := 5697) rfl] at h1
        exact h1)
    -- Step b55: 4 mem ops (load 5636, load 1480, store 120, load 5640)
    ipm have [hp_02, hp_36] consuming [hpad7'] by
      Entails.of_eq (show ptsTo (ab 0 + 5633#64) .full [p0, p1, p2, p3, p4, p5, p6] =
          (ptsTo (ab 0 + 5633#64) .full [p0, p1, p2] ∗
           ptsToU32 (ab 0 + 5636#64) .full (word32OfBytesLE [p3, p4, p5, p6] 0)) by
        rw [split_bytes7_3_4 (ab 0 + 5633#64) p0 p1 p2 p3 p4 p5 p6,
            ab_add (ab 0) (a := 5633) (b := 3) (c := 5636) rfl])
    v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 8)
    ipm have h120_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    -- Re-split pad7 as 4 + 3 to load 5633 (w32)
    ipm have [hp_03, hp_46] consuming [hp_02, hp_36] by
      Entails.of_eq (show (ptsTo (ab 0 + 5633#64) .full [p0, p1, p2] ∗
            ptsToU32 (ab 0 + 5636#64) .full (word32OfBytesLE [p3, p4, p5, p6] 0)) = _ by
        rw [← ab_add (ab 0) (a := 5633) (b := 3) (c := 5636) rfl,
            ← split_bytes7_3_4 (ab 0 + 5633#64) p0 p1 p2 p3 p4 p5 p6,
            split_bytes7_4_3 (ab 0 + 5633#64) p0 p1 p2 p3 p4 p5 p6,
            ab_add (ab 0) (a := 5633) (b := 4) (c := 5637) rfl])
    -- Split hu1880_7 into 4 + 3 for store at 1880 (8 mem ops = 16 batches)
    ipm have [hu1880_4, hu1884_3] consuming [hu1880_7] by u_split_ab (ab 0) 1880 4 3 1884
    v5_ipm_do (prog_steps_block 16; repeat prog_pure)
    -- Prepare overlapping store at 1883 (absorbed by Op.store .w32 at 1883!)
    ipm update [h1880_3, hu1883_4] consuming [H, hu1884_3] by
      (by
        have h := prep_overlap_store_lo_hi (ab 0 + 1880#64) p0 p1 p2 p3
        rw [ab_add (ab 0) (a := 1880) (b := 4) (c := 1884) rfl,
            ab_add (ab 0) (a := 1880) (b := 3) (c := 1883) rfl] at h
        exact h)
    -- Step rest of b55 through condBr!
    hs_step_ops
    -- H=1864, H1=1872, H11=1883
    ipm have h1864_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have h1872_u consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have h1883_u consuming [H11] by Entails.of_eq (enc32_to_u32 _ _)
    -- Dispatch b55's condBr (dropFn == 0 → b57 | else → b56 noop → b57) → b59!
    have hpost_b59 :
        m.Heap pa2 sa2 ⊢
        ((ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 664#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          KeyPairAt (ab 0 + 664#64) .full baseKp ∗
          ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
          ptsToU128 (ab 0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
          ptsToU64 (ab 0 + 760#64) .full (bundlePtr + 88#64) ∗
          OptPreKeyIdAt (ab 0 + 768#64) .full bundle.preKeyId ∗
          ptsToUninit (ab 0 + 776#64) 696 ∗ ptsToU64 (ab 0 + 1472#64) .full futPtr ∗
          ptsToU64 (ab 0 + 1480#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (ab 0 + 1488#64) 8 ∗
          InitiateWakerSlots pl (ab 0) ∗ ptsToUninit (ab 0 + 1520#64) 344 ∗
          ptsToU64 (ab 0 + 1864#64) .full (word64OfBytesLE tail16 0) ∗
          ptsToU8 (ab 0 + 1872#64) .full t8 ∗ ptsToUninit (ab 0 + 1873#64) 7 ∗
          ptsTo (ab 0 + 1880#64) .full [p0, p1, p2] ∗
          ptsToU32 (ab 0 + 1883#64) .full (word32OfBytesLE [p3, p4, p5, p6] 0) ∗
          ptsToUninit (ab 0 + 1887#64) 3745 ∗
          ptsToU8 (ab 0 + 5632#64) .full 1#8 ∗ ptsToU32 (ab 0 + 5633#64) .full (word32OfBytesLE [p0, p1, p2, p3] 0) ∗
          ptsTo (ab 0 + 5637#64) .full [p4, p5, p6] ∗
          ptsToU64 (ab 0 + 5640#64) .full w0 ∗
          ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE bs40 0) ∗
          ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs40.drop 8) 0) ∗
          ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs40.drop 16) 0) ∗
          ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs40.drop 24) 0) ∗
          ptsToU64 (ab 0 + 5680#64) .full (word64OfBytesLE (bs40.drop 32) 0) ∗
          ptsToU64 (ab 0 + 5688#64) .full (word64OfBytesLE tail16 0) ∗
          ptsToU8 (ab 0 + 5696#64) .full t8 ∗ ptsTo (ab 0 + 5697#64) .full t9_rest ∗
          ptsToUninit (ab 0 + 5704#64) 1608 ∗
          ptsToUninit sretPtr 48 ∗
          ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
            SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          (∀ₛ (pa' sa' : Nat),
            (⌜True ∧
              pa1 - (140000 + sops.keyPollPhys) ≤ pa' ∧ sa1 - (32 + sops.keyPollSlots) ≤ sa'⌝ ∗
              ctx ∗ ptsToUninit (ab 0) 7312 ∗ PollReadyUnitResultOwn m.Block sretPtr false ∗
              DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa' sa') -∗ retPost [])) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 59
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 w0,
             .int .w64 (word64OfBytesLE (bs40.drop 32) 0), .int .w64 1#64,
             .int .w64 (word64OfBytesLE (bs40.drop 24) 0), .int .w64 (word64OfBytesLE (bs40.drop 8) 0),
             .int .w64 (word64OfBytesLE bs40 0), .int .w64 (word64OfBytesLE (bs40.drop 16) 0)]) := by
      ipm enter as [hheapa]
      ipm intro [hctxa, hu0a, h120a, hloca, hsra, hkpa, h728a, h736a, h744a, h760a, hpkida, hu776a,
        hf1472, hf1480, hu1488a, hwakera, hu1520a, h1864a, h1872a, hu1873a, h1880a, h1883a, hu1887a,
        h5632, h5633, h5637, h5640, h5648, h5656, h5664, h5672, h5680, h5688, h5696, h5697, hu5704a,
        hsreta, hspeWa, hdira, hbuna, hoaa, hfsa, herra]
      -- b59 (tag=1 → b60 → b169)
      v5_ipm_do prog_enter
      hs_step_ops
      v5_ipm_do prog_enter
      hs_step_ops
      ipm goal apply by hs_blk169_drop_sr E retPost tailPost sretPtr
        w0 (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 8) 0)
        (word64OfBytesLE (bs40.drop 16) 0) (word64OfBytesLE (bs40.drop 24) 0) (word64OfBytesLE (bs40.drop 32) 0)
        hw0P.1.2 prev curr pa2 sa2
      ipm frame
      ipm intro [hsrU, hsret0, hsret8, hheap4]
      ipm have hsret8' consuming [hsret8] by
        Entails.of_eq (congrArg (ptsTo (sretPtr + 8#64) .full) (pack_leBytes64_5 hw0P.2))
      ipm have hsret48_ok consuming [hspeWa, hsret0, hsret8'] by sepImp_mp _ _
      ipm have hpoll_err consuming [hsret48_ok] by
        (show SignalProtocolErrorAnyOwn m.Block sretPtr .full ⊢ PollReadyUnitResultOwn m.Block sretPtr false by
          dsimp only [PollReadyUnitResultOwn]; exact Entails.rfl)
      ipm update u120 consuming [h120a] by u_reclaim8 _ _
      ipm have u0_128 consuming [hu0a, u120] by u_merge (p := ab 0) (m := 120) (n := 8) (k := 128) rfl rfl
      ipm update ukp consuming [hkpa] by reclaim_keyPair _ _
      ipm update u728 consuming [h728a] by u_reclaim8 _ _
      ipm update u736 consuming [h736a] by u_reclaim8 _ _
      ipm update u744 consuming [h744a] by u_reclaim16 _ _
      ipm update u760 consuming [h760a] by u_reclaim8 _ _
      ipm update u768 consuming [hpkida] by reclaim_optPreKeyId _ _
      ipm update u1472 consuming [hf1472] by u_reclaim8 _ _
      ipm update u1480 consuming [hf1480] by u_reclaim8 _ _
      ipm have u664_1 consuming [ukp, u728] by u_merge_ab (ab 0) 664 64 8 728
      ipm have u664_2 consuming [u664_1, u736] by u_merge_ab (ab 0) 664 72 8 736
      ipm have u664_3 consuming [u664_2, u744] by u_merge_ab (ab 0) 664 80 16 744
      ipm have u664_4 consuming [u664_3, u760] by u_merge_ab (ab 0) 664 96 8 760
      ipm have u664_5 consuming [u664_4, u768] by u_merge_ab (ab 0) 664 104 8 768
      ipm have u664_6 consuming [u664_5, hu776a] by u_merge_ab (ab 0) 664 112 696 776
      ipm have u664_7 consuming [u664_6, u1472] by u_merge_ab (ab 0) 664 808 8 1472
      ipm have u664_8 consuming [u664_7, u1480] by u_merge_ab (ab 0) 664 816 8 1480
      ipm have u664_all consuming [u664_8, hu1488a] by u_merge_ab (ab 0) 664 824 8 1488
      ipm update u1864 consuming [h1864a] by u_reclaim8 _ _
      ipm update u1872 consuming [h1872a] by u_reclaim1 _ _
      ipm update u1880 consuming [h1880a] by ptsTo_reclaim_len (bs := [p0, p1, p2]) 3 rfl
      ipm update u1883 consuming [h1883a] by u_reclaim4 _ _
      ipm update u5632 consuming [h5632] by u_reclaim1 _ _
      ipm update u5633 consuming [h5633] by u_reclaim4 _ _
      ipm update u5637 consuming [h5637] by ptsTo_reclaim_len (bs := [p4, p5, p6]) 3 rfl
      ipm update u5640 consuming [h5640] by u_reclaim8 _ _
      ipm update u5648 consuming [h5648] by u_reclaim8 _ _
      ipm update u5656 consuming [h5656] by u_reclaim8 _ _
      ipm update u5664 consuming [h5664] by u_reclaim8 _ _
      ipm update u5672 consuming [h5672] by u_reclaim8 _ _
      ipm update u5680 consuming [h5680] by u_reclaim8 _ _
      ipm update u5688 consuming [h5688] by u_reclaim8 _ _
      ipm update u5696 consuming [h5696] by u_reclaim1 _ _
      ipm update u5697 consuming [h5697] by ptsTo_reclaim_len (bs := t9_rest) 7 ht9_len
      ipm have u1520_1 consuming [hu1520a, u1864] by u_merge_ab (ab 0) 1520 344 8 1864
      ipm have u1520_2 consuming [u1520_1, u1872] by u_merge_ab (ab 0) 1520 352 1 1872
      ipm have u1520_3 consuming [u1520_2, hu1873a] by u_merge_ab (ab 0) 1520 353 7 1873
      ipm have u1520_4 consuming [u1520_3, u1880] by u_merge_ab (ab 0) 1520 360 3 1880
      ipm have u1520_5 consuming [u1520_4, u1883] by u_merge_ab (ab 0) 1520 363 4 1883
      ipm have u1520_6 consuming [u1520_5, hu1887a] by u_merge_ab (ab 0) 1520 367 3745 1887
      ipm have u1520_7 consuming [u1520_6, u5632] by u_merge_ab (ab 0) 1520 4112 1 5632
      ipm have u1520_8 consuming [u1520_7, u5633] by u_merge_ab (ab 0) 1520 4113 4 5633
      ipm have u1520_9 consuming [u1520_8, u5637] by u_merge_ab (ab 0) 1520 4117 3 5637
      ipm have u1520_10 consuming [u1520_9, u5640] by u_merge_ab (ab 0) 1520 4120 8 5640
      ipm have u1520_11 consuming [u1520_10, u5648] by u_merge_ab (ab 0) 1520 4128 8 5648
      ipm have u1520_12 consuming [u1520_11, u5656] by u_merge_ab (ab 0) 1520 4136 8 5656
      ipm have u1520_13 consuming [u1520_12, u5664] by u_merge_ab (ab 0) 1520 4144 8 5664
      ipm have u1520_14 consuming [u1520_13, u5672] by u_merge_ab (ab 0) 1520 4152 8 5672
      ipm have u1520_15 consuming [u1520_14, u5680] by u_merge_ab (ab 0) 1520 4160 8 5680
      ipm have u1520_16 consuming [u1520_15, u5688] by u_merge_ab (ab 0) 1520 4168 8 5688
      ipm have u1520_17 consuming [u1520_16, u5696] by u_merge_ab (ab 0) 1520 4176 1 5696
      ipm have u1520_18 consuming [u1520_17, u5697] by u_merge_ab (ab 0) 1520 4177 7 5697
      ipm have u1520_all consuming [u1520_18, hu5704a] by u_merge_ab (ab 0) 1520 4184 1608 5704
      ipm update u7312 consuming [u0_128, hloca, hsrU, u664_all, hwakera, u1520_all] by
        reclaim_alloca_from_stage1 pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
      ipm have herr' consuming [herra] by sepForall2_elim pa2 sa2
      ipm goal apply hyp herr'
      ipm goal split left []; · ipm goal pure; exact ⟨trivial, hpa2_ge, hsa2_ge⟩
      ipm goal split left [hctxa]; · ipm frame
      ipm frame
    ipm have hbupd_emp by (show emp ⊢ |==> emp from AtomSep.bupd_intro emp)
    by_cases hdrop0 : pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rw [show (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = true by simp [hdrop0]]
      simp only [↓reduceIte]
      ipm goal apply by hs_blk57_dealloc16 E retPost tailPost sretPtr idPtr futPtr
        w0 (word64OfBytesLE (bs40.drop 32) 0) 1#64 (word64OfBytesLE (bs40.drop 24) 0)
        (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 16) 0) pa2 sa2 emp
      ipm goal split left [hvt8]; · ipm frame
      ipm goal split left [hvt16]; · ipm frame
      ipm frame
      ipm intro [_hemp, hheap']
      ipm have hw consuming [hheap'] by hpost_b59
      ipm goal apply hyp hw
      ipm goal split left [hctx]; · ipm frame
      ipm frame
    · rw [show (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hdrop0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipm goal apply by hs_blk56_drop_noop E retPost tailPost sretPtr futPtr
        w0 (word64OfBytesLE (bs40.drop 32) 0) 1#64 (word64OfBytesLE (bs40.drop 24) 0)
        (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 16) 0)
      ipm goal apply by hs_blk57_dealloc16 E retPost tailPost sretPtr idPtr futPtr
        w0 (word64OfBytesLE (bs40.drop 32) 0) 1#64 (word64OfBytesLE (bs40.drop 24) 0)
        (word64OfBytesLE (bs40.drop 8) 0) (word64OfBytesLE bs40 0) (word64OfBytesLE (bs40.drop 16) 0) pa2 sa2 emp
      ipm goal split left [hvt8]; · ipm frame
      ipm goal split left [hvt16]; · ipm frame
      ipm frame
      ipm intro [_hemp, hheap']
      ipm have hw consuming [hheap'] by hpost_b59
      ipm goal apply hyp hw
      ipm goal split left [hctx]; · ipm frame
      ipm frame
  | some p =>
    rcases p with ⟨ourIk, ourIdSk⟩
    ipm ctx clear [herr]
    dsimp only [PollReadyIdentityKeyPairResultOwn] at *
    ipm have ⟨pure pad7, pure hpP, htag, hidkpAt, hpad7⟩ from hyp hpoll
    ipm have hpad7' consuming [hpad7] by
      Entails.of_eq (congrArg (fun p => ptsTo p .full pad7) (ab_add (ab 0) (a := 5632) (b := 65) (c := 5697) rfl))
    -- Step b40 tag load (0#8 ≠ 2#8 → b55)
    hs_step_ops
    -- Split 0#8 + IdentityKeyPairAt (5633..5697) using split_idKp_poll_some
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63,
      hl25, hl7, hl16, hsplitSret, hjoinPub, hjoinPriv⟩ :=
      split_idKp_poll_some (ab 0 + 5632#64) (ab 0 + 776#64) ourIk ourIdSk (ab0_bound hab (by omega))
    let sp : SplitIdKp (ab 0) ourIk ourIdSk :=
      ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16,
       by simpa only [ab_add (ab 0) (a := 776) (b := 7) (c := 783) rfl,
                      ab_add (ab 0) (a := 776) (b := 32) (c := 808) rfl] using hjoinPub,
       by simpa only [ab_add (ab 0) (a := 776) (b := 32) (c := 808) rfl,
                      ab_add (ab 0) (a := 776) (b := 39) (c := 815) rfl,
                      ab_add (ab 0) (a := 776) (b := 55) (c := 831) rfl,
                      ab_add (ab 0) (a := 776) (b := 63) (c := 839) rfl] using hjoinPriv⟩
    ipm have [h8, h48, hw55, ha63] consuming [htag, hidkpAt] by
      (Entails.trans hsplitSret (by
        rw [ab_add (ab 0) (a := 5632) (b := 8) (c := 5640) rfl,
            ab_add (ab 0) (a := 5632) (b := 0x38) (c := 5688) rfl,
            ab_add (ab 0) (a := 5632) (b := 0x40) (c := 5696) rfl]; exact Entails.rfl))
    ipm have [ht0, ha06] consuming [h8] by
      Entails.of_eq (show ptsTo (ab 0 + 5632#64) .full [0#8, a0, a1, a2, a3, a4, a5, a6] = _ by
        rw [split_bytes8_1_7 (ab 0 + 5632#64) 0#8 a0 a1 a2 a3 a4 a5 a6,
            ab_add (ab 0) (a := 5632) (b := 1) (c := 5633) rfl])
    ipm have [ha02, ha36] consuming [ha06] by
      Entails.of_eq (show ptsTo (ab 0 + 5633#64) .full [a0, a1, a2, a3, a4, a5, a6] = _ by
        rw [split_bytes7_3_4 (ab 0 + 5633#64) a0 a1 a2 a3 a4 a5 a6,
            ab_add (ab 0) (a := 5633) (b := 3) (c := 5636) rfl])
    let bs48 := (ikTail25 ++ skHead7) ++ mid16
    have hbs48_len : bs48.length = 48 := by simp [bs48, hl25, hl7, hl16]
    ipm have [h48_0, h48_1, h48_2, h48_3, h48_4, h48_5] consuming [h48] by
      Entails.of_eq (show ptsTo (ab 0 + 5640#64) .full bs48 =
          (ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs48 0) ∗
           ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
           ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
           ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗
           ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗
           ptsToU64 (ab 0 + 5680#64) .full (word64OfBytesLE (bs48.drop 40) 0)) by
        rw [split_ptsTo_48_6x64 (ab 0 + 5640#64) hbs48_len,
            ab_add (ab 0) (a := 5640) (b := 8) (c := 5648) rfl,
            ab_add (ab 0) (a := 5640) (b := 16) (c := 5656) rfl,
            ab_add (ab 0) (a := 5640) (b := 24) (c := 5664) rfl,
            ab_add (ab 0) (a := 5640) (b := 32) (c := 5672) rfl,
            ab_add (ab 0) (a := 5640) (b := 40) (c := 5680) rfl])
    -- Step b55: 4 mem ops (load 5636, load 1480, store 120, load 5640)
    v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 8)
    ipm have h120_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    -- Re-split ha06 as 4 + 3 for 5633 load
    ipm have [ha03, ha46] consuming [ha02, ha36] by
      Entails.of_eq (show (ptsTo (ab 0 + 5633#64) .full [a0, a1, a2] ∗
            ptsToU32 (ab 0 + 5636#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0)) = _ by
        rw [← ab_add (ab 0) (a := 5633) (b := 3) (c := 5636) rfl,
            ← split_bytes7_3_4 (ab 0 + 5633#64) a0 a1 a2 a3 a4 a5 a6,
            split_bytes7_4_3 (ab 0 + 5633#64) a0 a1 a2 a3 a4 a5 a6,
            ab_add (ab 0) (a := 5633) (b := 4) (c := 5637) rfl])
    -- Split hu1880_7 into 4 + 3 for store at 1880 (8 mem ops = 16 batches)
    ipm have [hu1880_4, hu1884_3] consuming [hu1880_7] by u_split_ab (ab 0) 1880 4 3 1884
    v5_ipm_do (prog_steps_block 16; repeat prog_pure)
    ipm update [h1880_3, hu1883_4] consuming [H, hu1884_3] by
      (by
        have h := prep_overlap_store_lo_hi (ab 0 + 1880#64) a0 a1 a2 a3
        rw [ab_add (ab 0) (a := 1880) (b := 4) (c := 1884) rfl,
            ab_add (ab 0) (a := 1880) (b := 3) (c := 1883) rfl] at h
        exact h)
    -- Step rest of b55 through condBr!
    hs_step_ops
    ipm have h1864_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have h1872_u consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have h1883_u consuming [H11] by Entails.of_eq (enc32_to_u32 _ _)
    ipm have h1880_7 consuming [h1880_3, h1883_u] by
      (by
        have h := fold_bytes7_overlap (ab 0 + 1880#64) a0 a1 a2 a3 a4 a5 a6
        rw [ab_add (ab 0) (a := 1880) (b := 3) (c := 1883) rfl] at h
        exact h)
    -- Reclaim 1472..1488 & 5632..5704 under |==> (absorbed by hs_blk57_dealloc16's dealloc call!)
    have hrecl_some :
        (ptsToUninit (ab 0 + 776#64) 696 ∗ ptsToU64 (ab 0 + 1472#64) .full futPtr ∗
          ptsToU64 (ab 0 + 1480#64) .full (pl.atomAddr getIdentityKeyPairFutVtAtom.id) ∗
          ptsToUninit (ab 0 + 1488#64) 8 ∗
          ptsToUninit (ab 0 + 1887#64) 3745 ∗
          ptsToU8 (ab 0 + 5632#64) .full 0#8 ∗ ptsToU32 (ab 0 + 5633#64) .full (word32OfBytesLE [a0, a1, a2, a3] 0) ∗
          ptsTo (ab 0 + 5637#64) .full [a4, a5, a6] ∗
          ptsToU64 (ab 0 + 5640#64) .full (word64OfBytesLE bs48 0) ∗
          ptsToU64 (ab 0 + 5648#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
          ptsToU64 (ab 0 + 5656#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU64 (ab 0 + 5664#64) .full (word64OfBytesLE (bs48.drop 24) 0) ∗
          ptsToU64 (ab 0 + 5672#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗
          ptsToU64 (ab 0 + 5680#64) .full (word64OfBytesLE (bs48.drop 40) 0) ∗
          ptsToU64 (ab 0 + 5688#64) .full w55 ∗ ptsToU8 (ab 0 + 5696#64) .full a63 ∗
          ptsTo (ab 0 + 5697#64) .full pad7 ∗ ptsToUninit (ab 0 + 5704#64) 1608) ⊢
        |==> (ptsToUninit (ab 0 + 776#64) 720 ∗ ptsToUninit (ab 0 + 1887#64) 5425) := by
      ipm enter as [hu776a, hf1472, hf1480, hu1488a, hu1887a,
        h5632, h5633, h5637, h5640, h5648, h5656, h5664, h5672, h5680, h5688, h5696, h5697, hu5704a]
      ipm update u1472 consuming [hf1472] by u_reclaim8 _ _
      ipm update u1480 consuming [hf1480] by u_reclaim8 _ _
      ipm have u776_1 consuming [hu776a, u1472] by u_merge_ab (ab 0) 776 696 8 1472
      ipm have u776_2 consuming [u776_1, u1480] by u_merge_ab (ab 0) 776 704 8 1480
      ipm have u776_all consuming [u776_2, hu1488a] by u_merge_ab (ab 0) 776 712 8 1488
      ipm update u5632 consuming [h5632] by u_reclaim1 _ _
      ipm update u5633 consuming [h5633] by u_reclaim4 _ _
      ipm update u5637 consuming [h5637] by ptsTo_reclaim_len (bs := [a4, a5, a6]) 3 rfl
      ipm update u5640 consuming [h5640] by u_reclaim8 _ _
      ipm update u5648 consuming [h5648] by u_reclaim8 _ _
      ipm update u5656 consuming [h5656] by u_reclaim8 _ _
      ipm update u5664 consuming [h5664] by u_reclaim8 _ _
      ipm update u5672 consuming [h5672] by u_reclaim8 _ _
      ipm update u5680 consuming [h5680] by u_reclaim8 _ _
      ipm update u5688 consuming [h5688] by u_reclaim8 _ _
      ipm update u5696 consuming [h5696] by u_reclaim1 _ _
      ipm update u5697 consuming [h5697] by ptsTo_reclaim_len (bs := pad7) 7 hpP.2
      ipm have m1 consuming [hu1887a, u5632] by u_merge_ab (ab 0) 1887 3745 1 5632
      ipm have m2 consuming [m1, u5633] by u_merge_ab (ab 0) 1887 3746 4 5633
      ipm have m3 consuming [m2, u5637] by u_merge_ab (ab 0) 1887 3750 3 5637
      ipm have m4 consuming [m3, u5640] by u_merge_ab (ab 0) 1887 3753 8 5640
      ipm have m5 consuming [m4, u5648] by u_merge_ab (ab 0) 1887 3761 8 5648
      ipm have m6 consuming [m5, u5656] by u_merge_ab (ab 0) 1887 3769 8 5656
      ipm have m7 consuming [m6, u5664] by u_merge_ab (ab 0) 1887 3777 8 5664
      ipm have m8 consuming [m7, u5672] by u_merge_ab (ab 0) 1887 3785 8 5672
      ipm have m9 consuming [m8, u5680] by u_merge_ab (ab 0) 1887 3793 8 5680
      ipm have m10 consuming [m9, u5688] by u_merge_ab (ab 0) 1887 3801 8 5688
      ipm have m11 consuming [m10, u5696] by u_merge_ab (ab 0) 1887 3809 1 5696
      ipm have m12 consuming [m11, u5697] by u_merge_ab (ab 0) 1887 3810 7 5697
      ipm have hu1887_all consuming [m12, hu5704a] by u_merge_ab (ab 0) 1887 3817 1608 5704
      ipm update intro; ipm frame
    ipm have hbupd_some consuming [hu776_696, h1472_u, h1480_u, hu1488_8, hu1887,
        ht0, ha03, ha46, h48_0, h48_1, h48_2, h48_3, h48_4, h48_5, hw55, ha63, hpad7', hu5704] by hrecl_some
    -- Post-b59 handler (b59 tag=0 → b61, ZERO ElimBupd needed!)
    have hpost_b59 :
        ((ptsToUninit (ab 0 + 776#64) 720 ∗ ptsToUninit (ab 0 + 1887#64) 5425) ∗ m.Heap pa2 sa2) ⊢
        ((ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 664#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          KeyPairAt (ab 0 + 664#64) .full baseKp ∗
          ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
          ptsToU128 (ab 0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
          ptsToU64 (ab 0 + 760#64) .full (bundlePtr + 88#64) ∗
          OptPreKeyIdAt (ab 0 + 768#64) .full bundle.preKeyId ∗
          InitiateWakerSlots pl (ab 0) ∗ ptsToUninit (ab 0 + 1520#64) 344 ∗
          ptsToU64 (ab 0 + 1864#64) .full w55 ∗ ptsToU8 (ab 0 + 1872#64) .full a63 ∗
          ptsToUninit (ab 0 + 1873#64) 7 ∗ ptsTo (ab 0 + 1880#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
          ptsToUninit sretPtr 48 ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
          (∀ₛ (ourIk' : IdentityKey) (ourIdSk' : PrivateKey) (sp' : SplitIdKp (ab 0) ourIk' ourIdSk') (pa2' sa2' : Nat),
            let bs48' := (sp'.ikTail25 ++ sp'.skHead7) ++ sp'.mid16
            (⌜some (ourIk, ourIdSk) = some (ourIk', ourIdSk') ∧
              pa1 - (140000 + sops.keyPollPhys) ≤ pa2' ∧ sa1 - (32 + sops.keyPollSlots) ≤ sa2'⌝ ∗
              ctx ∗ ptsToUninit (ab 0) 120 ∗ ptsToU64 (ab 0 + 120#64) .full (ab 0 + 664#64) ∗
              InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
              SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
              KeyPairAt (ab 0 + 664#64) .full baseKp ∗
              ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
              ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
              ptsToU128 (ab 0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
              ptsToU64 (ab 0 + 760#64) .full (bundlePtr + 88#64) ∗
              OptPreKeyIdAt (ab 0 + 768#64) .full bundle.preKeyId ∗
              ptsToUninit (ab 0 + 776#64) 720 ∗ InitiateWakerSlots pl (ab 0) ∗
              ptsToUninit (ab 0 + 1520#64) 344 ∗ ptsToU64 (ab 0 + 1864#64) .full sp'.w55 ∗
              ptsToU8 (ab 0 + 1872#64) .full sp'.a63 ∗ ptsToUninit (ab 0 + 1873#64) 7 ∗
              ptsTo (ab 0 + 1880#64) .full [sp'.a0, sp'.a1, sp'.a2, sp'.a3, sp'.a4, sp'.a5, sp'.a6] ∗
              ptsToUninit (ab 0 + 1887#64) 5425 ∗ ptsToUninit sretPtr 48 ∗
              DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa2' sa2') -∗
              hsWpBlock pl ctx m pops sops ab retPost tailPost 61
                [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
                 .int .w64 (word64OfBytesLE bs48' 0), .int .w64 (word64OfBytesLE (bs48'.drop 40) 0),
                 .int .w64 (word64OfBytesLE (bs48'.drop 32) 0), .int .w64 (word64OfBytesLE (bs48'.drop 16) 0),
                 .int .w64 (word64OfBytesLE (bs48'.drop 8) 0), .int .w64 (word64OfBytesLE (bs48'.drop 24) 0)])) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 59
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 (word64OfBytesLE bs48 0),
             .int .w64 (word64OfBytesLE (bs48.drop 40) 0), .int .w64 0#64,
             .int .w64 (word64OfBytesLE (bs48.drop 32) 0), .int .w64 (word64OfBytesLE (bs48.drop 16) 0),
             .int .w64 (word64OfBytesLE (bs48.drop 8) 0), .int .w64 (word64OfBytesLE (bs48.drop 24) 0)]) := by
      ipm enter as [[hu776_all, hu1887_all], hheapa]
      ipm intro [hctxa, hu0a, h120a, hloca, hsra, hkpa, h728a, h736a, h744a, h760a,
        hpkida, hwakera, hu1520a, h1864a, h1872a, hu1873a, h1880a,
        hsreta, hdira, hbuna, hoaa, hfsa, hoka]
      v5_ipm_do (prog_enter; dsimp +zetaHave only)
      hs_step_ops
      ipm have hok1 consuming [hoka] by sepForall1_elim ourIk
      ipm have hok2 consuming [hok1] by sepForall1_elim ourIdSk
      ipm have hok3 consuming [hok2] by sepForall1_elim sp
      ipm have hok4 consuming [hok3] by sepForall1_elim pa2
      ipm have hok' consuming [hok4] by sepForall1_elim sa2
      ipm goal apply hyp hok'
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa2_ge, hsa2_ge⟩
      ipm goal split left [hctxa]; · ipm frame
      ipm frame
    by_cases hdrop0 : pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id = 0#64
    · rw [show (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = true by simp [hdrop0]]
      simp only [↓reduceIte]
      ipm goal apply by hs_blk57_dealloc16 E retPost tailPost sretPtr idPtr futPtr
        (word64OfBytesLE bs48 0) (word64OfBytesLE (bs48.drop 40) 0) 0#64
        (word64OfBytesLE (bs48.drop 32) 0) (word64OfBytesLE (bs48.drop 16) 0)
        (word64OfBytesLE (bs48.drop 8) 0) (word64OfBytesLE (bs48.drop 24) 0) pa2 sa2
        (ptsToUninit (ab 0 + 776#64) 720 ∗ ptsToUninit (ab 0 + 1887#64) 5425)
      ipm goal split left [hvt8]; · ipm frame
      ipm goal split left [hvt16]; · ipm frame
      ipm frame
      ipm intro [hextra', hheap']
      ipm have hw consuming [hextra', hheap'] by hpost_b59
      ipm goal apply hyp hw
      ipm goal split left [hctx]; · ipm frame
      ipm frame
    · rw [show (pl.atomAddr LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout.cliDropGlueGetIdentityClosureAtom.id == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hdrop0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ipm goal apply by hs_blk56_drop_noop E retPost tailPost sretPtr futPtr
        (word64OfBytesLE bs48 0) (word64OfBytesLE (bs48.drop 40) 0) 0#64
        (word64OfBytesLE (bs48.drop 32) 0) (word64OfBytesLE (bs48.drop 16) 0)
        (word64OfBytesLE (bs48.drop 8) 0) (word64OfBytesLE (bs48.drop 24) 0)
      ipm goal apply by hs_blk57_dealloc16 E retPost tailPost sretPtr idPtr futPtr
        (word64OfBytesLE bs48 0) (word64OfBytesLE (bs48.drop 40) 0) 0#64
        (word64OfBytesLE (bs48.drop 32) 0) (word64OfBytesLE (bs48.drop 16) 0)
        (word64OfBytesLE (bs48.drop 8) 0) (word64OfBytesLE (bs48.drop 24) 0) pa2 sa2
        (ptsToUninit (ab 0 + 776#64) 720 ∗ ptsToUninit (ab 0 + 1887#64) 5425)
      ipm goal split left [hvt8]; · ipm frame
      ipm goal split left [hvt16]; · ipm frame
      ipm frame
      ipm intro [hextra', hheap']
      ipm have hw consuming [hextra', hheap'] by hpost_b59
      ipm goal apply hyp hw
      ipm goal split left [hctx]; · ipm frame
      ipm frame

/-- Shared reclamation of `b61..b67` scratch (`1520..7312`, `728..768`, `776..840`). -/
private theorem reclaim_b61_scratch (ab0 : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (bundle : PreKeyBundleData)
    (a0 a1 a2 a3 a4 a5 a6 a63 : BitVec 8) (w55 : BitVec 64)
    (w760 : BitVec 64) (v1904 v1920 v2496 v2512 v4064 v4080 v4096 v4112 v5632 v5648 v5664 v5680 : BitVec 128) :
    (ptsToU128 (ab0 + 728#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
      ptsToU128 (ab0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
      ptsToU64 (ab0 + 760#64) .full w760 ∗
      IdentityKeyAt (ab0 + 776#64) .full ourIk ∗
      ptsToU128 (ab0 + 808#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
      ptsToU128 (ab0 + 824#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
      ptsToUninit (ab0 + 1520#64) 344 ∗
      ptsToU64 (ab0 + 1864#64) .full w55 ∗ ptsToU8 (ab0 + 1872#64) .full a63 ∗
      ptsToUninit (ab0 + 1873#64) 7 ∗
      ptsTo (ab0 + 1880#64) .full [a0, a1, a2] ∗
      ptsToU32 (ab0 + 1883#64) .full (word32OfBytesLE [a3, a4, a5, a6] 0) ∗
      ptsToUninit (ab0 + 1887#64) 17 ∗
      ptsToU128 (ab0 + 1904#64) .full v1904 ∗ ptsToU128 (ab0 + 1920#64) .full v1920 ∗
      ptsToUninit (ab0 + 1936#64) 400 ∗
      ptsToU128 (ab0 + 2336#64) .full (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 (ab0 + 2352#64) .full (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToUninit (ab0 + 2368#64) 128 ∗
      ptsToU128 (ab0 + 2496#64) .full v2496 ∗ ptsToU128 (ab0 + 2512#64) .full v2512 ∗
      ptsToUninit (ab0 + 2528#64) 1536 ∗
      ptsToU128 (ab0 + 4064#64) .full v4064 ∗ ptsToU128 (ab0 + 4080#64) .full v4080 ∗
      ptsToU128 (ab0 + 4096#64) .full v4096 ∗ ptsToU128 (ab0 + 4112#64) .full v4112 ∗
      ptsToUninit (ab0 + 4128#64) 1504 ∗
      ptsToU128 (ab0 + 5632#64) .full v5632 ∗ ptsToU128 (ab0 + 5648#64) .full v5648 ∗
      ptsToU128 (ab0 + 5664#64) .full v5664 ∗ ptsToU128 (ab0 + 5680#64) .full v5680 ∗
      ptsToUninit (ab0 + 5696#64) 1616) ⊢
      |==> (ptsToUninit (ab0 + 728#64) 40 ∗ ptsToUninit (ab0 + 776#64) 64 ∗ ptsToUninit (ab0 + 1520#64) 5792) := by
  ipm enter as [h728, h744, h760, h776, h808, h824, hu1520, h1864, h1872, hu1873, h1880, h1883,
    hu1887, h1904, h1920, hu1936, h2336, h2352, hu2368, h2496, h2512, hu2528, h4064, h4080,
    h4096, h4112, hu4128, h5632, h5648, h5664, h5680, hu5696]
  ipm update u728 consuming [h728] by u_reclaim16 _ _
  ipm update u744 consuming [h744] by u_reclaim16 _ _
  ipm update u760 consuming [h760] by u_reclaim8 _ _
  ipm have u728_32 consuming [u728, u744] by u_merge_ab ab0 728 16 16 744
  ipm have u728_40 consuming [u728_32, u760] by u_merge_ab ab0 728 32 8 760
  ipm update u776 consuming [h776] by reclaim_pubKey _ _
  ipm update u808 consuming [h808] by u_reclaim16 _ _
  ipm update u824 consuming [h824] by u_reclaim16 _ _
  ipm have u776_48 consuming [u776, u808] by u_merge_ab ab0 776 32 16 808
  ipm have u776_64 consuming [u776_48, u824] by u_merge_ab ab0 776 48 16 824
  ipm update u1864 consuming [h1864] by u_reclaim8 _ _
  ipm update u1872 consuming [h1872] by u_reclaim1 _ _
  ipm update u1880 consuming [h1880] by ptsTo_reclaim_len (bs := [a0, a1, a2]) 3 rfl
  ipm update u1883 consuming [h1883] by u_reclaim4 _ _
  ipm update u1904 consuming [h1904] by u_reclaim16 _ _
  ipm update u1920 consuming [h1920] by u_reclaim16 _ _
  ipm update u2336 consuming [h2336] by u_reclaim16 _ _
  ipm update u2352 consuming [h2352] by u_reclaim16 _ _
  ipm update u2496 consuming [h2496] by u_reclaim16 _ _
  ipm update u2512 consuming [h2512] by u_reclaim16 _ _
  ipm update u4064 consuming [h4064] by u_reclaim16 _ _
  ipm update u4080 consuming [h4080] by u_reclaim16 _ _
  ipm update u4096 consuming [h4096] by u_reclaim16 _ _
  ipm update u4112 consuming [h4112] by u_reclaim16 _ _
  ipm update u5632 consuming [h5632] by u_reclaim16 _ _
  ipm update u5648 consuming [h5648] by u_reclaim16 _ _
  ipm update u5664 consuming [h5664] by u_reclaim16 _ _
  ipm update u5680 consuming [h5680] by u_reclaim16 _ _
  ipm have s1 consuming [hu1520, u1864] by u_merge_ab ab0 1520 344 8 1864
  ipm have s2 consuming [s1, u1872] by u_merge_ab ab0 1520 352 1 1872
  ipm have s3 consuming [s2, hu1873] by u_merge_ab ab0 1520 353 7 1873
  ipm have s4 consuming [s3, u1880] by u_merge_ab ab0 1520 360 3 1880
  ipm have s5 consuming [s4, u1883] by u_merge_ab ab0 1520 363 4 1883
  ipm have s6 consuming [s5, hu1887] by u_merge_ab ab0 1520 367 17 1887
  ipm have s7 consuming [s6, u1904] by u_merge_ab ab0 1520 384 16 1904
  ipm have s8 consuming [s7, u1920] by u_merge_ab ab0 1520 400 16 1920
  ipm have s9 consuming [s8, hu1936] by u_merge_ab ab0 1520 416 400 1936
  ipm have s10 consuming [s9, u2336] by u_merge_ab ab0 1520 816 16 2336
  ipm have s11 consuming [s10, u2352] by u_merge_ab ab0 1520 832 16 2352
  ipm have s12 consuming [s11, hu2368] by u_merge_ab ab0 1520 848 128 2368
  ipm have s13 consuming [s12, u2496] by u_merge_ab ab0 1520 976 16 2496
  ipm have s14 consuming [s13, u2512] by u_merge_ab ab0 1520 992 16 2512
  ipm have s15 consuming [s14, hu2528] by u_merge_ab ab0 1520 1008 1536 2528
  ipm have s16 consuming [s15, u4064] by u_merge_ab ab0 1520 2544 16 4064
  ipm have s17 consuming [s16, u4080] by u_merge_ab ab0 1520 2560 16 4080
  ipm have s18 consuming [s17, u4096] by u_merge_ab ab0 1520 2576 16 4096
  ipm have s19 consuming [s18, u4112] by u_merge_ab ab0 1520 2592 16 4112
  ipm have s20 consuming [s19, hu4128] by u_merge_ab ab0 1520 2608 1504 4128
  ipm have s21 consuming [s20, u5632] by u_merge_ab ab0 1520 4112 16 5632
  ipm have s22 consuming [s21, u5648] by u_merge_ab ab0 1520 4128 16 5648
  ipm have s23 consuming [s22, u5664] by u_merge_ab ab0 1520 4144 16 5664
  ipm have s24 consuming [s23, u5680] by u_merge_ab ab0 1520 4160 16 5680
  ipm have hu1520_all consuming [s24, hu5696] by u_merge_ab ab0 1520 4176 1616 5696
  ipm update intro; ipm frame

set_option maxHeartbeats 800000 in
/-- `b61..b68 → b69`: reassembles `ourIk`/`ourIdSk` at `776..840`, copies keys to scratch, clones
`bundle.kyberPreKeyPublicRaw` (`1568` B) via `__rust_alloc` + `memcpy`, computes `selfSession` via
`is_same_account`, stages `InitiateParams75c`, and copies `OptPublicKeyAt` (`bundle.preKeyPublic`)
to `ab 0 + 1080#64`. -/
private theorem hs_blk61_stage_params {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (sp : SplitIdKp (ab 0) ourIk ourIdSk)
    {pa2 sa2 : Nat}
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hpa2 : mallocPhysCost 1568 ≤ pa2) (hsa2 : mallocSlotsCost 1568 ≤ sa2)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let bs48 := (sp.ikTail25 ++ sp.skHead7) ++ sp.mid16
    let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
    (ptsToUninit (ab 0) 120 ∗
      ptsToU64 (ab 0 + 120#64) .full (ab 0 + 664#64) ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      KeyPairAt (ab 0 + 664#64) .full baseKp ∗
      ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
      ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
      ptsToU128 (ab 0 + 744#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0) ∗
      ptsToU64 (ab 0 + 760#64) .full (bundlePtr + 88#64) ∗
      OptPreKeyIdAt (ab 0 + 768#64) .full bundle.preKeyId ∗
      ptsToUninit (ab 0 + 776#64) 720 ∗
      ptsToUninit (ab 0 + 1520#64) 344 ∗
      ptsToU64 (ab 0 + 1864#64) .full sp.w55 ∗
      ptsToU8 (ab 0 + 1872#64) .full sp.a63 ∗
      ptsToUninit (ab 0 + 1873#64) 7 ∗
      ptsTo (ab 0 + 1880#64) .full [sp.a0, sp.a1, sp.a2, sp.a3, sp.a4, sp.a5, sp.a6] ∗
      ptsToUninit (ab 0 + 1887#64) 5425 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      m.Heap pa2 sa2 ∗
      (∀ₛ kpkClonePtr : BitVec 64,
        (ptsToUninit (ab 0) 120 ∗
          ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568)) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 69
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
             .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
             .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 1000#64),
             .int .w64 1568#64, .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 61
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
       .int .w64 (word64OfBytesLE bs48 0),
       .int .w64 (word64OfBytesLE (bs48.drop 40) 0),
       .int .w64 (word64OfBytesLE (bs48.drop 32) 0),
       .int .w64 (word64OfBytesLE (bs48.drop 16) 0),
       .int .w64 (word64OfBytesLE (bs48.drop 8) 0),
       .int .w64 (word64OfBytesLE (bs48.drop 24) 0)] := by
  intro bs48 selfS
  ipm enter as [hu0, h120, hloc, hkp, h728, h736, h744, h760, hpkid, hu776, hu1520,
    h1864, h1872, hu1873, h1880, hu1887, hrem, hlocA, hbun, hheap, hcont]
  ipm have [[hremP, hlocP, hbunP256, hbun288], hlocW] consuming [hloc] by locals_borrow_b61 (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr
  -- Split 1880..1887 as 4 + 3 first (for load 1880), then re-split as 3 + 4 (for load 1883)
  ipm have [h1880_03, h1884_46] consuming [h1880] by
    Entails.of_eq (show ptsTo (ab 0 + 1880#64) .full [sp.a0, sp.a1, sp.a2, sp.a3, sp.a4, sp.a5, sp.a6] = _ by
      rw [split_bytes7_4_3 (ab 0 + 1880#64) sp.a0 sp.a1 sp.a2 sp.a3 sp.a4 sp.a5 sp.a6,
          ab_add (ab 0) (a := 1880) (b := 4) (c := 1884) rfl])
  -- Split hu776 (720B) into 776(3)+779(4)+783(8*6)+831(8)+839(1)+840(656)
  ipm have [hu776_3, hu779] consuming [hu776] by u_split_ab (ab 0) 776 3 717 779
  ipm have [hu779_4, hu783] consuming [hu779] by u_split_ab (ab 0) 779 4 713 783
  ipm have [hu783_8, hu791] consuming [hu783] by u_split_ab (ab 0) 783 8 705 791
  ipm have [hu791_8, hu799] consuming [hu791] by u_split_ab (ab 0) 791 8 697 799
  ipm have [hu799_8, hu807] consuming [hu799] by u_split_ab (ab 0) 799 8 689 807
  ipm have [hu807_8, hu815] consuming [hu807] by u_split_ab (ab 0) 807 8 681 815
  ipm have [hu815_8, hu823] consuming [hu815] by u_split_ab (ab 0) 815 8 673 823
  ipm have [hu823_8, hu831] consuming [hu823] by u_split_ab (ab 0) 823 8 665 831
  ipm have [hu831_8, hu839] consuming [hu831] by u_split_ab (ab 0) 831 8 657 839
  ipm have [hu839_1, hu840] consuming [hu839] by u_split_ab (ab 0) 839 1 656 840
  -- Split hu1887 (5425B) around 1904..1936, 2336..2368, 2496..2528, 4064..4128, 5632..5696
  ipm have [hu1887_17, hu1904] consuming [hu1887] by u_split_ab (ab 0) 1887 17 5408 1904
  ipm have [hu1904_16, hu1920] consuming [hu1904] by u_split_ab (ab 0) 1904 16 5392 1920
  ipm have [hu1920_16, hu1936] consuming [hu1920] by u_split_ab (ab 0) 1920 16 5376 1936
  ipm have [hu1936_400, hu2336] consuming [hu1936] by u_split_ab (ab 0) 1936 400 4976 2336
  ipm have [hu2336_16, hu2352] consuming [hu2336] by u_split_ab (ab 0) 2336 16 4960 2352
  ipm have [hu2352_16, hu2368] consuming [hu2352] by u_split_ab (ab 0) 2352 16 4944 2368
  ipm have [hu2368_128, hu2496] consuming [hu2368] by u_split_ab (ab 0) 2368 128 4816 2496
  ipm have [hu2496_16, hu2512] consuming [hu2496] by u_split_ab (ab 0) 2496 16 4800 2512
  ipm have [hu2512_16, hu2528] consuming [hu2512] by u_split_ab (ab 0) 2512 16 4784 2528
  ipm have [hu2528_1536, hu4064] consuming [hu2528] by u_split_ab (ab 0) 2528 1536 3248 4064
  ipm have [hu4064_16, hu4080] consuming [hu4064] by u_split_ab (ab 0) 4064 16 3232 4080
  ipm have [hu4080_16, hu4096] consuming [hu4080] by u_split_ab (ab 0) 4080 16 3216 4096
  ipm have [hu4096_16, hu4112] consuming [hu4096] by u_split_ab (ab 0) 4096 16 3200 4112
  ipm have [hu4112_16, hu4128] consuming [hu4112] by u_split_ab (ab 0) 4112 16 3184 4128
  ipm have [hu4128_1504, hu5632] consuming [hu4128] by u_split_ab (ab 0) 4128 1504 1680 5632
  ipm have [hu5632_16, hu5648] consuming [hu5632] by u_split_ab (ab 0) 5632 16 1664 5648
  ipm have [hu5648_16, hu5664] consuming [hu5648] by u_split_ab (ab 0) 5648 16 1648 5664
  ipm have [hu5664_16, hu5680] consuming [hu5664] by u_split_ab (ab 0) 5664 16 1632 5680
  ipm have [hu5680_16, hu5696] consuming [hu5680] by u_split_ab (ab 0) 5680 16 1616 5696
  -- Step b61 mem op 1: load 1880 (w32)
  v5_ipm_do (prog_enter; dsimp +zetaHave only; prog_steps_block 2)
  -- Re-split 1880..1887 as 3 + 4 for load 1883 w32
  ipm have [h1880_02, h1883_36] consuming [h1880_03, h1884_46] by
    Entails.of_eq (show (ptsToU32 (ab 0 + 1880#64) .full (word32OfBytesLE [sp.a0, sp.a1, sp.a2, sp.a3] 0) ∗
          ptsTo (ab 0 + 1884#64) .full [sp.a4, sp.a5, sp.a6]) = _ by
      rw [← ab_add (ab 0) (a := 1880) (b := 4) (c := 1884) rfl,
          ← split_bytes7_4_3 (ab 0 + 1880#64) sp.a0 sp.a1 sp.a2 sp.a3 sp.a4 sp.a5 sp.a6,
          split_bytes7_3_4 (ab 0 + 1880#64) sp.a0 sp.a1 sp.a2 sp.a3 sp.a4 sp.a5 sp.a6,
          ab_add (ab 0) (a := 1880) (b := 3) (c := 1883) rfl])
  -- Step b61 mem ops 2..5 (load 1883, load 288, store 779, load 1872) = 8 batches, plus pure ops before store 776
  v5_ipm_do (prog_steps_block 8; repeat prog_pure)
  -- Prepare overlapping store at 776 (absorbed by Op.store .w32 at 776!)
  ipm update [hu776_4, h780_3] consuming [hu776_3, H] by
    (by
      have h := prep_overlap_store_hi_lo (ab 0 + 776#64) sp.a3 sp.a4 sp.a5 sp.a6
      rw [ab_add (ab 0) (a := 776) (b := 3) (c := 779) rfl,
          ab_add (ab 0) (a := 776) (b := 4) (c := 780) rfl] at h
      exact h)
  -- Step b61 mem ops 6..11 (store 776, store 783, 791, 799, 807, load 1864) = 12 batches
  v5_ipm_do (prog_steps_block 12)
  -- H=807, H1=799, H11=791, H111=783, H1111=776!
  have hrepack := repack_48_32_16 (bs32 := sp.ikTail25 ++ sp.skHead7) (bs16 := sp.mid16) (by simp [sp.hl25, sp.hl7]) sp.hl16
  ipm have h776_7 consuming [H1111, h780_3] by
    Entails.of_eq (show (ptsTo (ab 0 + 776#64) .full (Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [sp.a0, sp.a1, sp.a2, sp.a3] 0))) ∗
          ptsTo (ab 0 + 780#64) .full [sp.a4, sp.a5, sp.a6]) =
        ptsTo (ab 0 + 776#64) .full [sp.a0, sp.a1, sp.a2, sp.a3, sp.a4, sp.a5, sp.a6] by
      rw [show Val.encodeLE .w32 (.int .w32 (word32OfBytesLE [sp.a0, sp.a1, sp.a2, sp.a3] 0)) = [sp.a0, sp.a1, sp.a2, sp.a3] from
        AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [sp.a0, sp.a1, sp.a2, sp.a3]) (off := 0) (by simp)]
      have h1 := (ptsTo_append (addr := ab 0 + 776#64) (dq := .full) (bs1 := [sp.a0, sp.a1, sp.a2, sp.a3]) (bs2 := [sp.a4, sp.a5, sp.a6]) (by simp)).symm
      rw [show BitVec.ofNat 64 ([sp.a0, sp.a1, sp.a2, sp.a3] : List (BitVec 8)).length = 4#64 from rfl,
          ab_add (ab 0) (a := 776) (b := 4) (c := 780) rfl] at h1
      exact h1)
  ipm have h783_u consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h791_u consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h799_u consuming [H1] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h807_u consuming [H] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h783_32 consuming [h783_u, h791_u, h799_u, h807_u] by
    Entails.of_eq (show (ptsToU64 (ab 0 + 783#64) .full (word64OfBytesLE bs48 0) ∗
          ptsToU64 (ab 0 + 791#64) .full (word64OfBytesLE (bs48.drop 8) 0) ∗
          ptsToU64 (ab 0 + 799#64) .full (word64OfBytesLE (bs48.drop 16) 0) ∗
          ptsToU64 (ab 0 + 807#64) .full (word64OfBytesLE (bs48.drop 24) 0)) =
        ptsTo (ab 0 + 783#64) .full (sp.ikTail25 ++ sp.skHead7) by
      dsimp only [ptsToU64]
      have ha1 := (ptsTo_append (addr := ab 0 + 783#64) (dq := .full)
        (bs1 := leBytes64 (word64OfBytesLE bs48 0)) (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl, ab_add (ab 0) (a := 783) (b := 8) (c := 791) rfl] at ha1
      have ha2 := (ptsTo_append (addr := ab 0 + 799#64) (dq := .full)
        (bs1 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0)) (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl, ab_add (ab 0) (a := 799) (b := 8) (c := 807) rfl] at ha2
      have ha3 := (ptsTo_append (addr := ab 0 + 783#64) (dq := .full)
        (bs1 := leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0))
        (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes64 _ ++ leBytes64 _).length = 16#64 from rfl,
          ab_add (ab 0) (a := 783) (b := 16) (c := 799) rfl, hrepack.1] at ha3
      rw [← sepConj_assoc, ← sepConj_assoc, ha1, sepConj_assoc, ha2, ha3])
  ipm have [hourik776, hskhead7] consuming [h776_7, h783_32] by sp.hjoinPub
  dsimp only [PublicKeyAt] at *
  ipm have [pure _hoikB, hourik776_bs] from hyp hourik776
  ipm have [hoik_lo, hoik_hi] consuming [hourik776_bs] by
    split32_qpair_ab (ab 0) 776 792 rfl .full ourIk.publicKey.bytes.toList ourIk.publicKey.bytes.2
  -- Step b61 mem ops 12..19 (load 776/792, store 815/823/831, load 120, store 839, store 4064) = 16 batches
  v5_ipm_do (prog_steps_block 16)
  -- H=4064, H1=839, H11=831, H111=823, H1111=815
  ipm have h4064_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h839_u consuming [H1] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have h831_u consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h823_u consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h815_u consuming [H1111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have h815_16 consuming [h815_u, h823_u] by
    Entails.of_eq (show (ptsToU64 (ab 0 + 815#64) .full (word64OfBytesLE (bs48.drop 32) 0) ∗
          ptsToU64 (ab 0 + 823#64) .full (word64OfBytesLE (bs48.drop 40) 0)) =
        ptsTo (ab 0 + 815#64) .full sp.mid16 by
      dsimp only [ptsToU64]
      have ha := (ptsTo_append (addr := ab 0 + 815#64) (dq := .full)
        (bs1 := leBytes64 (word64OfBytesLE (bs48.drop 32) 0)) (bs2 := leBytes64 (word64OfBytesLE (bs48.drop 40) 0)) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl,
          ab_add (ab 0) (a := 815) (b := 8) (c := 823) rfl, hrepack.2] at ha
      exact ha)
  ipm have hsk808 consuming [hskhead7, h815_16, h831_u, h839_u] by sp.hjoinPriv
  dsimp only [PrivateKeyAt] at *
  ipm have [pure _hskB, hsk808_bs] from hyp hsk808
  ipm have [hsk_lo, hsk_hi] consuming [hsk808_bs] by
    split32_qpair_ab (ab 0) 808 824 rfl .full ourIdSk.bytes.toList ourIdSk.bytes.2
  -- Split KeyPairAt (ab 0 + 664) baseKp into 4 w128s
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt] at *
  ipm have [pure hbkp0, hbkpPub, hbkpPriv] from hyp hkp
  ipm have [pure hbkp1, hbkpPubBs] from hyp hbkpPub
  ipm have [pure hbkp2, hbkpPrivBs] from hyp hbkpPriv
  ipm have [hbpub_lo, hbpub_hi] consuming [hbkpPubBs] by
    split32_qpair_ab (ab 0) 664 680 rfl .full baseKp.publicKey.bytes.toList baseKp.publicKey.bytes.2
  ipm have [hbpriv_lo, hbpriv_hi] consuming [hbkpPrivBs] by
    (Entails.trans (Entails.of_eq (congrArg (fun p => ptsTo p .full baseKp.privateKey.bytes.toList)
        (ab_add (ab 0) (a := 664) (b := 32) (c := 696) rfl)))
      (split32_qpair_ab (ab 0) 696 712 rfl .full baseKp.privateKey.bytes.toList baseKp.privateKey.bytes.2))
  -- Prepare bundle.identityKey & bundle.kyberPreKeyPublicRaw for b62
  ipm have [[hkpkBox, hbunIk], hbunW] consuming [hbun] by preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle
  ipm have ⟨pure kpkSrcPtr, pure hkpkSrcP, hkpkP0, hkpkP8, hkpkSrcBs, hkpkBoxW⟩ consuming [hkpkBox] by
    rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpkLen
  dsimp only [IdentityKeyAt, PublicKeyAt] at *
  ipm have [pure hbunIkB, hbunIkBs] from hyp hbunIk
  ipm have [hbik_lo, hbik_hi] consuming [hbunIkBs] by
    split32_qpair_ab bundlePtr 120 136 rfl dqB bundle.identityKey.publicKey.bytes.toList bundle.identityKey.publicKey.bytes.2
  -- Combine 728 (8) + 736 (8) → w128 at 728 for b62
  ipm have h728_16 consuming [h728, h736] by
    Entails.of_eq (show (ptsToU64 (ab 0 + 728#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
          ptsToU64 (ab 0 + 736#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0)) =
        ptsToU128 (ab 0 + 728#64) .full (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) by
      have ha := (ptsTo_append (addr := ab 0 + 728#64) (dq := .full)
        (bs1 := leBytes64 (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0))
        (bs2 := leBytes64 (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0)) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes64 _).length = 8#64 from rfl,
          ab_add (ab 0) (a := 728) (b := 8) (c := 736) rfl] at ha
      have h16 : leBytes64 (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
          leBytes64 (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) =
          leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) := by
        have h32 : bundle.signedPreKeyPublic.bytes.toList.length = 32 := by simp
        have e0 : leBytes64 (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) = bundle.signedPreKeyPublic.bytes.toList.take 8 := by
          simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bundle.signedPreKeyPublic.bytes.toList) (off := 0) (by omega)
        have e1 : leBytes64 (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) = (bundle.signedPreKeyPublic.bytes.toList.drop 8).take 8 := by
          simpa using AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bundle.signedPreKeyPublic.bytes.toList.drop 8) (off := 0) (by simp)
        have e16 : leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) = bundle.signedPreKeyPublic.bytes.toList.take 16 := by
          simpa using AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bundle.signedPreKeyPublic.bytes.toList) (off := 0) (by omega)
        rw [e0, e1, e16]
        have := List.take_append_drop 8 (bundle.signedPreKeyPublic.bytes.toList.take 16)
        simpa [List.take_take, List.drop_take] using this
      dsimp only [ptsToU64, ptsToU128]; rw [ha, h16])
  -- Step rest of b61 → b62 → b63 up to no_alloc_shim (sym 11 cc 14)
  hs_step_ops
  v5_ipm_do (prog_enter; dsimp +zetaHave only)
  hs_step_ops
  v5_ipm_do prog_enter
  hs_step_ops
  -- Name the 13 w128 scratch stores:
  -- b61: 4080, 4096, 4112, 5632, 5648; b62: 5664, 5680, 2336, 2352, 2496, 2512, 1904, 1920
  ipm have h1920_u consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h1904_u consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2512_u consuming [H11] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2496_u consuming [H111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2352_u consuming [H1111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h2336_u consuming [H11111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h5680_u consuming [H111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h5664_u consuming [H1111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h5648_u consuming [H11111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h5632_u consuming [H1111111148] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h4112_u consuming [H1111111147] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h4096_u consuming [H1111111146] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have h4080_u consuming [H1111111145] by Entails.of_eq (enc128_to_u128 _ _)
  -- Call no_alloc_shim (sym 11 cc 14)
  hs_exec 11, 14, 0, 0, E.noAllocShimOk, rustNoAllocShimSpec, [] by ipm frame
  ipm intro _hshim
  hs_step_ops
  -- Call __rust_alloc(1568, 1) (sym 12 cc 11)
  hs_exec 12, 11, 2, 1, (E.allocOk 1568 1 pa2 sa2), hsAllocSpec, [hheap] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, hpa2, hsa2⟩
    ipm frame
  ipm intro kpkClonePtr; ipm intro [pure hkpkP, hkpkU, hkpkBlk, hheap3]
  hs_step_ops
  rw [show (kpkClonePtr == 0#64) = false by rw [beq_eq_false_iff_ne]; exact hkpkP.1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  v5_ipm_do prog_enter
  hs_step_ops
  -- Call memcpy(kpkClonePtr, kpkSrcPtr, 1568) (sym 6 cc 10)
  hs_exec 6, 10, 3, 1, (E.memcpyOk dqB bundle.kyberPreKeyPublicRaw), memcpyUninitSpec, [hkpkU, hkpkSrcBs] by
    ipm goal split left []
    · ipm goal pure; exact ⟨by rw [hkpkLen]; rfl, hkpkP.2.2, hkpkSrcP.2⟩
    rw [show (1568#64).toNat = 1568 from rfl]; ipm frame
  ipm intro _hmcRet; ipm intro [hkpkClBs, hkpkSrcBs', pure _hmcEq]
  -- Restore kpkBox, step b64 tail → b66 up to is_same_account (sym 13 cc 15)
  ipm have hkpkBox' consuming [hkpkBoxW, hkpkP0, hkpkP8, hkpkSrcBs'] by sepImp_mp _ _
  ipm have hbunIk' consuming [hbik_lo, hbik_hi] by
    (show (ptsToU128 (bundlePtr + 120#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
           ptsToU128 (bundlePtr + 136#64) dqB (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ⊢
          IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp hbunIkB, emp_sepConj,
          split32_qpair (bundlePtr + 120#64) dqB bundle.identityKey.publicKey.bytes.toList bundle.identityKey.publicKey.bytes.2,
          show (bundlePtr + 120#64) + 16#64 = bundlePtr + 136#64 by bv_omega]; exact Entails.rfl)
  hs_step_ops
  v5_ipm_do (prog_enter; dsimp +zetaHave only)
  hs_step_ops
  -- Prepare is_same_account args: ab0+776 (ourIk), localPtr, bundlePtr+0x78 (bundle.identityKey), remotePtr
  ipm have h776_ik consuming [hoik_lo, hoik_hi] by
    (show (ptsToU128 (ab 0 + 776#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
           ptsToU128 (ab 0 + 792#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ⊢
          IdentityKeyAt (ab 0 + 776#64) .full ourIk by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [pure_eq_emp (ab0_bound hab (by omega)), emp_sepConj,
          split32_qpair (ab 0 + 776#64) .full ourIk.publicKey.bytes.toList ourIk.publicKey.bytes.2,
          ab_add (ab 0) (a := 776) (b := 16) (c := 792) rfl]; exact Entails.rfl)
  ipm have ⟨pure lDev32, pure hlDev32, hlocPA⟩ consuming [hlocA] by cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev
  ipm have ⟨pure rDev32, pure hrDev32, hremPA⟩ consuming [hrem] by cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev
  hs_exec 13, 15, 4, 1, (E.hproto.identity_key_same_account_ok (ab 0 + 776#64) localPtr (bundlePtr + 0x78#64) remotePtr
      .full dqL dqB dqR ourIk lName lDev32 bundle.identityKey rName rDev32),
    identityKeyIsSameAccountSpec, [h776_ik, hlocPA, hbunIk', hremPA] by
    ipm goal split left []; · ipm goal pure; exact ⟨rfl, rfl, rfl, rfl⟩
    ipm frame
  ipm intro sameRet; ipm intro [pure hsame, h776_ik', hlocPA', hbunIk'', hremPA']
  ipm have hbun' consuming [hbunW, hkpkBox', hbunIk''] by sepImp_mp _ _
  ipm have hlocA' consuming [hlocPA'] by
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32)
      (Entails.of_eq (by rw [hlDev32])))
  ipm have hrem' consuming [hremPA'] by
    (Entails.trans (protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32)
      (Entails.of_eq (by rw [hrDev32])))
  -- Restore InitiateLocals (with 208=remotePtr, 216=localPtr, 256=bundlePtr, 288=bundlePtr+0x78)
  -- and keep hbunP256 borrowed through b66!
  ipm have [hu840_16, hu856] consuming [hu840] by u_split_ab (ab 0) 840 16 640 856
  ipm have [hu856_16, hu872] consuming [hu856] by u_split_ab (ab 0) 856 16 624 872
  ipm have [hu872_16, hu888] consuming [hu872] by u_split_ab (ab 0) 872 16 608 888
  ipm have [hu888_16, hu904] consuming [hu888] by u_split_ab (ab 0) 888 16 592 904
  ipm have [hu904_16, hu920] consuming [hu904] by u_split_ab (ab 0) 904 16 576 920
  ipm have [hu920_16, hu936] consuming [hu920] by u_split_ab (ab 0) 920 16 560 936
  ipm have [hu936_16, hu952] consuming [hu936] by u_split_ab (ab 0) 936 16 544 952
  ipm have [hu952_16, hu968] consuming [hu952] by u_split_ab (ab 0) 952 16 528 968
  ipm have [hu968_16, hu984] consuming [hu968] by u_split_ab (ab 0) 968 16 512 984
  ipm have [hu984_16, hu1000] consuming [hu984] by u_split_ab (ab 0) 984 16 496 1000
  ipm have [hu1000_16, hu1016] consuming [hu1000] by u_split_ab (ab 0) 1000 16 480 1016
  ipm have [hu1016_16, hu1032] consuming [hu1016] by u_split_ab (ab 0) 1016 16 464 1032
  ipm have [hu1032_16, hu1048] consuming [hu1032] by u_split_ab (ab 0) 1032 16 448 1048
  ipm have [hu1048_16, hu1064] consuming [hu1048] by u_split_ab (ab 0) 1048 16 432 1064
  ipm have [hu1064_8, hu1072] consuming [hu1064] by u_split_ab (ab 0) 1064 8 424 1072
  ipm have [hu1072_8, hu1080] consuming [hu1072] by u_split_ab (ab 0) 1072 8 416 1080
  ipm have [hu1080_1, hu1081] consuming [hu1080] by u_split_ab (ab 0) 1080 1 415 1081
  ipm have [hu1081_32, hu1113] consuming [hu1081] by u_split_ab (ab 0) 1081 32 383 1113
  ipm have [hu1113_1, hu1114] consuming [hu1113] by u_split_ab (ab 0) 1113 1 382 1114
  -- Step rest of b66 → b67!
  hs_step_ops
  -- Name the b66 stores (16 stores: 840, 856, 872, 888, 120, 904, 920, 1080, 936, 952, 1064, 968, 984, 1072, 1000, 1016)
  ipm have s1016 consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s1000 consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s1072 consuming [H11] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have s984 consuming [H111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s968 consuming [H1111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s1064 consuming [H11111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have s952 consuming [H111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s936 consuming [H1111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s1080 consuming [H11111111] by Entails.of_eq (enc8_to_u8 _ _)
  ipm have s920 consuming [H111111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s904 consuming [H1111111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s120 consuming [H11111111111] by Entails.of_eq (enc64_to_u64 _ _)
  ipm have s888 consuming [H111111111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s872 consuming [H1111111111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s856 consuming [H11111111111111] by Entails.of_eq (enc128_to_u128 _ _)
  ipm have s840 consuming [H111111111111111] by Entails.of_eq (enc128_to_u128 _ _)
  -- Restore InitiateLocals and borrow OptPublicKeyAt from PreKeyBundleOwn
  ipm have hloc_final consuming [hlocW, hremP, hlocP, hbunP256, hbun288] by sepImp_mp _ _
  ipm have [hopk, hbunW2] consuming [hbun'] by preKeyBundle_opk m.Block bundlePtr dqB bundle
  -- Reconstruct baseKp at 664
  ipm have hkp_final consuming [hbpub_lo, hbpub_hi, hbpriv_lo, hbpriv_hi] by
    (show (ptsToU128 (ab 0 + 664#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
           ptsToU128 (ab 0 + 680#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
           ptsToU128 (ab 0 + 696#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
           ptsToU128 (ab 0 + 712#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0)) ⊢
          KeyPairAt (ab 0 + 664#64) .full baseKp by
      dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
      rw [pure_eq_emp hbkp0, pure_eq_emp hbkp1, pure_eq_emp hbkp2, emp_sepConj, emp_sepConj, emp_sepConj,
          split32_qpair (ab 0 + 664#64) .full baseKp.publicKey.bytes.toList baseKp.publicKey.bytes.2,
          ab_add (ab 0) (a := 664) (b := 16) (c := 680) rfl,
          ab_add (ab 0) (a := 664) (b := 32) (c := 696) rfl,
          split32_qpair (ab 0 + 696#64) .full baseKp.privateKey.bytes.toList baseKp.privateKey.bytes.2,
          ab_add (ab 0) (a := 696) (b := 16) (c := 712) rfl]; sep_perm)
  have hself_tr : BitVec.truncate 8 sameRet = if selfS then 1#8 else 0#8 := by
    rw [hsame]; dsimp only [selfS]; split <;> rfl
  -- Branch on bundle.preKeyPublic in b67 (b67 → b69 or b67 → b68 → b69)!
  cases hopkV : bundle.preKeyPublic with
  | none =>
    dsimp only [OptPublicKeyAt] at *
    ipm have ⟨pure t32, pure hopkP, hopkTag, hopkTail⟩ from hyp hopk
    v5_ipm_do prog_enter
    hs_step_ops
    -- H=1048, H1=1032, H11=1113
    ipm have s1048 consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have s1032 consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have s1113_raw consuming [H11] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have s1113 consuming [s1113_raw] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 1113#64) .full) hself_tr)
    -- Restore OptPublicKeyAt none in PreKeyBundleOwn
    ipm have hopk_rest consuming [hopkTag, hopkTail] by
      (show (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB t32) ⊢
            OptPublicKeyAt (bundlePtr + 0x9c#64) dqB none by
        dsimp only [OptPublicKeyAt]; refine Entails.trans ?_ (sepExists_intro _ t32)
        rw [pure_eq_emp hopkP, emp_sepConj]; exact Entails.rfl)
    ipm have hbun_final consuming [hbunW2, hopk_rest] by sepImp_mp _ _
    ipm have hopk_dst consuming [s1080, hu1081_32] by
      (show (ptsToU8 (ab 0 + 1080#64) .full 0#8 ∗ ptsToUninit (ab 0 + 1081#64) 32) ⊢
            OptPublicKeyUninitAt (ab 0 + 1080#64) none by
        dsimp only [OptPublicKeyUninitAt]
        rw [pure_eq_emp (ab0_bound hab (by omega)), emp_sepConj,
            ab_add (ab 0) (a := 1080) (b := 1) (c := 1081) rfl]; exact Entails.rfl)
    ipm update [u728_40, u776_64, hu1520_all] consuming [h728_16, h744, h760, h776_ik', hsk_lo, hsk_hi,
        hu1520, h1864, h1872, hu1873, h1880_02, h1883_36, hu1887_17, h1904_u, h1920_u, hu1936_400,
        h2336_u, h2352_u, hu2368_128, h2496_u, h2512_u, hu2528_1536, h4064_u, h4080_u, h4096_u,
        h4112_u, hu4128_1504, h5632_u, h5648_u, h5664_u, h5680_u, hu5696] by
      reclaim_b61_scratch (ab 0) ourIk ourIdSk bundle sp.a0 sp.a1 sp.a2 sp.a3 sp.a4 sp.a5 sp.a6 sp.a63 sp.w55
        (bundlePtr + 88#64) _ _ _ _ _ _ _ _ _ _ _ _
    ipm have hopk_dst' consuming [hopk_dst] by
      Entails.of_eq (congrArg (OptPublicKeyUninitAt (ab 0 + 1080#64)) hopkV.symm)
    ipm have hparams consuming [hkp_final, u728_40, hpkid, u776_64,
        s840, s856, s872, s888, s904, s920, s936, s952,
        s968, s984, s1000, s1016, s1032, s1048,
        s1064, s1072, hopk_dst', s1113, hu1114, hkpkClBs, hkpkBlk] by
      fold_params75c m (ab 0) kpkClonePtr baseKp bundle ourIk ourIdSk selfS
        (by have := hab.2.2; omega) hkpkP.1 hkpkP.2.2
    ipm have hcont' consuming [hcont] by sepForall1_elim kpkClonePtr
    ipm goal apply hyp hcont'
    ipm frame
  | some opk =>
    dsimp only [OptPublicKeyAt, PublicKeyAt] at *
    ipm have [pure hopkP, hopkTag, hopkPub] from hyp hopk
    ipm have [pure hopkPubP, hopkBs] from hyp hopkPub
    ipm have [ho4, ho2, ho1a, ho8, ho16, ho1b] consuming [hopkBs] by
      Entails.of_eq (show ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB opk.bytes.toList =
          (ptsToU32 (bundlePtr + 157#64) dqB (word32OfBytesLE opk.bytes.toList 0) ∗
           ptsToU16 (bundlePtr + 161#64) dqB (word16OfBytesLE (opk.bytes.toList.drop 4) 0) ∗
           ptsToU8 (bundlePtr + 163#64) dqB (opk.bytes.toList.getD 6 0#8) ∗
           ptsToU64 (bundlePtr + 164#64) dqB (word64OfBytesLE (opk.bytes.toList.drop 7) 0) ∗
           ptsToU128 (bundlePtr + 172#64) dqB (word128OfBytesLE (opk.bytes.toList.drop 15) 0) ∗
           ptsToU8 (bundlePtr + 188#64) dqB (opk.bytes.toList.getD 31 0#8)) by
        rw [split_ptsTo_32_opk (bs := opk.bytes.toList) ((bundlePtr + 0x9c#64) + 1#64) dqB (by simp),
            show (bundlePtr + 0x9c#64) + 1#64 = bundlePtr + 157#64 by bv_omega,
            show (bundlePtr + 157#64) + 4#64 = bundlePtr + 161#64 by bv_omega,
            show (bundlePtr + 157#64) + 6#64 = bundlePtr + 163#64 by bv_omega,
            show (bundlePtr + 157#64) + 7#64 = bundlePtr + 164#64 by bv_omega,
            show (bundlePtr + 157#64) + 15#64 = bundlePtr + 172#64 by bv_omega,
            show (bundlePtr + 157#64) + 31#64 = bundlePtr + 188#64 by bv_omega])
    ipm have [hd4, hd1085] consuming [hu1081_32] by u_split_ab (ab 0) 1081 4 28 1085
    ipm have [hd2, hd1087] consuming [hd1085] by u_split_ab (ab 0) 1085 2 26 1087
    ipm have [hd1a, hd1088] consuming [hd1087] by u_split_ab (ab 0) 1087 1 25 1088
    ipm have [hd8, hd1096] consuming [hd1088] by u_split_ab (ab 0) 1088 8 17 1096
    ipm have [hd16, hd1b] consuming [hd1096] by u_split_ab (ab 0) 1096 16 1 1112
    -- Step b67 → b68 → b69!
    v5_ipm_do prog_enter
    hs_step_ops
    ipm have s1048 consuming [H] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have s1032 consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have s1113_raw consuming [H11] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have s1113 consuming [s1113_raw] by Entails.of_eq (congrArg (ptsToU8 (ab 0 + 1113#64) .full) hself_tr)
    v5_ipm_do (prog_enter; dsimp +zetaHave only)
    hs_step_ops
    -- b68 stores (in order): 1085(w16), 1087(w8), 1081(w32), 1088(w64), 1080(w8), 1096(w128), 1112(w8)
    ipm have d1112 consuming [H] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have d1096 consuming [H1] by Entails.of_eq (enc128_to_u128 _ _)
    ipm have d1080 consuming [H11] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have d1088 consuming [H111] by Entails.of_eq (enc64_to_u64 _ _)
    ipm have d1081 consuming [H1111] by Entails.of_eq (enc32_to_u32 _ _)
    ipm have d1087 consuming [H11111] by Entails.of_eq (enc8_to_u8 _ _)
    ipm have d1085 consuming [H111111] by Entails.of_eq (enc16_to_u16 _ _)
    -- Restore OptPublicKeyAt (some opk) in PreKeyBundleOwn
    ipm have hopk_rest consuming [hopkTag, ho4, ho2, ho1a, ho8, ho16, ho1b] by
      (show (ptsToU8 (bundlePtr + 0x9c#64) dqB 1#8 ∗
             ptsToU32 (bundlePtr + 157#64) dqB (word32OfBytesLE opk.bytes.toList 0) ∗
             ptsToU16 (bundlePtr + 161#64) dqB (word16OfBytesLE (opk.bytes.toList.drop 4) 0) ∗
             ptsToU8 (bundlePtr + 163#64) dqB (opk.bytes.toList.getD 6 0#8) ∗
             ptsToU64 (bundlePtr + 164#64) dqB (word64OfBytesLE (opk.bytes.toList.drop 7) 0) ∗
             ptsToU128 (bundlePtr + 172#64) dqB (word128OfBytesLE (opk.bytes.toList.drop 15) 0) ∗
             ptsToU8 (bundlePtr + 188#64) dqB (opk.bytes.toList.getD 31 0#8)) ⊢
            OptPublicKeyAt (bundlePtr + 0x9c#64) dqB (some opk) by
        dsimp only [OptPublicKeyAt, PublicKeyAt]
        rw [pure_eq_emp hopkP, emp_sepConj, pure_eq_emp hopkPubP, emp_sepConj,
            split_ptsTo_32_opk (bs := opk.bytes.toList) ((bundlePtr + 0x9c#64) + 1#64) dqB (by simp),
            show (bundlePtr + 0x9c#64) + 1#64 = bundlePtr + 157#64 by bv_omega,
            show (bundlePtr + 157#64) + 4#64 = bundlePtr + 161#64 by bv_omega,
            show (bundlePtr + 157#64) + 6#64 = bundlePtr + 163#64 by bv_omega,
            show (bundlePtr + 157#64) + 7#64 = bundlePtr + 164#64 by bv_omega,
            show (bundlePtr + 157#64) + 15#64 = bundlePtr + 172#64 by bv_omega,
            show (bundlePtr + 157#64) + 31#64 = bundlePtr + 188#64 by bv_omega]; sep_perm)
    ipm have hbun_final consuming [hbunW2, hopk_rest] by sepImp_mp _ _
    -- Fold OptPublicKeyUninitAt (ab 0 + 1080#64) (some opk) via join_ptsTo_32_opk!
    ipm have hopk_dst consuming [d1080, d1081, d1085, d1087, d1088, d1096, d1112] by
      (by
        have h := join_ptsTo_32_opk (ab 0 + 1081#64) opk (by
          rw [show (ab 0 + 1081#64) - 1#64 = ab 0 + 1080#64 by bv_omega]; exact ab0_bound hab (by omega))
        rw [show (ab 0 + 1081#64) - 1#64 = ab 0 + 1080#64 by bv_omega,
            ab_add (ab 0) (a := 1081) (b := 4) (c := 1085) rfl,
            ab_add (ab 0) (a := 1081) (b := 6) (c := 1087) rfl,
            ab_add (ab 0) (a := 1081) (b := 7) (c := 1088) rfl,
            ab_add (ab 0) (a := 1081) (b := 15) (c := 1096) rfl,
            ab_add (ab 0) (a := 1081) (b := 31) (c := 1112) rfl] at h
        exact h)
    ipm update [u728_40, u776_64, hu1520_all] consuming [h728_16, h744, h760, h776_ik', hsk_lo, hsk_hi,
        hu1520, h1864, h1872, hu1873, h1880_02, h1883_36, hu1887_17, h1904_u, h1920_u, hu1936_400,
        h2336_u, h2352_u, hu2368_128, h2496_u, h2512_u, hu2528_1536, h4064_u, h4080_u, h4096_u,
        h4112_u, hu4128_1504, h5632_u, h5648_u, h5664_u, h5680_u, hu5696] by
      reclaim_b61_scratch (ab 0) ourIk ourIdSk bundle sp.a0 sp.a1 sp.a2 sp.a3 sp.a4 sp.a5 sp.a6 sp.a63 sp.w55
        (bundlePtr + 88#64) _ _ _ _ _ _ _ _ _ _ _ _
    ipm have hopk_dst' consuming [hopk_dst] by
      Entails.of_eq (congrArg (OptPublicKeyUninitAt (ab 0 + 1080#64)) hopkV.symm)
    ipm have hparams consuming [hkp_final, u728_40, hpkid, u776_64,
        s840, s856, s872, s888, s904, s920, s936, s952,
        s968, s984, s1000, s1016, s1032, s1048,
        s1064, s1072, hopk_dst', s1113, hu1114, hkpkClBs, hkpkBlk] by
      fold_params75c m (ab 0) kpkClonePtr baseKp bundle ourIk ourIdSk selfS
        (by have := hab.2.2; omega) hkpkP.1 hkpkP.2.2
    ipm have hcont' consuming [hcont] by sepForall1_elim kpkClonePtr
    ipm goal apply hyp hcont'
    ipm frame

/-! ## 4. Combined Stage 2b (`b39..b68`) -/

@[expose] def stage2bPhys (sops : CliStoresSpqrOps) : Nat := 350000 + sops.keyPollPhys
@[expose] def stage2bSlots (sops : CliStoresSpqrOps) : Nat := 64 + sops.keyPollSlots

/-- Combined Stage 2b (`b39..b68`): completes `SessionRecordPendingOwn`, generates `baseKp`,
polls `get_identity_key_pair`, clones `bundle.kyberPreKeyPublicRaw` (`1568` B), computes
`selfSession`, and stages `InitiateParams75c`, arriving at `b69` (or returning `retPost []` on
`get_identity_key_pair` error). -/
theorem hs_stage2b_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortP : SepProp}
    (E : HsEnv ctx m F K pops sops abortP)
    {sp0 : BitVec 64} {ab : AllocaId → BitVec 64} (hab : HsHab sp0 ab)
    (retPost tailPost : List Val → SepProp)
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr prevBuf prevCap currWord0 prevLen : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac} {tree : FsTree}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    {pa1 sa1 : Nat}
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpkLen : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hv_idkp : DirValidRead tree [] chIdOwn idKeyPairFileBytes)
    (hpa1 : stage2bPhys sops ≤ pa1) (hsa1 : stage2bSlots sops ≤ sa1)
    [∀ rv, AtomSep.IPM.ElimBupd (retPost rv)] :
    let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
    let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
    let tape1 := tape0.drop 32
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
      SessionRecordPendingOwn m.Block (ab 0 + 296#64) prevCap prevBuf prevLen currWord0 prev curr ∗
      ptsToUninit (ab 0 + 664#64) 832 ∗
      InitiateWakerSlots pl (ab 0) ∗
      ptsToUninit (ab 0 + 1520#64) 5792 ∗
      ptsToUninit sretPtr 48 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗
      CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
      PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
      CoinsState pl dqTape nextPtr tape0 ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗
      m.Heap pa1 sa1 ∗
      (∀ₛ (pa' sa' : Nat),
        (⌜evalGetIdentityKeyPair tree.entries chIdOwn = none ∧
          pa1 - stage2bPhys sops ≤ pa' ∧ sa1 - stage2bSlots sops ≤ sa'⌝ ∗
          ctx ∗ ptsToUninit (ab 0) 7312 ∗
          PollReadyUnitResultOwn m.Block sretPtr false ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap pa' sa') -∗ retPost []) ∗
      (∀ₛ (ourIk : IdentityKey) (ourIdSk : PrivateKey) (kpkClonePtr : BitVec 64) (pa2 sa2 : Nat),
        let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
        (⌜evalGetIdentityKeyPair tree.entries chIdOwn = some (ourIk, ourIdSk) ∧
          pa1 - stage2bPhys sops ≤ pa2 ∧ sa1 - stage2bSlots sops ≤ sa2⌝ ∗
          ctx ∗
          ptsToUninit (ab 0) 120 ∗
          ptsToU64 (ab 0 + 120#64) .full (ab 0 + 968#64) ∗
          InitiateLocals pl (ab 0) remotePtr localPtr sessPtr idPtr bundlePtr ∗
          SessionRecordRawOwn m.Block (ab 0 + 296#64) .full prev curr ∗
          InitiateParams75c m (ab 0) kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          InitiateWakerSlots pl (ab 0) ∗
          ptsToUninit (ab 0 + 1520#64) 5792 ∗
          ptsToUninit sretPtr 48 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape np1 tape1 ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗
          m.Heap pa2 sa2) -∗
          hsWpBlock pl ctx m pops sops ab retPost tailPost 69
            [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64),
             .int .w64 (ab 0 + 840#64), .int .w64 (ab 0 + 904#64),
             .int .w64 (ab 0 + 1032#64), .int .w64 (ab 0 + 1000#64),
             .int .w64 1568#64, .int .w64 (ab 0 + 128#64)])) ⊢
    hsWpBlock pl ctx m pops sops ab retPost tailPost 39
      [.int .w64 sretPtr, .int .w64 (ab 0 + 7312#64), .int .w64 prevBuf, .int .w64 prevCap,
       .int .w64 currWord0, .int .w64 prevLen, .int .w64 (ab 0 + 128#64)] := by
  intro baseKp np1 tape1
  ipm enter as [hctx, hu0, hloc, hsrp, hu664, hwaker, hu1520, hsret, hrem, hlocA, hdir, hbun, hcoins, hoa, hfs, hheap, herr, hok]
  ipm goal apply by hs_blk39_basekp E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr
    prevBuf prevCap currWord0 prevLen (dqTape := dqTape) tape0 prev curr
  ipm frame
  ipm intro [hloc1, hsr1, hkp1, hu728_1, hu1520_1, hcoins1]
  have hpa1_idkp : 140000 + sops.keyPollPhys ≤ pa1 := by dsimp only [stage2bPhys] at hpa1; omega
  have hsa1_idkp : 32 + sops.keyPollSlots ≤ sa1 := by dsimp only [stage2bSlots] at hsa1; omega
  cases hidkp : evalGetIdentityKeyPair tree.entries chIdOwn with
  | none =>
    ipm ctx clear [hok]
    ipm goal apply by hs_blk40_idkp E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (dqB := dqB) (dqOwn := dqOwn) (dqFs := dqFs) (tree := tree) (chIdOwn := chIdOwn)
      baseKp bundle prev curr hsret48 hv_idkp hpa1_idkp hsa1_idkp
    ipm frame
    ipm goal split left [herr, hrem, hlocA, hcoins1]
    · ipm intro pa'; ipm intro sa'
      ipm intro [pure hP, hctx', hu7312, hres, hdir', hbun', hoa', hfs', hheap']
      have hpa'_ge : pa1 - stage2bPhys sops ≤ pa' := by dsimp only [stage2bPhys] at *; omega
      have hsa'_ge : sa1 - stage2bSlots sops ≤ sa' := by dsimp only [stage2bSlots] at *; omega
      ipm have herr' consuming [herr] by sepForall2_elim pa' sa'
      ipm goal apply hyp herr'
      ipm goal split left []; · ipm goal pure; exact ⟨rfl, hpa'_ge, hsa'_ge⟩
      ipm frame
    · ipm intro ourIk; ipm intro ourIdSk; ipm intro sp; ipm intro pa2; ipm intro sa2
      ipm intro [pure hP, _]
      exfalso; rw [hidkp] at hP; cases hP.1
  | some p =>
    ipm ctx clear [herr]
    ipm goal apply by hs_blk40_idkp E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      (dqB := dqB) (dqOwn := dqOwn) (dqFs := dqFs) (tree := tree) (chIdOwn := chIdOwn)
      baseKp bundle prev curr hsret48 hv_idkp hpa1_idkp hsa1_idkp
    ipm frame
    ipm goal split left []
    · ipm intro pa'; ipm intro sa'
      ipm intro [pure hP, _]
      exfalso; rw [hidkp] at hP; cases hP.1
    · ipm intro ourIk; ipm intro ourIdSk; ipm intro sp; ipm intro pa2; ipm intro sa2
      ipm intro [pure hP, hctx', hu0a, h120a, hloca, hsra, hkpa, h728a, h736a, h744a, h760a, hpkida,
        hu776a, hwakera, hu1520a, h1864a, h1872a, hu1873a, h1880a, hu1887a, hsreta, hdira, hbuna, hoaa, hfsa, hheapa]
      have hm1568p : mallocPhysCost 1568 ≤ pa2 := by
        have : mallocPhysCost 1568 ≤ 210000 := by decide
        dsimp only [stage2bPhys] at hpa1; omega
      have hm1568s : mallocSlotsCost 1568 ≤ sa2 := by
        have : mallocSlotsCost 1568 ≤ 32 := by decide
        dsimp only [stage2bSlots] at hsa1; omega
      ipm goal apply by hs_blk61_stage_params E hab retPost tailPost sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
        (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (lName := lName) (rDev := rDev) (lDev := lDev)
        baseKp bundle ourIk ourIdSk sp hkpkLen hm1568p hm1568s
      ipm frame
      ipm intro kpkClonePtr
      ipm intro [hu0b, h120b, hlocb, hparams, hu1520b, hremb, hlocAb, hbunb, hheapb]
      have hpa3_ge : pa1 - stage2bPhys sops ≤ pa2 - mallocPhysCost 1568 := by
        have : mallocPhysCost 1568 ≤ 210000 := by decide
        dsimp only [stage2bPhys] at *; omega
      have hsa3_ge : sa1 - stage2bSlots sops ≤ sa2 - mallocSlotsCost 1568 := by
        have : mallocSlotsCost 1568 ≤ 32 := by decide
        dsimp only [stage2bSlots] at *; omega
      ipm have hok1 consuming [hok] by sepForall1_elim ourIk
      ipm have hok2 consuming [hok1] by sepForall1_elim ourIdSk
      ipm have hok3 consuming [hok2] by sepForall1_elim kpkClonePtr
      ipm have hok4 consuming [hok3] by sepForall1_elim (pa2 - mallocPhysCost 1568)
      ipm have hok' consuming [hok4] by sepForall1_elim (sa2 - mallocSlotsCost 1568)
      dsimp only
      ipm goal apply hyp hok'
      ipm goal split left []; · ipm goal pure; exact ⟨by rw [← hidkp]; exact hP.1, hpa3_ge, hsa3_ge⟩
      ipm frame

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
