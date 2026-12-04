/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.HandshakeInitiate1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.HandshakeDrops3
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# `libsignal_cli_handshake::initiate` Helpers & Shared Error Cleanups (`Cli.HandshakeInitiate2a`)

Proves store vtable extractors, scalar clamping helpers, `InitiateParams75c`, and shared
`SessionRecord` / `kpkClone` / `secBuf` / `kyberCtBox` error cleanup epilogues
(`+0x1570`, `+0x1564`, `+0x1558`, `+0x12d4`, `+0x12c0`, `+0x153c`) for
`libsignal_cli_handshake::initiate` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeInitiate2a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk CodeAtomLoaded StackBelow Reaches ReachesAt emp regsOwn ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left sepImp sepImp_intro sepImp_mp pers_dup ptsTo_append ptsToUninit_add ptsToUninit_zero)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord speTagBaseWord RustVecVecU8Own RustVecU8SliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PollReadyUnitResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom getIdentityKeyPairSym getLocalRegistrationIdSym saveIdentitySym storeSessionSym StoresTraitVtablesLoaded stores_trait_vtables_of_hrm_ctx)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeInitiateAtom hrm_ctx_initiate)
open LibsignalBinary.Proofs.Cli.HandshakeDrops3 (handshake_drop_glue_session_structure_hrm_ok)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp ptsToU64_pair_eq ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_bind_framed reaches_forget_vecHdr24 reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 reaches_materialize_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (spe_copy_tag_own reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub sessionStructure_peek_cap)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (InitiateLocals InitiateWakerSlots initiate_epilogue_350 mul24_bv_eq ss_cap_ne_neg1 hs_drop_prev_elems_err)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (regs_eq_of_fields simdCsEq_of_cs reaches_clean_ctx neg3_add3_ne_zero_iff sepImp_mp_swap split_ptsTo_word64_dq)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30

/-! ## 1. Vtable Extractors, Clamping Helpers, & `InitiateParams75c` -/

theorem vt_slot_get_id_kp {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x18#64) .discarded (pl.symAddr getIdentityKeyPairSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_get_local_reg {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr getLocalRegistrationIdSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_save_identity {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr identityStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr identityStoreVtAtom.id).toNat + 64 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr identityStoreVtAtom.id + 0x28#64) .discarded (pl.symAddr saveIdentitySym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨_, _, h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem vt_slot_store_session {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CliHrmLoadedCtx pl) :
    ctx ⊢ ⌜(pl.atomAddr sessionStoreVtAtom.id).toNat % 8 = 0 ∧ (pl.atomAddr sessionStoreVtAtom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsToU64 (pl.atomAddr sessionStoreVtAtom.id + 0x20#64) .discarded (pl.symAddr storeSessionSym) :=
  Entails.trans (stores_trait_vtables_of_hrm_ctx hctx)
    (by dsimp only [StoresTraitVtablesLoaded]; exact pure_sepConj_elim_left fun ⟨h1, h2, _⟩ => pure_sepConj_intro_left ⟨h1, h2⟩ (by sep_cancel))

theorem drop_min_length_eq {α : Type} (xs : List α) (n : Nat) :
    xs.drop (min xs.length n) = xs.drop n := by
  by_cases h : xs.length ≤ n
  · rw [Nat.min_eq_left h, List.drop_of_length_le (Nat.le_refl _), List.drop_of_length_le h]
  · rw [Nat.min_eq_right (by omega)]

theorem clampScalarBytes_split32 {raw : List (BitVec 8)} (h32 : raw.length = 32) :
    ∃ b0 mid30 b31, mid30.length = 30 ∧
      raw = [b0] ++ mid30 ++ [b31] ∧
      clampScalarBytes raw = [b0 &&& 0xf8#8] ++ mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8] := by
  rcases raw with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (exfalso; simp at h32; done)
  exact ⟨b0, [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15,
    b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30], b31, rfl, rfl, rfl⟩

theorem clamp_bfxil_u8 (b : BitVec 8) :
    (((((0x40#64 : BitVec 64) &&& 0xffffffffffffffc0#64) |||
      (b.zeroExtend 64 &&& 0x3f#64)).truncate 32).zeroExtend 64).truncate 8 =
      (b &&& 0x7f#8) ||| 0x40#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => simp
  | 6, _ => simp
  | 7, _ => simp

theorem clamp_and_f8_u8 (b : BitVec 8) :
    (((b.zeroExtend 64 &&& 0xf8#64).truncate 32).zeroExtend 64).truncate 8 =
      b &&& 0xf8#8 := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth,
    BitVec.getElem_setWidth, BitVec.getElem_and]
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp

theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32))
    (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗
      (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗
      (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    let bs8 := leBytes32 0#32 ++ t4
    have hl8 : bs8.length = 8 := by simp [bs8, hl4]
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 0#32 ∗ ptsTo (p + 4#64) d t4) = ptsToU64 p d (word64OfBytesLE bs8 0) := by
      intro p d; dsimp only [ptsToU32]
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 0#32) (bs2 := t4) (by simp [hl4])).symm
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at ha
      rw [ha, split_ptsTo_word64_dq p d (n := 0) hl8,
        List.eq_nil_of_length_eq_zero (by simp [hl8] : (bs8.drop 8).length = 0), Carbon.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]
    refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ t4)
      rw [pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full]; refine Entails.trans ?_ (sepExists_intro _ t4)
      rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    let bs8 := leBytes32 1#32 ++ leBytes32 id
    have hl8 : bs8.length = 8 := rfl
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 1#32 ∗ ptsToU32 (p + 4#64) d id) = ptsToU64 p d (word64OfBytesLE bs8 0) := by
      intro p d; dsimp only [ptsToU32]
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at ha
      rw [ha, split_ptsTo_word64_dq p d (n := 0) hl8,
        List.eq_nil_of_length_eq_zero (by simp [hl8] : (bs8.drop 8).length = 0), Carbon.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]
    refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl

/-- Staged `InitiatorParameters` + `baseKp` + `preKeyId` + `1568`-byte `kpkClone` ownership across
`spF + 0x298 .. spF + 0x5d8` (`0x340 = 832` B) established at `+0x075c`. -/
@[expose] def InitiateParams75c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
  ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x459#64) .full (if selfSession then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

theorem reaches_forget_optPreKeyId {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option (BitVec 32)) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPreKeyIdAt p .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 8 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun t4 => ?_
    simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hl4⟩ => ?_
    refine reaches_forget_ptsTo_len p 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (p + 4#64) 4 hl4 (by sep_frame; exact Entails.rfl) ?_
    exact reaches_merge_uninit p 4 4 (by decide) (by sep_frame) hk
  | some id =>
    dsimp only [OptPreKeyIdAt]; simp only [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
    refine reaches_forget_ptsTo_len p 4 rfl (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (p + 4#64) 4 rfl (by sep_frame; exact Entails.rfl) ?_
    exact reaches_merge_uninit p 4 4 (by decide) (by sep_frame) hk

theorem reaches_forget_optPublicKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (opt : Option PublicKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ OptPublicKeyAt p .full opt ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 33 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  cases opt with
  | none =>
    dsimp only [OptPublicKeyAt]; rw [sepExists_sepConj_left]; refine Reaches.exists_left fun t32 => ?_
    simp only [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hl32⟩ => ?_
    refine reaches_forget_u8 p 0#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (p + 1#64) 32 hl32 (by sep_frame; exact Entails.rfl) ?_
    exact reaches_merge_uninit p 1 32 (by decide) (by sep_frame) hk
  | some pk =>
    dsimp only [OptPublicKeyAt, PublicKeyAt, List.Vector.toList]; simp only [sepConj_assoc]
    refine Reaches.pure_left fun _ => ?_
    refine Reaches.mono_pre
      (by dsimp only [List.Vector.toList]; sep_perm : _ ⊢ ⌜(p + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 p .full 1#8 ∗ ptsTo (p + 1#64) .full pk.bytes.toList ∗ R))
      (Reaches.pure_left fun _ => ?_)
    refine reaches_forget_u8 p 1#8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len (p + 1#64) 32 (show pk.bytes.toList.length = 32 from pk.bytes.2) (by sep_frame; exact Entails.rfl) ?_
    exact reaches_merge_uninit p 1 32 (by decide) (by sep_frame) hk

theorem reaches_forget_keyPair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (kp : KeyPair) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ KeyPairAt p .full kp ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 64 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, List.Vector.toList]; simp only [sepConj_assoc]
  refine Reaches.pure_left fun _ => Reaches.pure_left fun _ => ?_
  refine Reaches.mono_pre
    (by dsimp only [List.Vector.toList]; sep_perm : _ ⊢ ⌜(p + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsTo p .full kp.publicKey.bytes.toList ∗ ptsTo (p + 32#64) .full kp.privateKey.bytes.toList ∗ R))
    (Reaches.pure_left fun _ => ?_)
  refine reaches_forget_ptsTo_len p 32 (show kp.publicKey.bytes.toList.length = 32 from kp.publicKey.bytes.2) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (p + 32#64) 32 (show kp.privateKey.bytes.toList.length = 32 from kp.privateKey.bytes.2) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_merge_uninit p 32 32 (by decide) (by sep_frame) hk

theorem reaches_forget_idKeyPair {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (ik : IdentityKey) (sk : PrivateKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ IdentityKeyPairAt p .full ik sk ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 64 ∗ R) post) : Reaches onExit pc P post :=
  reaches_forget_keyPair p ⟨ik.publicKey, sk⟩ hperm hk

theorem reaches_forget_pubKey {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (p : BitVec 64) (pk : PublicKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ PublicKeyAt p .full pk ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 32 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [PublicKeyAt, List.Vector.toList]; simp only [sepConj_assoc]; refine Reaches.pure_left fun _ => ?_
  exact reaches_forget_ptsTo_len p 32 pk.bytes.2 (by sep_frame) hk

theorem reaches_forget_paramsStack_298 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (spF kpkClonePtr : BitVec 64) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (KeyPairAt (spF + 0x298#64) .full baseKp ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗
      OptPreKeyIdAt (spF + 0x300#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x308#64) 0x40 ∗
      IdentityKeyPairAt (spF + 0x348#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x388#64) .full baseKp ∗
      IdentityKeyAt (spF + 0x3c8#64) .full bundle.identityKey ∗ PublicKeyAt (spF + 0x3e8#64) .full bundle.signedPreKeyPublic ∗
      PublicKeyAt (spF + 0x408#64) .full bundle.signedPreKeyPublic ∗ ptsToU64 (spF + 0x428#64) .full kpkClonePtr ∗
      ptsToU64 (spF + 0x430#64) .full 1568#64 ∗ OptPublicKeyAt (spF + 0x438#64) .full bundle.preKeyPublic ∗
      ptsToU8 (spF + 0x459#64) .full (if selfS then 1#8 else 0#8) ∗ ptsToUninit (spF + 0x45a#64) 0x17e) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x298#64) 0x340 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  refine reaches_forget_keyPair (spF + 0x298#64) baseKp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optPreKeyId (spF + 0x300#64) bundle.preKeyId (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_idKeyPair (spF + 0x348#64) ourIk ourIdSk (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_keyPair (spF + 0x388#64) baseKp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pubKey (spF + 0x3c8#64) bundle.identityKey.publicKey (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pubKey (spF + 0x3e8#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_pubKey (spF + 0x408#64) bundle.signedPreKeyPublic (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x428#64) kpkClonePtr (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x430#64) 1568#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_optPublicKey (spF + 0x438#64) bundle.preKeyPublic (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u8 (spF + 0x459#64) _ (by sep_frame; exact Entails.rfl) ?_
  have hm_all : ptsToUninit (spF + 0x298#64) 0x340 =
      (ptsToUninit (spF + 0x298#64) 64 ∗ ptsToUninit (spF + 0x2d8#64) 0x28 ∗ ptsToUninit (spF + 0x300#64) 8 ∗
        ptsToUninit (spF + 0x308#64) 0x40 ∗ ptsToUninit (spF + 0x348#64) 64 ∗ ptsToUninit (spF + 0x388#64) 64 ∗
        ptsToUninit (spF + 0x3c8#64) 32 ∗ ptsToUninit (spF + 0x3e8#64) 32 ∗ ptsToUninit (spF + 0x408#64) 32 ∗
        ptsToUninit (spF + 0x428#64) 8 ∗ ptsToUninit (spF + 0x430#64) 8 ∗ ptsToUninit (spF + 0x438#64) 33 ∗
        ptsToUninit (spF + 0x459#64) 1 ∗ ptsToUninit (spF + 0x45a#64) 0x17e) := by
    rw [ptsToUninit_add (m := 64) (n := 0x300) (by decide), show (spF + 0x298#64) + 64#64 = spF + 0x2d8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x2d8#64) (m := 0x28) (n := 0x2d8) (by decide), show (spF + 0x2d8#64) + 0x28#64 = spF + 0x300#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x300#64) (m := 8) (n := 0x2d0) (by decide), show (spF + 0x300#64) + 8#64 = spF + 0x308#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x308#64) (m := 0x40) (n := 0x290) (by decide), show (spF + 0x308#64) + 0x40#64 = spF + 0x348#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x348#64) (m := 64) (n := 0x250) (by decide), show (spF + 0x348#64) + 64#64 = spF + 0x388#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x388#64) (m := 64) (n := 0x210) (by decide), show (spF + 0x388#64) + 64#64 = spF + 0x3c8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x3c8#64) (m := 32) (n := 0x1f0) (by decide), show (spF + 0x3c8#64) + 32#64 = spF + 0x3e8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x3e8#64) (m := 32) (n := 0x1d0) (by decide), show (spF + 0x3e8#64) + 32#64 = spF + 0x408#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x408#64) (m := 32) (n := 0x1b0) (by decide), show (spF + 0x408#64) + 32#64 = spF + 0x428#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x428#64) (m := 8) (n := 0x1a8) (by decide), show (spF + 0x428#64) + 8#64 = spF + 0x430#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x430#64) (m := 8) (n := 0x1a0) (by decide), show (spF + 0x430#64) + 8#64 = spF + 0x438#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x438#64) (m := 33) (n := 0x17f) (by decide), show (spF + 0x438#64) + 33#64 = spF + 0x459#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x459#64) (m := 1) (n := 0x17e) (by decide), show (spF + 0x459#64) + 1#64 = spF + 0x45a#64 by bv_omega]
  exact Reaches.mono_pre (by rw [hm_all]; sep_perm) hk

/-! ## 2. Shared Error Cleanup Epilogues (`+0x1570`, `+0x1558`, `+0x12d4`, `+0x12c0`, `+0x153c`) -/

set_option maxHeartbeats 400000 in
private theorem err_1570_curr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr : BitVec 64) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hsimd : SimdCsEq rb0 rb) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1570#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x1584#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        OptSessionStructureOwn m.Block (spF + 0x140#64) .full curr ∗ m.Heap pa sa)
      (∃ₛ r1 : MachineRegs,
        ⌜r1.sp = spF ∧ r1.x19 = sretPtr ∧ r1.x21 = rb.x21 ∧ r1.x24 = rb.x24 ∧
          r1.x25 = rb.x25 ∧ r1.x26 = rb.x26 ∧ r1.x27 = rb.x27 ∧ r1.x28 = rb.x28 ∧
          r1.x29 = rb.x29 ∧ SimdCsEq rb0 r1⌝ ∗
        regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x140#64) 344 ∗ m.Heap pa sa) := by
  have hcode := hrm_ctx_initiate hctx; have hv_ss := hpl.no_veneers handshakeInitiateAtom.id 0x1580
  have _ := hcode; have _ := hv_ss; have _ := hsp0; have _ := hf_le; have _ := hrem
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; unfold ReachesAt
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64 }
    (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn]; sym_open_inv as ⟨tail336, _, hl336⟩
    dsimp only [spF]; sym_steps to 0x1584
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x140#64) vecNoneNicheWord (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x148#64) 336 hl336 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x140#64) 8 336 (by decide)
      (by rw [show ((rb0.sp - 7408#64) + 0x140#64) + 8#64 = (rb0.sp - 7408#64) + 0x148#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1; sym_pack_post [r1]
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    refine reaches_apply_sub (sessionStructure_peek_cap (block := m.Block) (spF + 0x140#64) sd) (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨ssCap, ssRest, hss63⟩
    dsimp only [spF]; sym_steps to 0x1578; sym_branch heq1
    · exact False.elim (ss_cap_ne_neg1 hss63 (beq_iff_eq.mp heq1))
    · have hrest : (ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest ∗
          ((ptsToU64 ((rb0.sp - 7408#64) + 0x140#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest) -∗
            SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd)) ⊢
          SessionStructureOwn m.Block ((rb0.sp - 7408#64) + 0x140#64) .full sd :=
        Entails.trans (by rw [← sepConj_assoc]; exact Entails.rfl) (sepImp_mp_swap _ _)
      refine reaches_apply_sub hrest (by sep_frame; exact Entails.rfl) ?_
      sym_steps to 0x1580
      sym_call (handshake_drop_glue_session_structure_hrm_ok m ((rb0.sp - 7408#64) + 0x140#64)
        sd pa sa hpl hctx hrt hm)
      have hcsS := ‹CalleeSavedPreserved _ _›
      sym_bind_regs r1; sym_pack_post [r1]
      exact simdCsEq_of_cs hsimd hcsS

set_option maxHeartbeats 400000 in
private theorem err_1584_prev {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {rb0 r1 : MachineRegs} {rem pa sa pCap : Nat}
    (sretPtr pBuf : BitVec 64) (prev : List (List (BitVec 8)))
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hsp1 : r1.sp = rb0.sp - 7408#64) (h19_1 : r1.x19 = sretPtr) (hsimd1 : SimdCsEq rb0 r1) :
    let spF := rb0.sp - 7408#64
    ReachesAt onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1584#64)
      (pl.atomAddr handshakeInitiateAtom.id + 0x15b8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
          (ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
            m.Block pBuf (24 * pCap))) ∗ m.Heap pa sa)
      (∃ₛ r2 : MachineRegs,
        ⌜r2.sp = spF ∧ r2.x19 = sretPtr ∧ r2.x20 = pBuf ∧ r2.x21 = r1.x21 ∧
          r2.x24 = r1.x24 ∧ r2.x25 = r1.x25 ∧ r2.x26 = r1.x26 ∧ r2.x27 = r1.x27 ∧
          r2.x28 = r1.x28 ∧ r2.x29 = r1.x29 ∧ SimdCsEq rb0 r2⌝ ∗
        regsOwn r2 ∗ StackBelow spF rem ∗
        ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
        ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length) ∗
        (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
        m.Heap pa sa) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; have _ := hsp0; have _ := hf_le
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  unfold ReachesAt
  rw [regs_eq_of_fields r1 { r1 with sp := spF, x19 := sretPtr } (h19 := h19_1) (hsp := hsp1)]
  have hp16 : (ptsToU64 ((spF + 0x128#64) + 8#64) .full pBuf ∗
      ptsToU64 ((spF + 0x128#64) + 16#64) .full (BitVec.ofNat 64 prev.length)) =
      ptsTo (spF + 0x130#64) .full (leBytes64 pBuf ++ leBytes64 (BitVec.ofNat 64 prev.length)) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      ptsToU64_pair_eq (spF + 0x130#64) pBuf (BitVec.ofNat 64 prev.length)
  sep_rw [Entails.of_eq hp16]
  cases prev with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, RustVecU8SliceOwn, emp_sepConj, BitVec.add_zero]
    dsimp only [spF]; sym_steps to 0x15b8
    sep_rw [Entails.of_eq hp16.symm]; sym_bind_regs r2; sym_pack_post [r2]
  | cons v0 rest =>
    have hne0 : pCap ≠ 0 := by simp only [List.length_cons] at hpLe; omega
    simp only [hne0, ↓reduceIte]
    have hlen_ne : BitVec.ofNat 64 (v0 :: rest).length ≠ 0#64 := by
      intro heq; have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; simp at ht
    dsimp only [spF]; sym_steps to 0x1588; sym_branch hz
    · exact False.elim (hlen_ne (beq_iff_eq.mp hz))
    · sym_steps to 0x15a0; sym_bind_regs rLoop
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (hs_drop_prev_elems_err (rb0 := rb0) (pa := pa) (sa := sa) (rb0.sp - 7408#64)
          hpl hctx hrt hm hspF_al (by omega) rest v0 pBuf rLoop
          (by simp only [List.length_cons] at hpLe; omega)
          (by simp only [List.length_cons] at hpLe; omega)
          rfl rfl (by dsimp only [rLoop, List.length_cons])
          (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd1
              exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩)) ?_
      sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h21_2, h24_2, h25_2, h26_2, h27_2, h28_2, h29_2, hsimd2⟩
      refine reaches_merge_uninit pBuf (24 * (rest.length + 1)) (24 * (pCap - (v0 :: rest).length))
        (by simp only [List.length_cons] at hpLe ⊢; omega)
        (by simp only [List.length_cons]; sep_frame; exact Entails.rfl) ?_
      rw [show 24 * (rest.length + 1) + 24 * (pCap - (v0 :: rest).length) = 24 * pCap by
        simp only [List.length_cons] at hpLe ⊢; omega]
      sep_rw [Entails.of_eq hp16.symm]; sym_pack_post [r2]

set_option maxHeartbeats 400000 in
/-- Drops `SessionRecordRawOwn m.Block (spF + 0x128) .full prev curr` at `+0x1570..+0x15d8` and
returns through `initiate_epilogue_350`. -/
theorem initiate_err_1570 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat)
    (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗
      ptsTo (sretPtr + 8#64) .full
        (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++
         leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1570#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        ptsToUninit (spF + 0x298#64) 0x340 ∗
        InitiateWakerSlots pl spF ∗
        ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv_df := hpl.no_veneers handshakeInitiateAtom.id 0x15d0
  have _ := hcode; have _ := hv_df; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [SessionRecordRawOwn]; sym_open_inv as ⟨_⟩
  rw [show (spF + 0x128#64) + 0x18#64 = spF + 0x140#64 by bv_omega]
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (err_1570_curr (rb0 := rb0) (rb := rb) (rem := rem) (pa := pa) (sa := sa) sretPtr curr
      hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hsp hx19 hx23 hsimd) ?_
  sym_open_inv as ⟨r1, hsp1, h19_1, h21_1, h24_1, h25_1, h26_1, h27_1, h28_1, h29_1, hsimd1⟩
  dsimp only [RustVecVecU8Own]; simp only [↓reduceIte]
  sym_open_inv as ⟨pCap, pBuf, _, hpLe, hp63, hp24_63, hpNe, _, hpBnd⟩
  refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
    (err_1584_prev (rb0 := rb0) (r1 := r1) (rem := rem) (pa := pa) (sa := sa) (pCap := pCap)
      sretPtr pBuf prev hpl hctx hs.runtimeCtx hm hsp0 hf_le hrem hpLe hp63 hpBnd hsp1 h19_1 hsimd1) ?_
  sym_open_inv as ⟨r2, hsp2, h19_2, h20_2, h21_2, h24_2, h25_2, h26_2, h27_2, h28_2, _, hsimd2⟩
  let r2' : MachineRegs := { r2 with sp := spF, x19 := sretPtr, x20 := pBuf, x21 := rb.x21, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x27 := rb.x27, x28 := rb.x28 }
  rw [regs_eq_of_fields r2 r2' (h19 := h19_2) (h20 := h20_2) (h21 := h21_2.trans h21_1)
    (h24 := h24_2.trans h24_1) (h25 := h25_2.trans h25_1) (h26 := h26_2.trans h26_1)
    (h27 := h27_2.trans h27_1) (h28 := h28_2.trans h28_1) (hsp := hsp2)]
  dsimp only [r2', spF]; sym_steps to 0x15bc; sym_branch hc0
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hc0)
    subst hp0; simp only [↓reduceIte, emp_sepConj]
    sym_steps to 0x15d8; sym_branch hne3
    · refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 24 344 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 24#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 368 0x340 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 368#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rE
      refine Reaches.mono_pre ?_
        (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
          (Frame := m.Heap pa sa ∗ Frame) hctx hsp0 hf_le hsret_al hsret_48 rfl rfl
          (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd2
              exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) hwand)
      simp only [Nat.reduceAdd]; sep_perm
    · exact False.elim (neg3_add3_ne_zero_iff hx26_ne3 (bne_eq_false_iff_eq.mp hne3))
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hc0
    simp only [hp_ne, ↓reduceIte]; have _ := hpNe
    sym_steps to 0x15d0; sym_bind_regs rPreF
    have hrF_x1 : rPreF.x1 = BitVec.ofNat 64 (24 * pCap) := mul24_bv_eq pCap
    rw [regs_eq_of_fields rPreF { rPreF with x1 := BitVec.ofNat 64 (24 * pCap) } (h1 := hrF_x1)]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m pBuf (24 * pCap) pa sa hpl hs.runtimeCtx hm)
    have hcsF := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_steps to 0x15d8; sym_branch hne3
    · refine reaches_forget_vecHdr24 ((rb0.sp - 7408#64) + 0x128#64) _ _ _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 24 344 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 24#64 = (rb0.sp - 7408#64) + 0x140#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit ((rb0.sp - 7408#64) + 0x128#64) 368 0x340 (by decide)
        (by rw [show ((rb0.sp - 7408#64) + 0x128#64) + 368#64 = (rb0.sp - 7408#64) + 0x298#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
      sym_bind_regs rE
      refine Reaches.mono_pre ?_
        (initiate_epilogue_350 (rb := rE) (remotePtr := remotePtr) (localPtr := localPtr)
          (sessPtr := sessPtr) (idPtr := idPtr) (bundlePtr := bundlePtr)
          (Frame := m.Heap pa sa ∗ Frame) hctx hsp0 hf_le hsret_al hsret_48 rfl rfl
          (by dsimp only [rE]; exact simdCsEq_of_cs hsimd2 hcsF) hwand)
      simp only [Nat.reduceAdd]; sep_perm
    · exact False.elim (neg3_add3_ne_zero_iff hx26_ne3 (bne_eq_false_iff_eq.mp hne3))

set_option maxHeartbeats 400000 in
theorem initiate_err_1564 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx1 : rb.x1 = 1568#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1564#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x156c
  have _ := hcode; have _ := hv
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, _⟩; have _ := hkpk_ne
  refine reaches_forget_ptsTo_len kpkClonePtr 1568 hkpk_len (by sep_frame; exact Entails.rfl) ?_
  let rb' : MachineRegs := { rb with sp := spF, x1 := 1568#64, x19 := sretPtr, x23 := spF + 0x80#64 }
  rw [regs_eq_of_fields rb rb' (h1 := hx1) (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  dsimp only [rb', spF]; sym_steps to 0x156c
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m kpkClonePtr 1568 pa sa hpl hs.runtimeCtx hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  refine reaches_forget_paramsStack_298 (rb0.sp - 7408#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rRet
  refine Reaches.mono_pre ?_
    (initiate_err_1570 (rb := rRet) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
      prev curr hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_48 rfl rfl rfl
      hx26_ne3 (by dsimp only [rRet]; exact simdCsEq_of_cs hsimd hcs) hwand)
  sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_err_1558 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x1558#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; intro spF
  dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have hsp_5b9 : ptsToUninit (spF + 0x45a#64) 0x17e = (ptsToUninit (spF + 0x45a#64) 0x15f ∗
      ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 0x1e) := by
    rw [ptsToUninit_add (m := 0x15f) (n := 0x1f) (by decide), show (spF + 0x45a#64) + 0x15f#64 = spF + 0x5b9#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5b9#64) (m := 1) (n := 0x1e) (by decide), show (spF + 0x5b9#64) + 1#64 = spF + 0x5ba#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_5b9]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr, x23 := spF + 0x80#64 } (h19 := hx19) (h23 := hx23) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x1564
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp_5b9.symm]; sym_bind_regs r1
  refine Reaches.mono_pre ?_
    (initiate_err_1564 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
      hrem hsret_al hsret_48 hkpk_len rfl rfl rfl rfl hx26_ne3
      (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd; exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) hwand)
  dsimp only [InitiateParams75c]; rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, emp_sepConj]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_err_12d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12d4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have _ := hcode; intro spF
  dsimp only [InitiateParams75c]; sym_open_inv as ⟨hkpk_ne, hkpk_bnd⟩
  have hsp_5b9 : ptsToUninit (spF + 0x45a#64) 0x17e = (ptsToUninit (spF + 0x45a#64) 0x15f ∗
      ptsToUninit (spF + 0x5b9#64) 1 ∗ ptsToUninit (spF + 0x5ba#64) 0x1e) := by
    rw [ptsToUninit_add (m := 0x15f) (n := 0x1f) (by decide), show (spF + 0x45a#64) + 0x15f#64 = spF + 0x5b9#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x5b9#64) (m := 1) (n := 0x1e) (by decide), show (spF + 0x5b9#64) + 1#64 = spF + 0x5ba#64 by bv_omega]
  sep_rw [Entails.of_eq hsp_5b9]
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x1564
  refine reaches_forget_u8 ((rb0.sp - 7408#64) + 0x5b9#64) 0#8 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp_5b9.symm]; sym_bind_regs r1
  refine Reaches.mono_pre ?_
    (initiate_err_1564 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
      hrem hsret_al hsret_48 hkpk_len rfl rfl rfl rfl hx26_ne3
      (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd; exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) hwand)
  dsimp only [InitiateParams75c]; rw [pure_eq_emp ⟨hkpk_ne, hkpk_bnd⟩, emp_sepConj]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_err_12c0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr ctPtr ctLen : BitVec 64)
    (ctBs : List (BitVec 8)) (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsp : rb.sp = rb0.sp - 7408#64) (hx19 : rb.x19 = sretPtr)
    (hx26_ne3 : rb.x26 ≠ (-3#64 : BitVec 64)) (hsimd : SimdCsEq rb0 rb)
    (hwand : (ptsToU64 sretPtr .full rb.x26 ∗ ptsTo (sretPtr + 8#64) .full
      (leBytes64 rb.x27 ++ leBytes64 rb.x25 ++ leBytes64 rb.x28 ++ leBytes64 rb.x24 ++ leBytes64 rb.x21)) ∗
      m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x12c0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x60 ∗
        ptsToU64 (spF + 0x60#64) .full ctPtr ∗ ptsToU64 (spF + 0x68#64) .full ctLen ∗
        ptsToUninit (spF + 0x70#64) 0x10 ∗ BoxSliceRegsOwn m.Block ctPtr ctLen ctBs ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x12d0
  have _ := hcode; have _ := hv; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; dsimp only [BoxSliceRegsOwn]; sym_open_inv as ⟨hct63, hct_ne, hct_bnd, hct_eq⟩
  have _ := hct_ne; have _ := hct_bnd; subst hct_eq
  rw [regs_eq_of_fields rb { rb with sp := spF, x19 := sretPtr } (h19 := hx19) (hsp := hsp)]
  dsimp only [spF]; sym_steps to 0x12c4; sym_branch hz
  · have hl0 : ctBs.length = 0 := (ofNat64_eq_zero_iff (by omega)).mp (beq_iff_eq.mp hz)
    simp only [hl0, ↓reduceIte, emp_sepConj]
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x60#64) ctPtr (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x70 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs r1
    refine Reaches.mono_pre ?_
      (initiate_err_12d4 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
        bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
        hrem hsret_al hsret_48 hkpk_len rfl rfl hx26_ne3
        (by obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd; exact ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩) hwand)
    simp only [Nat.reduceAdd]; sep_perm
  · have hl_ne : ctBs.length ≠ 0 := fun h0 => by simp [h0] at hz
    simp only [hl_ne, ↓reduceIte]
    refine reaches_forget_ptsTo_len ctPtr ctBs.length rfl (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x12d0
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (dealloc_no_refund_in_hrm_ctx m ctPtr ctBs.length pa sa hpl hs.runtimeCtx hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x60#64) ctPtr (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 ((rb0.sp - 7408#64) + 0x68#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x60 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x68 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (rb0.sp - 7408#64) 0x70 0x10 (by decide) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rRet
    refine Reaches.mono_pre ?_
      (initiate_err_12d4 (rb := rRet) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
        bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
        hrem hsret_al hsret_48 hkpk_len rfl rfl hx26_ne3
        (by dsimp only [rRet]; exact simdCsEq_of_cs hsimd hcs) hwand)
    simp only [Nat.reduceAdd]; sep_perm

set_option maxHeartbeats 400000 in
theorem initiate_err_153c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr kpkClonePtr secBuf : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair) (bundle : PreKeyBundleData) (selfS : Bool)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7408 ≤ rb0.sp.toNat) (hrem : 128 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568) (hsec_ne : secBuf ≠ 0#64)
    (hsp : rb.sp = rb0.sp - 7408#64) (hx1 : rb.x1 = 192#64) (hx19 : rb.x19 = sretPtr)
    (hx23 : rb.x23 = (rb0.sp - 7408#64) + 0x80#64) (hx25 : rb.x25 = secBuf)
    (hx26 : rb.x26 = speTagBaseWord + 10#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyUnitResultOwn m.Block sretPtr false ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 7408#64
    Reaches onExit (pl.atomAddr handshakeInitiateAtom.id + 0x153c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗ ptsToUninit spF 0x80 ∗
        InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        SessionRecordRawOwn m.Block (spF + 0x128#64) .full prev curr ∗
        InitiateParams75c m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        InitiateWakerSlots pl spF ∗ ptsToUninit (spF + 0x5f0#64) 0x16a0 ∗
        SavedRegs96 (spF + 0x1c90#64) rb0 ∗
        ptsToUninit secBuf 192 ∗ m.Block secBuf 192 ∗ m.Heap pa sa ∗ Frame)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (rem + 7408) ∗ Out) := by
  have hcode := hrm_ctx_initiate hctx; have hv := hpl.no_veneers handshakeInitiateAtom.id 0x1544
  have _ := hcode; have _ := hv; have _ := hsec_ne; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have _ := hspF_al
  let rb' : MachineRegs := { rb with sp := spF, x1 := 192#64, x19 := sretPtr, x23 := spF + 0x80#64, x25 := secBuf, x26 := speTagBaseWord + 10#64 }
  rw [regs_eq_of_fields rb rb' (h1 := hx1) (h19 := hx19) (h23 := hx23) (h25 := hx25) (h26 := hx26) (hsp := hsp)]
  dsimp only [rb', spF]; sym_steps to 0x1544
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (dealloc_no_refund_in_hrm_ctx m secBuf 192 pa sa hpl hs.runtimeCtx hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  have h5f0_sp : ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x16a0 =
      (ptsToUninit ((rb0.sp - 7408#64) + 0x5f0#64) 0x348 ∗ ptsToUninit ((rb0.sp - 7408#64) + 0x938#64) 32 ∗
        ptsToUninit ((rb0.sp - 7408#64) + 0x958#64) 0x1338) := by
    rw [ptsToUninit_add (m := 0x348) (n := 0x1358) (by decide), show ((rb0.sp - 7408#64) + 0x5f0#64) + 0x348#64 = (rb0.sp - 7408#64) + 0x938#64 by bv_omega,
      ptsToUninit_add (addr := (rb0.sp - 7408#64) + 0x938#64) (m := 32) (n := 0x1338) (by decide), show ((rb0.sp - 7408#64) + 0x938#64) + 32#64 = (rb0.sp - 7408#64) + 0x958#64 by bv_omega]
  sep_rw [Entails.of_eq h5f0_sp]
  refine reaches_materialize_uninit ((rb0.sp - 7408#64) + 0x938#64) 32 (by sep_frame; exact Entails.rfl) fun bs32 hl32 => ?_
  have hbs32 : ptsTo ((rb0.sp - 7408#64) + 0x938#64) .full bs32 =
      (ptsToU64 ((rb0.sp - 7408#64) + 0x938#64) .full (word64OfBytesLE bs32 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x940#64) .full (word64OfBytesLE (bs32.drop 8) 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x948#64) .full (word64OfBytesLE (bs32.drop 16) 0) ∗
        ptsToU64 ((rb0.sp - 7408#64) + 0x950#64) .full (word64OfBytesLE (bs32.drop 24) 0)) := by
    rw [split_ptsTo_word64 _ (n := 24) hl32, split_ptsTo_word64 _ (n := 16) (by simp [hl32]),
      split_ptsTo_word64 _ (n := 8) (by simp [hl32]), split_ptsTo_word64 _ (n := 0) (by simp [hl32]),
      List.eq_nil_of_length_eq_zero (by simp [hl32] : ((((bs32.drop 8).drop 8).drop 8).drop 8).length = 0),
      Carbon.ptsTo_nil, sepConj_emp]
    simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  sep_rw [Entails.of_eq hbs32]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_steps to 0x1558; sep_rw [Entails.of_eq hbs32.symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7408#64) + 0x938#64) 32 hl32 (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h5f0_sp.symm]; sym_bind_regs r1
  refine Reaches.mono_pre ?_
    (initiate_err_1558 (rb := r1) (Frame := Frame) sretPtr remotePtr localPtr sessPtr idPtr
      bundlePtr kpkClonePtr ourIk ourIdSk baseKp bundle selfS prev curr hpl hctx hm hs hsp0 hf_le
      hrem hsret_al hsret_48 hkpk_len rfl rfl rfl (by dsimp only [r1, speTagBaseWord]; decide)
      (by dsimp only [r1]; exact simdCsEq_of_cs hsimd hcs)
      (Entails.trans (sepConj_mono_left _ (spe_copy_tag_own m.Block sretPtr 10 hsret_48 (by decide)
        (by simp))) hwand))
  sep_perm

end LibsignalBinary.Proofs.Cli.HandshakeInitiate2a

