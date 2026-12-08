/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Bug02.Initiate1
import LibsignalBinary.Specifications.Curve25519
import VerifiedLibraries.RustStd
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b
import LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3

/-!
# Mutated `libsignal_cli_handshake::initiate` Stage 2 (`+0x03a8..+0x0b64`) (`Bug02.Initiate2`)

Proves the straight-line happy path of `Bug02`'s mutated `initiate` from `+0x03a8` (after
pre-checks) through ephemeral `baseKp` generation, `get_identity_key_pair` (`Ok(ourIk, ourIdSk)`),
`1568`-byte Kyber PK clone, `is_same_account`, `Bug02Params758` staging (`bundle.preKeyPublic = none`),
`192`-byte PQXDH `secrets` allocation, and DH1–DH3 (`dh1, dh2, dh3 ≠ 0`), arriving at `+0x0b64`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 200000

public section

namespace BugInjection.Proofs.Computational.Bug02.Initiate2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved AbiSpec AbiCallOk
  CodeAtomLoaded StackBelow Reaches emp regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128
  ptsToUninit fdCredit fsEntries emp_sepConj sepConj_emp sepConj_comm sepConj_assoc
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists sepExists_intro sepExists_elim
  sepExists_mono sepExists_sepConj_left pure_sepConj_intro_left pure_sepConj_elim_left
  sepImp sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Common (clampScalarBytes)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
)
open CryptoGames.RFC7748 (x25519Ref)
open CryptoGames.LibsignalSession (ShaCompress PublicKey PrivateKey KeyPair IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  listNatSum UninitSegments ptsToUninit_eq_segments
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  RustBoxSliceOwn PublicKeyAt PrivateKeyAt KeyPairAt IdentityKeyAt IdentityKeyPairAt
  ProtoSessionData SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  CliAddressOwn OptPreKeyIdAt OptPublicKeyAt PreKeyBundleData PreKeyBundleOwn DirOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (CurveAgreementResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  isSameAccountBool privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  identityStoreVtAtom getIdentityKeyPairFutVtAtom
  cliAddressOwn_to_protocolAddressOwn protocolAddressOwn_to_cliAddressOwn DynFutureVtableLoaded
  noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30 DirValidRead idKeyPairFileBytes
  evalGetIdentityKeyPair PollReadyIdentityKeyPairResultOwn BoxedFuture16SelfOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16SelfTraitSpec getIdentityKeyPairSpec getIdentityKeyPairPollSpec
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_strip_alloc_pure)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_v8_15 pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  SavedRegs96 split_ptsTo_word128 reaches_materialize_uninit reaches_blr_call
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate0 (
  initKeyPairFromRaw32 coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  clampScalar_toList_eq reaches_forget_boxed16Self
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate1 (
  regs_eq_of_fields simdCsEq_of_cs reaches_pers_extract reaches_clean_ctx sepImp_mp_swap
  split_ptsTo_word64_dq split_ptsTo_word128_dq publicKeyAt_as_wwq split_ptsTo_48_6x64
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b (
  drop_min_length_eq clampScalarBytes_split32
)
open LibsignalBinary.Proofs.Cli.HandshakeInitiate2b2 (mk_lens)
open BugInjection.Proofs.Computational.Bug02.Carve (bug02InitiateAtom)
open BugInjection.Proofs.Computational.Bug02.Initiate1 (
  Bug02InitiateEnv Bug02InitiateLocals Bug02WakerSlots
  bug02_vt_get_id_kp bug02_memcpy_uninit_ok bug02_dealloc_ok
  bug02_coins_fill_uninit_drop_ok bug02_rust_no_alloc_shim_ok bug02_rust_alloc_ok
)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  coinsFillUninitDropSpec_frameX16 coinsFillUninitDropSpec_frameX30
  privateKeyDerivePubBytesSpec_frameX16 privateKeyDerivePubBytesSpec_frameX30
  identityKeyIsSameAccountSpec_frameX16 identityKeyIsSameAccountSpec_frameX30
  privateKeyCalculateAgreementSpec_frameX16 privateKeyCalculateAgreementSpec_frameX30
  x25519Drop32CallSpec_frameX16 x25519Drop32CallSpec_frameX30
  boxed16SelfTraitSpec_frameX16 boxed16SelfTraitSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := rfl
@[local simp] private theorem word64_leBytes64_pair_0 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 0 = a := by simp
@[local simp] private theorem word64_leBytes64_pair_8 (a b : BitVec 64) :
    word64OfBytesLE (leBytes64 a ++ leBytes64 b) 8 = b := by simp
@[local simp] private theorem readSlice_leBytes64_pair_8 (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 8 8 = leBytes64 b := rfl
@[local simp] private theorem readSlice_7_0_4 (b0 b1 b2 b3 b4 b5 b6 : BitVec 8) :
    AtomSep.Pure.readSlice [b0, b1, b2, b3, b4, b5, b6] 0 4 = [b0, b1, b2, b3] := rfl
@[local simp] private theorem writeSlice_7_0 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 0 [b0, b1, b2, b3] =
      [b0, b1, b2, b3, u4, u5, u6] := rfl
@[local simp] private theorem writeSlice_7_3 (u0 u1 u2 u3 u4 u5 u6 b0 b1 b2 b3 : BitVec 8) :
    AtomSep.Pure.writeSlice [u0, u1, u2, u3, u4, u5, u6] 3 [b0, b1, b2, b3] =
      [u0, u1, u2, b0, b1, b2, b3] := rfl
@[local simp] private theorem leBytes32_word32_4 (x0 x1 x2 x3 : BitVec 8) :
    leBytes32 (word32OfBytesLE [x0, x1, x2, x3] 0) = [x0, x1, x2, x3] :=
  AtomSep.Pure.leBytes32_word32OfBytesLE (xs := [x0, x1, x2, x3]) (off := 0) (by simp)
@[local simp] private theorem truncate8_zeroExtend64 (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 64 b) = b := by bv_omega

private theorem uninit_seg (a : BitVec 64) (ns : List Nat) {N : Nat}
    (hsum : listNatSum ns = N := by decide) (hb : listNatSum ns ≤ 2 ^ 64 := by decide) :
    ptsToUninit a N = UninitSegments a ns :=
  hsum ▸ ptsToUninit_eq_segments ns a hb

/-! ## 1. `Bug02Params758` (`-0x10`-Shifted Staged Initiator Parameters) -/

/-- Staged `InitiatorParameters` + `baseKp` + `preKeyId` + `1568`-byte `kpkClone` ownership
across `spF + 0x288 .. spF + 0x5c8` (`0x340 = 832` B) in `Bug02`'s `7392`-byte frame. -/
@[expose] def Bug02Params758 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfSession : Bool) : SepProp :=
  ⌜kpkClonePtr ≠ 0#64 ∧ kpkClonePtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
  KeyPairAt (spF + 0x288#64) .full baseKp ∗ ptsToUninit (spF + 0x2c8#64) 0x28 ∗
  OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗ ptsToUninit (spF + 0x2f8#64) 0x40 ∗
  IdentityKeyPairAt (spF + 0x338#64) .full ourIk ourIdSk ∗ KeyPairAt (spF + 0x378#64) .full baseKp ∗
  IdentityKeyAt (spF + 0x3b8#64) .full bundle.identityKey ∗
  PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
  PublicKeyAt (spF + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
  ptsToU64 (spF + 0x418#64) .full kpkClonePtr ∗ ptsToU64 (spF + 0x420#64) .full 1568#64 ∗
  OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic ∗
  ptsToU8 (spF + 0x449#64) .full (if selfSession then 1#8 else 0#8) ∗
  ptsToUninit (spF + 0x44a#64) 0x17e ∗
  ptsTo kpkClonePtr .full bundle.kyberPreKeyPublicRaw ∗ m.Block kpkClonePtr 1568

/-! ## 2. Private Layout Splitters, Lenses, & Byte Helpers -/

section Private

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem}
  {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}

private theorem getD_of_drop_cons {bs rest : List (BitVec 8)} {k : Nat} {b d : BitVec 8}
    (h : bs.drop k = b :: rest) : bs.getD k d = b := by
  rw [List.getD_eq_getElem?_getD, show bs[k]? = (bs.drop k)[0]? by simp [List.getElem?_drop], h]; rfl

private theorem split32_qpair (p : BitVec 64) (d : Dfrac) (bs : List (BitVec 8)) (h : bs.length = 32) :
    ptsTo p d bs =
      (ptsToU128 p d (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) d (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128_dq p d (n := 16) h, split_ptsTo_word128_dq (p + 16#64) d (n := 0) (by simp [h]),
    List.eq_nil_of_length_eq_zero (by simp [h] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

private theorem optPreKeyIdAt_reloc_u64 (src dst : BitVec 64) (dq : Dfrac) (opt : Option (BitVec 32))
    (hdst : dst.toNat + 8 ≤ 2 ^ 64) :
    OptPreKeyIdAt src dq opt ⊢ ∃ₛ w : BitVec 64,
      ptsToU64 src dq w ∗ (ptsToU64 src dq w -∗ OptPreKeyIdAt src dq opt) ∗
      (ptsToU64 dst .full w -∗ OptPreKeyIdAt dst .full opt) := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt]; refine sepExists_elim fun t4 => pure_sepConj_elim_left fun ⟨hs, hl4⟩ => ?_
    let bs8 := leBytes32 0#32 ++ t4
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 0#32 ∗ ptsTo (p + 4#64) d t4) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 0#32) (bs2 := t4) (by simp [hl4])).symm
      rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) (by simp [hl4]),
        List.eq_nil_of_length_eq_zero (by simp [bs8, hl4] : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq]
      exact Entails.trans (by rw [pure_eq_emp ⟨hs, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
    · rw [emp_sepConj, ← hjoin dst .full]
      exact Entails.trans (by rw [pure_eq_emp ⟨hdst, hl4⟩, emp_sepConj]; exact Entails.rfl) (sepExists_intro _ t4)
  | some id =>
    dsimp only [OptPreKeyIdAt]; refine pure_sepConj_elim_left fun hs => ?_
    let bs8 := leBytes32 1#32 ++ leBytes32 id
    have hjoin : ∀ (p : BitVec 64) (d : Dfrac),
        (ptsToU32 p d 1#32 ∗ ptsToU32 (p + 4#64) d id) = ptsToU64 p d (word64OfBytesLE bs8 0) := fun p d => by
      have ha := (ptsTo_append (addr := p) (dq := d) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
      rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at ha
      dsimp only [ptsToU32]; rw [ha, split_ptsTo_word64_dq p d (n := 0) rfl,
        List.eq_nil_of_length_eq_zero (rfl : (bs8.drop 8).length = 0), AtomSep.ptsTo_nil, sepConj_emp]
    rw [hjoin src dq]; refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE bs8 0))
    conv_lhs => rw [← sepConj_emp (ptsToU64 src dq _), ← sepConj_emp (ptsToU64 src dq _ ∗ emp)]
    rw [sepConj_assoc]; refine sepConj_mono_right _ (sepConj_mono (sepImp_intro ?_) (sepImp_intro ?_))
    · rw [emp_sepConj, ← hjoin src dq, pure_eq_emp hs, emp_sepConj]; exact Entails.rfl
    · rw [emp_sepConj, ← hjoin dst .full, pure_eq_emp hdst, emp_sepConj]; exact Entails.rfl

private theorem fold_initKeyPairFromRaw32 (p : BitVec 64) {raw : List (BitVec 8)}
    (h32 : raw.length = 32) (hp : p.toNat + 64 ≤ 2 ^ 64) :
    (ptsTo p .full (CryptoGames.RFC7748.x25519Pubkey (clampScalarBytes raw)) ∗
      ptsTo (p + 32#64) .full (clampScalarBytes raw)) ⊢
    KeyPairAt p .full (initKeyPairFromRaw32 raw h32) := by
  have hc := clampScalar_toList_eq h32
  dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt, initKeyPairFromRaw32]
  rw [pure_eq_emp hp, pure_eq_emp (by omega), pure_eq_emp (by bv_omega)]
  simp only [emp_sepConj, hc]; exact Entails.rfl

private theorem preKeyBundle_spk_preKeyId (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
        OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) ∗
      ((PublicKeyAt (ptr + 0x18#64) dq b.signedPreKeyPublic ∗
        OptPreKeyIdAt (ptr + 0x70#64) dq b.preKeyId) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
    pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1)
  refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_ik_kpk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      (RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) ∗
      ((RustBoxSliceOwn block (ptr + 0x58#64) dq b.kyberPreKeyPublicRaw ∗
        IdentityKeyAt (ptr + 0x78#64) dq b.identityKey) -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
    pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1)
  refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem preKeyBundle_opk (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (b : PreKeyBundleData) :
    PreKeyBundleOwn block ptr dq b ⊢
      OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic ∗
      (OptPublicKeyAt (ptr + 0x9c#64) dq b.preKeyPublic -∗ PreKeyBundleOwn block ptr dq b) := by
  unfold PreKeyBundleOwn
  refine sepExists_elim fun p1 => sepExists_elim fun p2 => sepExists_elim fun p3 =>
    pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ p1)
  refine Entails.trans ?_ (sepExists_intro _ p2)
  refine Entails.trans ?_ (sepExists_intro _ p3)
  rw [pure_eq_emp hp, emp_sepConj]; sep_perm

private theorem rustBoxSlice_1568_lens (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (hlen : bs.length = 1568) :
    RustBoxSliceOwn block ptr dq bs ⊢ ∃ₛ bufPtr : BitVec 64,
      ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat + 1568 ≤ 2 ^ 64⌝ ∗
      ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗
      ((ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs) -∗
        RustBoxSliceOwn block ptr dq bs) := by
  unfold RustBoxSliceOwn
  refine sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨hp16, _, hne, hbnd⟩ => ?_
  simp only [hlen, show (1568 = 0) = False by decide, ↓reduceIte] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ bufPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]
  let Extra := if dq = .full then block bufPtr 1568 else emp
  refine Entails.trans
    (by dsimp only [Extra]; sep_perm :
      _ ⊢ ptsToU64 ptr dq bufPtr ∗ ptsToU64 (ptr + 8#64) dq 1568#64 ∗ ptsTo bufPtr dq bs ∗ Extra)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))))
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hp16, by decide, hne, hbnd⟩, emp_sepConj]; dsimp only [Extra]; sep_perm

private theorem repack_48_32_16 {bs32 bs16 : List (BitVec 8)}
    (h32 : bs32.length = 32) (h16 : bs16.length = 16) :
    let bs48 := bs32 ++ bs16
    (leBytes64 (word64OfBytesLE bs48 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 8) 0)) ++
      (leBytes64 (word64OfBytesLE (bs48.drop 16) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 24) 0)) = bs32 ∧
    leBytes64 (word64OfBytesLE (bs48.drop 32) 0) ++ leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16 := by
  intro bs48
  have w0 : leBytes64 (word64OfBytesLE bs48 0) = bs32.take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.take_append_of_le_length (by omega)]
  have w1 : leBytes64 (word64OfBytesLE (bs48.drop 8) 0) = (bs32.drop 8).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w2 : leBytes64 (word64OfBytesLE (bs48.drop 16) 0) = (bs32.drop 16).take 8 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32])]
  have w3 : leBytes64 (word64OfBytesLE (bs48.drop 24) 0) = bs32.drop 24 := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [bs48, h32, h16]), List.drop_zero,
      List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [h32]),
      List.take_of_length_le (by simp [h32])]
  have hdrop32 : bs48.drop 32 = bs16 := by simp [bs48, h32]
  have w4 : leBytes64 (word64OfBytesLE (bs48.drop 32) 0) = bs16.take 8 := by
    rw [hdrop32, AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
  have w5 : leBytes64 (word64OfBytesLE (bs48.drop 40) 0) = bs16.drop 8 := by
    rw [show bs48.drop 40 = bs16.drop 8 by rw [show (40 : Nat) = 32 + 8 from rfl, ← List.drop_drop, hdrop32],
      AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [h16]), List.drop_zero, List.take_of_length_le (by simp [h16])]
  refine ⟨?_, by rw [w4, w5, List.take_append_drop]⟩; rw [w0, w1, w2, w3]
  have t2 : (bs32.drop 16).take 8 ++ bs32.drop 24 = bs32.drop 16 := by
    simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 16)
  have t1 : (bs32.drop 8).take 8 ++ bs32.drop 16 = bs32.drop 8 := by
    simpa [List.drop_drop] using List.take_append_drop 8 (bs32.drop 8)
  rw [t2, List.append_assoc, t1, List.take_append_drop]

private theorem split_idKp_poll_some (sret dst : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (hdst : dst.toNat + 64 ≤ 2 ^ 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 : BitVec 8, ∃ ikTail25 skHead7 mid16 : List (BitVec 8),
      ∃ w55 : BitVec 64, ∃ a63 : BitVec 8,
      ikTail25.length = 25 ∧ skHead7.length = 7 ∧ mid16.length = 16 ∧
      ((ptsToU8 sret .full 0#8 ∗ IdentityKeyPairAt (sret + 1#64) .full ourIk ourIdSk) ⊢
        ptsTo sret .full [0#8, a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo (sret + 8#64) .full ((ikTail25 ++ skHead7) ++ mid16) ∗
        ptsToU64 (sret + 0x38#64) .full w55 ∗ ptsToU8 (sret + 0x40#64) .full a63) ∧
      ((ptsTo dst .full [a0, a1, a2, a3, a4, a5, a6] ∗ ptsTo (dst + 7#64) .full (ikTail25 ++ skHead7)) ⊢
        PublicKeyAt dst .full ourIk.publicKey ∗ ptsTo (dst + 32#64) .full skHead7) ∧
      ((ptsTo (dst + 32#64) .full skHead7 ∗ ptsTo (dst + 39#64) .full mid16 ∗
        ptsToU64 (dst + 55#64) .full w55 ∗ ptsToU8 (dst + 63#64) .full a63) ⊢
        PrivateKeyAt (dst + 32#64) .full ourIdSk) := by
  have hik32 : ourIk.publicKey.bytes.toList.length = 32 := ourIk.publicKey.bytes.2
  have hsk32 : ourIdSk.bytes.toList.length = 32 := ourIdSk.bytes.2
  rcases h_ik : ourIk.publicKey.bytes.toList with
    _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, ikTail25⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; rw [h_ik] at hik32; simp at hik32; done)
  have hl25 : ikTail25.length = 25 := by rw [h_ik] at hik32; simp at hik32; omega
  let skBs := ourIdSk.bytes.toList
  let skHead7 := skBs.take 7; let mid16 := (skBs.drop 7).take 16
  let w55 := word64OfBytesLE (skBs.drop 23) 0; let a63 := skBs.getD 31 0#8
  have hl7 : skHead7.length = 7 := by simp [skHead7, skBs, hsk32]
  have hl16 : mid16.length = 16 := by simp [mid16, skBs, hsk32]
  have hw55 : leBytes64 w55 = (skBs.drop 23).take 8 := by
    simpa only [List.drop_zero] using
      AtomSep.Pure.leBytes64_word64OfBytesLE (xs := skBs.drop 23) (off := 0) (by simp [skBs, hsk32])
  have ha63 : [a63] = skBs.drop 31 := by
    rcases h31 : skBs.drop 31 with _ | ⟨b31, rest⟩
    · exfalso; simpa [skBs, hsk32] using congrArg List.length h31
    have hr0 : rest = [] := by simpa [skBs, hsk32] using congrArg List.length h31
    dsimp only [a63]; rw [getD_of_drop_cons h31, hr0]
  have hsk_eq : skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63] = skBs := by
    rw [hw55, ha63]
    have t3 : (skBs.drop 23).take 8 ++ skBs.drop 31 = skBs.drop 23 := by
      simpa [List.drop_drop] using List.take_append_drop 8 (skBs.drop 23)
    have t2 : mid16 ++ skBs.drop 23 = skBs.drop 7 := by
      simpa [mid16, List.drop_drop] using List.take_append_drop 16 (skBs.drop 7)
    simp only [List.append_assoc, t3, t2, skHead7, List.take_append_drop]
  refine ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16, ?_, ?_, ?_⟩
  · dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜(sret + 1#64).toNat + 64 ≤ 2 ^ 64⌝ ∗ (⌜(sret + 1#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
        (⌜((sret + 1#64) + 32#64).toNat + 32 ≤ 2 ^ 64⌝ ∗ (ptsToU8 sret .full 0#8 ∗
          ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
          ptsTo ((sret + 1#64) + 32#64) .full ourIdSk.bytes.toList))))
      (pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ => ?_)
    change (ptsTo sret .full [0#8] ∗ ptsTo (sret + 1#64) .full ourIk.publicKey.bytes.toList ∗
      ptsTo ((sret + 1#64) + 32#64) .full skBs) ⊢ _
    rw [h_ik, show (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: ikTail25) =
      [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25 from rfl, ← hsk_eq]
    have j1 := (ptsTo_append (addr := sret + 1#64) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25)
      (bs2 := skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at j1
    have j0 := (ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8])
      (bs2 := ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++ (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63]))
      (by simp [hl25, hl7, hl16])).symm
    rw [show BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length = 1#64 from rfl] at j0
    have s1 := ptsTo_append (addr := sret) (dq := .full) (bs1 := [0#8, a0, a1, a2, a3, a4, a5, a6])
      (bs2 := ((ikTail25 ++ skHead7) ++ mid16) ++ (leBytes64 w55 ++ [a63])) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ([0#8, a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 8#64 from rfl] at s1
    have s2 := ptsTo_append (addr := sret + 8#64) (dq := .full)
      (bs1 := (ikTail25 ++ skHead7) ++ mid16) (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl25, hl7, hl16])
    rw [show BitVec.ofNat 64 ((ikTail25 ++ skHead7) ++ mid16).length = 48#64 by simp [hl25, hl7, hl16],
      show (sret + 8#64) + 48#64 = sret + 0x38#64 by bv_omega] at s2
    have s3 := ptsTo_append (addr := sret + 0x38#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl,
      show (sret + 0x38#64) + 8#64 = sret + 0x40#64 by bv_omega] at s3
    dsimp only [ptsToU64, ptsToU8]
    rw [j1, j0, show [0#8] ++ (([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) ++
        (skHead7 ++ mid16 ++ leBytes64 w55 ++ [a63])) =
        [0#8, a0, a1, a2, a3, a4, a5, a6] ++ (((ikTail25 ++ skHead7) ++ mid16) ++
        (leBytes64 w55 ++ [a63])) by simp [List.append_assoc], s1, s2, s3]; sep_perm
  · dsimp only [PublicKeyAt]; rw [pure_eq_emp (by omega : dst.toNat + 32 ≤ 2 ^ 64), emp_sepConj, h_ik]
    have j := (ptsTo_append (addr := dst) (dq := .full) (bs1 := [a0, a1, a2, a3, a4, a5, a6])
      (bs2 := ikTail25 ++ skHead7) (by simp [hl25, hl7])).symm
    have s := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := [a0, a1, a2, a3, a4, a5, a6] ++ ikTail25) (bs2 := skHead7) (by simp [hl25, hl7])
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] : List (BitVec 8)).length = 7#64 from rfl] at j
    rw [show BitVec.ofNat 64 ([a0, a1, a2, a3, a4, a5, a6] ++ ikTail25).length = 32#64 by simp [hl25]] at s
    rw [j, ← List.append_assoc, s]; exact Entails.rfl
  · dsimp only [PrivateKeyAt, ptsToU64, ptsToU8]
    rw [pure_eq_emp (by bv_omega : (dst + 32#64).toNat + 32 ≤ 2 ^ 64), emp_sepConj]
    change _ ⊢ ptsTo (dst + 32#64) .full skBs; rw [← hsk_eq]
    have j3 := (ptsTo_append (addr := dst + 55#64) (dq := .full) (bs1 := leBytes64 w55) (bs2 := [a63]) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes64 w55).length = 8#64 from rfl,
      show (dst + 55#64) + 8#64 = dst + 63#64 by bv_omega] at j3
    have j2 := (ptsTo_append (addr := dst + 39#64) (dq := .full) (bs1 := mid16)
      (bs2 := leBytes64 w55 ++ [a63]) (by simp [hl16])).symm
    rw [show BitVec.ofNat 64 mid16.length = 16#64 by simp [hl16],
      show (dst + 39#64) + 16#64 = dst + 55#64 by bv_omega] at j2
    have j1 := (ptsTo_append (addr := dst + 32#64) (dq := .full) (bs1 := skHead7)
      (bs2 := mid16 ++ (leBytes64 w55 ++ [a63])) (by simp [hl7, hl16])).symm
    rw [show BitVec.ofNat 64 skHead7.length = 7#64 by simp [hl7],
      show (dst + 32#64) + 7#64 = dst + 39#64 by bv_omega] at j1
    rw [j3, j2, j1]; simp only [List.append_assoc]; exact Entails.rfl

private theorem obtain_bytes7 {bs : List (BitVec 8)} (h : bs.length = 7) :
    ∃ b0 b1 b2 b3 b4 b5 b6, bs = [b0, b1, b2, b3, b4, b5, b6] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | _⟩⟩⟩⟩⟩⟩⟩
    <;> try (exfalso; simp at h; done)
  exact ⟨b0, b1, b2, b3, b4, b5, b6, rfl⟩

private theorem reaches_opt_drop_55c {P Frame : SepProp} {rb : MachineRegs} {dropFn : BitVec 64}
    {rem : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded bug02InitiateAtom pl)
    (hdrop : AbiCallOk onExit dropFn ctx noopRetSpec) (hsp : rb.sp.toNat % 16 = 0) (hx8 : rb.x8 = dropFn)
    (hpre : P ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp rem ∗ Frame)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x568#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp rem ∗ Frame) post) :
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x55c#64) P post := by
  have _ := hcode; refine Reaches.mono_pre hpre ?_
  rw [regs_eq_of_fields rb { rb with x8 := dropFn } (h8 := hx8)]; sym_branch hbr
  · sym_bind_regs r0; exact hcont r0 (by constructor <;> rfl)
  · sym_steps; sym_step; sym_bind_regs rC
    exact reaches_blr_call (Frame := Frame) (rb := rC) (cap := rem)
      (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x568#64) hdrop hsp rfl (Nat.zero_le rem)
      (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
      fun rb' hcs => Reaches.mono_pre (by dsimp only [noopRetSpec]; rw [show rC.sp = rb.sp from rfl, emp_sepConj]; sep_perm)
        (hcont rb' (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs))

private theorem ok_5e0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5e0#64) 0x1010 =
      (ptsToUninit (spF + 0x5e0#64) 0x158 ∗ ptsToUninit (spF + 0x738#64) 8 ∗
        ptsToUninit (spF + 0x740#64) 1 ∗ ptsToUninit (spF + 0x741#64) 7 ∗
        ptsToUninit (spF + 0x748#64) 7 ∗ ptsToUninit (spF + 0x74f#64) 0xea1) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x5e0#64) [0x158, 8, 1, 7, 7, 0xea1] (N := 0x1010)

private theorem ok_2ff_join (spF : BitVec 64) {w0 w1 w2 w3 : BitVec 64} {bs32 : List (BitVec 8)}
    (h : (leBytes64 w0 ++ leBytes64 w1) ++ (leBytes64 w2 ++ leBytes64 w3) = bs32) :
    (ptsTo (spF + 0x2ff#64) .full (leBytes64 w0 ++ leBytes64 w1) ∗
      ptsTo (spF + 0x30f#64) .full (leBytes64 w2 ++ leBytes64 w3)) =
    ptsTo (spF + 0x2ff#64) .full bs32 := by
  have j := (ptsTo_append (addr := spF + 0x2ff#64) (dq := .full)
    (bs1 := leBytes64 w0 ++ leBytes64 w1) (bs2 := leBytes64 w2 ++ leBytes64 w3) (by simp)).symm
  rw [show BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1).length = 16#64 from rfl,
    show (spF + 0x2ff#64) + 16#64 = spF + 0x30f#64 by bv_omega, h] at j
  exact j

private theorem spF_5e0_split (spF : BitVec 64) :
    ptsToUninit (spF + 0x5e0#64) 0x16a0 =
      (ptsToUninit (spF + 0x5e0#64) 0x180 ∗ ptsToUninit (spF + 0x760#64) 16 ∗ ptsToUninit (spF + 0x770#64) 16 ∗
        ptsToUninit (spF + 0x780#64) 0x190 ∗ ptsToUninit (spF + 0x910#64) 16 ∗ ptsToUninit (spF + 0x920#64) 16 ∗
        ptsToUninit (spF + 0x930#64) 0x80 ∗ ptsToUninit (spF + 0x9b0#64) 16 ∗ ptsToUninit (spF + 0x9c0#64) 16 ∗
        ptsToUninit (spF + 0x9d0#64) 0x600 ∗ ptsToUninit (spF + 0xfd0#64) 16 ∗ ptsToUninit (spF + 0xfe0#64) 16 ∗
        ptsToUninit (spF + 0xff0#64) 16 ∗ ptsToUninit (spF + 0x1000#64) 16 ∗ ptsToUninit (spF + 0x1010#64) 0x5e0 ∗
        ptsToUninit (spF + 0x15f0#64) 16 ∗ ptsToUninit (spF + 0x1600#64) 16 ∗ ptsToUninit (spF + 0x1610#64) 16 ∗
        ptsToUninit (spF + 0x1620#64) 16 ∗ ptsToUninit (spF + 0x1630#64) 0x650) := by
  simpa only [UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc] using
    uninit_seg (spF + 0x5e0#64)
      [0x180, 16, 16, 0x190, 16, 16, 0x80, 16, 16, 0x600, 16, 16, 16, 16, 0x5e0, 16, 16, 16, 16, 0x650] (N := 0x16a0)

private theorem reaches_forget_pubKey {pc : BitVec 64} {P R : SepProp} (p : BitVec 64) (pk : PublicKey)
    {post : BitVec 64 → SepProp} (hperm : P ⊢ PublicKeyAt p .full pk ∗ R)
    (hk : Reaches onExit pc (ptsToUninit p 32 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [PublicKeyAt]; simp only [sepConj_assoc]
  exact Reaches.pure_left fun _ => reaches_forget_ptsTo_len p 32 (List.Vector.toList_length pk.bytes) (by sep_frame) hk

private theorem reaches_cleanup_684 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (spF : BitVec 64) (baseKp : KeyPair) (spk : PublicKey) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (w2e8 : BitVec 64) (h288_64 : (spF + 0x288#64).toNat + 64 ≤ 2 ^ 64)
    (h288_pub : (spF + 0x288#64).toNat + 32 ≤ 2 ^ 64) (h288_priv : ((spF + 0x288#64) + 32#64).toNat + 32 ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsToU128 (spF + 0x288#64) .full (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x298#64) .full (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2a8#64) .full (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2b8#64) .full (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0) ∗
      ptsToU128 (spF + 0x2c8#64) .full (word128OfBytesLE spk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x2d8#64) .full (word128OfBytesLE (spk.bytes.toList.drop 16) 0) ∗
      ptsToU64 (spF + 0x2e8#64) .full w2e8 ∗ IdentityKeyAt (spF + 0x2f8#64) .full ourIk ∗
      ptsToU128 (spF + 0x318#64) .full (word128OfBytesLE ourIdSk.bytes.toList 0) ∗
      ptsToU128 (spF + 0x328#64) .full (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0) ∗
      ptsToUninit (spF + 0x338#64) 0x290) ∗ R)
    (hk : Reaches onExit pc (KeyPairAt (spF + 0x288#64) .full baseKp ∗
      ptsToUninit (spF + 0x2c8#64) 0x28 ∗ ptsToUninit (spF + 0x2f8#64) 0x2d0 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair (spF + 0x288#64) .full baseKp.publicKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair (spF + 0x2a8#64) .full baseKp.privateKey.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair (spF + 0x2c8#64) .full spk.bytes.toList (by simp)).symm)]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair (spF + 0x318#64) .full ourIdSk.bytes.toList (by simp)).symm)]
  have hfold_bkp : (ptsTo (spF + 0x288#64) .full baseKp.publicKey.bytes.toList ∗
      ptsTo (spF + 0x2a8#64) .full baseKp.privateKey.bytes.toList) ⊢ KeyPairAt (spF + 0x288#64) .full baseKp := by
    dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
    rw [pure_eq_emp h288_64, pure_eq_emp h288_pub, pure_eq_emp h288_priv]
    simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_bkp (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := spk.bytes.toList) (spF + 0x2c8#64) 32 (by simp) (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 (spF + 0x2e8#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_pubKey (spF + 0x2f8#64) ourIk.publicKey (by dsimp only [IdentityKeyAt]; sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := ourIdSk.bytes.toList) (spF + 0x318#64) 32 (by simp) (by sep_frame; exact Entails.rfl) ?_))))
  have hm1 := uninit_seg (spF + 0x2c8#64) [32, 8] (N := 0x28)
  have hm2 := uninit_seg (spF + 0x2f8#64) [32, 32, 0x290] (N := 0x2d0)
  exact Reaches.mono_pre (by rw [hm1, hm2]; dsimp only [UninitSegments]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm) hk

private theorem reaches_reset_5e0_16a0 {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp} (spF : BitVec 64)
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 : BitVec 128}
    (hperm : P ⊢ (ptsToUninit (spF + 0x5e0#64) 0x180 ∗ ptsToU128 (spF + 0x760#64) .full v1 ∗ ptsToU128 (spF + 0x770#64) .full v2 ∗
      ptsToUninit (spF + 0x780#64) 0x190 ∗ ptsToU128 (spF + 0x910#64) .full v3 ∗ ptsToU128 (spF + 0x920#64) .full v4 ∗
      ptsToUninit (spF + 0x930#64) 0x80 ∗ ptsToU128 (spF + 0x9b0#64) .full v5 ∗ ptsToU128 (spF + 0x9c0#64) .full v6 ∗
      ptsToUninit (spF + 0x9d0#64) 0x600 ∗ ptsToU128 (spF + 0xfd0#64) .full v7 ∗ ptsToU128 (spF + 0xfe0#64) .full v8 ∗
      ptsToU128 (spF + 0xff0#64) .full v9 ∗ ptsToU128 (spF + 0x1000#64) .full v10 ∗ ptsToUninit (spF + 0x1010#64) 0x5e0 ∗
      ptsToU128 (spF + 0x15f0#64) .full v11 ∗ ptsToU128 (spF + 0x1600#64) .full v12 ∗ ptsToU128 (spF + 0x1610#64) .full v13 ∗
      ptsToU128 (spF + 0x1620#64) .full v14 ∗ ptsToUninit (spF + 0x1630#64) 0x650) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ R) post) : Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [ptsToU128]
  refine reaches_forget_ptsTo_len (bs := leBytes128 v1) (spF + 0x760#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes128 v2) (spF + 0x770#64) 16 rfl (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len (bs := leBytes128 v3) (spF + 0x910#64) 16 rfl (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len (bs := leBytes128 v4) (spF + 0x920#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len (bs := leBytes128 v5) (spF + 0x9b0#64) 16 rfl (by sep_frame; exact Entails.rfl)
            (reaches_forget_ptsTo_len (bs := leBytes128 v6) (spF + 0x9c0#64) 16 rfl (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len (bs := leBytes128 v7) (spF + 0xfd0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                (reaches_forget_ptsTo_len (bs := leBytes128 v8) (spF + 0xfe0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                  (reaches_forget_ptsTo_len (bs := leBytes128 v9) (spF + 0xff0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                    (reaches_forget_ptsTo_len (bs := leBytes128 v10) (spF + 0x1000#64) 16 rfl (by sep_frame; exact Entails.rfl)
                      (reaches_forget_ptsTo_len (bs := leBytes128 v11) (spF + 0x15f0#64) 16 rfl (by sep_frame; exact Entails.rfl)
                        (reaches_forget_ptsTo_len (bs := leBytes128 v12) (spF + 0x1600#64) 16 rfl (by sep_frame; exact Entails.rfl)
                          (reaches_forget_ptsTo_len (bs := leBytes128 v13) (spF + 0x1610#64) 16 rfl (by sep_frame; exact Entails.rfl)
                            (reaches_forget_ptsTo_len (bs := leBytes128 v14) (spF + 0x1620#64) 16 rfl (by sep_frame; exact Entails.rfl)
                              (Reaches.mono_pre (by rw [spF_5e0_split spF]; sep_perm) hk))))))))))))))

private theorem pull_pure_mid {A : SepProp} {P : Prop} {B Q : SepProp} (h : P → A ∗ B ⊢ Q) :
    A ∗ ⌜P⌝ ∗ B ⊢ Q := by
  rw [← sepConj_assoc, sepConj_comm A, sepConj_assoc]; exact pure_sepConj_elim_left h

private theorem params758_dh_lens (m : MallocngIface onExit pl) (spF kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool) :
    Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ⊢
      (PrivateKeyAt (spF + 0x358#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x398#64) .full baseKp.privateKey ∗
        PublicKeyAt (spF + 0x3b8#64) .full bundle.identityKey.publicKey ∗
        PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
        OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic) ∗
      ((PrivateKeyAt (spF + 0x358#64) .full ourIdSk ∗ PrivateKeyAt (spF + 0x398#64) .full baseKp.privateKey ∗
          PublicKeyAt (spF + 0x3b8#64) .full bundle.identityKey.publicKey ∗
          PublicKeyAt (spF + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
          OptPublicKeyAt (spF + 0x428#64) .full bundle.preKeyPublic) -∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS) := by
  unfold Bug02Params758 IdentityKeyPairAt KeyPairAt IdentityKeyAt; conv_lhs => simp only [sepConj_assoc]
  refine pure_sepConj_elim_left fun h0 => ?_; rw [pure_eq_emp h0]; simp only [emp_sepConj]
  refine pure_sepConj_elim_left fun h1 => ?_; rw [pure_eq_emp h1]; simp only [emp_sepConj]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h2 => ?_; rw [pure_eq_emp h2]; simp only [emp_sepConj]; conv_lhs => simp only [sepConj_assoc]
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine pull_pure_mid fun h3 => ?_; rw [pure_eq_emp h3]; simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]
  refine mk_lens (by sep_frame; exact Entails.rfl) ?_; sep_perm

private theorem curveAgr_ok_open (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (pa sa : Nat) (sret : BitVec 64) (sk : PrivateKey) (pk : PublicKey)
    (hok : ((x25519Ref sk.bytes pk.bytes).toList == List.replicate 32 0#8) = false) :
    CurveAgreementResultOwn heap block pa sa sret sk pk ⊢ ∃ₛ dhPtr : BitVec 64,
      ⌜dhPtr ≠ 0#64 ∧ dhPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 sret .full 0#64 ∗ ptsToU64 (sret + 8#64) .full dhPtr ∗ ptsToU64 (sret + 16#64) .full 32#64 ∗
      ptsTo dhPtr .full (x25519Ref sk.bytes pk.bytes).toList ∗ block dhPtr 32 ∗
      heap (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32) := by
  dsimp only [CurveAgreementResultOwn]; rw [hok]; simp only [Bool.false_eq_true, ↓reduceIte]
  refine pure_sepConj_elim_left fun _ => ?_; unfold RustBoxSliceOwn
  rw [← sepConj_assoc, sepConj_comm (ptsToU64 sret .full 0#64), sepConj_assoc, sepExists_sepConj_left]
  refine sepExists_elim fun dhPtr => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨_, _, hne, hbnd⟩ => ?_
  have hl32 : (x25519Ref sk.bytes pk.bytes).toList.length = 32 := (x25519Ref sk.bytes pk.bytes).2
  simp only [hl32, show (32 = 0) = False by decide, ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd] at hbnd ⊢
  refine Entails.trans ?_ (sepExists_intro _ dhPtr); rw [pure_eq_emp ⟨hne, hbnd⟩, emp_sepConj]; sep_perm

private theorem reaches_forget_15f0 {pc p : BitVec 64} {w0 w1 w2 : BitVec 64}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗ F)
    (hcont : Reaches onExit pc (ptsToUninit p 24 ∗ F) post) : Reaches onExit pc P post := by
  refine reaches_forget_u64 p w0 (Entails.trans h (by sep_perm)) ?_
  refine reaches_forget_u64 (p + 8#64) w1 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (p + 16#64) w2 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit p 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by simp only [Nat.reduceAdd]; sep_perm) hcont

private theorem reaches_forget_privKey {pc p : BitVec 64} {sk : PrivateKey}
    {P F : SepProp} {post : BitVec 64 → SepProp}
    (h : P ⊢ PrivateKeyAt p .full sk ∗ F) (hcont : Reaches onExit pc (ptsToUninit p 32 ∗ F) post) :
    Reaches onExit pc P post := by
  refine reaches_apply_sub
    (show PrivateKeyAt p .full sk ⊢ ⌜p.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo p .full sk.bytes.toList from Entails.rfl) h ?_
  sym_open_inv as ⟨_⟩
  exact reaches_forget_ptsTo_len p 32 (bs := sk.bytes.toList) (List.Vector.toList_length _) (by sep_frame) hcont

private theorem ptsTo_append_len (p : BitVec 64) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (h1 : bs1.length = n) (hsum : n + bs2.length ≤ 2 ^ 64) :
    (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 n) .full bs2) = ptsTo p .full (bs1 ++ bs2) := by
  have j := (ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)).symm
  rw [h1] at j; exact j

private theorem ptsTo_32_u128_pair (p : BitVec 64) (bs : List (BitVec 8)) (hl : bs.length = 32) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗ ptsToU128 (p + 16#64) .full (word128OfBytesLE (bs.drop 16) 0)) := by
  rw [split_ptsTo_word128 p (n := 16) hl, split_ptsTo_word128 (p + 16#64) (n := 0) (by simp [hl]),
    List.eq_nil_of_length_eq_zero (by simp [hl] : ((bs.drop 16).drop 16).length = 0), AtomSep.ptsTo_nil, sepConj_emp]

/-! ## 3. Step 2a: Ephemeral `baseKp` (`+0x03a8..+0x0438`) & `get_identity_key_pair` (`+0x0438..+0x05e4`) -/

set_option maxHeartbeats 600000 in
private theorem bug02_base_kp_3a8_to_438 {rb0 r1 : MachineRegs} {rem : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqB dqTape : Dfrac} (bundle : PreKeyBundleData) (tape0 : List (BitVec 8)) {Keep : SepProp}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat) (hrem : 128 + pops.callStack ≤ rem)
    (hsp : r1.sp = rb0.sp - 7392#64) (hx0 : r1.x0 = (rb0.sp - 7392#64) + 0x15f0#64) (hx1 : r1.x1 = 32#64)
    (hx19 : r1.x19 = sretPtr) (hx21 : r1.x21 = (rb0.sp - 7392#64) + 0x288#64)
    (hx23 : r1.x23 = (rb0.sp - 7392#64) + 0x80#64) (hx29 : r1.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hv0 : r1.simd.v0 = 0#128) (hsimd : SimdCsEq rb0 r1)
    (hk : ∀ (r2 : MachineRegs), let spF := rb0.sp - 7392#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      r2.sp = spF → r2.x0 = idPtr → r2.x8 = pl.atomAddr identityStoreVtAtom.id → r2.x19 = sretPtr →
      r2.x20 = spF + 0x8a0#64 → r2.x21 = spF + 0x288#64 → r2.x23 = spF + 0x80#64 →
      r2.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r2 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x438#64)
        (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
          ptsToUninit (spF + 0x2f8#64) 0x2d0 ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x288#64) 0x340 ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ CoinsState pl dqTape nextPtr tape0 ∗ Keep) post := by
  have hcode := env.hcode
  have hv1 := env.hpl.no_veneers bug02InitiateAtom.id 0x3b0
  have hv2 := env.hpl.no_veneers bug02InitiateAtom.id 0x3ec
  have hv3 := env.hpl.no_veneers bug02InitiateAtom.id 0x404
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h288_64 : (spF + 0x288#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h2c8_32 : (spF + 0x2c8#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h2f0_8 : (spF + 0x2f0#64).toNat + 8 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hfd0_32 : (spF + 0xfd0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h15f0_32 : (spF + 0x15f0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have _ := hspF_al; have _ := hfd0_32; have _ := h15f0_32
  have h288_sp := uninit_seg (spF + 0x288#64) [32, 32, 8, 8, 16, 8, 8, 0x2d0] (N := 0x340)
  have h5e0_sp := uninit_seg (spF + 0x5e0#64) [0x9f0, 16, 16, 0x600, 16, 16, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h288_sp h5e0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h288_sp h5e0_sp
  sep_rw [Entails.of_eq h288_sp]; sep_rw [Entails.of_eq h5e0_sp]
  let r1' : MachineRegs := { r1 with
    sp := spF, x0 := spF + 0x15f0#64, x1 := 32#64, x19 := sretPtr,
    x21 := spF + 0x288#64, x23 := spF + 0x80#64, x29 := spF + 0x1c80#64,
    simd := { r1.simd with v0 := 0#128 } }
  have hr1 : r1 = r1' := by
    cases r1 with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r1'] at *; subst_vars; rfl
  rw [hr1]; dsimp only [r1', spF]
  sym_steps to 0x3b0
  refine reaches_forget_ptsTo_len (bs := leBytes128 0#128) ((rb0.sp - 7392#64) + 0x15f0#64) 16 rfl
    (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len (bs := leBytes128 0#128) ((rb0.sp - 7392#64) + 0x1600#64) 16 rfl
      (by sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 7392#64) + 0x15f0#64) 16 16 (by decide)
        (by rw [show ((rb0.sp - 7392#64) + 0x15f0#64) + 16#64 = (rb0.sp - 7392#64) + 0x1600#64 by bv_omega]
            sep_frame; exact Entails.rfl) ?_))
  simp only [Nat.reduceAdd]
  sym_call (bug02_coins_fill_uninit_drop_ok env dqTape ((rb0.sp - 7392#64) + 0x15f0#64) nextPtr 32 tape0)
  have hcsC := ‹CalleeSavedPreserved _ _›; rw [drop_min_length_eq tape0 32]
  have h32 : (coinsDraw tape0 32).1.length = 32 := coinsDraw_fst_length tape0 32
  obtain ⟨b0, mid30, b31, hl30, hraw_eq, hcl_eq⟩ := clampScalarBytes_split32 h32
  have hsp_raw : ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (coinsDraw tape0 32).1 =
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full b0 ∗
       ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full b31) := by
    rw [hraw_eq]; dsimp only [ptsToU8]
    have a1 := ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f0#64) (dq := .full)
      (bs1 := [b0]) (bs2 := mid30 ++ [b31]) (by simp [hl30])
    have a2 := ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f1#64) (dq := .full)
      (bs1 := mid30) (bs2 := [b31]) (by simp [hl30])
    rw [show BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7392#64) + 0x15f0#64) + 1#64 = (rb0.sp - 7392#64) + 0x15f1#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7392#64) + 0x15f1#64) + 30#64 = (rb0.sp - 7392#64) + 0x160f#64 by bv_omega] at a2
    rw [List.append_assoc, a1, a2]
  sep_rw [Entails.of_eq hsp_raw]; (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x3dc
  have hjoin_cl : ∀ (v0 v31 : BitVec 8), v0 = b0 &&& 0xf8#8 → v31 = (b31 &&& 0x7f#8) ||| 0x40#8 →
      (ptsToU8 ((rb0.sp - 7392#64) + 0x15f0#64) .full v0 ∗
       ptsTo ((rb0.sp - 7392#64) + 0x15f1#64) .full mid30 ∗
       ptsToU8 ((rb0.sp - 7392#64) + 0x160f#64) .full v31) ⊢
      ptsTo ((rb0.sp - 7392#64) + 0x15f0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    rintro _ _ rfl rfl; rw [hcl_eq]; dsimp only [ptsToU8]
    have a1 := (ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f0#64) (dq := .full)
      (bs1 := [b0 &&& 0xf8#8]) (bs2 := mid30 ++ [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    have a2 := (ptsTo_append (addr := (rb0.sp - 7392#64) + 0x15f1#64) (dq := .full)
      (bs1 := mid30) (bs2 := [(b31 &&& 0x7f#8) ||| 0x40#8]) (by simp [hl30])).symm
    rw [show BitVec.ofNat 64 ([b0 &&& 0xf8#8] : List (BitVec 8)).length = 1#64 from rfl,
      show ((rb0.sp - 7392#64) + 0x15f0#64) + 1#64 = (rb0.sp - 7392#64) + 0x15f1#64 by bv_omega] at a1
    rw [show BitVec.ofNat 64 mid30.length = 30#64 by simp [hl30],
      show ((rb0.sp - 7392#64) + 0x15f1#64) + 30#64 = (rb0.sp - 7392#64) + 0x160f#64 by bv_omega] at a2
    rw [a2, a1, ← List.append_assoc]; exact Entails.rfl
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl) (sepConj_mono_left _ (hjoin_cl _ _
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)
    (by ext i hi; simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_setWidth, BitVec.getElem_or, BitVec.getElem_and]
        match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp)))) ?_
  have hcl32 : (clampScalarBytes (coinsDraw tape0 32).1).length = 32 := by rw [hcl_eq]; simp [hl30]
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full _ hcl32)]; sym_steps to 0x3ec
  have hfd0_join :
      (ptsToU128 ((rb0.sp - 7392#64) + 0xfd0#64) .full (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ∗
       ptsToU128 ((rb0.sp - 7392#64) + 0xfe0#64) .full (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7392#64) + 0xfd0#64) .full (clampScalarBytes (coinsDraw tape0 32).1) := by
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32).symm
  sep_rw [Entails.of_eq hfd0_join]
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split32_qpair ((rb0.sp - 7392#64) + 0x15f0#64) .full _ hcl32).symm)]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x15f0#64) 32 hcl32 (by sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.private_key_derive_pub_ok ((rb0.sp - 7392#64) + 0x288#64) ((rb0.sp - 7392#64) + 0xfd0#64)
    .full (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsD := ‹CalleeSavedPreserved _ _›
  sep_rw [Entails.of_eq (split32_qpair ((rb0.sp - 7392#64) + 0xfd0#64) .full _ hcl32)]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x404; sep_rw [Entails.of_eq hfd0_join]
  sep_rw [Entails.of_eq (show ptsTo ((rb0.sp - 7392#64) + 0x2a8#64) .full
      (leBytes128 (word128OfBytesLE (clampScalarBytes (coinsDraw tape0 32).1) 0) ++
       leBytes128 (word128OfBytesLE ((clampScalarBytes (coinsDraw tape0 32).1).drop 16) 0)) =
      ptsTo ((rb0.sp - 7392#64) + 0x2a8#64) .full (clampScalarBytes (coinsDraw tape0 32).1) by
    rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ hcl32])]
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (env.x25519_static_drop_ok ((rb0.sp - 7392#64) + 0xfd0#64) (clampScalarBytes (coinsDraw tape0 32).1))
  have hcsX := ‹CalleeSavedPreserved _ _›
  have h5e0_back := uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x9f0, 32, 0x600, 32, 0x670] (N := 0x16a0)
  dsimp only [UninitSegments] at h5e0_back; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5e0_back
  sep_rw [Entails.of_eq h5e0_back.symm]
  refine reaches_apply_sub (by
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        fold_initKeyPairFromRaw32 ((rb0.sp - 7392#64) + 0x288#64) h32 h288_64)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (preKeyBundle_spk_preKeyId m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq (publicKeyAt_as_wwq (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic)]
  sym_open_inv as ⟨hspk_bnd⟩
  refine reaches_apply_sub (optPreKeyIdAt_reloc_u64 (bundlePtr + 0x70#64) ((rb0.sp - 7392#64) + 0x2f0#64) dqB
    bundle.preKeyId h2f0_8) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wOptId⟩; dsimp only [Bug02InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x438; sym_bind_regs rOut
  have hfold_spk_src :
      (ptsToU64 (bundlePtr + 0x18#64) dqB (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
       ptsToU64 (bundlePtr + 0x20#64) dqB (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
       ptsToU128 (bundlePtr + 0x28#64) dqB (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp hspk_bnd, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  have hfold_spk_dst :
      (ptsToU64 ((rb0.sp - 7392#64) + 0x2c8#64) .full (word64OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ∗
       ptsToU64 ((rb0.sp - 7392#64) + 0x2d0#64) .full (word64OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 8) 0) ∗
       ptsToU128 ((rb0.sp - 7392#64) + 0x2d8#64) .full (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
      PublicKeyAt ((rb0.sp - 7392#64) + 0x2c8#64) .full bundle.signedPreKeyPublic := by
    rw [publicKeyAt_as_wwq, pure_eq_emp h2c8_32, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_spk_src (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub hfold_spk_dst (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (ptsToU64 (bundlePtr + 0x70#64) dqB wOptId)
          (OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap (ptsToU64 ((rb0.sp - 7392#64) + 0x2f0#64) .full wOptId)
            (OptPreKeyIdAt ((rb0.sp - 7392#64) + 0x2f0#64) .full bundle.preKeyId)) (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (PublicKeyAt (bundlePtr + 0x18#64) dqB bundle.signedPreKeyPublic ∗
               OptPreKeyIdAt (bundlePtr + 0x70#64) dqB bundle.preKeyId)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_))))
  exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
    (hk rOut rfl (by dsimp only [rOut]) (by dsimp only [rOut]) rfl rfl rfl rfl rfl
      (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsC) hcsD) hcsX))

set_option maxHeartbeats 600000 in
private theorem bug02_poll_id_kp_post_57c {Rest : SepProp} {rb0 rF : MachineRegs} {rem : Nat}
    {post : BitVec 64 → SepProp} (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    {a0 a1 a2 a3 a4 a5 a6 v0 v1 v2 v3 v4 v5 v6 a63 : BitVec 8}
    {ikTail25 skHead7 mid16 bs48 pad7 b15f0 : List (BitVec 8)} {w55 w5b0 w5b8 : BitVec 64}
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hl25 : ikTail25.length = 25) (hl7 : skHead7.length = 7) (hl16 : mid16.length = 16)
    (hbs48 : bs48 = (ikTail25 ++ skHead7) ++ mid16) (hl15f0 : b15f0.length = 8) (hlpad7 : pad7.length = 7)
    (hdst_pk : (ptsTo ((rb0.sp - 7392#64) + 0x2f8#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsTo ((rb0.sp - 7392#64) + 0x2ff#64) .full (ikTail25 ++ skHead7)) ⊢
      PublicKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey ∗
      ptsTo ((rb0.sp - 7392#64) + 0x318#64) .full skHead7)
    (hdst_sk : (ptsTo ((rb0.sp - 7392#64) + 0x318#64) .full skHead7 ∗
        ptsTo ((rb0.sp - 7392#64) + 0x31f#64) .full mid16 ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x32f#64) .full w55 ∗
        ptsToU8 ((rb0.sp - 7392#64) + 0x337#64) .full a63) ⊢
      PrivateKeyAt ((rb0.sp - 7392#64) + 0x318#64) .full ourIdSk)
    (hspF : rF.sp = rb0.sp - 7392#64) (hx19 : rF.x19 = sretPtr)
    (hx21 : rF.x21 = word64OfBytesLE (bs48.drop 40) 0) (hx22 : rF.x22 = 0#64)
    (hx24 : rF.x24 = word64OfBytesLE (bs48.drop 32) 0) (hx25 : rF.x25 = word64OfBytesLE (bs48.drop 16) 0)
    (hx26 : rF.x26 = word64OfBytesLE bs48 0) (hx27 : rF.x27 = word64OfBytesLE (bs48.drop 8) 0)
    (hx28 : rF.x28 = word64OfBytesLE (bs48.drop 24) 0) (hx29 : rF.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimdF : SimdCsEq rb0 rF)
    (hok : ∀ (r3 : MachineRegs), let spF := rb0.sp - 7392#64
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x288#64 → r3.x9 = spF + 0x2c8#64 →
      r3.x10 = spF + 0x2f8#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x2ff#64 → r3.x29 = spF + 0x1c80#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x5e4#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          IdentityKeyPairAt (spF + 0x2f8#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x338#64) 0x290 ∗
          ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ Rest) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x57c#64)
      (ctx ∗ regsOwn rF ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
        ptsTo (spF + 0x78#64) .full (leBytes64 (spF + 0x288#64)) ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsTo (spF + 0x2f8#64) .full [v0, v1, v2, v3, v4, v5, v6] ∗
        ptsToUninit (spF + 0x2ff#64) 16 ∗ ptsToUninit (spF + 0x30f#64) 16 ∗ ptsToUninit (spF + 0x31f#64) 16 ∗
        ptsToUninit (spF + 0x32f#64) 8 ∗ ptsToUninit (spF + 0x337#64) 1 ∗ ptsToUninit (spF + 0x338#64) 0x278 ∗
        ptsToU64 (spF + 0x5b0#64) .full w5b0 ∗ ptsToU64 (spF + 0x5b8#64) .full w5b8 ∗
        ptsToUninit (spF + 0x5c0#64) 8 ∗ ptsToUninit (spF + 0x5e0#64) 0x158 ∗
        ptsTo (spF + 0x738#64) .full (leBytes64 w55) ∗ ptsTo (spF + 0x740#64) .full [a63] ∗
        ptsToUninit (spF + 0x741#64) 7 ∗ ptsTo (spF + 0x748#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
        ptsToUninit (spF + 0x74f#64) 0xea1 ∗ ptsTo (spF + 0x15f0#64) .full b15f0 ∗
        ptsTo (spF + 0x15f8#64) .full bs48 ∗ ptsToU64 (spF + 0x1628#64) .full w55 ∗
        ptsToU8 (spF + 0x1630#64) .full a63 ∗ ptsTo (spF + 0x1631#64) .full pad7 ∗
        ptsToUninit (spF + 0x1638#64) 0x648 ∗ Rest) post := by
  have hcode := env.hcode; have _ := hcode; have _ := hsp0; intro spF
  have h2f8_64 : (spF + 0x2f8#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hl48 : bs48.length = 48 := by rw [hbs48]; simp [hl25, hl7, hl16]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) :=
    ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  rw [regs_eq_of_fields rF { rF with
      sp := spF, x19 := sretPtr, x21 := word64OfBytesLE (bs48.drop 40) 0, x22 := 0#64,
      x24 := word64OfBytesLE (bs48.drop 32) 0, x25 := word64OfBytesLE (bs48.drop 16) 0,
      x26 := word64OfBytesLE bs48 0, x27 := word64OfBytesLE (bs48.drop 8) 0,
      x28 := word64OfBytesLE (bs48.drop 24) 0, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h21 := hx21) (h22 := hx22) (h24 := hx24) (h25 := hx25)
    (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29) (hsp := hspF)]
  dsimp only [spF, Bug02InitiateLocals]
  sym_steps to 0x5ac; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_3]
  sym_steps to 0x5cc; simp only [leBytes32_word32_4, writeSlice_7_0]
  obtain ⟨hrep32, hrep16⟩ := repack_48_32_16 (bs32 := ikTail25 ++ skHead7) (bs16 := mid16) (by simp [hl25, hl7]) hl16
  rw [← hbs48] at hrep32 hrep16; sep_rw [Entails.of_eq (ok_2ff_join (rb0.sp - 7392#64) hrep32)]
  refine reaches_apply_sub hdst_pk (by sep_frame; exact Entails.rfl) ?_
  have hpk_q : PublicKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey =
      (ptsToU128 ((rb0.sp - 7392#64) + 0x2f8#64) .full (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ∗
       ptsToU128 ((rb0.sp - 7392#64) + 0x308#64) .full (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) := by
    dsimp only [PublicKeyAt]; rw [pure_eq_emp (by dsimp only [spF] at h2f8_64; omega), emp_sepConj]
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      split32_qpair ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey.bytes.toList (by simp)
  sep_rw [Entails.of_eq hpk_q]; sym_steps to 0x5e4; sym_bind_regs rOut
  sep_rw [Entails.of_eq hpk_q.symm]; rw [hrep16]
  refine reaches_apply_sub hdst_sk (by sep_frame; exact Entails.rfl) ?_
  have hfold_idkp :
      (PublicKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey ∗
       PrivateKeyAt ((rb0.sp - 7392#64) + 0x318#64) .full ourIdSk) ⊢
      IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk ourIdSk := by
    dsimp only [IdentityKeyPairAt, KeyPairAt]; rw [pure_eq_emp h2f8_64, emp_sepConj]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  refine reaches_apply_sub hfold_idkp (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x78#64) _ (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq hsp0_split.symm]
  refine reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x5b8#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x738#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7392#64) + 0x740#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x748#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_))))
  sep_rw [Entails.of_eq (ok_5e0_split (rb0.sp - 7392#64)).symm]
  refine reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x15f0#64) 8 hl15f0 (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x15f8#64) 48 hl48 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 7392#64) + 0x1628#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u8 ((rb0.sp - 7392#64) + 0x1630#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 7392#64) + 0x1631#64) 7 hlpad7 (by sep_frame; exact Entails.rfl) ?_))))
  have hm338 := uninit_seg ((rb0.sp - 7392#64) + 0x338#64) [0x278, 8, 8, 8] (N := 0x290)
  have hm5e0 := uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x1010, 8, 48, 8, 1, 7, 0x648] (N := 0x16a0)
  exact Reaches.mono_pre
    (by rw [hm338, hm5e0]; dsimp only [UninitSegments, Bug02InitiateLocals]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm)
    (hok rOut rfl (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut])
      (by dsimp only [rOut]) rfl rfl rfl (by dsimp only [rOut]) rfl
      (by dsimp only [rOut]) (by dsimp only [rOut]) (by dsimp only [rOut]; exact hsimdF))

set_option maxHeartbeats 600000 in
private theorem bug02_poll_id_kp_438_to_5e4 {Keep : SepProp} {rb0 r2 : MachineRegs}
    {rem pa1 sa1 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqOwn dqFs : Dfrac} {entries : FsPath → Option FsEntry} {chIdOwn : DirChanges}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 128 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hpa1 : 132608 + sops.keyPollPhys ≤ pa1) (hsa1 : 32 + sops.keyPollSlots ≤ sa1)
    (hsp2 : r2.sp = rb0.sp - 7392#64) (hx0_2 : r2.x0 = idPtr)
    (hx8_2 : r2.x8 = pl.atomAddr identityStoreVtAtom.id) (hx19_2 : r2.x19 = sretPtr)
    (hx20_2 : r2.x20 = (rb0.sp - 7392#64) + 0x8a0#64) (hx21_2 : r2.x21 = (rb0.sp - 7392#64) + 0x288#64)
    (hx29_2 : r2.x29 = (rb0.sp - 7392#64) + 0x1c80#64) (hsimd2 : SimdCsEq rb0 r2)
    (hok : ∀ pa2 sa2 (r3 : MachineRegs), let spF := rb0.sp - 7392#64
      pa1 - (132608 + sops.keyPollPhys) ≤ pa2 → sa1 - (32 + sops.keyPollSlots) ≤ sa2 →
      r3.sp = spF → r3.x2 = bundlePtr + 0x78#64 → r3.x8 = spF + 0x288#64 → r3.x9 = spF + 0x2c8#64 →
      r3.x10 = spF + 0x2f8#64 → r3.x19 = sretPtr → r3.x22 = spF + 0x80#64 → r3.x23 = spF + 0x80#64 →
      r3.x27 = spF + 0x2ff#64 → r3.x29 = spF + 0x1c80#64 →
      r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0 →
      r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 → SimdCsEq rb0 r3 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x5e4#64)
        (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
          ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
          IdentityKeyPairAt (spF + 0x2f8#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x338#64) 0x290 ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x438#64)
      (ctx ∗ regsOwn r2 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
        ptsToUninit (spF + 0x2f8#64) 0x2d0 ∗ Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  have hcode := env.hcode; have hv := env.hpl.no_veneers bug02InitiateAtom.id 0x578
  have _ := hcode; have _ := hv; intro spF
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h15f0_al : (spF + 0x15f0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h15f0_72 : (spF + 0x15f0#64).toNat + 72 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h2f8_64 : (spF + 0x2f8#64).toNat + 64 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpa16 : mallocPhysCost 16 ≤ pa1 := Nat.le_trans (by decide : mallocPhysCost 16 ≤ 132608) (by omega)
  have hsa16 : mallocSlotsCost 16 ≤ sa1 := Nat.le_trans (by decide : mallocSlotsCost 16 ≤ 32) (by omega)
  refine reaches_pers_extract (bug02_vt_get_id_kp env) ?_; sym_open_inv
  have h2f8_sp := uninit_seg (spF + 0x2f8#64) [0x2b8, 8, 8, 8] (N := 0x2d0)
  have h5e0_sp := uninit_seg (spF + 0x5e0#64) [0x1010, 72, 0x648] (N := 0x16a0)
  dsimp only [UninitSegments] at h2f8_sp h5e0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2f8_sp h5e0_sp
  sep_rw [Entails.of_eq h2f8_sp]; sep_rw [Entails.of_eq h5e0_sp]
  rw [regs_eq_of_fields r2 { r2 with
      sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id, x19 := sretPtr,
      x20 := spF + 0x8a0#64, x21 := spF + 0x288#64, x29 := spF + 0x1c80#64 }
    (h0 := hx0_2) (h8 := hx8_2) (h19 := hx19_2) (h20 := hx20_2) (h21 := hx21_2) (h29 := hx29_2) (hsp := hsp2)]
  dsimp only [spF]; sym_steps to 0x43c; sym_step; sym_bind_regs rC
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  refine reaches_blr_call (rb := rC) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x440#64)
    (env.hs.get_id_kp_ok idPtr pa1 sa1) hspF_al rfl
    (by dsimp [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; omega)
    (by dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]
        rw [show rC.sp = rb0.sp - 7392#64 from rfl, pure_eq_emp ⟨rfl, hpa16, hsa16⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rF hcsF => ?_
  rw [show rC.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getIdentityKeyPairSpec, boxed16SelfTraitSpec]; sym_open_inv as ⟨hvt⟩
  refine reaches_pers_extract env.hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  rw [regs_eq_of_fields rF { rF with
      sp := rb0.sp - 7392#64, x1 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x19 := sretPtr,
      x20 := (rb0.sp - 7392#64) + 0x8a0#64, x21 := (rb0.sp - 7392#64) + 0x288#64,
      x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h1 := hvt) (h19 := hcsF.x19_eq) (h20 := hcsF.x20_eq) (h21 := hcsF.x21_eq)
    (h29 := hcsF.x29_eq) (hsp := hcsF.sp_eq)]
  sym_steps to 0x458; sym_step; sym_bind_regs rPoll
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  have hpaP : sops.keyPollPhys ≤ pa1 - mallocPhysCost 16 := by
    have : mallocPhysCost 16 ≤ 132608 := by decide
    omega
  have hsaP : sops.keyPollSlots ≤ sa1 - mallocSlotsCost 16 := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  refine reaches_blr_call (rb := rPoll) (cap := rem) (nextPc := pl.atomAddr bug02InitiateAtom.id + 0x45c#64)
    (env.hs.poll_get_id_kp_ok ((rb0.sp - 7392#64) + 0x15f0#64) rF.x0 idPtr dqOwn dqFs entries chIdOwn
      (pa1 - mallocPhysCost 16) (sa1 - mallocSlotsCost 16))
    hspF_al rfl (by dsimp [getIdentityKeyPairPollSpec]; omega)
    (by dsimp only [getIdentityKeyPairPollSpec]
        rw [show rPoll.sp = rb0.sp - 7392#64 from rfl,
          pure_eq_emp ⟨rfl, rfl, h15f0_al, h15f0_72, hv_idkp, hpaP, hsaP⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rP hcsP => ?_
  rw [show rPoll.sp = rb0.sp - 7392#64 from rfl]
  dsimp only [getIdentityKeyPairPollSpec]; sym_open_inv as ⟨paP, saP, hpaP', hsaP'⟩
  have hpa_bound : pa1 - (132608 + sops.keyPollPhys) ≤ paP := by
    have : mallocPhysCost 16 ≤ 132608 := by decide
    omega
  have hsa_bound : sa1 - (32 + sops.keyPollSlots) ≤ saP := by
    have : mallocSlotsCost 16 ≤ 32 := by decide
    omega
  have hsimdP : SimdCsEq rb0 rP := simdCsEq_of_cs (simdCsEq_of_cs hsimd2 hcsF) hcsP
  rw [hidkp]; dsimp only [PollReadyIdentityKeyPairResultOwn]; sym_open_inv as ⟨pad7, _, hlpad7⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, ikTail25, skHead7, mid16, w55, a63, hl25, hl7, hl16,
    hsrc, hdst_pk, hdst_sk⟩ := split_idKp_poll_some (spF + 0x15f0#64) (spF + 0x2f8#64) ourIk ourIdSk h2f8_64
  rw [List.append_assoc] at hsrc; refine reaches_apply_sub hsrc (by sep_frame; exact Entails.rfl) ?_
  have hl48 : (ikTail25 ++ (skHead7 ++ mid16)).length = 48 := by simp [hl25, hl7, hl16]
  sep_rw [Entails.of_eq (split_ptsTo_48_6x64 ((spF + 0x15f0#64) + 8#64) hl48)]
  have hsp0_split : ptsToUninit spF 0x80 = (ptsToUninit spF 0x78 ∗ ptsToUninit (spF + 0x78#64) 8) :=
    ptsToUninit_add (addr := spF) (m := 0x78) (n := 8) (by decide)
  have h2f8_sp2 := uninit_seg (spF + 0x2f8#64) [7, 16, 16, 16, 8, 1, 0x278] (N := 0x2b8)
  dsimp only [UninitSegments] at h2f8_sp2; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2f8_sp2
  sep_rw [Entails.of_eq hsp0_split]; sep_rw [Entails.of_eq h2f8_sp2]; sep_rw [Entails.of_eq (ok_5e0_split spF)]
  refine reaches_materialize_uninit (spF + 0x748#64) 7 (by sep_frame; exact Entails.rfl) fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (spF + 0x2f8#64) 7 (by sep_frame; exact Entails.rfl) fun v7 hv7 => ?_
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, rfl⟩ := obtain_bytes7 hv7
  rw [regs_eq_of_fields rP { rP with
      sp := spF, x19 := sretPtr, x20 := spF + 0x8a0#64, x21 := spF + 0x288#64, x29 := spF + 0x1c80#64 }
    (h19 := hcsP.x19_eq) (h20 := hcsP.x20_eq) (h21 := hcsP.x21_eq) (h29 := hcsP.x29_eq) (hsp := hcsP.sp_eq)]
  dsimp only [spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (P' := ctx ∗ _) (by sep_perm) ?_
  refine reaches_pers_extract env.hs.vt_get_id_kp ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv
  sym_steps to 0x53c; simp only [readSlice_7_0_4, leBytes32_word32_4, writeSlice_7_0]
  sym_steps to 0x55c; simp only [leBytes32_word32_4, writeSlice_7_3]; sym_bind_regs rPreD
  refine reaches_opt_drop_55c (rb := rPreD) (rem := rem) env.hcode env.hs.fut_drop_noop_ok hspF_al rfl
    (by dsimp only [rPreD]; sep_frame; exact Entails.rfl) fun rAD hcsD => ?_
  rw [show rPreD.sp = rb0.sp - 7392#64 from rfl]
  refine reaches_forget_boxed16Self rF.x0 idPtr 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  rw [regs_eq_of_fields rAD { rAD with
      sp := rb0.sp - 7392#64, x19 := sretPtr, x20 := rF.x0, x21 := rPreD.x21, x22 := 0#64,
      x23 := pl.atomAddr getIdentityKeyPairFutVtAtom.id, x24 := rPreD.x24, x25 := rPreD.x25,
      x26 := rPreD.x26, x27 := rPreD.x27, x28 := rPreD.x28, x29 := (rb0.sp - 7392#64) + 0x1c80#64 }
    (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq) (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq)
    (h23 := hcsD.x23_eq) (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
    (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq) (hsp := hcsD.sp_eq)]
  dsimp only [rPreD]; sym_steps to 0x578; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_dealloc_ok env rF.x0 16 paP saP)
  have hcsDe := ‹CalleeSavedPreserved _ _›; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_bind_regs rAfterF
  sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
    (split_ptsTo_48_6x64 ((rb0.sp - 7392#64) + 0x15f8#64) hl48).symm)]
  simp only [truncate8_zeroExtend64]; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst_pk hdst_sk
  exact Reaches.mono_pre (by sep_perm)
    (bug02_poll_id_kp_post_57c (rb0 := rb0) (rF := rAfterF) (rem := rem)
      (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
      (bs48 := ikTail25 ++ (skHead7 ++ mid16)) (b15f0 := [0#8, a0, a1, a2, a3, a4, a5, a6]) (pad7 := pad7)
      (w5b0 := rF.x0) (w5b8 := pl.atomAddr getIdentityKeyPairFutVtAtom.id)
      (Rest := KeyPairAt ((rb0.sp - 7392#64) + 0x288#64) .full baseKp ∗
        PublicKeyAt ((rb0.sp - 7392#64) + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 ((rb0.sp - 7392#64) + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗
        OptPreKeyIdAt ((rb0.sp - 7392#64) + 0x2f0#64) .full bundle.preKeyId ∗
        Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paP saP ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr ourIk ourIdSk env hsp0 hf_le
      hl25 hl7 hl16 (List.append_assoc _ _ _).symm rfl hlpad7 hdst_pk hdst_sk
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by dsimp only [rAfterF]; exact simdCsEq_of_cs (simdCsEq_of_cs hsimdP hcsD) hcsDe)
      fun r3 hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3 =>
        Reaches.mono_pre (by sep_perm)
          (hok paP saP r3 hpa_bound hsa_bound hsp3 h2 h8 h9 h10 h19 h22 h23 h27 h29 hv0 hv1 hsimd3))

/-! ## 4. Step 2b: `1568`-Byte `kpkClone`, `is_same_account`, & `Bug02Params758` (`+0x05e4..+0x0758`) -/

set_option maxHeartbeats 600000 in
private theorem bug02_clone_same_5e4_to_758 {Keep : SepProp} {rb0 r3 : MachineRegs}
    {rem pa2 sa2 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr : BitVec 64)
    {dqR dqL dqB : Dfrac} {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    (baseKp : KeyPair) (bundle : PreKeyBundleData) (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 1200 + m.mallocStackNeed ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hpa2 : 207872 ≤ pa2) (hsa2 : 32 ≤ sa2)
    (hsp : r3.sp = rb0.sp - 7392#64) (hx2 : r3.x2 = bundlePtr + 0x78#64)
    (hx8 : r3.x8 = (rb0.sp - 7392#64) + 0x288#64) (hx9 : r3.x9 = (rb0.sp - 7392#64) + 0x2c8#64)
    (hx10 : r3.x10 = (rb0.sp - 7392#64) + 0x2f8#64) (hx19 : r3.x19 = sretPtr)
    (hx22 : r3.x22 = (rb0.sp - 7392#64) + 0x80#64) (hx23 : r3.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx27 : r3.x27 = (rb0.sp - 7392#64) + 0x2ff#64) (hx29 : r3.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hv0 : r3.simd.v0 = word128OfBytesLE ourIk.publicKey.bytes.toList 0)
    (hv1 : r3.simd.v1 = word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)
    (hsimd : SimdCsEq rb0 r3)
    (hk : ∀ (kpkClonePtr : BitVec 64) (r5 : MachineRegs), let spF := rb0.sp - 7392#64
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      r5.sp = spF → r5.x19 = sretPtr → r5.x20 = spF + 0x338#64 → r5.x21 = spF + 0x378#64 →
      r5.x22 = spF + 0x3f8#64 → r5.x23 = spF + 0x80#64 → r5.x24 = spF + 0x3d8#64 →
      r5.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r5 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x758#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
          CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
          m.Heap (pa2 - mallocPhysCost 1568) (sa2 - mallocSlotsCost 1568) ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x5e4#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        KeyPairAt (spF + 0x288#64) .full baseKp ∗ PublicKeyAt (spF + 0x2c8#64) .full bundle.signedPreKeyPublic ∗
        ptsToU64 (spF + 0x2e8#64) .full (bundlePtr + 0x58#64) ∗ OptPreKeyIdAt (spF + 0x2f0#64) .full bundle.preKeyId ∗
        IdentityKeyPairAt (spF + 0x2f8#64) .full ourIk ourIdSk ∗ ptsToUninit (spF + 0x338#64) 0x290 ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
        CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
        m.Heap pa2 sa2 ∗ Keep) post := by
  have hcode := env.hcode
  have hv1 := env.hpl.no_veneers bug02InitiateAtom.id 0x648
  have hv2 := env.hpl.no_veneers bug02InitiateAtom.id 0x654
  have hv3 := env.hpl.no_veneers bug02InitiateAtom.id 0x668
  have hv4 := env.hpl.no_veneers bug02InitiateAtom.id 0x680
  have _ := hcode; have _ := hrem; have _ := hv1; have _ := hv2; have _ := hv3; have _ := hv4; intro spF
  sep_rw [Entails.of_eq (spF_5e0_split spF)]
  dsimp only [KeyPairAt, IdentityKeyPairAt, IdentityKeyAt, PublicKeyAt, PrivateKeyAt]
  sym_open_inv as ⟨h288_64, h288_pub, h288_priv, h2c8_32, h2f8_64, h2f8_pub, h2f8_priv⟩
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x288#64) .full baseKp.publicKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x288#64) + 32#64) .full baseKp.privateKey.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair (spF + 0x2c8#64) .full bundle.signedPreKeyPublic.bytes.toList (by simp))]
  sep_rw [Entails.of_eq (split32_qpair ((spF + 0x2f8#64) + 32#64) .full ourIdSk.bytes.toList (by simp))]
  refine reaches_apply_sub (preKeyBundle_ik_kpk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (rustBoxSlice_1568_lens m.Block (bundlePtr + 0x58#64) dqB hkpk_len)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨kpkSrcPtr, hkpk_ne, hkpk_bnd⟩; have _ := hkpk_ne; have _ := hkpk_bnd
  have hunf_ik : IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey ⊢
      ⌜(bundlePtr + 0x78#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
      ptsToU128 ((bundlePtr + 0x78#64) + 16#64) dqB
        (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0) := by
    dsimp only [IdentityKeyAt, PublicKeyAt]
    rw [split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)]; exact Entails.rfl
  refine reaches_apply_sub hunf_ik (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨hik_bnd⟩
  let r3' : MachineRegs := { r3 with
    sp := spF, x2 := bundlePtr + 0x78#64, x8 := spF + 0x288#64, x9 := spF + 0x2c8#64,
    x10 := spF + 0x2f8#64, x19 := sretPtr, x22 := spF + 0x80#64, x23 := spF + 0x80#64,
    x27 := spF + 0x2ff#64, x29 := spF + 0x1c80#64,
    simd := { r3.simd with
      v0 := word128OfBytesLE ourIk.publicKey.bytes.toList 0,
      v1 := word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0 } }
  have hr3 : r3 = r3' := by
    cases r3 with
    | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ simd =>
      cases simd; dsimp only [r3'] at *; subst_vars; rfl
  rw [hr3]; dsimp only [r3', spF, Bug02InitiateLocals]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps to 0x648; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_rust_no_alloc_shim_ok env); have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x654
  have hpa_1568 : mallocPhysCost 1568 ≤ pa2 := Nat.le_trans (by decide : mallocPhysCost 1568 ≤ 207872) hpa2
  have hsa_1568 : mallocSlotsCost 1568 ≤ sa2 := Nat.le_trans (by decide : mallocSlotsCost 1568 ≤ 32) hsa2
  have hpure_al : 1 ≤ (1568#64 : BitVec 64).toNat ∧ (1568#64 : BitVec 64).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (1568#64 : BitVec 64).toNat ∧
      mallocPhysCost (1568#64 : BitVec 64).toNat ≤ pa2 ∧ mallocSlotsCost (1568#64 : BitVec 64).toNat ≤ sa2 :=
    ⟨by decide, by decide, by decide, by decide, hpa_1568, hsa_1568⟩
  have _ := hpa_1568; have _ := hsa_1568; have _ := hpure_al
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_rust_alloc_ok env pa2 sa2); have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hkpk_cne, _, _, hkpk_cbnd⟩; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hcz
  · exact False.elim (hkpk_cne (beq_iff_eq.mp hcz))
  · sym_steps to 0x668; sym_bind_regs rMc
    have hdst_mc : rMc.x0.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      simp [hkpk_len]; omega
    have hsrc_mc : rMc.x1.toNat + (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat ≤ 2 ^ 64 := by
      dsimp only [rMc]; simp [hkpk_len]; omega
    have hlen_mc : bundle.kyberPreKeyPublicRaw.length = (BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length).toNat := by
      simp [hkpk_len]
    rw [regs_eq_of_fields rMc { rMc with x2 := BitVec.ofNat 64 bundle.kyberPreKeyPublicRaw.length }
      (h2 := by dsimp only [rMc]; simp [hkpk_len])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_memcpy_uninit_ok env dqB bundle.kyberPreKeyPublicRaw); have hcsM := ‹CalleeSavedPreserved _ _›
    have hfold_ik_src :
        (ptsToU128 (bundlePtr + 0x78#64) dqB (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ∗
         ptsToU128 (bundlePtr + 0x88#64) dqB (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ⊢
        IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp hik_bnd, emp_sepConj]
      simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
        Entails.of_eq (split32_qpair (bundlePtr + 0x78#64) dqB bundle.identityKey.publicKey.bytes.toList (by simp)).symm
    have hfold_ourIk : ptsTo ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk.publicKey.bytes.toList ⊢
        IdentityKeyAt ((rb0.sp - 7392#64) + 0x2f8#64) .full ourIk := by
      dsimp only [IdentityKeyAt, PublicKeyAt]; rw [pure_eq_emp h2f8_pub, emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub hfold_ik_src (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_ourIk (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block localPtr dqL lName lDev)
          (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (cliAddressOwn_to_protocolAddressOwn m.Block remotePtr dqR rName rDev)
            (by sep_frame; exact Entails.rfl) ?_)))
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x680
    sym_open_inv as ⟨rDev32, lDev32, hrDev32, hlDev32⟩
    sym_call (env.identity_key_same_account_ok ((rb0.sp - 7392#64) + 0x2f8#64) localPtr
      (bundlePtr + 0x78#64) remotePtr .full dqL dqB dqR ourIk lName lDev32
      bundle.identityKey rName rDev32)
    have hcsI := ‹CalleeSavedPreserved _ _›
    sym_open_inv as ⟨hself_x0⟩
    refine reaches_apply_sub (by simpa only [hlDev32] using
        protocolAddressOwn_to_cliAddressOwn m.Block localPtr dqL lName lDev32)
      (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (by simpa only [hrDev32] using
          protocolAddressOwn_to_cliAddressOwn m.Block remotePtr dqR rName rDev32)
        (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub (sepImp_mp_swap
            (ptsToU64 (bundlePtr + 0x58#64) dqB kpkSrcPtr ∗ ptsToU64 (bundlePtr + 0x60#64) dqB 1568#64 ∗
             ptsTo kpkSrcPtr dqB bundle.kyberPreKeyPublicRaw)
            (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw))
          (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub (sepImp_mp_swap
              (RustBoxSliceOwn m.Block (bundlePtr + 0x58#64) dqB bundle.kyberPreKeyPublicRaw ∗
               IdentityKeyAt (bundlePtr + 0x78#64) dqB bundle.identityKey)
              (PreKeyBundleOwn m.Block bundlePtr dqB bundle)) (by sep_frame; exact Entails.rfl) ?_)))
    refine reaches_cleanup_684 (rb0.sp - 7392#64) baseKp bundle.signedPreKeyPublic ourIk ourIdSk
      (bundlePtr + 0x58#64) h288_64 h288_pub h288_priv (by sep_frame; exact Entails.rfl) ?_
    -- Split `spF` (`0x78 + 8`), `spF + 0x2f8` (`0x40 + 0x290`), and read `bundle.preKeyPublic = none`!
    have hsp0_sp := ptsToUninit_add (addr := rb0.sp - 7392#64) (m := 0x78) (n := 8) (by decide)
    have h2f8_sp := uninit_seg ((rb0.sp - 7392#64) + 0x2f8#64)
      [0x40, 32, 32, 32, 32, 32, 32, 32, 8, 8, 1, 32, 1, 0x17e] (N := 0x2d0)
    dsimp only [UninitSegments] at h2f8_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2f8_sp
    sep_rw [Entails.of_eq hsp0_sp]; sep_rw [Entails.of_eq h2f8_sp]
    refine reaches_apply_sub (preKeyBundle_opk m.Block bundlePtr dqB bundle) (by sep_frame; exact Entails.rfl) ?_
    have hopk_open_src : OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic ⊢
        ∃ₛ opkPad, ⌜(bundlePtr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ opkPad.length = 32⌝ ∗
          ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗
          ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB opkPad := by
      rw [hopk_none]; exact Entails.rfl
    refine reaches_apply_sub hopk_open_src (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨opkPad, hopkBnd, hlOpkPad⟩
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x758; sym_bind_regs rOut
    -- Refold `OptPublicKeyAt (bundlePtr + 0x9c) dqB bundle.preKeyPublic` and `PreKeyBundleOwn`, and materialize `spF + 0x429`!
    have hfold_opk_src :
        (ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗ ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB opkPad) ⊢
        OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      exact Entails.trans (pure_sepConj_intro_left (And.intro hopkBnd hlOpkPad) Entails.rfl)
        (sepExists_intro (fun tail32 =>
          ⌜(bundlePtr + 0x9c#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsToU8 (bundlePtr + 0x9c#64) dqB 0#8 ∗
            ptsTo ((bundlePtr + 0x9c#64) + 1#64) dqB tail32) opkPad)
    refine reaches_apply_sub hfold_opk_src
      (by rw [show (bundlePtr + 0x9c#64) + 1#64 = bundlePtr + 0x9d#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (sepImp_mp_swap (OptPublicKeyAt (bundlePtr + 0x9c#64) dqB bundle.preKeyPublic)
          (PreKeyBundleOwn m.Block bundlePtr dqB bundle))
        (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_materialize_uninit ((rb0.sp - 7392#64) + 0x429#64) 32 (by sep_frame; exact Entails.rfl) fun stPad hstPad => ?_
    have hfold_opk_dst :
        (ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
         ptsTo ((rb0.sp - 7392#64) + 0x429#64) .full stPad) ⊢
        OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      have h428_bnd : ((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 := by bv_omega
      rw [show ((rb0.sp - 7392#64) + 0x428#64) + 1#64 = (rb0.sp - 7392#64) + 0x429#64 by bv_omega]
      exact Entails.trans (pure_sepConj_intro_left (And.intro h428_bnd hstPad) Entails.rfl)
        (sepExists_intro (fun tail32 =>
          ⌜((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
            ptsTo ((rb0.sp - 7392#64) + 0x429#64) .full tail32) stPad)
    have hfold_p338 :
        (ptsTo ((rb0.sp - 7392#64) + 0x338#64) .full
           (leBytes128 (word128OfBytesLE ourIk.publicKey.bytes.toList 0) ++
            leBytes128 (word128OfBytesLE (ourIk.publicKey.bytes.toList.drop 16) 0)) ∗
         ptsTo ((rb0.sp - 7392#64) + 0x358#64) .full
           (leBytes128 (word128OfBytesLE ourIdSk.bytes.toList 0) ++
            leBytes128 (word128OfBytesLE (ourIdSk.bytes.toList.drop 16) 0))) ⊢
        IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ourIdSk := by
      dsimp only [IdentityKeyPairAt, IdentityKeyAt, KeyPairAt, PublicKeyAt, PrivateKeyAt]
      rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
          ← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
          pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega)]
      simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hfold_p378 :
        (ptsTo ((rb0.sp - 7392#64) + 0x378#64) .full
           (leBytes128 (word128OfBytesLE baseKp.publicKey.bytes.toList 0) ++
            leBytes128 (word128OfBytesLE (baseKp.publicKey.bytes.toList.drop 16) 0)) ∗
         ptsTo ((rb0.sp - 7392#64) + 0x398#64) .full
           (leBytes128 (word128OfBytesLE baseKp.privateKey.bytes.toList 0) ++
            leBytes128 (word128OfBytesLE (baseKp.privateKey.bytes.toList.drop 16) 0))) ⊢
        KeyPairAt ((rb0.sp - 7392#64) + 0x378#64) .full baseKp := by
      dsimp only [KeyPairAt, PublicKeyAt, PrivateKeyAt]
      rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
          ← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp),
          pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega), pure_eq_emp (by bv_omega)]
      simp only [emp_sepConj, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
    have hfold_p3b8 :
        ptsTo ((rb0.sp - 7392#64) + 0x3b8#64) .full
          (leBytes128 (word128OfBytesLE bundle.identityKey.publicKey.bytes.toList 0) ++
           leBytes128 (word128OfBytesLE (bundle.identityKey.publicKey.bytes.toList.drop 16) 0)) ⊢
        IdentityKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey := by
      dsimp only [IdentityKeyAt, PublicKeyAt]
      rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
      exact Entails.rfl
    have hfold_p3d8 :
        ptsTo ((rb0.sp - 7392#64) + 0x3d8#64) .full
          (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
           leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3d8#64) .full bundle.signedPreKeyPublic := by
      dsimp only [PublicKeyAt]
      rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
      exact Entails.rfl
    have hfold_p3f8 :
        ptsTo ((rb0.sp - 7392#64) + 0x3f8#64) .full
          (leBytes128 (word128OfBytesLE bundle.signedPreKeyPublic.bytes.toList 0) ++
           leBytes128 (word128OfBytesLE (bundle.signedPreKeyPublic.bytes.toList.drop 16) 0)) ⊢
        PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic := by
      dsimp only [PublicKeyAt]
      rw [← ptsToU128_pair_eq, ← split32_qpair _ .full _ (by simp), pure_eq_emp (by bv_omega), emp_sepConj]
      exact Entails.rfl
    refine reaches_apply_sub hfold_opk_dst (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub hfold_p338 (by sep_frame; exact Entails.rfl)
        (reaches_apply_sub hfold_p378 (by sep_frame; exact Entails.rfl)
          (reaches_apply_sub hfold_p3b8 (by sep_frame; exact Entails.rfl)
            (reaches_apply_sub hfold_p3d8 (by sep_frame; exact Entails.rfl)
              (reaches_apply_sub hfold_p3f8 (by sep_frame; exact Entails.rfl) ?_)))))
    refine reaches_reset_5e0_16a0 (rb0.sp - 7392#64) (by sep_frame; exact Entails.rfl) ?_
    have hss_tr : BitVec.truncate 8 (if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#64 else 0#64) =
        if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#8 else 0#8 := by
      cases isSameAccountBool ourIk lName bundle.identityKey rName <;> rfl
    rw [hself_x0, hss_tr]
    have hfold_params :
        (KeyPairAt ((rb0.sp - 7392#64) + 0x288#64) .full baseKp ∗
         ptsToUninit ((rb0.sp - 7392#64) + 0x2c8#64) 0x28 ∗
         OptPreKeyIdAt ((rb0.sp - 7392#64) + 0x2f0#64) .full bundle.preKeyId ∗
         ptsToUninit ((rb0.sp - 7392#64) + 0x2f8#64) 0x40 ∗
         IdentityKeyPairAt ((rb0.sp - 7392#64) + 0x338#64) .full ourIk ourIdSk ∗
         KeyPairAt ((rb0.sp - 7392#64) + 0x378#64) .full baseKp ∗
         IdentityKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey ∗
         PublicKeyAt ((rb0.sp - 7392#64) + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
         PublicKeyAt ((rb0.sp - 7392#64) + 0x3f8#64) .full bundle.signedPreKeyPublic ∗
         ptsToU64 ((rb0.sp - 7392#64) + 0x418#64) .full rMc.x0 ∗
         ptsToU64 ((rb0.sp - 7392#64) + 0x420#64) .full 1568#64 ∗
         OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic ∗
         ptsToU8 ((rb0.sp - 7392#64) + 0x449#64) .full
           (if isSameAccountBool ourIk lName bundle.identityKey rName = true then 1#8 else 0#8) ∗
         ptsToUninit ((rb0.sp - 7392#64) + 0x44a#64) 0x17e ∗
         ptsTo rMc.x0 .full bundle.kyberPreKeyPublicRaw ∗ m.Block rMc.x0 1568) ⊢
        Bug02Params758 m (rb0.sp - 7392#64) rMc.x0 ourIk ourIdSk baseKp bundle
          (isSameAccountBool ourIk lName bundle.identityKey rName) := by
      dsimp only [Bug02Params758]
      have hb64 : rMc.x0.toNat + 1568 ≤ 2 ^ 64 := by dsimp only [rMc]; omega
      rw [pure_eq_emp ⟨hkpk_cne, hb64⟩, emp_sepConj]; sep_perm
    refine reaches_apply_sub hfold_params (by sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [Bug02InitiateLocals]; sep_perm)
      (hk rMc.x0 rOut rfl rfl rfl rfl rfl rfl rfl rfl
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_v8_15 hsimd) hcsS) hcsA) hcsM) hcsI))

/-! ## 5. Step 2c: `192`-Byte `secrets` Alloc & DH1–DH3 (`+0x0758..+0x0b64`) -/

set_option maxHeartbeats 600000 in
private theorem bug02_dh123_758_to_b64 {Keep : SepProp} {rb0 r5 : MachineRegs}
    {rem pa2 sa2 : Nat} {post : BitVec 64 → SepProp}
    (sretPtr kpkClonePtr : BitVec 64)
    (ourIk : IdentityKey) (ourIdSk : PrivateKey) (baseKp : KeyPair)
    (bundle : PreKeyBundleData) (selfS : Bool)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (_hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hopk_none : bundle.preKeyPublic = none)
    (hdh1 : (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hdh2 : (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ≠ List.replicate 32 0#8)
    (hdh3 : (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hpa2 : 831488 ≤ pa2) (hsa2 : 128 ≤ sa2)
    (hsp : r5.sp = rb0.sp - 7392#64) (hx19 : r5.x19 = sretPtr)
    (hx20 : r5.x20 = (rb0.sp - 7392#64) + 0x338#64) (hx21 : r5.x21 = (rb0.sp - 7392#64) + 0x378#64)
    (hx22 : r5.x22 = (rb0.sp - 7392#64) + 0x3f8#64) (hx23 : r5.x23 = (rb0.sp - 7392#64) + 0x80#64)
    (hx24 : r5.x24 = (rb0.sp - 7392#64) + 0x3d8#64) (hx29 : r5.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hsimd : SimdCsEq rb0 r5)
    (hok : ∀ (secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs), let spF := rb0.sp - 7392#64
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa2 - 831488 ≤ pa3 → sa2 - 128 ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x338#64 → r7.x21 = spF + 0x378#64 →
      r7.x22 = spF + 0x3f8#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
          ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
          ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗
          m.Block secBuf 192 ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x758#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
        Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
        ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗ m.Heap pa2 sa2 ∗ Keep) post := by
  have hcode := env.hcode
  have _ := hcode; have _ := hrem
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x758
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x764
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x79c
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x7fc
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x814
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x874
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x8d8
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x8f0
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x970
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x9d8
  have _ := env.hpl.no_veneers bug02InitiateAtom.id 0x9f0
  intro spF
  have h5e0_sp := uninit_seg (spF + 0x5e0#64) [0x3b0, 32, 0xc40, 24, 0x648, 16, 8, 0x18] (N := 0x16a0)
  dsimp only [UninitSegments] at h5e0_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5e0_sp
  sep_rw [Entails.of_eq h5e0_sp]
  refine reaches_apply_sub (params758_dh_lens m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS)
    (by sep_frame; exact Entails.rfl) ?_
  rw [regs_eq_of_fields r5 { r5 with
      sp := spF, x19 := sretPtr, x20 := spF + 0x338#64, x21 := spF + 0x378#64,
      x22 := spF + 0x3f8#64, x23 := spF + 0x80#64, x24 := spF + 0x3d8#64, x29 := spF + 0x1c80#64 }
    (h19 := hx19) (h20 := hx20) (h21 := hx21) (h22 := hx22) (h23 := hx23) (h24 := hx24) (h29 := hx29) (hsp := hsp)]
  dsimp only [spF]; (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_call (bug02_rust_no_alloc_shim_ok env); have hcsS := ‹CalleeSavedPreserved _ _›
  (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x764
  have hc192 : mallocPhysCost 192 ≤ 207872 ∧ mallocSlotsCost 192 ≤ 32 := ⟨by decide, by decide⟩
  have hc32 : mallocPhysCost 32 ≤ 207872 ∧ mallocSlotsCost 32 ≤ 32 := ⟨by decide, by decide⟩
  have hpa_192 : mallocPhysCost 192 ≤ pa2 := Nat.le_trans hc192.1 (by omega)
  have hsa_192 : mallocSlotsCost 192 ≤ sa2 := Nat.le_trans hc192.2 (by omega)
  have _ := hpa_192; have _ := hsa_192
  sym_call (bug02_rust_alloc_ok env pa2 sa2); have hcsA := ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨hsec_ne, _, _, hsec_bnd⟩; have _ := hsec_ne
  (apply reaches_clean_ctx ctx; (case h => infer_instance))
  sym_branch hsz
  · exact False.elim (hsec_ne (beq_iff_eq.mp hsz))
  · sym_bind_regs rAlloc
    set secBuf := rAlloc.x0
    have hsec_bnd64 : secBuf.toNat + 192 ≤ 2 ^ 64 := Nat.le_trans hsec_bnd (by decide)
    have hsec_sp := uninit_seg secBuf [32, 32, 32, 32, 64] (N := 192)
    dsimp only [UninitSegments] at hsec_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsec_sp
    sep_rw [Entails.of_eq hsec_sp]
    sym_steps to 0x79c
    have hff32 : ptsTo secBuf .full (leBytes128 0xffffffffffffffffffffffffffffffff#128 ++
        leBytes128 0xffffffffffffffffffffffffffffffff#128) = ptsTo secBuf .full (List.replicate 32 0xff#8) := rfl
    sep_rw [Entails.of_eq hff32]
    let paA := pa2 - mallocPhysCost 192; let saA := sa2 - mallocSlotsCost 192
    have hpaA : mallocPhysCost 32 ≤ paA := by omega
    have hsaA : mallocSlotsCost 32 ≤ saA := by omega
    -- DH1 (`ourIdSk`, `bundle.signedPreKeyPublic`)
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (env.private_key_calc_agr_ok ((rb0.sp - 7392#64) + 0x15f0#64)
      ((rb0.sp - 7392#64) + 0x358#64) ((rb0.sp - 7392#64) + 0x3d8#64) .full .full
      ourIdSk bundle.signedPreKeyPublic paA saA)
    have hcs1 := ‹CalleeSavedPreserved _ _›
    let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
    have hdh1_b : (dh1 == List.replicate 32 0#8) = false := beq_false_of_ne hdh1
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paA saA
      ((rb0.sp - 7392#64) + 0x15f0#64) ourIdSk bundle.signedPreKeyPublic hdh1_b)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh1Ptr, hdh1_ne, hdh1_bnd⟩; have _ := hdh1_ne; have _ := hdh1_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x7fc; sym_bind_regs rM1
    have hl1 : dh1.length = 32 := List.Vector.toList_length _
    have _ : rM1.x0.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1]; change rM1.x0.toNat + 32 ≤ 2 ^ 64
      have hsec_u : rAlloc.x0.toNat + 192 ≤ 2 ^ 64 := hsec_bnd64
      dsimp only [rM1, rAlloc] at hsec_u ⊢; bv_omega
    have _ : rM1.x1.toNat + (BitVec.ofNat 64 dh1.length).toNat ≤ 2 ^ 64 := by
      rw [hl1]; change rM1.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM1]; omega
    have _ : dh1.length = (BitVec.ofNat 64 dh1.length).toNat := by rw [hl1]; rfl
    rw [regs_eq_of_fields rM1 { rM1 with x2 := BitVec.ofNat 64 dh1.length } (h2 := by rw [hl1])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_memcpy_uninit_ok env .full dh1); have hcsM1 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x814
    refine reaches_forget_ptsTo_len dh1Ptr 32 (bs := dh1) hl1 (by sep_frame; exact Entails.rfl) ?_
    let paB := paA - mallocPhysCost 32; let saB := saA - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_dealloc_ok env dh1Ptr 32 paB saB); have hcsD1 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_15f0 (p := (rb0.sp - 7392#64) + 0x15f0#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8) dh1 32 rfl (by simp [hl1]))]
    -- DH2 (`baseKp.privateKey` copied to `spF + 0x990`, `bundle.identityKey.publicKey`)
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x850
    have h990_sp := uninit_seg ((rb0.sp - 7392#64) + 0x990#64) [16, 16] (N := 32)
    dsimp only [UninitSegments] at h990_sp; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h990_sp
    sep_rw [Entails.of_eq h990_sp]
    have h398_open : PrivateKeyAt ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey ⊢
        ptsTo ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey.bytes.toList := by
      dsimp only [PrivateKeyAt]; exact AtomSep.sepConj_elim_right _ _
    refine reaches_apply_sub h398_open (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_32_u128_pair ((rb0.sp - 7392#64) + 0x398#64) baseKp.privateKey.bytes.toList
      (List.Vector.toList_length _))]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sym_steps to 0x874
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsTo_32_u128_pair ((rb0.sp - 7392#64) + 0x398#64) baseKp.privateKey.bytes.toList (List.Vector.toList_length _)).symm)]
    sep_rw [Entails.of_eq (by simpa only [BitVec.add_assoc, BitVec.reduceAdd] using
      (ptsTo_32_u128_pair ((rb0.sp - 7392#64) + 0x990#64) baseKp.privateKey.bytes.toList (List.Vector.toList_length _)).symm)]
    have h990_pk : ptsTo ((rb0.sp - 7392#64) + 0x990#64) .full baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7392#64) + 0x990#64) .full baseKp.privateKey := by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
    have h398_pk : ptsTo ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey.bytes.toList ⊢
        PrivateKeyAt ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey := by
      dsimp only [PrivateKeyAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; exact Entails.rfl
    refine reaches_apply_sub h990_pk (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub h398_pk (by sep_frame; exact Entails.rfl) ?_)
    have hpaB : mallocPhysCost 32 ≤ paB := by omega
    have hsaB : mallocSlotsCost 32 ≤ saB := by omega
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (env.private_key_calc_agr_ok ((rb0.sp - 7392#64) + 0x15f0#64)
      ((rb0.sp - 7392#64) + 0x990#64) ((rb0.sp - 7392#64) + 0x3b8#64) .full .full
      baseKp.privateKey bundle.identityKey.publicKey paB saB)
    have hcs2 := ‹CalleeSavedPreserved _ _›
    let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
    have hdh2_b : (dh2 == List.replicate 32 0#8) = false := beq_false_of_ne hdh2
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paB saB
      ((rb0.sp - 7392#64) + 0x15f0#64) baseKp.privateKey bundle.identityKey.publicKey hdh2_b)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh2Ptr, hdh2_ne, hdh2_bnd⟩; have _ := hdh2_ne; have _ := hdh2_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x8d8; sym_bind_regs rM2
    have hl2 : dh2.length = 32 := List.Vector.toList_length _
    have _ : rM2.x0.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2]; change rM2.x0.toNat + 32 ≤ 2 ^ 64
      have hsec_u : rAlloc.x0.toNat + 192 ≤ 2 ^ 64 := hsec_bnd64
      dsimp only [rM2, rAlloc] at hsec_u ⊢; bv_omega
    have _ : rM2.x1.toNat + (BitVec.ofNat 64 dh2.length).toNat ≤ 2 ^ 64 := by
      rw [hl2]; change rM2.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM2]; omega
    have _ : dh2.length = (BitVec.ofNat 64 dh2.length).toNat := by rw [hl2]; rfl
    rw [regs_eq_of_fields rM2 { rM2 with x2 := BitVec.ofNat 64 dh2.length } (h2 := by rw [hl2])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_memcpy_uninit_ok env .full dh2); have hcsM2 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x8f0
    refine reaches_forget_ptsTo_len dh2Ptr 32 (bs := dh2) hl2 (by sep_frame; exact Entails.rfl) ?_
    let paC := paB - mallocPhysCost 32; let saC := saB - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_dealloc_ok env dh2Ptr 32 paC saC); have hcsD2 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_15f0 (p := (rb0.sp - 7392#64) + 0x15f0#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1) dh2 64
      (by simp [hl1]) (by simp [hl2]))]
    -- DH3 (`baseKp.privateKey` at `spF + 0x990`, `bundle.signedPreKeyPublic`)
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x970
    have hpaC : mallocPhysCost 32 ≤ paC := by omega
    have hsaC : mallocSlotsCost 32 ≤ saC := by omega
    sym_call (env.private_key_calc_agr_ok ((rb0.sp - 7392#64) + 0x15f0#64)
      ((rb0.sp - 7392#64) + 0x990#64) ((rb0.sp - 7392#64) + 0x3d8#64) .full .full
      baseKp.privateKey bundle.signedPreKeyPublic paC saC)
    have hcs3 := ‹CalleeSavedPreserved _ _›
    let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
    have hdh3_b : (dh3 == List.replicate 32 0#8) = false := beq_false_of_ne hdh3
    refine reaches_apply_sub (curveAgr_ok_open m.Heap m.Block paC saC
      ((rb0.sp - 7392#64) + 0x15f0#64) baseKp.privateKey bundle.signedPreKeyPublic hdh3_b)
      (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨dh3Ptr, hdh3_ne, hdh3_bnd⟩; have _ := hdh3_ne; have _ := hdh3_bnd
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x9d8; sym_bind_regs rM3
    have hl3 : dh3.length = 32 := List.Vector.toList_length _
    have _ : rM3.x0.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3]; change rM3.x0.toNat + 32 ≤ 2 ^ 64
      have hsec_u : rAlloc.x0.toNat + 192 ≤ 2 ^ 64 := hsec_bnd64
      dsimp only [rM3, rAlloc] at hsec_u ⊢; bv_omega
    have _ : rM3.x1.toNat + (BitVec.ofNat 64 dh3.length).toNat ≤ 2 ^ 64 := by
      rw [hl3]; change rM3.x1.toNat + 32 ≤ 2 ^ 64; dsimp only [rM3]; omega
    have _ : dh3.length = (BitVec.ofNat 64 dh3.length).toNat := by rw [hl3]; rfl
    rw [regs_eq_of_fields rM3 { rM3 with x2 := BitVec.ofNat 64 dh3.length } (h2 := by rw [hl3])]
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_memcpy_uninit_ok env .full dh3); have hcsM3 := ‹CalleeSavedPreserved _ _›
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0x9f0
    refine reaches_forget_ptsTo_len dh3Ptr 32 (bs := dh3) hl3 (by sep_frame; exact Entails.rfl) ?_
    let pa3 := paC - mallocPhysCost 32; let sa3 := saC - mallocSlotsCost 32
    (apply reaches_clean_ctx ctx; (case h => infer_instance))
    sym_call (bug02_dealloc_ok env dh3Ptr 32 pa3 sa3); have hcsD3 := ‹CalleeSavedPreserved _ _›
    refine reaches_forget_15f0 (p := (rb0.sp - 7392#64) + 0x15f0#64)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_privKey (p := (rb0.sp - 7392#64) + 0x990#64) (sk := baseKp.privateKey)
      (by sep_frame; exact Entails.rfl) ?_
    sep_rw [Entails.of_eq (ptsTo_append_len secBuf (List.replicate 32 0xff#8 ++ dh1 ++ dh2) dh3 96
      (by simp [hl1, hl2]) (by simp [hl3]))]
    -- Skip DH4 (`bundle.preKeyPublic = none`): `[sp + 0x428] = 0#8 ≠ 1` -> branch to `+0xb64`!
    have hopk_open : OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic ⊢
        ∃ₛ opkPad, ⌜((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 ∧ opkPad.length = 32⌝ ∗
          ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
          ptsTo (((rb0.sp - 7392#64) + 0x428#64) + 1#64) .full opkPad := by
      rw [hopk_none]; exact Entails.rfl
    refine reaches_apply_sub hopk_open (by sep_frame; exact Entails.rfl) ?_
    sym_open_inv as ⟨opkPad, hopkBnd, hlOpkPad⟩
    (apply reaches_clean_ctx ctx; (case h => infer_instance)); sym_steps to 0xb64; sym_bind_regs rOut
    have hfold_opk :
        (ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
         ptsTo (((rb0.sp - 7392#64) + 0x428#64) + 1#64) .full opkPad) ⊢
        OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic := by
      rw [hopk_none]; dsimp only [OptPublicKeyAt]
      exact Entails.trans (pure_sepConj_intro_left (And.intro hopkBnd hlOpkPad) Entails.rfl)
        (sepExists_intro (fun tail32 =>
          ⌜((rb0.sp - 7392#64) + 0x428#64).toNat + 33 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
            ptsToU8 ((rb0.sp - 7392#64) + 0x428#64) .full 0#8 ∗
            ptsTo (((rb0.sp - 7392#64) + 0x428#64) + 1#64) .full tail32) opkPad)
    refine reaches_apply_sub hfold_opk (by sep_frame; exact Entails.rfl) ?_
    refine reaches_apply_sub (sepImp_mp_swap
        (PrivateKeyAt ((rb0.sp - 7392#64) + 0x358#64) .full ourIdSk ∗
         PrivateKeyAt ((rb0.sp - 7392#64) + 0x398#64) .full baseKp.privateKey ∗
         PublicKeyAt ((rb0.sp - 7392#64) + 0x3b8#64) .full bundle.identityKey.publicKey ∗
         PublicKeyAt ((rb0.sp - 7392#64) + 0x3d8#64) .full bundle.signedPreKeyPublic ∗
         OptPublicKeyAt ((rb0.sp - 7392#64) + 0x428#64) .full bundle.preKeyPublic)
        (Bug02Params758 m (rb0.sp - 7392#64) kpkClonePtr ourIk ourIdSk baseKp bundle selfS))
      (by sep_frame; exact Entails.rfl) ?_
    have h5e0_back := uninit_seg ((rb0.sp - 7392#64) + 0x5e0#64) [0x3b0, 32, 0xc40, 24, 0x648] (N := 0x1670)
    dsimp only [UninitSegments] at h5e0_back; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h5e0_back
    sep_rw [Entails.of_eq h5e0_back.symm]
    have hlen128 :
        ptsTo ((rb0.sp - 7392#64) + 0x1c60#64) .full
          (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) + 96#64)) =
        ptsToU64 ((rb0.sp - 7392#64) + 0x1c60#64) .full 128#64 := rfl
    sep_rw [Entails.of_eq hlen128]
    have hsimdOut : SimdCsEq rb0 rOut :=
      simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
        (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs (simdCsEq_of_cs
          (simdCsEq_v8_15 hsimd) hcsS) hcsA) hcs1) hcsM1) hcsD1) hcs2) hcsM2) hcsD2) hcs3) hcsM3) hcsD3
    exact Reaches.mono_pre (by sep_perm)
      (hok secBuf pa3 sa3 rOut hsec_ne hsec_bnd64 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl hsimdOut)

end Private

/-! ## 6. Public Combined Stage 2 Theorem (`+0x03a8..+0x0b64`) -/

set_option maxHeartbeats 400000 in
/-- Steps `Bug02`'s mutated `initiate` from `+0x03a8` (after pre-checks) through `baseKp`,
`get_identity_key_pair`, `1568`-byte `kpkClone`, `is_same_account`, `Bug02Params758`, `192`-byte
`secrets`, and DH1–DH3 (`dh1..dh3 ≠ 0`, `bundle.preKeyPublic = none`), arriving at `+0x0b64`. -/
theorem bug02_initiate_3a8_to_b64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Keep : SepProp} {rb0 r1 : MachineRegs} {rem pa1 sa1 : Nat}
    {post : BitVec 64 → SepProp}
    (sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr : BitVec 64)
    {dqR dqL dqB dqOwn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {rName lName : List (BitVec 8)} {rDev lDev : BitVec 8} {chIdOwn : DirChanges}
    (bundle : PreKeyBundleData) (tape0 : List (BitVec 8))
    (ourIk : IdentityKey) (ourIdSk : PrivateKey)
    (env : Bug02InitiateEnv onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 7392 ≤ rb0.sp.toNat)
    (hrem : 4352 + m.mallocStackNeed + m.freeStackNeed + pops.callStack + sops.pollStack ≤ rem)
    (hkpk_len : bundle.kyberPreKeyPublicRaw.length = 1568)
    (hopk_none : bundle.preKeyPublic = none)
    (hv_idkp : DirValidRead entries [] chIdOwn idKeyPairFileBytes)
    (hidkp : evalGetIdentityKeyPair entries chIdOwn = some (ourIk, ourIdSk))
    (hdh1 : (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hdh2 : let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList ≠ List.replicate 32 0#8)
    (hdh3 : let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList ≠ List.replicate 32 0#8)
    (hpa1 : 1171968 + sops.keyPollPhys ≤ pa1) (hsa1 : 192 + sops.keyPollSlots ≤ sa1)
    (hsp : r1.sp = rb0.sp - 7392#64) (hx0 : r1.x0 = (rb0.sp - 7392#64) + 0x15f0#64) (hx1 : r1.x1 = 32#64)
    (hx19 : r1.x19 = sretPtr) (hx21 : r1.x21 = (rb0.sp - 7392#64) + 0x288#64)
    (hx23 : r1.x23 = (rb0.sp - 7392#64) + 0x80#64) (hx29 : r1.x29 = (rb0.sp - 7392#64) + 0x1c80#64)
    (hv0 : r1.simd.v0 = 0#128) (hsimd : SimdCsEq rb0 r1)
    (hok : ∀ (kpkClonePtr secBuf : BitVec 64) pa3 sa3 (r7 : MachineRegs),
      let spF := rb0.sp - 7392#64
      let baseKp := initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32)
      let selfS := isSameAccountBool ourIk lName bundle.identityKey rName
      let dh1 := (x25519Ref ourIdSk.bytes bundle.signedPreKeyPublic.bytes).toList
      let dh2 := (x25519Ref baseKp.privateKey.bytes bundle.identityKey.publicKey.bytes).toList
      let dh3 := (x25519Ref baseKp.privateKey.bytes bundle.signedPreKeyPublic.bytes).toList
      let secPrefix := List.replicate 32 0xff#8 ++ dh1 ++ dh2 ++ dh3
      let np1 := nextPtr + BitVec.ofNat 64 (min tape0.length 32)
      let tape1 := tape0.drop 32
      secBuf ≠ 0#64 → secBuf.toNat + 192 ≤ 2 ^ 64 →
      pa1 - (1171968 + sops.keyPollPhys) ≤ pa3 → sa1 - (192 + sops.keyPollSlots) ≤ sa3 →
      r7.sp = spF → r7.x19 = sretPtr → r7.x20 = spF + 0x338#64 → r7.x21 = spF + 0x378#64 →
      r7.x22 = spF + 0x3f8#64 → r7.x23 = spF + 0x80#64 → r7.x29 = spF + 0x1c80#64 → SimdCsEq rb0 r7 →
      Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0xb64#64)
        (ctx ∗ regsOwn r7 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x78 ∗
          ptsToU64 (spF + 0x78#64) .full (spF + 0x3b8#64) ∗
          Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
          Bug02Params758 m spF kpkClonePtr ourIk ourIdSk baseKp bundle selfS ∗
          Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x1670 ∗
          ptsTo (spF + 0x1c50#64) .full (leBytes64 192#64 ++ leBytes64 secBuf) ∗
          ptsToU64 (spF + 0x1c60#64) .full 128#64 ∗ ptsToUninit (spF + 0x1c68#64) 0x18 ∗
          ptsTo secBuf .full secPrefix ∗ ptsToUninit (secBuf + 128#64) 64 ∗ m.Block secBuf 192 ∗
          CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ CoinsState pl dqTape np1 tape1 ∗ m.Heap pa3 sa3 ∗ Keep) post) :
    let spF := rb0.sp - 7392#64
    Reaches onExit (pl.atomAddr bug02InitiateAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn r1 ∗ StackBelow spF rem ∗ ptsToUninit spF 0x80 ∗
        Bug02InitiateLocals pl spF remotePtr localPtr sessPtr idPtr bundlePtr ∗
        ptsToUninit (spF + 0x288#64) 0x340 ∗ Bug02WakerSlots pl spF ∗ ptsToUninit (spF + 0x5e0#64) 0x16a0 ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ CoinsState pl dqTape nextPtr tape0 ∗ m.Heap pa1 sa1 ∗ Keep) post := by
  intro spF
  dsimp only [spF]
  refine Reaches.mono_pre (by sep_perm)
    (bug02_base_kp_3a8_to_438 (rb0 := rb0) (r1 := r1) (rem := rem) (dqB := dqB) (dqTape := dqTape)
      (Keep := ptsToUninit (rb0.sp - 7392#64) 0x80 ∗ Bug02WakerSlots pl (rb0.sp - 7392#64) ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa1 sa1 ∗ Keep)
      sretPtr remotePtr localPtr sessPtr idPtr bundlePtr nextPtr bundle tape0 env hsp0 hf_le (by omega)
      hsp hx0 hx1 hx19 hx21 hx23 hx29 hv0 hsimd
      fun r2 hsp2 hx0_2 hx8_2 hx19_2 hx20_2 hx21_2 _ hx29_2 hsimd2 =>
        Reaches.mono_pre (by sep_perm)
          (bug02_poll_id_kp_438_to_5e4 (rb0 := rb0) (r2 := r2) (rem := rem) (pa1 := pa1) (sa1 := sa1)
            (dqOwn := dqOwn) (dqFs := dqFs)
            (Keep := CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
              PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
              CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
            sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
            (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
            bundle ourIk ourIdSk env hsp0 hf_le (by omega) hv_idkp hidkp (by omega) (by omega)
            hsp2 hx0_2 hx8_2 hx19_2 hx20_2 hx21_2 hx29_2 hsimd2
            fun pa2 sa2 r3 hpa2 hsa2 hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx23_3 hx27_3 hx29_3 hv0_3 hv1_3 hsimd3 =>
              Reaches.mono_pre (by sep_perm)
                (bug02_clone_same_5e4_to_758 (rb0 := rb0) (r3 := r3) (rem := rem) (pa2 := pa2) (sa2 := sa2)
                  (dqR := dqR) (dqL := dqL) (dqB := dqB) (rName := rName) (rDev := rDev) (lName := lName) (lDev := lDev)
                  (Keep := Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗
                    fdCredit 1 ∗ fsEntries dqFs entries ∗
                    CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
                  sretPtr remotePtr localPtr sessPtr idPtr bundlePtr
                  (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
                  bundle ourIk ourIdSk env hsp0 hf_le (by omega) hkpk_len hopk_none (by omega) (by omega)
                  hsp3 hx2_3 hx8_3 hx9_3 hx10_3 hx19_3 hx22_3 hx23_3 hx27_3 hx29_3 hv0_3 hv1_3 hsimd3
                  fun kpkClonePtr r5 hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5 =>
                    Reaches.mono_pre (by sep_perm)
                      (bug02_dh123_758_to_b64 (rb0 := rb0) (r5 := r5) (rem := rem)
                        (pa2 := pa2 - mallocPhysCost 1568) (sa2 := sa2 - mallocSlotsCost 1568)
                        (Keep := ptsToUninit (rb0.sp - 7392#64) 0x78 ∗
                          Bug02InitiateLocals pl (rb0.sp - 7392#64) remotePtr localPtr sessPtr idPtr bundlePtr ∗
                          Bug02WakerSlots pl (rb0.sp - 7392#64) ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗
                          CliAddressOwn m.Block localPtr dqL lName lDev ∗ PreKeyBundleOwn m.Block bundlePtr dqB bundle ∗
                          DirOwn m.Block idPtr 1#64 0 dqOwn chIdOwn ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
                          CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape0.length 32)) (tape0.drop 32) ∗ Keep)
                        sretPtr kpkClonePtr ourIk ourIdSk
                        (initKeyPairFromRaw32 (coinsDraw tape0 32).1 (coinsDraw_fst_length tape0 32))
                        bundle (isSameAccountBool ourIk lName bundle.identityKey rName) env hsp0 hf_le (by omega)
                        hopk_none hdh1 hdh2 hdh3
                        (by have : mallocPhysCost 1568 ≤ 207872 := by decide
                            omega)
                        (by have : mallocSlotsCost 1568 ≤ 32 := by decide
                            omega)
                        hsp5 hx19_5 hx20_5 hx21_5 hx22_5 hx23_5 hx24_5 hx29_5 hsimd5
                        fun secBuf pa3 sa3 r7 hsec_ne hsec_bnd hpa3 hsa3 hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7 =>
                          Reaches.mono_pre (by sep_perm)
                            (hok kpkClonePtr secBuf pa3 sa3 r7 hsec_ne hsec_bnd
                              (by have : mallocPhysCost 1568 ≤ 207872 := by decide
                                  omega)
                              (by have : mallocSlotsCost 1568 ≤ 32 := by decide
                                  omega)
                              hsp7 hx19_7 hx20_7 hx21_7 hx22_7 hx23_7 hx29_7 hsimd7)))))

end BugInjection.Proofs.Computational.Bug02.Initiate2
