/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b
public import LibsignalBinary.Proofs.Cli.StoresDropSpe
public import LibsignalBinary.Proofs.Cli.RatchetClone0
public import LibsignalBinary.Proofs.Cli.RatchetDefs
public import LibsignalBinary.Proofs.Cli.RatchetDrop1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

/-!
# `Natural/Bug33` `message_decrypt_prekey` Stage A Part 2 (`Bug33DecryptPrekey2`)

Verifies `Bug33`'s `message_decrypt_prekey<Coins>` closure on the OPK happy path
from `+0x0ddc` (`get_signed_pre_key`) through `get_kyber_pre_key`, eager 21B
error alloc+drop, `MAX_LOG_LEVEL_FILTER = 0`, and `get_pre_key` (`some opkId`)
to `+0x35d0` (`get_identity_key_pair`).
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches
  SepPersistent SepProp StackBelow emp extract_pers fdCredit fsEntries ptsTo
  ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_agree ptsTo_append
  ptsTo_split_own pure_sepConj_elim_left pure_sepConj_intro_left regsOwn
  sepConj_assoc sepConj_comm sepConj_elim_left sepConj_elim_right sepConj_emp
  sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro emp_sepConj word64OfBytesLE_leBytes64
)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
)
open CryptoGames.LibsignalSession (KeyPair ShaCompress)
open CryptoGames.LibsignalSessionApi (KyberPayload PreKeySignalMessage)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Generated.Cli (
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_f338034f43cf1bed19add95adef97012_89Atom
  libsignal_cli_handshake_cst16_off30Atom
)
open LibsignalBinary.Proofs.Runtime.Spec (
  RuntimeLoadedCtx RuntimePlacement RuntimeSatisfiesModule
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  KemKeyPairOwn KeyPairAt PreKeyRecordOwn ProtoSessionData ResultNeg2AnyErrOwn
  RustBoxSliceOwn RustVecU8Own SessionRecordRawOwn SignalProtocolErrorValOwn
  resultOkNeg2Word speTagBaseWord
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirOwn OptKeyPairAt OptKyberPayloadOwn OptPreKeyIdAt PreKeySignalMessageOwn
  SignedPreKeyRecordStructureOwn decimalBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (
  BoxedFuture16IdOwn DirValidRead PollReadyPreKeyResultOwn
  PollReadySignedPreKeyResultOwn SpkFileBounded StoresTraitVtablesLoaded
  evalGetKyberPreKey evalGetPreKey evalGetSignedPreKey getKyberPreKeyFutVtAtom
  getPreKeyFutVtAtom getSignedPreKeyFutVtAtom kyberPreKeyStoreVtAtom
  lastResortKyberDirBytes noopRetSpec noopRetSpec_frameX16 noopRetSpec_frameX30
  oneTimeKyberDirBytes oneTimePreKeysDirBytes preKeyStoreVtAtom
  signedPreKeyStoreVtAtom signedPreKeysDirBytes
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (
  boxed16IdTraitSpec boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getKyberPreKeyPollSpec getKyberPreKeyPollSpec_frameX16
  getKyberPreKeyPollSpec_frameX30 getKyberPreKeySpec getPreKeyPollSpec
  getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30 getPreKeySpec
  getSignedPreKeyPollSpec getSignedPreKeyPollSpec_frameX16
  getSignedPreKeyPollSpec_frameX30 getSignedPreKeySpec
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (
  CurveKeyPairSerdeResultOwn KemKeyPairSerdeResultOwn curveKeyPairDecode
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (
  CliExtProtocol CliProtocolModelOps
)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (
  kemKeyPairHeapAfter kemKeyPairOpt curveKeyPairSerdeFromPubPrivSpec_frameX16
  curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (
  CliExtStoresSpqr CliStoresSpqrOps
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  handshakeDropGlueSpeAtom messageDecryptPrekeyClosureAtom
  pack_rustVecU8Own_full_exact
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 (
  BoxedFutRawOwn MdpSavedRegs SimdV10To15Eq boxedFut16Id_to_raw
  simdV10To15Eq_step
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid exit_mdpSub neg1_add1_ne_zero
  neg2_add2_ne_zero reaches_bupd_sub reaches_pers_extract reaches_with_fut_vt
  regs_eq_of_fields simdV10To15Eq_upd split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a (
  reaches_bind_framed reaches_forget_u32
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2b (
  OptBlockOwn VecTailOwn cap64_not_niche cap64_zero_iff leBytes32_word32_4
  obtain_bytes7 orr_wzr_trunc32 reaches_cond_dealloc_slot
  reaches_cond_dealloc_sub reaches_forget_vec_to_opt reaches_step_sub
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  rustBoxSlice_ptr_lens split_kp_sret_1 trunc8_zext64 unpack_vecU8_full
  writeSlice_7_0 writeSlice_7_3 zext64_trunc32
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDefs (
  mallocPhysCost_le_linear mallocSlotsCost_le_const
)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (
  reaches_blr_call reaches_materialize_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (
  reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_u8
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  shiftAtomPl shiftAtomAddr shiftAtomPl_atomAddr_ne shiftAtomPl_no_veneers
)
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey1

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed16IdTraitSpec_frameX16 boxed16IdTraitSpec_frameX30
  getSignedPreKeyPollSpec_frameX16 getSignedPreKeyPollSpec_frameX30
  getKyberPreKeyPollSpec_frameX16 getKyberPreKeyPollSpec_frameX30
  getPreKeyPollSpec_frameX16 getPreKeyPollSpec_frameX30
  curveKeyPairSerdeFromPubPrivSpec_frameX16 curveKeyPairSerdeFromPubPrivSpec_frameX30
  kemKeyPairFromPubPrivSpec_frameX16 kemKeyPairFromPubPrivSpec_frameX30
  preKeyRecordKeyPairSpec_frameX16 preKeyRecordKeyPairSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  readSlice_7_0_4 readSlice_7_3_4 readSlice_8_1_4 readSlice_8_4_4
  writeSlice_7_0 writeSlice_7_3 leBytes32_word32_4 zext64_trunc32
  trunc8_zext64 orr_wzr_trunc32

/-! ## 1. Local Macros & Half-Borrow Helpers -/

local macro "exit_mdp2_to " c:term:max targetOff:term : tactic =>
  `(tactic| (
    apply exit_mdpSub $c $targetOff
    on_goal 1 => (
      dsimp only [shiftAtomPl, shiftAtomAddr]
      simp only [BEq.rfl, ↓reduceIte, BitVec.sub_eq_add_neg,
        BitVec.add_assoc, BitVec.reduceAdd]
      try rfl)))

local macro "bug33_cond_dealloc" m:term:arg hpl:term:arg hrt:term:arg hm:term:arg
    subAtom:term:arg off:term:arg cap:ident hcap63:term:arg bufPtr:term:arg
    pa:term:arg sa:term:arg : tactic => `(tactic|
  ((try dsimp only [OptBlockOwn, ptsToU64])
   cases $cap:ident with
   | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps; sym_pack_post
   | succ c =>
     have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 :=
       (cap64_zero_iff $hcap63).not.mpr (Nat.succ_ne_zero c)
     simp only [Nat.succ_ne_zero, ↓reduceIte]; (try sym_steps); sym_branch hz
     · exact False.elim (hnz (by simpa using hz))
     · sym_steps
       sym_call (liftBug33MdpSymOk $subAtom $off
         (ptsTo_drop_future_dealloc $m $bufPtr (c + 1) $pa $sa $hpl $hrt $hm))
       (try dsimp only [ptsToU64]); sym_pack_post))

private theorem own_half_ne_full : Dfrac.own Qp.half ≠ Dfrac.full := by
  intro h
  have hq : Qp.half.val = Qp.full.val :=
    congrArg (fun d => match d with | .own q => q.val | .discarded => 0) h
  dsimp only [Qp.half, Qp.full] at hq; grind

private theorem ptsTo_half_split (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs =
      (ptsTo addr (.own Qp.half) bs ∗ ptsTo addr (.own Qp.half) bs) := by
  change ptsTo addr (.own Qp.full) bs = _
  rw [Qp.full_eq_half_add_half, ptsTo_split_own]

private theorem ptsTo_half_merge_agree {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo addr (.own Qp.half) bs1 ∗ ptsTo addr (.own Qp.half) bs2) ⊢
      ⌜bs1 = bs2⌝ ∗ ptsTo addr .full bs2 := by
  refine Entails.trans (extract_pers (ptsTo_agree hlen))
    (pure_sepConj_elim_left fun heq => ?_)
  subst heq; refine pure_sepConj_intro_left rfl ?_
  rw [ptsTo_half_split]; exact Entails.rfl

private theorem ptsToU64_half_merge_agree {addr w1 w2 : BitVec 64} :
    (ptsToU64 addr (.own Qp.half) w1 ∗ ptsToU64 addr (.own Qp.half) w2) ⊢
      ⌜w1 = w2⌝ ∗ ptsToU64 addr .full w2 := by
  unfold ptsToU64
  refine Entails.trans (ptsTo_half_merge_agree (by simp))
    (pure_sepConj_elim_left fun heq => ?_)
  exact pure_sepConj_intro_left
    (by simpa only [word64OfBytesLE_leBytes64] using
      congrArg (fun bs => word64OfBytesLE bs 0) heq) Entails.rfl

private def PreKeyRecHalfWitness (block : BitVec 64 → Nat → SepProp) (recPtr : BitVec 64)
    (capPub : Nat) (pubPtr : BitVec 64) (pubBs : List (BitVec 8))
    (capPriv : Nat) (privPtr : BitVec 64) (privBs : List (BitVec 8))
    (opkId : BitVec 32) (pad4 : List (BitVec 8)) : SepProp :=
  ptsToU64 recPtr (.own Qp.half) (BitVec.ofNat 64 capPub) ∗
  ptsToU64 (recPtr + 8#64) (.own Qp.half) pubPtr ∗
  ptsToU64 (recPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 pubBs.length) ∗
  ptsTo pubPtr (.own Qp.half) pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
  ptsToU64 (recPtr + 24#64) (.own Qp.half) (BitVec.ofNat 64 capPriv) ∗
  ptsToU64 (recPtr + 32#64) (.own Qp.half) privPtr ∗
  ptsToU64 (recPtr + 40#64) (.own Qp.half) (BitVec.ofNat 64 privBs.length) ∗
  ptsTo privPtr (.own Qp.half) privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
  ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)

private theorem vec_borrow_half (block : BitVec 64 → Nat → SepProp)
    {hdrPtr bufPtr : BitVec 64} {cap : Nat} {bs : List (BitVec 8)}
    (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap)
    (hc63 : cap < 2 ^ 63) (hne : bufPtr ≠ 0#64)
    (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
     ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
     ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
     ptsTo bufPtr .full bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
      ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
      ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr (.own Qp.half) bs := by
  dsimp only [ptsToU64]
  rw [ptsTo_half_split hdrPtr, ptsTo_half_split (hdrPtr + 8#64),
    ptsTo_half_split (hdrPtr + 16#64), ptsTo_half_split bufPtr]
  have hbody : ptsTo bufPtr (.own Qp.half) bs =
      (if cap = 0 then emp
       else ptsTo bufPtr (.own Qp.half) bs ∗
         (if Dfrac.own Qp.half = Dfrac.full then
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            block bufPtr cap
          else emp)) := by
    cases cap with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  have hpack :
      (ptsTo hdrPtr (.own Qp.half) (leBytes64 (BitVec.ofNat 64 cap)) ∗
       ptsTo (hdrPtr + 8#64) (.own Qp.half) (leBytes64 bufPtr) ∗
       ptsTo (hdrPtr + 16#64) (.own Qp.half) (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
       ptsTo bufPtr (.own Qp.half) bs) ⊢
      RustVecU8Own block hdrPtr (.own Qp.half) bs := by
    unfold RustVecU8Own
    refine Entails.trans ?_ (sepExists_intro _ cap)
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    rw [pure_eq_emp ⟨hhdr, hle, hc63, hne, hbnd⟩, emp_sepConj, ← hbody]
    dsimp only [ptsToU64]; sep_perm
  exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem reaches_vec_unborrow_to_opt {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    {post : BitVec 64 → SepProp} (hle : bs.length ≤ cap)
    (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢
      (RustVecU8Own block hdrPtr (.own Qp.half) bs ∗
       ptsToU64 hdrPtr (.own Qp.half) (BitVec.ofNat 64 cap) ∗
       ptsToU64 (hdrPtr + 8#64) (.own Qp.half) bufPtr ∗
       ptsToU64 (hdrPtr + 16#64) (.own Qp.half) (BitVec.ofNat 64 bs.length) ∗
       ptsTo bufPtr (.own Qp.half) bs ∗ VecTailOwn block bufPtr bs.length cap) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit hdrPtr 24 ∗ OptBlockOwn block bufPtr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [RustVecU8Own]
  sym_open_inv as ⟨cap', bufPtr', _, hle', _, _, _⟩
  have hbody :
      (if cap' = 0 then emp
       else ptsTo bufPtr' (.own Qp.half) bs ∗
         (if Dfrac.own Qp.half = Dfrac.full then
            ptsToUninit (bufPtr' + BitVec.ofNat 64 bs.length) (cap' - bs.length) ∗
            block bufPtr' cap'
          else emp)) = ptsTo bufPtr' (.own Qp.half) bs := by
    cases cap' with
    | zero =>
      have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp only [↓reduceIte, AtomSep.ptsTo_nil]
    | succ c => simp only [Nat.succ_ne_zero, ↓reduceIte, own_half_ne_full, sepConj_emp]
  rw [hbody]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr) (w1 := BitVec.ofNat 64 cap')
    (w2 := BitVec.ofNat 64 cap)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 8#64) (w1 := bufPtr') (w2 := bufPtr)]
  sep_rw [ptsToU64_half_merge_agree (addr := hdrPtr + 16#64)
    (w1 := BitVec.ofNat 64 bs.length) (w2 := BitVec.ofNat 64 bs.length)]
  refine Reaches.assert_pure (φ := bufPtr' = bufPtr) (by sep_cancel) fun hptr => ?_
  subst hptr
  sep_rw [ptsTo_half_merge_agree (addr := bufPtr') (bs1 := bs) (bs2 := bs) rfl]
  refine reaches_forget_u64 hdrPtr _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (hdrPtr + 8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (hdrPtr + 16#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit hdrPtr 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit hdrPtr 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact reaches_forget_vec_to_opt block bufPtr' bs cap hle hbnd
    (by sep_frame; exact Entails.rfl) (Reaches.mono_pre (by sep_cancel) hk)

private theorem preKeyRecord_borrow_half (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    (hrec : recPtr.toNat + 56 ≤ 2 ^ 64) (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hcapPub63 : capPub < 2 ^ 63)
    (hpub_ne : pubPtr ≠ 0#64) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hcapPriv63 : capPriv < 2 ^ 63)
    (hpriv_ne : privPtr ≠ 0#64) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64) :
    (ptsToU64 recPtr .full (BitVec.ofNat 64 capPub) ∗
     ptsToU64 (recPtr + 8#64) .full pubPtr ∗
     ptsToU64 (recPtr + 16#64) .full (BitVec.ofNat 64 pubBs.length) ∗
     ptsTo pubPtr .full pubBs ∗ VecTailOwn block pubPtr pubBs.length capPub ∗
     ptsToU64 (recPtr + 24#64) .full (BitVec.ofNat 64 capPriv) ∗
     ptsToU64 (recPtr + 32#64) .full privPtr ∗
     ptsToU64 (recPtr + 40#64) .full (BitVec.ofNat 64 privBs.length) ∗
     ptsTo privPtr .full privBs ∗ VecTailOwn block privPtr privBs.length capPriv ∗
     ptsTo (recPtr + 48#64) .full (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
      PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4 := by
  have hv1 := vec_borrow_half block (hdrPtr := recPtr) (by omega)
    hpub_le hcapPub63 hpub_ne hpub_bnd
  have hv2 := vec_borrow_half block (hdrPtr := recPtr + 24#64) (by bv_omega)
    hpriv_le hcapPriv63 hpriv_ne hpriv_bnd
  rw [ptsTo_half_split (recPtr + 48#64) (leBytes32 opkId ++ pad4)]
  have hid_sp :
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4) =
      (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗
       ptsTo (recPtr + 52#64) (.own Qp.half) pad4) := by
    have hp := ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4) (by simp [hl4])
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc,
      BitVec.reduceAdd] using hp
  have hpack :
      (RustVecU8Own block recPtr (.own Qp.half) pubBs ∗
       RustVecU8Own block (recPtr + 24#64) (.own Qp.half) privBs ∗
       ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4)) ⊢
      PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId := by
    rw [hid_sp]; unfold PreKeyRecordOwn
    refine Entails.trans ?_ (sepExists_intro _ pad4)
    rw [pure_eq_emp ⟨hrec, hl4⟩, emp_sepConj]; sep_perm
  unfold PreKeyRecHalfWitness; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv2 ⊢
  sep_rw [hv1]; sep_rw [hv2]; exact Entails.trans (by sep_perm) (sepConj_mono_left _ hpack)

private theorem reaches_preKeyRecord_unborrow {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P R : SepProp} (block : BitVec 64 → Nat → SepProp)
    (recPtr : BitVec 64) {capPub capPriv : Nat} {pubPtr privPtr : BitVec 64}
    {pubBs privBs pad4 : List (BitVec 8)} {opkId : BitVec 32}
    {post : BitVec 64 → SepProp} (hl4 : pad4.length = 4)
    (hpub_le : pubBs.length ≤ capPub) (hpub_bnd : pubPtr.toNat + capPub ≤ 2 ^ 64)
    (hpriv_le : privBs.length ≤ capPriv) (hpriv_bnd : privPtr.toNat + capPriv ≤ 2 ^ 64)
    (hperm : P ⊢
      (PreKeyRecordOwn block recPtr (.own Qp.half) pubBs privBs opkId ∗
       PreKeyRecHalfWitness block recPtr capPub pubPtr pubBs capPriv privPtr privBs opkId pad4) ∗
      R)
    (hk : Reaches onExit pc
      (ptsToUninit recPtr 56 ∗ OptBlockOwn block pubPtr capPub ∗
       OptBlockOwn block privPtr capPriv ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [PreKeyRecordOwn, PreKeyRecHalfWitness]; sym_open_inv as ⟨pad4', _, hl4'⟩
  have hid_jn :
      (ptsToU32 (recPtr + 48#64) (.own Qp.half) opkId ∗
       ptsTo (recPtr + 52#64) (.own Qp.half) pad4') =
      ptsTo (recPtr + 48#64) (.own Qp.half) (leBytes32 opkId ++ pad4') := by
    have hp := (ptsTo_append (addr := recPtr + 48#64) (dq := .own Qp.half)
      (bs1 := leBytes32 opkId) (bs2 := pad4') (by simp [hl4'])).symm
    dsimp only [ptsToU32]
    simpa only [show (leBytes32 opkId).length = 4 from rfl, BitVec.add_assoc,
      BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid_jn]
  sep_rw [ptsTo_half_merge_agree (addr := recPtr + 48#64)
    (bs1 := leBytes32 opkId ++ pad4') (bs2 := leBytes32 opkId ++ pad4) (by simp [hl4', hl4])]
  refine reaches_forget_ptsTo_len (recPtr + 48#64) (bs := leBytes32 opkId ++ pad4) 8
    (by simp [hl4]) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_to_opt block recPtr pubPtr capPub pubBs hpub_le hpub_bnd
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_vec_unborrow_to_opt block (recPtr + 24#64) privPtr capPriv privBs
    hpriv_le hpriv_bnd (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit recPtr 24 24 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit recPtr 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by sep_cancel) hk

/-! ## 2. Step 4: `get_signed_pre_key` -> `get_kyber_pre_key` (`+0x0ddc -> +0x0850`) -/

set_option maxHeartbeats 400000 in
private theorem bug33_copy_spk_1260 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded bug33MdpWin_1260
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_1260.id 0x1260) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF : BitVec 64) (ourSpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_26 : r.x26 = a.futPtr + 0x378#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_1260.id 0x1260
    Reaches onExit (plS.atomAddr bug33MdpWin_1260.id + 0#64)
      ((CodeAtomLoaded bug33MdpWin_1260 plS ∗ ctx) ∗ regsOwn r ∗
       CurveKeyPairSerdeResultOwn m.Block (spF + 0xa80#64) .full (.ok ourSpkKp) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
       ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (a.futPtr + 0x378#64) 64)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_1260.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x21 = a.futPtr + 0x370#64 ∧
          r'.x22 = r.x22 ∧ r'.x24 = a.cxPtr ∧ r'.x26 = a.futPtr + 0x378#64 ∧
          r'.x27 = r.x27 ∧ r'.x28 = r.x28 ∧ r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
        ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
        ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
        ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (spF + 0xa80#64) 72) := by
  dsimp only
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hsp_lt; have _ := hspF_al
  have h378_sp : ptsToUninit (a.futPtr + 0x378#64) 64 =
      (ptsToUninit (a.futPtr + 0x378#64) 7 ∗ ptsToUninit (a.futPtr + 0x37f#64) 16 ∗
       ptsToUninit (a.futPtr + 0x38f#64) 8 ∗ ptsToUninit (a.futPtr + 0x397#64) 8 ∗
       ptsToUninit (a.futPtr + 0x39f#64) 16 ∗ ptsToUninit (a.futPtr + 0x3af#64) 8 ∗
       ptsToUninit (a.futPtr + 0x3b7#64) 1) := by
    rw [split_uninit (a.futPtr + 0x378#64) 7 57 64,
      show (a.futPtr + 0x378#64) + 7#64 = a.futPtr + 0x37f#64 by bv_omega,
      split_uninit (a.futPtr + 0x37f#64) 16 41 57,
      show (a.futPtr + 0x37f#64) + 16#64 = a.futPtr + 0x38f#64 by bv_omega,
      split_uninit (a.futPtr + 0x38f#64) 8 33 41,
      show (a.futPtr + 0x38f#64) + 8#64 = a.futPtr + 0x397#64 by bv_omega,
      split_uninit (a.futPtr + 0x397#64) 8 25 33,
      show (a.futPtr + 0x397#64) + 8#64 = a.futPtr + 0x39f#64 by bv_omega,
      split_uninit (a.futPtr + 0x39f#64) 16 9 25,
      show (a.futPtr + 0x39f#64) + 16#64 = a.futPtr + 0x3af#64 by bv_omega,
      split_uninit (a.futPtr + 0x3af#64) 8 1 9,
      show (a.futPtr + 0x3af#64) + 8#64 = a.futPtr + 0x3b7#64 by bv_omega]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0xa80#64) (a.futPtr + 0x378#64) ourSpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h378_sp]
  refine reaches_materialize_uninit (spF + 0x920#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x378#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x26 := a.futPtr + 0x378#64 }
    (hsp := hr_sp) (h19 := hr_19) (h26 := hr_26)]
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  refine reaches_apply_sub hfold_kp
    (by dsimp only [ptsToU8, ptsToU64, ptsToU128]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 0x3d0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x920#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa80#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa88#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xa98#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xaa8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xab8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac0#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0xac1#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xa80#64) 65 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

set_option maxHeartbeats 400000 in
theorem bug33_step4_get_spk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r3 : MachineRegs} {rem pa3 sa3 : Nat} {wD0 : BitVec 64}
    {dqCt dqSpk dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chSpk : DirChanges} {pm : PreKeySignalMessage}
    {innerAddrs : Option (List (BitVec 8))}
    {spkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {ourSpkKp : KeyPair} {kp : KyberPayload}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 304 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa3 : 300000 + sops.spkPollPhys ≤ pa3) (hsa3 : 64 + sops.spkPollSlots ≤ sa3)
    (hv_spk : DirValidRead entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hb_spk : SpkFileBounded entries signedPreKeysDirBytes chSpk
      (decimalBytes pm.signedPreKeyId.toNat))
    (hspk : evalGetSignedPreKey entries chSpk pm.signedPreKeyId = some spkRec)
    (hspk_dec : curveKeyPairDecode spkRec.publicKey spkRec.privateKey = .ok ourSpkKp)
    (hkp_eq : pm.kyberPayload = some kp)
    (hsp3 : r3.sp = rb0.sp - 0xcd0#64) (hx8 : r3.x8 = a.ctPtr)
    (hx19 : r3.x19 = a.futPtr) (hx20 : r3.x20 = pl.atomAddr signedPreKeyStoreVtAtom.id)
    (hx22 : r3.x22 = a.signedPreKeyStorePtr) (hx24 : r3.x24 = a.futPtr + 0x4d2#64)
    (hx26 : r3.x26 = a.futPtr + 0x378#64) (hx29 : r3.x29 = rb0.sp - 0x60#64)
    (hsimd3 : SimdV10To15Eq rb0 r3)
    (hk : ∀ (kpkFut : BitVec 64) pa4 sa4 (r4 : MachineRegs),
      pa3 - (300000 + sops.spkPollPhys) ≤ pa4 →
      sa3 - (64 + sops.spkPollSlots) ≤ sa4 →
      r4.sp = rb0.sp - 0xcd0#64 → r4.x0 = kpkFut →
      r4.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id →
      r4.x19 = a.futPtr → r4.x21 = a.futPtr + 0x370#64 →
      r4.x24 = a.cxPtr → r4.x26 = a.futPtr + 0x378#64 →
      r4.x27 = a.pollSretPtr → r4.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r4 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
        (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         Bug33PpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
         ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
         ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
         ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
         BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.signedPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd0#64) 8 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0ddc#64)
      (ctx ∗ regsOwn r3 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       Bug33PpiEnv pl a ∗
       ptsToUninit (a.futPtr + 0x378#64) 0x60 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.signedPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id) 15 dqSpk chSpk ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xc0#64) 8 ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToU64 (spF + 0xd0#64) .full wD0 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa3 sa3 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  have h378_sp : ptsToUninit (a.futPtr + 0x378#64) 0x60 =
      (ptsToUninit (a.futPtr + 0x378#64) 64 ∗ ptsToUninit (a.futPtr + 0x3b8#64) 0x20) := by
    rw [split_uninit (a.futPtr + 0x378#64) 64 0x20 0x60,
      show (a.futPtr + 0x378#64) + 64#64 = a.futPtr + 0x3b8#64 by bv_omega]
  have h4d3_sp : ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 =
      (ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗ ptsToUninit (a.futPtr + 0x4d8#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4e0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0) := by
    rw [split_uninit (a.futPtr + 0x4d3#64) 5 0x2e0 0x2e5,
      show (a.futPtr + 0x4d3#64) + 5#64 = a.futPtr + 0x4d8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4d8#64) 8 0x2d8 0x2e0,
      show (a.futPtr + 0x4d8#64) + 8#64 = a.futPtr + 0x4e0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4e0#64) 8 0x2d0 0x2d8,
      show (a.futPtr + 0x4e0#64) + 8#64 = a.futPtr + 0x4e8#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0xb0 =
      (ptsToUninit spF 0x98 ∗ ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToUninit (spF + 0xa0#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 8) := by
    rw [split_uninit spF 0x98 0x18 0xb0,
      split_uninit (spF + 0x98#64) 8 0x10 0x18,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 8 0x10,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]
  have he0_sp : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x2e8 ∗
       ptsToUninit (spF + 0x3d0#64) 88 ∗ ptsToUninit (spF + 0x428#64) 0x4f8 ∗
       ptsToUninit (spF + 0x920#64) 7 ∗ ptsToUninit (spF + 0x927#64) 0x159 ∗
       ptsToUninit (spF + 0xa80#64) 72 ∗ ptsToUninit (spF + 0xac8#64) 0x198) := by
    rw [split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2e8 0x890 0xb78,
      show (spF + 0xe8#64) + 0x2e8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 88 0x838 0x890,
      show (spF + 0x3d0#64) + 88#64 = spF + 0x428#64 by bv_omega,
      split_uninit (spF + 0x428#64) 0x4f8 0x340 0x838,
      show (spF + 0x428#64) + 0x4f8#64 = spF + 0x920#64 by bv_omega,
      split_uninit (spF + 0x920#64) 7 0x339 0x340,
      show (spF + 0x920#64) + 7#64 = spF + 0x927#64 by bv_omega,
      split_uninit (spF + 0x927#64) 0x159 0x1e0 0x339,
      show (spF + 0x927#64) + 0x159#64 = spF + 0xa80#64 by bv_omega,
      split_uninit (spF + 0xa80#64) 72 0x198 0x1e0,
      show (spF + 0xa80#64) + 72#64 = spF + 0xac8#64 by bv_omega]
  have h3d0_re : ptsToUninit (spF + 0x3d0#64) 88 =
      (ptsToUninit (spF + 0x3d0#64) 8 ∗ ptsToUninit (spF + 0x3d8#64) 1 ∗
       ptsToUninit (spF + 0x3d9#64) 79) := by
    rw [split_uninit (spF + 0x3d0#64) 8 80 88,
      show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by bv_omega,
      split_uninit (spF + 0x3d8#64) 1 79 80,
      show (spF + 0x3d8#64) + 1#64 = spF + 0x3d9#64 by bv_omega]
  sep_rw [Entails.of_eq h378_sp]; sep_rw [Entails.of_eq h4d3_sp]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq he0_sp]
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
  have hrepack_pm :
      (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
          pm.message innerAddrs ∗
       OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt pm.preKeyId ∗
       RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
       OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt
          pm.baseKey ∗
       LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt
          pm.identityKey ∗
       ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
       ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
       ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
       ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
      PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
    unfold PreKeySignalMessageOwn
    refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
    rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_pers_extract (vt_slot_get_spk_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_get_spk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0ddc 0xddc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 hven1 => ?_
  have _ := hcode1
  have hva8 := hven1 bug33MdpWin_0ddc.id 0xa8
  have hvcc := hven1 bug33MdpWin_0ddc.id 0xcc
  have _ := hva8; have _ := hvcc
  rw [regs_eq_of_fields r3
    { r3 with
      sp := spF, x8 := a.ctPtr, x19 := a.futPtr,
      x20 := pl.atomAddr signedPreKeyStoreVtAtom.id,
      x22 := a.signedPreKeyStorePtr, x24 := a.futPtr + 0x4d2#64,
      x26 := a.futPtr + 0x378#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp3) (h8 := hx8) (h19 := hx19) (h20 := hx20) (h22 := hx22)
    (h24 := hx24) (h26 := hx26) (h29 := hx29)]
  sym_steps to 0x10; sym_step; sym_bind_regs rCallSpk
  have hsimdCS : SimdV10To15Eq rb0 rCallSpk := simdV10To15Eq_upd hsimd3
  refine reaches_blr_call (rb := rCallSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0ddc.id 0xddc).atomAddr bug33MdpWin_0ddc.id + 0x14#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.get_spk_ok a.signedPreKeyStorePtr pm.signedPreKeyId pa3 sa3))
    hspF_al rfl (by dsimp [getSignedPreKeySpec, boxed16IdTraitSpec]; omega)
    (by rw [show rCallSpk.sp = spF from rfl]
        dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]
        rw [pure_eq_emp ⟨rfl, by simp [rCallSpk], by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rS1 hcsS1 => ?_
  rw [show rCallSpk.sp = spF from rfl]
  dsimp only [getSignedPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_s1⟩
  have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
  rw [regs_eq_of_fields rS1
    { rS1 with
      sp := spF, x1 := pl.atomAddr getSignedPreKeyFutVtAtom.id, x19 := a.futPtr,
      x26 := a.futPtr + 0x378#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS1.sp_eq) (h1 := hvt_s1) (h19 := hcsS1.x19_eq)
    (h26 := hcsS1.x26_eq) (h29 := hcsS1.x29_eq)]
  sym_steps to 0x34; sym_step; sym_bind_regs rPollSpk
  have hsimdPS : SimdV10To15Eq rb0 rPollSpk := simdV10To15Eq_upd hsimdS1
  refine reaches_blr_call (rb := rPollSpk) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0ddc.id 0xddc).atomAddr bug33MdpWin_0ddc.id + 0x38#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_spk_ok (spF + 0x3d0#64) rS1.x0 a.signedPreKeyStorePtr
        pm.signedPreKeyId dqSpk dqFs entries chSpk
        (pa3 - mallocPhysCost 16) (sa3 - mallocSlotsCost 16)))
    hspF_al rfl (by dsimp [getSignedPreKeyPollSpec]; omega)
    (by rw [show rPollSpk.sp = spF from rfl]
        dsimp only [getSignedPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hv_spk, hb_spk, by omega, by omega⟩,
          emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rS2 hcsS2 => ?_
  rw [show rPollSpk.sp = spF from rfl]
  dsimp only [getSignedPreKeyPollSpec]; sym_open_inv as ⟨paS, saS, hpaS, hsaS⟩
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block rS1.x0 a.signedPreKeyStorePtr pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rS2
    { rS2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsS2.sp_eq) (h19 := hcsS2.x19_eq) (h21 := hcsS2.x21_eq)
    (h24 := hcsS2.x24_eq) (h26 := hcsS2.x26_eq) (h27 := hcsS2.x27_eq)
    (h29 := hcsS2.x29_eq)]
  refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide)
    (by sep_frame; exact Entails.rfl) ?_
  rw [hspk]
  dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Spk, _, hl4Spk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3d0#64) spkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 24#64) spkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 48#64) spkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_steps to 0x8c; sym_bind_regs rPreD
    have hsimdPD : SimdV10To15Eq rb0 rPreD := simdV10To15Eq_upd hsimdS2
    refine reaches_step_sub ctx bug33MdpWin_0ddc 0xddc rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0ddc.id 0xddc).atomAddr bug33MdpWin_0ddc.id + 0x98#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x94; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem)
            (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
              bug33MdpWin_0ddc.id 0xddc).atomAddr bug33MdpWin_0ddc.id + 0x98#64)
            (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
            hspF_al rfl (by dsimp [noopRetSpec]; omega)
            (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
                sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD
      { rD with
        sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getSignedPreKeyFutVtAtom.id,
        x21 := rS1.x0, x22 := pubPtr, x23 := BitVec.ofNat 64 spkRec.publicKey.length,
        x24 := sigPtr, x25 := BitVec.ofNat 64 spkRec.privateKey.length,
        x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
        x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
      (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq)
      (h24 := hcsD.x24_eq) (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq)
      (h27 := hcsD.x27_eq) (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_0ddc 0xddc
      (ptsTo_drop_future_dealloc m rS1.x0 16 paS saS hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · have hpub63 : spkRec.publicKey.length < 2 ^ 63 := by omega
      have hpriv63 : spkRec.privateKey.length < 2 ^ 63 := by omega
      have hpub_lt : pubPtr.toNat + spkRec.publicKey.length ≤ 2 ^ 64 := by omega
      have hpriv_lt : privPtr.toNat + spkRec.privateKey.length ≤ 2 ^ 64 := by omega
      have ha80_72 : (spF + 0xa80#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
      have hst_serde : 304 ≤ rem := by omega
      sym_steps
      sym_call (liftBug33MdpSymOk bug33MdpWin_0ddc 0xddc
        (hp.curve_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
          spkRec.publicKey spkRec.privateKey))
      sym_bind_regs rKp; have hcsKp := ‹CalleeSavedPreserved _ _›
      have hsimdKp : SimdV10To15Eq rb0 rKp :=
        simdV10To15Eq_upd (simdV10To15Eq_step hsimdF hcsKp)
      refine reaches_forget_vec_to_opt m.Block pubPtr spkRec.publicKey capPub
        hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block privPtr spkRec.privateKey capPriv
        hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block sigPtr spkRec.signature capSig
        hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x424#64) 4 hl4Spk
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 80 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 84 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq h3d0_re]
      rw [hspk_dec]
      dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, hkp72, hl7K⟩
      sym_steps; sym_bind_regs rTo1260
      exit_mdp2_to ctx 0x1260#64
      have hrepack_kp :
          (ptsToU8 (spF + 0xa80#64) .full 0#8 ∗ KeyPairAt ((spF + 0xa80#64) + 1#64) .full ourSpkKp ∗
           ptsTo ((spF + 0xa80#64) + 65#64) .full pad7K) ⊢
          CurveKeyPairSerdeResultOwn m.Block (spF + 0xa80#64) .full (.ok ourSpkKp) := by
        unfold CurveKeyPairSerdeResultOwn
        refine Entails.trans ?_ (sepExists_intro _ pad7K)
        rw [pure_eq_emp ⟨hkp72, hl7K⟩, emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hrepack_kp (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
      refine reaches_pers_extract (vt_slot_get_kpk_of_vt hvt) (hk := ?_)
      refine reaches_with_bug33Mdp bug33MdpWin_1260 0x1260 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
      have _ := hcode2
      have hv88 := hven2 bug33MdpWin_1260.id 0x88
      have hv9c := hven2 bug33MdpWin_1260.id 0x9c
      have hvb0 := hven2 bug33MdpWin_1260.id 0xb0
      have _ := hv88; have _ := hv9c; have _ := hvb0
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_copy_spk_1260 ctx m a rb0 rTo1260 spF ourSpkKp ha hsp_lt hspF_al
          rfl rfl rfl (simdV10To15Eq_upd hsimdKp)) fun pc' => ?_
      sym_open_inv as ⟨rK1P, hpc', hspK, h19K, h21K, h22K, h24K, h26K, h27K, h28K, h29K, hsimdK1P⟩
      rw [hpc']
      rw [regs_eq_of_fields rK1P
        { rK1P with
          sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x22 := pubPtr,
          x24 := a.cxPtr, x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
          x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
        (hsp := hspK) (h19 := h19K) (h21 := h21K) (h22 := h22K)
        (h24 := h24K) (h26 := h26K) (h27 := h27K) (h28 := h28K) (h29 := h29K)]
      sym_bind_regs rK1P'
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_1260 0x1260 m rK1P' spF
        pubPtr capPub paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0x8c#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capPub hcapPub63 pubPtr paS saS) fun rK1 hcsK1 => ?_
      have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdK1P hcsK1
      rw [regs_eq_of_fields rK1
        { rK1 with
          sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
          x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsK1.sp_eq) (h19 := hcsK1.x19_eq) (h21 := hcsK1.x21_eq)
        (h24 := hcsK1.x24_eq) (h26 := hcsK1.x26_eq) (h27 := hcsK1.x27_eq)
        (h29 := hcsK1.x29_eq)]
      sym_steps to 0x90; sym_bind_regs rK2P
      have hsimdK2P : SimdV10To15Eq rb0 rK2P := simdV10To15Eq_upd hsimdK1
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_1260 0x1260 m rK2P spF
        (spF + 0xd0#64) privPtr capPriv paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0xa0#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capPriv hcapPriv63 privPtr paS saS) fun rK2 hcsK2 => ?_
      have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdK2P hcsK2
      rw [regs_eq_of_fields rK2
        { rK2 with
          sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
          x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h21 := hcsK2.x21_eq)
        (h24 := hcsK2.x24_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq)
        (h29 := hcsK2.x29_eq)]
      sym_steps to 0xa4; sym_bind_regs rK3P
      have hsimdK3P : SimdV10To15Eq rb0 rK3P := simdV10To15Eq_upd hsimdK2
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_1260 0x1260 m rK3P spF
        (spF + 0x98#64) sigPtr capSig paS saS rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0xb4#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_1260 0x1260
          capSig hcapSig63 sigPtr paS saS) fun rK3 hcsK3 => ?_
      have hsimdK3 : SimdV10To15Eq rb0 rK3 := simdV10To15Eq_step hsimdK3P hcsK3
      rw [regs_eq_of_fields rK3
        { rK3 with
          sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
          x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsK3.sp_eq) (h19 := hcsK3.x19_eq) (h21 := hcsK3.x21_eq)
        (h24 := hcsK3.x24_eq) (h26 := hcsK3.x26_eq) (h27 := hcsK3.x27_eq)
        (h29 := hcsK3.x29_eq)]
      dsimp only [Bug33PpiEnv]
      rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]
      sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
      refine reaches_apply_sub
        (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps; sym_branch hbr_kpz
      · exact False.elim (hct_ne (by simpa using hbr_kpz))
      · sym_steps to 0xd0; sym_step; sym_bind_regs rCallKpk
        have hsimdCK : SimdV10To15Eq rb0 rCallKpk := simdV10To15Eq_upd hsimdK3
        refine reaches_blr_call (rb := rCallKpk) (cap := rem)
          (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_1260.id 0x1260).atomAddr bug33MdpWin_1260.id + 0xd4#64)
          (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
            (hs.get_kpk_ok a.kyberPreKeyStorePtr kp.preKeyId paS saS))
          hspF_al rfl (by dsimp [getKyberPreKeySpec, boxed16IdTraitSpec]; omega)
          (by rw [show rCallKpk.sp = spF from rfl]
              dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]
              rw [pure_eq_emp ⟨rfl, by simp [rCallKpk], by omega, by omega⟩, emp_sepConj]
              sep_frame; try exact Entails.rfl) fun rK4 hcsK4 => ?_
        rw [show rCallKpk.sp = spF from rfl]
        dsimp only [getKyberPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_k4⟩
        have hsimdK4 : SimdV10To15Eq rb0 rK4 := simdV10To15Eq_step hsimdCK hcsK4
        rw [regs_eq_of_fields rK4
          { rK4 with
            sp := spF, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id, x19 := a.futPtr,
            x21 := a.futPtr + 0x370#64, x24 := a.cxPtr, x26 := a.futPtr + 0x378#64,
            x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
          (hsp := hcsK4.sp_eq) (h1 := hvt_k4) (h19 := hcsK4.x19_eq)
          (h21 := hcsK4.x21_eq) (h24 := hcsK4.x24_eq) (h26 := hcsK4.x26_eq)
          (h27 := hcsK4.x27_eq) (h29 := hcsK4.x29_eq)]
        sym_steps; sym_bind_regs rOut
        exit_mdp2_to ctx 0x0850#64
        refine reaches_apply_sub
          (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.sepImp_mp_swap
            (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
            (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
          (by sep_frame; exact Entails.rfl) ?_
        have hrepack_kp_opt :
            (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
             ptsToU32 (a.ctPtr + 0xa0#64) dqCt kp.preKeyId ∗
             ptsTo (a.ctPtr + 0xa4#64) dqCt pad4Kp) ⊢
            OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt pm.kyberPayload := by
          rw [hkp_eq]; unfold OptKyberPayloadOwn
          refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
          rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
        refine reaches_apply_sub hrepack_kp_opt (by sep_frame; exact Entails.rfl) ?_
        refine reaches_apply_sub hrepack_pm (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0x98#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
        refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit spF 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 8 0x2e8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x2f0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x2f8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x2f9 79 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x348 0x4f8 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x840 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x847 0x159 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x9a0 72 (by decide) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0xe0#64) 0x9e8 0x198 (by decide) (by sep_frame; exact Entails.rfl) ?_
        exact Reaches.mono_pre
          (by dsimp only [Bug33PpiEnv, ptsToU64, spF]; sep_cancel)
          (hk rK4.x0 (paS - mallocPhysCost 16) (saS - mallocSlotsCost 16) rOut
            (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (simdV10To15Eq_upd hsimdK4))

/-! ## 3. Step 5a: `get_kyber_pre_key` -> `get_pre_key` (`+0x0850 -> +0x0880`) -/

set_option maxHeartbeats 400000 in
private theorem bug33_kpk_eager_spe_09f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp) [SepPersistent ctx]
    [SepPersistent (CodeAtomLoaded bug33MdpWin_09f4
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF ctBoxPtr : BitVec 64) (dqCt : Dfrac) (pa sa rem : Nat)
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ m.Ctx) (hrts : RuntimeSatisfiesModule pl)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hpa21 : mallocPhysCost 21 ≤ pa) (hsa21 : mallocSlotsCost 21 ≤ sa)
    (hct_ne : ctBoxPtr ≠ 0#64)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr) (hr_24 : r.x24 = a.cxPtr)
    (hr_26 : r.x26 = a.futPtr + 0x378#64) (hr_27 : r.x27 = a.pollSretPtr)
    (hr_28 : r.x28 = spF + 0x360#64) (hr_29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4
    Reaches onExit (plS.atomAddr bug33MdpWin_09f4.id + 0x1f4#64)
      ((CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx) ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x448#64) .full a.ctPtr ∗
       ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
       ptsToUninit (spF + 0x3d0#64) 48 ∗ m.Heap pa sa)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_09f4.id + 0x254#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = a.ctPtr + 0x90#64 ∧
          r'.x24 = a.cxPtr ∧ r'.x26 = a.futPtr + 0x378#64 ∧ r'.x27 = a.pollSretPtr ∧
          r'.x28 = spF + 0x360#64 ∧ r'.x29 = rb0.sp - 0x60#64 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ StackBelow spF rem ∗
        ptsToU64 (a.futPtr + 0x448#64) .full a.ctPtr ∗
        ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr ∗
        ptsToUninit (spF + 0x3d0#64) 48 ∗
        m.Heap (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21)) := by
  dsimp only
  let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hct_248 : a.ctPtr.toNat + 248 ≤ 2 ^ 64 := by dsimp only [MdpFrontArgsValid] at ha; omega
  have h3d0_48 : (spF + 0x3d0#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have hro89 : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      ptsTo (plS.atomAddr lanon_f338034f43cf1bed19add95adef97012_89Atom.id) .discarded
        lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id
      lanon_f338034f43cf1bed19add95adef97012_89Atom.id 0x9f4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (bug33_ctx_lanon_89 hctx)
  have hroc30 : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      ptsTo (plS.atomAddr libsignal_cli_handshake_cst16_off30Atom.id) .discarded
        libsignal_cli_handshake_cst16_off30Atom.bytes := by
    rw [shiftAtomPl_atomAddr_ne pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id
      libsignal_cli_handshake_cst16_off30Atom.id 0x9f4 (by decide)]
    exact Entails.trans (sepConj_elim_right _ _) (bug33_ctx_cst16_30 hctx)
  refine reaches_pers_extract hro89 (hk := ?_)
  refine reaches_pers_extract hroc30 (hk := ?_)
  have h3d0_sp : ptsToUninit (spF + 0x3d0#64) 48 =
      (ptsToUninit (spF + 0x3d0#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 8 ∗
       ptsToUninit (spF + 0x3e8#64) 8 ∗ ptsToUninit (spF + 0x3f0#64) 1 ∗
       ptsToUninit (spF + 0x3f1#64) 15) := by
    rw [split_uninit (spF + 0x3d0#64) 16 32 48,
      show (spF + 0x3d0#64) + 16#64 = spF + 0x3e0#64 by bv_omega,
      split_uninit (spF + 0x3e0#64) 8 24 32,
      show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega,
      split_uninit (spF + 0x3e8#64) 8 16 24,
      show (spF + 0x3e8#64) + 8#64 = spF + 0x3f0#64 by bv_omega,
      split_uninit (spF + 0x3f0#64) 1 15 16,
      show (spF + 0x3f0#64) + 1#64 = spF + 0x3f1#64 by bv_omega]
  sep_rw [Entails.of_eq h3d0_sp]
  refine reaches_materialize_uninit (spF + 0x3f1#64) 15 (by sep_frame; exact Entails.rfl)
    fun pad15 hl15 => ?_
  have hcode : CodeAtomLoaded bug33MdpWin_09f4 plS ∗ ctx ⊢
      CodeAtomLoaded bug33MdpWin_09f4 plS := sepConj_elim_left _ _
  have hv1fc := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x1fc
  have hv208 := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x208
  have hv250 := shiftAtomPl_no_veneers (parentId := messageDecryptPrekeyClosureAtom.id)
    (subId := bug33MdpWin_09f4.id) (startOff := 0x9f4) hven bug33MdpWin_09f4.id 0x250
  have _ := hcode; have _ := hv1fc; have _ := hv208; have _ := hv250
  rw [regs_eq_of_fields r
    { r with
      sp := spF, x19 := a.futPtr, x24 := a.cxPtr, x26 := a.futPtr + 0x378#64,
      x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hr_sp) (h19 := hr_19) (h24 := hr_24) (h26 := hr_26)
    (h27 := hr_27) (h28 := hr_28) (h29 := hr_29)]
  have hshim_rem : 0 ≤ rem := Nat.zero_le _
  have halloc_rem : m.mallocStackNeed ≤ rem := by omega
  have hdrop_rem : 32 + m.freeStackNeed ≤ rem := by omega
  sym_steps
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4 (hrts.rust_no_alloc_shim_ok hrt))
  sym_bind_regs rSh; have hcsSh := ‹CalleeSavedPreserved _ _›
  have hsimdSh : SimdV10To15Eq rb0 rSh :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimd hcsSh)
  sym_steps
  have hpure_alloc :
      1 ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      (BitVec.zeroExtend 64 21#32).toNat ≤ MAX_MALLOC_REQ ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ 16 ∧
      (BitVec.zeroExtend 64 1#32).toNat ≤ (BitVec.zeroExtend 64 21#32).toNat ∧
      mallocPhysCost (BitVec.zeroExtend 64 21#32).toNat ≤ pa ∧
      mallocSlotsCost (BitVec.zeroExtend 64 21#32).toNat ≤ sa := by
    change 1 ≤ 21 ∧ 21 ≤ MAX_MALLOC_REQ ∧ 1 ≤ 16 ∧ 1 ≤ 21 ∧
      mallocPhysCost 21 ≤ pa ∧ mallocSlotsCost 21 ≤ sa
    dsimp [MAX_MALLOC_REQ]; exact ⟨by omega, by omega, by omega, by omega, hpa21, hsa21⟩
  sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4 (hrts.rust_alloc_ok m pa sa hrt hm))
  sym_bind_regs rAl; have hcsAl := ‹CalleeSavedPreserved _ _›
  have hsimdAl : SimdV10To15Eq rb0 rAl :=
    simdV10To15Eq_upd (simdV10To15Eq_step hsimdSh hcsAl)
  have h21_eq : (BitVec.zeroExtend 64 (BitVec.truncate 32 21#64)).toNat = 21 := rfl
  rw [h21_eq]
  refine Reaches.assert_pure
    (φ := rAl.x0 ≠ 0#64 ∧ rAl.x0.toNat % 16 = 0 ∧
      rAl.x0.toNat + 21 ≤ USER_VA_LIMIT ∧ rAl.x0.toNat + 21 ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
  sym_branch hbr_oom
  · exact False.elim (hbuf_nz (beq_iff_eq.mp hbr_oom))
  · refine reaches_materialize_uninit rAl.x0 21 (by sep_frame; exact Entails.rfl)
      fun u21 hu21 => ?_
    dsimp only [rAl] at hbuf_nz hbuf_bnd ⊢
    sym_steps to 0x238
    have hw1_len : (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))).length = 21 := by
      rw [AtomSep.Pure.writeSlice_length (by simp [hu21]), hu21]
    have _ := hw1_len
    sym_steps to 0x248; sym_branch hbr_ctz
    · exact False.elim (hct_ne (by simpa using hbr_ctz))
    · sym_step; sym_bind_regs rPreDrop
      let str21 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice u21 0
        (leBytes128 (word128OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 0 16) 0))) 13
        (leBytes64 (word64OfBytesLE
          (AtomSep.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_89Atom.bytes 13 8) 0))
      have hstr21 : str21.length = 21 := by
        dsimp only [str21]; rw [AtomSep.Pure.writeSlice_length (by simp [hw1_len]), hw1_len]
      have hc30_eq :
          leBytes128 (word128OfBytesLE
            (AtomSep.Pure.readSlice libsignal_cli_handshake_cst16_off30Atom.bytes 0 16) 0) =
          leBytes64 (speTagBaseWord + 24#64) ++ leBytes64 21#64 := by decide
      have hspe_pack :
          (ptsTo ((spF + 0x360#64) + 112#64) .full
              (leBytes128 (word128OfBytesLE
                (AtomSep.Pure.readSlice libsignal_cli_handshake_cst16_off30Atom.bytes 0 16) 0)) ∗
           ptsTo (spF + 0x3e0#64) .full (leBytes64 rAl.x0) ∗
           ptsTo (spF + 0x3e8#64) .full (leBytes64 (BitVec.zeroExtend 64 21#32)) ∗
           ptsTo (spF + 0x3f0#64) .full [BitVec.truncate 8 3#64] ∗
           ptsTo (spF + 0x3f1#64) .full pad15 ∗
           ptsTo rAl.x0 .full str21 ∗ m.Block rAl.x0 21) ⊢
          SignalProtocolErrorValOwn m.Block (spF + 0x3d0#64) .full
            (.withString 24 str21 (3#8 :: pad15)) := by
        rw [hc30_eq, ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq
          ((spF + 0x360#64) + 112#64) (speTagBaseWord + 24#64) 21#64]
        have ht16 :
            (ptsTo (spF + 0x3f0#64) .full [3#8] ∗ ptsTo (spF + 0x3f1#64) .full pad15) =
            ptsTo ((spF + 0x3d0#64) + 32#64) .full (3#8 :: pad15) := by
          have hp := (ptsTo_append (addr := spF + 0x3f0#64) (dq := .full)
            (bs1 := [3#8]) (bs2 := pad15) (by simp [hl15])).symm
          simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc,
            BitVec.reduceAdd] using hp
        have hvec := pack_rustVecU8Own_full_exact (block := m.Block)
          (hdrPtr := (spF + 0x3d0#64) + 8#64) (bufPtr := rAl.x0) (bs := str21)
          ⟨by bv_omega, Nat.le_refl _, by rw [hstr21]; decide, hbuf_nz,
            by rw [hstr21]; exact hbuf_bnd⟩ (by rw [hstr21]; decide)
        rw [hstr21] at hvec
        dsimp only [SignalProtocolErrorValOwn]
        rw [pure_eq_emp ⟨h3d0_48, by decide, by simp [hl15]⟩, emp_sepConj]
        dsimp only [ptsToU64] at hvec ⊢
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at ht16 hvec ⊢
        exact Entails.trans (by sep_rw [Entails.of_eq ht16]; sep_perm)
          (sepConj_mono_right _ (sepConj_mono_left _ hvec))
      refine reaches_apply_sub hspe_pack (by sep_frame; exact Entails.rfl) ?_
      sym_call (liftBug33MdpAtomOk bug33MdpWin_09f4 0x9f4 (by decide)
        (bug33_drop_glue_spe_val_ok m (spF + 0x3d0#64) (.withString 24 str21 (3#8 :: pad15))
          (pa - mallocPhysCost 21) (sa - mallocSlotsCost 21) hpl hven hctx hrt hm))
      sym_bind_regs rOut; have hcsOut := ‹CalleeSavedPreserved _ _›
      have hsimdOut : SimdV10To15Eq rb0 rOut :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdAl) hcsOut)
      refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
      refine Entails.trans ?_ (sepExists_intro _ rOut)
      exact pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimdOut⟩
        (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
          (sepConj_elim_left _ _))

set_option maxHeartbeats 800000 in
theorem bug33_step5a_get_kpk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r4 : MachineRegs} {rem pa4 sa4 : Nat} {kpkFut : BitVec 64}
    {dqCt dqKpkOt dqKpkLr dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chKpkOt chKpkLr : DirChanges} {pm : PreKeySignalMessage}
    {kp : KyberPayload} {innerAddrs : Option (List (BitVec 8))}
    {ourSpkKp : KeyPair}
    {kpkRec : CryptoVerification.RecordCodecs.SignedPreKeyRecordStructure}
    {kpkPub kpkSec : List (BitVec 8)} {opkId : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hrts : RuntimeSatisfiesModule pl) (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hpa4 : 4500000 + sops.kpkPollPhys ≤ pa4) (hsa4 : 256 + sops.kpkPollSlots ≤ sa4)
    (hkp_eq : pm.kyberPayload = some kp) (hopk_id : pm.preKeyId = some opkId)
    (hv_kpk_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_kpk_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_ot : SpkFileBounded entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hb_kpk_lr : SpkFileBounded entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat))
    (hkpk : evalGetKyberPreKey entries chKpkOt chKpkLr kp.preKeyId = some kpkRec)
    (hkem : kemKeyPairOpt kpkRec.publicKey kpkRec.privateKey = some (kpkPub, kpkSec))
    (hsp4 : r4.sp = rb0.sp - 0xcd0#64) (hx0 : r4.x0 = kpkFut)
    (hx1 : r4.x1 = pl.atomAddr getKyberPreKeyFutVtAtom.id)
    (hx19 : r4.x19 = a.futPtr) (hx21 : r4.x21 = a.futPtr + 0x370#64)
    (hx24 : r4.x24 = a.cxPtr) (hx26 : r4.x26 = a.futPtr + 0x378#64)
    (hx27 : r4.x27 = a.pollSretPtr) (hx29 : r4.x29 = rb0.sp - 0x60#64)
    (hsimd4 : SimdV10To15Eq rb0 r4)
    (hk : ∀ (opkFut : BitVec 64) pa5 sa5 (r5 : MachineRegs),
      pa4 - (4500000 + sops.kpkPollPhys) ≤ pa5 →
      sa4 - (256 + sops.kpkPollSlots) ≤ sa5 →
      r5.sp = rb0.sp - 0xcd0#64 → r5.x0 = opkFut →
      r5.x1 = pl.atomAddr getPreKeyFutVtAtom.id →
      r5.x19 = a.futPtr → r5.x21 = a.futPtr + 0x370#64 →
      r5.x24 = a.cxPtr → r5.x26 = a.futPtr + 0x378#64 →
      r5.x27 = a.pollSretPtr → r5.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 →
      r5.x29 = rb0.sp - 0x60#64 → SimdV10To15Eq rb0 r5 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0880#64)
        (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         Bug33PpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec ∗
         ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
         ptsToUninit (a.futPtr + 0x470#64) 0x61 ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
         ptsToU64 (a.futPtr + 0x4d8#64) .full opkFut ∗
         ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
         BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
         PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
         DirOwn m.Block a.kyberPreKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
         DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd0#64) 8 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa5 sa5 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0850#64)
      (ctx ∗ regsOwn r4 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       Bug33PpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       ptsToUninit (a.futPtr + 0x3b8#64) 0x20 ∗
       ptsToUninit (a.futPtr + 0x468#64) 0x69 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 0#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4d8#64) .full kpkFut ∗
       ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getKyberPreKeyFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
       BoxedFuture16IdOwn m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 0#8 ∗
       PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs ∗
       DirOwn m.Block a.kyberPreKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id) 23 dqKpkOt chKpkOt ∗
       DirOwn m.Block (a.kyberPreKeyStorePtr + 40#64)
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id) 26 dqKpkLr chKpkLr ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa4 sa4 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64 := by
    dsimp only [MdpFrontArgsValid] at ha; tauto
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_al : (spF + 0x3d0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3d0_88 : (spF + 0x3d0#64).toNat + 88 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hmc16 : mallocPhysCost 16 ≤ 132608 ∧ mallocSlotsCost 16 ≤ 32 := by decide
  have hmc21 : mallocPhysCost 21 ≤ 133000 ∧ mallocSlotsCost 21 ≤ 64 := by decide
  have h3b8_sp : ptsToUninit (a.futPtr + 0x3b8#64) 0x20 =
      (ptsToUninit (a.futPtr + 0x3b8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3c0#64) 8 ∗
       ptsToUninit (a.futPtr + 0x3c8#64) 8 ∗ ptsToUninit (a.futPtr + 0x3d0#64) 8) := by
    rw [split_uninit (a.futPtr + 0x3b8#64) 8 24 32,
      show (a.futPtr + 0x3b8#64) + 8#64 = a.futPtr + 0x3c0#64 by bv_omega,
      split_uninit (a.futPtr + 0x3c0#64) 8 16 24,
      show (a.futPtr + 0x3c0#64) + 8#64 = a.futPtr + 0x3c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x3c8#64) 8 8 16,
      show (a.futPtr + 0x3c8#64) + 8#64 = a.futPtr + 0x3d0#64 by bv_omega]
  have h468_sp : ptsToUninit (a.futPtr + 0x468#64) 0x69 =
      (ptsToUninit (a.futPtr + 0x468#64) 8 ∗ ptsToUninit (a.futPtr + 0x470#64) 0x61) := by
    rw [split_uninit (a.futPtr + 0x468#64) 8 0x61 0x69,
      show (a.futPtr + 0x468#64) + 8#64 = a.futPtr + 0x470#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0xb0 =
      (ptsToUninit spF 0x98 ∗ ptsToUninit (spF + 0x98#64) 8 ∗
       ptsToUninit (spF + 0xa0#64) 8 ∗ ptsToUninit (spF + 0xa8#64) 8) := by
    rw [split_uninit spF 0x98 0x18 0xb0,
      split_uninit (spF + 0x98#64) 8 0x10 0x18,
      show (spF + 0x98#64) + 8#64 = spF + 0xa0#64 by bv_omega,
      split_uninit (spF + 0xa0#64) 8 8 0x10,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]
  have he0_sp : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x2e8 ∗
       ptsToUninit (spF + 0x3d0#64) 88 ∗ ptsToUninit (spF + 0x428#64) 0x658 ∗
       ptsToUninit (spF + 0xa80#64) 48 ∗ ptsToUninit (spF + 0xab0#64) 0x1b0) := by
    rw [split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x2e8 0x890 0xb78,
      show (spF + 0xe8#64) + 0x2e8#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 88 0x838 0x890,
      show (spF + 0x3d0#64) + 88#64 = spF + 0x428#64 by bv_omega,
      split_uninit (spF + 0x428#64) 0x658 0x1e0 0x838,
      show (spF + 0x428#64) + 0x658#64 = spF + 0xa80#64 by bv_omega,
      split_uninit (spF + 0xa80#64) 48 0x1b0 0x1e0,
      show (spF + 0xa80#64) + 48#64 = spF + 0xab0#64 by bv_omega]
  sep_rw [Entails.of_eq h3b8_sp]; sep_rw [Entails.of_eq h468_sp]
  sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq he0_sp]
  refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0850 0x850 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r4
    { r4 with
      sp := spF, x0 := kpkFut, x1 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp4) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21)
    (h24 := hx24) (h26 := hx26) (h27 := hx27) (h29 := hx29)]
  sym_steps to 0x0c; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd hsimd4
  refine reaches_blr_call (rb := rPollK) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0850.id 0x850).atomAddr bug33MdpWin_0850.id + 0x10#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_kpk_ok (spF + 0x3d0#64) kpkFut a.kyberPreKeyStorePtr kp.preKeyId
        dqKpkOt dqKpkLr dqFs entries chKpkOt chKpkLr pa4 sa4))
    hspF_al rfl (by dsimp [getKyberPreKeyPollSpec]; omega)
    (by rw [show rPollK.sp = spF from rfl]
        dsimp only [getKyberPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3d0_al, h3d0_88, hkpk_80, hv_kpk_ot, hv_kpk_lr,
          hb_kpk_ot, hb_kpk_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rK2 hcsK2 => ?_
  rw [show rPollK.sp = spF from rfl]
  dsimp only [getKyberPreKeyPollSpec]; sym_open_inv as ⟨paK, saK, hpaK, hsaK⟩
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block kpkFut a.kyberPreKeyStorePtr kp.preKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rK2
    { rK2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsK2.sp_eq) (h19 := hcsK2.x19_eq) (h21 := hcsK2.x21_eq)
    (h24 := hcsK2.x24_eq) (h26 := hcsK2.x26_eq) (h27 := hcsK2.x27_eq)
    (h29 := hcsK2.x29_eq)]
  rw [hkpk]
  dsimp only [PollReadySignedPreKeyResultOwn, SignedPreKeyRecordStructureOwn]
  sym_open_inv as ⟨pad4Kpk, _, hl4Kpk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0x3d0#64) kpkRec.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 24#64) kpkRec.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0x3d0#64) + 48#64) kpkRec.signature)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capSig, sigPtr, hsig_le, hcapSig63, hsig_ne, hsig_bnd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_bind_regs rToAe8
    exit_mdp2_to ctx 0x0ae8#64
    refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_fut_vt hs.vt_get_kpk (hk := ?_); dsimp only
    refine reaches_with_bug33Mdp bug33MdpWin_09f4 0x9f4 0xf4 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcodeB hvenB => ?_
    have _ := hcodeB
    have hv148 := hvenB bug33MdpWin_09f4.id 0x148
    have hv170 := hvenB bug33MdpWin_09f4.id 0x170
    have hv1bc := hvenB bug33MdpWin_09f4.id 0x1bc
    have hv1d8 := hvenB bug33MdpWin_09f4.id 0x1d8
    have hv1f0 := hvenB bug33MdpWin_09f4.id 0x1f0
    have _ := hv148; have _ := hv170; have _ := hv1bc; have _ := hv1d8; have _ := hv1f0
    sym_steps to 0x12c; sym_bind_regs rPreD
    have hsimdPD : SimdV10To15Eq rb0 rPreD :=
      simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK2)
    refine reaches_step_sub ctx bug33MdpWin_09f4 0x9f4 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x138#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x134; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem)
            (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
              bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x138#64)
            (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
            hspF_al rfl (by dsimp [noopRetSpec]; omega)
            (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
                sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD
      { rD with
        sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getKyberPreKeyFutVtAtom.id,
        x21 := pubPtr, x22 := BitVec.ofNat 64 kpkRec.publicKey.length,
        x23 := sigPtr, x25 := BitVec.ofNat 64 kpkRec.privateKey.length,
        x26 := kpkFut, x27 := a.pollSretPtr,
        x28 := BitVec.ofNat 64 capPub, x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
      (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq)
      (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
      (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
      (ptsTo_drop_future_dealloc m kpkFut 16 paK saK hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · have hpub63 : kpkRec.publicKey.length < 2 ^ 63 := by omega
      have hpriv63 : kpkRec.privateKey.length < 2 ^ 63 := by omega
      have hpub_lt : pubPtr.toNat + kpkRec.publicKey.length ≤ 2 ^ 64 := by omega
      have hpriv_lt : privPtr.toNat + kpkRec.privateKey.length ≤ 2 ^ 64 := by omega
      have ha80_48 : (spF + 0xa80#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
      have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by bv_omega
      have hpa_kem : mallocPhysCost 1568 + mallocPhysCost 3168 ≤ paK := by
        have _ := mallocPhysCost_le_linear 1568
        have _ := mallocPhysCost_le_linear 3168
        omega
      have hsa_kem : mallocSlotsCost 1568 + mallocSlotsCost 3168 ≤ saK := by
        have _ := mallocSlotsCost_le_const 1568
        have _ := mallocSlotsCost_le_const 3168
        omega
      have hst_kem : 64 + m.mallocStackNeed ≤ rem := by omega
      sym_steps
      sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
        (hp.kem_kp_serde_ok (spF + 0xa80#64) pubPtr privPtr .full .full
          kpkRec.publicKey kpkRec.privateKey paK saK))
      sym_bind_regs rKm; have hcsKm := ‹CalleeSavedPreserved _ _›
      have hsimdKm : SimdV10To15Eq rb0 rKm :=
        simdV10To15Eq_upd (simdV10To15Eq_step hsimdF hcsKm)
      rw [hkem]
      have hheap_eq : kemKeyPairHeapAfter m kpkRec.publicKey kpkRec.privateKey paK saK =
          m.Heap (paK - mallocPhysCost 1568 - mallocPhysCost 3168)
            (saK - mallocSlotsCost 1568 - mallocSlotsCost 3168) := by
        unfold kemKeyPairOpt at hkem; split at hkem
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          unfold kemKeyPairHeapAfter; simp [hc.1.1.1, hc.1.1.2, hc.1.2, hc.2]
        · cases hkem
      rw [hheap_eq]
      obtain ⟨paK2, hpaK2⟩ :
          ∃ n, paK - mallocPhysCost 1568 - mallocPhysCost 3168 = n := ⟨_, rfl⟩
      obtain ⟨saK2, hsaK2⟩ :
          ∃ n, saK - mallocSlotsCost 1568 - mallocSlotsCost 3168 = n := ⟨_, rfl⟩
      rw [hpaK2, hsaK2]
      refine reaches_forget_vec_to_opt m.Block pubPtr kpkRec.publicKey capPub
        hpub_le hpub_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block privPtr kpkRec.privateKey capPriv
        hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_vec_to_opt m.Block sigPtr kpkRec.signature capSig
        hsig_le hsig_bnd (by sep_frame; exact Entails.rfl) ?_
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64)
        (a.futPtr + 0x378#64) a.cxPtr).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 (spF + 0x3d0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3e8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3f0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x3f8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x400#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x408#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x410#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0x418#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u32 (spF + 0x420#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0x424#64) 4 hl4Kpk
        (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 16 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 40 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 64 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 72 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 80 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x3d0#64) 84 4 (by decide) (by sep_frame; exact Entails.rfl) ?_
      have h3d0_48_40 : ptsToUninit (spF + 0x3d0#64) 88 =
          (ptsToUninit (spF + 0x3d0#64) 48 ∗ ptsToUninit (spF + 0x400#64) 40) := by
        rw [split_uninit (spF + 0x3d0#64) 48 40 88,
          show (spF + 0x3d0#64) + 48#64 = spF + 0x400#64 by bv_omega]
      sep_rw [Entails.of_eq h3d0_48_40]
      dsimp only [ResultNeg2AnyErrOwn, KemKeyPairOwn, RustBoxSliceOwn]
      sym_open_inv as ⟨pad8K, ekPtr, dkPtr, _, _, hl8K, _, hek1568, hdk3168,
        _, hek_63, hek_ne, hek_bnd, _, hdk_63, hdk_ne, hdk_bnd⟩
      simp only [hek1568, hdk3168, show ¬(1568 = 0) by decide, show ¬(3168 = 0) by decide,
        ↓reduceIte, BitVec.add_assoc, BitVec.reduceAdd]
      sym_steps to 0x1ac; sym_bind_regs rC1P
      have hsimdC1P : SimdV10To15Eq rb0 rC1P := simdV10To15Eq_upd hsimdKm
      have hpack_kem :
          (ptsTo (a.futPtr + 0x3b8#64) .full (leBytes64 ekPtr) ∗
           ptsTo (a.futPtr + 0x3c0#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗
           ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568 ∗
           ptsTo (a.futPtr + 0x3c8#64) .full (leBytes64 dkPtr) ∗
           ptsTo (a.futPtr + 0x3d0#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗
           ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) ⊢
          KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec := by
        unfold KemKeyPairOwn
        have hek :
            (ptsTo (a.futPtr + 0x3b8#64) .full (leBytes64 ekPtr) ∗
             ptsTo (a.futPtr + 0x3c0#64) .full (leBytes64 (BitVec.ofNat 64 1568)) ∗
             ptsTo ekPtr .full kpkPub ∗ m.Block ekPtr 1568) ⊢
            RustBoxSliceOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub := by
          unfold RustBoxSliceOwn
          refine Entails.trans ?_ (sepExists_intro _ ekPtr)
          rw [pure_eq_emp ⟨by bv_omega, hek_63, hek_ne, hek_bnd⟩, emp_sepConj]
          simp only [hek1568, show ¬(1568 = 0) by decide, ↓reduceIte,
            BitVec.add_assoc, BitVec.reduceAdd]
          dsimp only [ptsToU64]; sep_perm
        have hdk :
            (ptsTo (a.futPtr + 0x3c8#64) .full (leBytes64 dkPtr) ∗
             ptsTo (a.futPtr + 0x3d0#64) .full (leBytes64 (BitVec.ofNat 64 3168)) ∗
             ptsTo dkPtr .full kpkSec ∗ m.Block dkPtr 3168) ⊢
            RustBoxSliceOwn m.Block (a.futPtr + 0x3c8#64) .full kpkSec := by
          unfold RustBoxSliceOwn
          refine Entails.trans ?_ (sepExists_intro _ dkPtr)
          rw [pure_eq_emp ⟨by bv_omega, hdk_63, hdk_ne, hdk_bnd⟩, emp_sepConj]
          simp only [hdk3168, show ¬(3168 = 0) by decide, ↓reduceIte,
            BitVec.add_assoc, BitVec.reduceAdd]
          dsimp only [ptsToU64]; sep_perm
        rw [pure_eq_emp ⟨by bv_omega, hek1568, hdk3168⟩, emp_sepConj]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        refine Entails.trans ?_ (sepConj_mono hek hdk); sep_perm
      refine reaches_apply_sub hpack_kem (by sep_frame; exact Entails.rfl) ?_
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_09f4 0x9f4 m rC1P spF
        pubPtr capPub paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1c0#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_09f4 0x9f4
          capPub hcapPub63 pubPtr paK2 saK2) fun rC1 hcsC1 => ?_
      have hsimdC1 : SimdV10To15Eq rb0 rC1 := simdV10To15Eq_step hsimdC1P hcsC1
      rw [regs_eq_of_fields rC1
        { rC1 with
          sp := spF, x19 := a.futPtr, x24 := a.cxPtr, x27 := a.pollSretPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsC1.sp_eq) (h19 := hcsC1.x19_eq) (h24 := hcsC1.x24_eq)
        (h27 := hcsC1.x27_eq) (h29 := hcsC1.x29_eq)]
      sym_steps to 0x1cc; sym_bind_regs rC2P
      have hsimdC2P : SimdV10To15Eq rb0 rC2P := simdV10To15Eq_upd hsimdC1
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_09f4 0x9f4 m rC2P spF
        (spF + 0xd0#64) privPtr capPriv paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1dc#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by
          dsimp only [OptBlockOwn, ptsToU64]
          cases capPriv with
          | zero => simp only [↓reduceIte, emp_sepConj]; sym_steps 1; sym_pack_post
          | succ c =>
            have hnz : BitVec.ofNat 64 (c + 1) ≠ 0#64 :=
              (cap64_zero_iff hcapPriv63).not.mpr (Nat.succ_ne_zero c)
            simp only [Nat.succ_ne_zero, ↓reduceIte]; sym_branch hz
            · exact False.elim (hnz (by simpa using hz))
            · sym_steps
              sym_call (liftBug33MdpSymOk bug33MdpWin_09f4 0x9f4
                (ptsTo_drop_future_dealloc m privPtr (c + 1) paK2 saK2 hpl hrt hm))
              (try dsimp only [ptsToU64]); sym_pack_post) fun rC2 hcsC2 => ?_
      have hsimdC2 : SimdV10To15Eq rb0 rC2 := simdV10To15Eq_step hsimdC2P hcsC2
      rw [regs_eq_of_fields rC2
        { rC2 with
          sp := spF, x19 := a.futPtr, x20 := BitVec.ofNat 64 capSig,
          x24 := a.cxPtr, x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
          x29 := rb0.sp - 0x60#64 }
        (hsp := hcsC2.sp_eq) (h19 := hcsC2.x19_eq) (h20 := hcsC2.x20_eq)
        (h24 := hcsC2.x24_eq) (h26 := hcsC2.x26_eq) (h27 := hcsC2.x27_eq)
        (h29 := hcsC2.x29_eq)]
      sym_steps to 0x1e0; sym_bind_regs rC3P
      have hsimdC3P : SimdV10To15Eq rb0 rC3P := simdV10To15Eq_upd hsimdC2
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_09f4 0x9f4 m rC3P spF
        (spF + 0x98#64) sigPtr capSig paK2 saK2 rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_09f4.id 0x9f4).atomAddr bug33MdpWin_09f4.id + 0x1f4#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_09f4 0x9f4
          capSig hcapSig63 sigPtr paK2 saK2) fun rC3 hcsC3 => ?_
      have hsimdC3 : SimdV10To15Eq rb0 rC3 := simdV10To15Eq_step hsimdC3P hcsC3
      dsimp only [Bug33PpiEnv, PreKeySignalMessageOwn]
      sym_open_inv as ⟨pad7Pm, hct_248, hpad7Pm⟩
      rw [hkp_eq]; dsimp only [OptKyberPayloadOwn]
      sym_open_inv as ⟨pad4Kp, hkp24, hl4Kp⟩
      refine reaches_apply_sub
        (rustBoxSlice_ptr_lens m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext)
        (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨ctBoxPtr, hct_ne⟩
      have hdupB :
          CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx ⊢
          (CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx) ∗
          (CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx) :=
        Entails.of_eq (AtomSep.pers_dup _)
      refine reaches_apply_sub hdupB (by sep_frame; exact Entails.rfl) ?_
      have _ := mallocPhysCost_le_linear 1568
      have _ := mallocPhysCost_le_linear 3168
      have _ := mallocPhysCost_le_linear 21
      have _ := mallocPhysCost_le_linear 16
      have _ := mallocSlotsCost_le_const 1568
      have _ := mallocSlotsCost_le_const 3168
      have _ := mallocSlotsCost_le_const 21
      have _ := mallocSlotsCost_le_const 16
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_kpk_eager_spe_09f4 ctx m a rb0 rC3 spF ctBoxPtr dqCt paK2 saK2 rem
          hpl hven hctx hrt hm hrts ha hsp_lt hspF_al (by omega) (by omega) (by omega)
          hct_ne hcsC3.sp_eq hcsC3.x19_eq hcsC3.x24_eq hcsC3.x26_eq hcsC3.x27_eq
          hcsC3.x28_eq hcsC3.x29_eq hsimdC3) fun pcE => ?_
      sym_open_inv as ⟨rE, hpcE, hEsp, hE19, hE20, hE24, hE26, hE27, hE28, hE29, hsimdE⟩
      rw [hpcE]
      rw [hopk_id]; dsimp only [OptPreKeyIdAt]; sym_open_inv as ⟨hopk8⟩
      have hopk_pair :
          (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
           ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) =
          ptsTo (a.ctPtr + 0x78#64) dqCt (leBytes32 1#32 ++ leBytes32 opkId) := by
        have hp := (ptsTo_append (addr := a.ctPtr + 0x78#64) (dq := dqCt)
          (bs1 := leBytes32 1#32) (bs2 := leBytes32 opkId) (by simp)).symm
        dsimp only [ptsToU32]
        simpa only [show (leBytes32 1#32).length = 4 from rfl] using hp
      sep_rw [Entails.of_eq hopk_pair]
      have hlog_ex :
          CodeAtomLoaded bug33MdpWin_09f4
            (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_09f4.id 0x9f4) ∗ ctx ⊢
          ptsToU64 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
            bug33MdpWin_09f4.id 0x9f4).symAddr "_RNvCsgkHwHkA7nyL_3log20MAX_LOG_LEVEL_FILTER")
            .discarded 0#64 := by
        exact Entails.trans (sepConj_elim_right _ _) hlog
      refine reaches_pers_extract hlog_ex (hk := ?_)
      rw [regs_eq_of_fields rE
        { rE with
          sp := spF, x19 := a.futPtr, x20 := a.ctPtr + 0x90#64, x24 := a.cxPtr,
          x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
          x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hEsp) (h19 := hE19) (h20 := hE20) (h24 := hE24) (h26 := hE26)
        (h27 := hE27) (h28 := hE28) (h29 := hE29)]
      sym_steps; sym_bind_regs rToCc0
      exit_mdp2_to ctx 0x0cc0#64
      sep_rw [Entails.of_eq hopk_pair.symm]
      refine reaches_apply_sub
        (LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1.sepImp_mp_swap
          (ptsToU64 (a.ctPtr + 0x90#64) dqCt ctBoxPtr)
          (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext))
        (by sep_frame; exact Entails.rfl) ?_
      have hrepack_pm2 :
          (LibsignalBinary.Proofs.Protocol.DefsLayout.SignalMessageOwn m.Block a.ctPtr dqCt
              pm.message innerAddrs ∗
           ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
           ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId ∗
           RustBoxSliceOwn m.Block (a.ctPtr + 0x80#64) dqCt pm.serialized ∗
           RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
           ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
           ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp ∗
           LibsignalBinary.Proofs.Protocol.DefsLayout.PublicKeyAt (a.ctPtr + 0xa8#64) dqCt
              pm.baseKey ∗
           LibsignalBinary.Proofs.Protocol.DefsLayout.IdentityKeyAt (a.ctPtr + 0xc8#64) dqCt
              pm.identityKey ∗
           ptsToU32 (a.ctPtr + 0xe8#64) dqCt pm.registrationId ∗
           ptsToU32 (a.ctPtr + 0xec#64) dqCt pm.signedPreKeyId ∗
           ptsToU8 (a.ctPtr + 0xf0#64) dqCt pm.messageVersion ∗
           ptsTo (a.ctPtr + 0xf1#64) dqCt pad7Pm) ⊢
          PreKeySignalMessageOwn m.Block a.ctPtr dqCt pm innerAddrs := by
        unfold PreKeySignalMessageOwn
        refine Entails.trans ?_ (sepExists_intro _ pad7Pm)
        rw [pure_eq_emp ⟨hct_248, hpad7Pm⟩, emp_sepConj, hopk_id, hkp_eq]
        have hopk_pk :
            (ptsToU32 (a.ctPtr + 0x78#64) dqCt 1#32 ∗
             ptsToU32 ((a.ctPtr + 0x78#64) + 4#64) dqCt opkId) ⊢
            OptPreKeyIdAt (a.ctPtr + 0x78#64) dqCt (some opkId) := by
          unfold OptPreKeyIdAt; dsimp only; rw [pure_eq_emp hopk8, emp_sepConj]; exact Entails.rfl
        have hkp_pk :
            (RustBoxSliceOwn m.Block (a.ctPtr + 0x90#64) dqCt kp.ciphertext ∗
             ptsToU32 ((a.ctPtr + 0x90#64) + 16#64) dqCt kp.preKeyId ∗
             ptsTo ((a.ctPtr + 0x90#64) + 20#64) dqCt pad4Kp) ⊢
            OptKyberPayloadOwn m.Block (a.ctPtr + 0x90#64) dqCt (some kp) := by
          unfold OptKyberPayloadOwn; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ pad4Kp)
          rw [pure_eq_emp ⟨hkp24, hl4Kp⟩, emp_sepConj]; exact Entails.rfl
        sep_rw [hopk_pk]; sep_rw [hkp_pk]; sep_perm
      refine reaches_apply_sub hrepack_pm2 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_pers_extract (vt_slot_get_opk_of_vt hvt) (hk := ?_)
      refine reaches_with_bug33Mdp bug33MdpWin_0cc0 0xcc0 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcodeC _ => ?_
      have _ := hcodeC
      sym_steps to 0x10; sym_step; sym_bind_regs rCallOpk
      have hsimdCO : SimdV10To15Eq rb0 rCallOpk :=
        simdV10To15Eq_upd (simdV10To15Eq_upd hsimdE)
      refine reaches_blr_call (rb := rCallOpk) (cap := rem)
        (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_0cc0.id 0xcc0).atomAddr bug33MdpWin_0cc0.id + 0x14#64)
        (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
          (hs.get_opk_ok a.preKeyStorePtr opkId
            (paK2 - mallocPhysCost 21) (saK2 - mallocSlotsCost 21)))
        hspF_al rfl (by dsimp [getPreKeySpec, boxed16IdTraitSpec]; omega)
        (by rw [show rCallOpk.sp = spF from rfl]
            dsimp only [getPreKeySpec, boxed16IdTraitSpec]
            rw [pure_eq_emp ⟨rfl, by simp [rCallOpk], by omega, by omega⟩, emp_sepConj]
            sep_frame; try exact Entails.rfl) fun rO1 hcsO1 => ?_
      rw [show rCallOpk.sp = spF from rfl]
      dsimp only [getPreKeySpec, boxed16IdTraitSpec]; sym_open_inv as ⟨hvt_o1⟩
      have hsimdO1 : SimdV10To15Eq rb0 rO1 := simdV10To15Eq_step hsimdCO hcsO1
      rw [regs_eq_of_fields rO1
        { rO1 with
          sp := spF, x1 := pl.atomAddr getPreKeyFutVtAtom.id, x19 := a.futPtr,
          x24 := a.cxPtr, x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
          x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsO1.sp_eq) (h1 := hvt_o1) (h19 := hcsO1.x19_eq)
        (h24 := hcsO1.x24_eq) (h26 := hcsO1.x26_eq) (h27 := hcsO1.x27_eq)
        (h28 := hcsO1.x28_eq) (h29 := hcsO1.x29_eq)]
      sym_steps; sym_bind_regs rOut
      exit_mdp2_to ctx 0x0880#64
      refine reaches_forget_u64 (spF + 0x98#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa80#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa88#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa90#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa98#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_ptsTo_len (spF + 0xaa8#64) 8 hl8K (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0x98 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 8 0x2e8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x2f0 48 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x320 40 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x348 0x658 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9a0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9a8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9b0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9b8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9c0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9c8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9d0 0x1b0 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre
        (by dsimp only [Bug33PpiEnv, ptsToU8, ptsToU64, spF]; sep_cancel)
        (hk rO1.x0 (paK2 - mallocPhysCost 21 - mallocPhysCost 16)
          (saK2 - mallocSlotsCost 21 - mallocSlotsCost 16) rOut
          (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdO1))

/-! ## 4. Step 5b: `get_pre_key` Poll & `PreKeyRecord::key_pair` (`+0x0880 -> +0x35d0`) -/

set_option maxHeartbeats 400000 in
private theorem bug33_copy_opk_13dc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx : SepProp)
    [SepPersistent (CodeAtomLoaded bug33MdpWin_13dc
      (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_13dc.id 0x13dc) ∗ ctx)]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs) (rb0 r : MachineRegs)
    (spF : BitVec 64) (ourOpkKp : KeyPair)
    (ha : MdpFrontArgsValid a) (hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64)
    (hspF_al : spF.toNat % 16 = 0)
    (hr_sp : r.sp = spF) (hr_19 : r.x19 = a.futPtr)
    (hr_28 : r.x28 = spF + 0x360#64) (hsimd : SimdV10To15Eq rb0 r) :
    let plS := shiftAtomPl pl messageDecryptPrekeyClosureAtom.id bug33MdpWin_13dc.id 0x13dc
    Reaches onExit (plS.atomAddr bug33MdpWin_13dc.id + 0#64)
      ((CodeAtomLoaded bug33MdpWin_13dc plS ∗ ctx) ∗ regsOwn r ∗
       CurveKeyPairSerdeResultOwn m.Block (spF + 0x3d0#64) .full (.ok ourOpkKp) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
       ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (a.futPtr + 0x490#64) 65)
      (fun pc' => ⌜pc' = plS.atomAddr bug33MdpWin_13dc.id + 0x78#64⌝ ∗
        ∃ₛ r', ⌜r'.sp = spF ∧ r'.x19 = a.futPtr ∧ r'.x20 = r.x20 ∧
          r'.x21 = a.futPtr + 0x370#64 ∧ r'.x22 = r.x22 ∧ r'.x24 = a.cxPtr ∧
          r'.x26 = r.x26 ∧ r'.x27 = r.x27 ∧ r'.x28 = spF + 0x360#64 ∧
          r'.x29 = r.x29 ∧ SimdV10To15Eq rb0 r'⌝ ∗
        regsOwn r' ∗ OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) ∗
        ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
        ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
        ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
        ptsToUninit (spF + 0x3a0#64) 7 ∗ ptsToUninit (spF + 0x3d0#64) 72) := by
  dsimp only
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have _ := hsp_lt; have _ := hspF_al
  have h490_sp : ptsToUninit (a.futPtr + 0x490#64) 65 =
      (ptsToUninit (a.futPtr + 0x490#64) 1 ∗ ptsToUninit (a.futPtr + 0x491#64) 7 ∗
       ptsToUninit (a.futPtr + 0x498#64) 16 ∗ ptsToUninit (a.futPtr + 0x4a8#64) 8 ∗
       ptsToUninit (a.futPtr + 0x4b0#64) 8 ∗ ptsToUninit (a.futPtr + 0x4b8#64) 16 ∗
       ptsToUninit (a.futPtr + 0x4c8#64) 8 ∗ ptsToUninit (a.futPtr + 0x4d0#64) 1) := by
    rw [split_uninit (a.futPtr + 0x490#64) 1 64 65,
      show (a.futPtr + 0x490#64) + 1#64 = a.futPtr + 0x491#64 by bv_omega,
      split_uninit (a.futPtr + 0x491#64) 7 57 64,
      show (a.futPtr + 0x491#64) + 7#64 = a.futPtr + 0x498#64 by bv_omega,
      split_uninit (a.futPtr + 0x498#64) 16 41 57,
      show (a.futPtr + 0x498#64) + 16#64 = a.futPtr + 0x4a8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4a8#64) 8 33 41,
      show (a.futPtr + 0x4a8#64) + 8#64 = a.futPtr + 0x4b0#64 by bv_omega,
      split_uninit (a.futPtr + 0x4b0#64) 8 25 33,
      show (a.futPtr + 0x4b0#64) + 8#64 = a.futPtr + 0x4b8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4b8#64) 16 9 25,
      show (a.futPtr + 0x4b8#64) + 16#64 = a.futPtr + 0x4c8#64 by bv_omega,
      split_uninit (a.futPtr + 0x4c8#64) 8 1 9,
      show (a.futPtr + 0x4c8#64) + 8#64 = a.futPtr + 0x4d0#64 by bv_omega]
  dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7K, _, hl7K⟩
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, qMid0, wMid2, wMid3, qMid4, w55, a63, hsp_kp, hfold_kp⟩ :=
    split_kp_sret_1 (spF + 0x3d0#64) (a.futPtr + 0x491#64) ourOpkKp (by bv_omega)
  refine reaches_apply_sub hsp_kp (by sep_frame; exact Entails.rfl) ?_
  sep_rw [Entails.of_eq h490_sp]
  refine reaches_materialize_uninit (spF + 0x3a0#64) 7 (by sep_frame; exact Entails.rfl)
    fun u7 hu7 => ?_
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, rfl⟩ := obtain_bytes7 hu7
  refine reaches_materialize_uninit (a.futPtr + 0x491#64) 7 (by sep_frame; exact Entails.rfl)
    fun d7 hd7 => ?_
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, rfl⟩ := obtain_bytes7 hd7
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [regs_eq_of_fields r { r with sp := spF, x19 := a.futPtr, x28 := spF + 0x360#64 }
    (hsp := hr_sp) (h19 := hr_19) (h28 := hr_28)]
  sym_steps to 0x78
  simp only [AtomSep.Pure.readSlice, AtomSep.Pure.writeSlice, orr_wzr_trunc32, trunc8_zext64,
    leBytes32_word32_4, List.take, List.drop]
  have hfold_opt :
      (ptsTo (a.futPtr + 0x490#64) .full [BitVec.truncate 8 1#64] ∗
       ptsTo (a.futPtr + 0x491#64) .full [a0, a1, a2, a3, a4, a5, a6] ∗
       ptsToU128 (a.futPtr + 0x498#64) .full qMid0 ∗
       ptsToU64 (a.futPtr + 0x4a8#64) .full wMid2 ∗
       ptsToU64 (a.futPtr + 0x4b0#64) .full wMid3 ∗
       ptsToU128 (a.futPtr + 0x4b8#64) .full qMid4 ∗
       ptsToU64 (a.futPtr + 0x4c8#64) .full w55 ∗
       ptsTo (a.futPtr + 0x4d0#64) .full [a63]) ⊢
      OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) := by
    dsimp only [OptKeyPairAt]; rw [pure_eq_emp (by bv_omega), emp_sepConj]
    dsimp only [ptsToU8, ptsToU64, ptsToU128] at hfold_kp ⊢
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hfold_kp ⊢
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ hfold_kp)
  refine reaches_apply_sub hfold_opt (by dsimp only [ptsToU64, ptsToU128]; sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rOut
  refine reaches_forget_ptsTo_len (spF + 0x290#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x298#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3a0#64) 7 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3d0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3d8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3e8#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f0#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x3f8#64) 16 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x408#64) 8 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x410#64) 1 rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x411#64) 7 hl7K (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 8 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 24 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 32 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 40 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 56 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 64 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x3d0#64) 65 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit _ _)
  refine Entails.trans ?_ (sepExists_intro _ rOut)
  exact pure_sepConj_intro_left
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, simdV10To15Eq_upd hsimd⟩
    (Entails.trans (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl)
      (sepConj_elim_left _ _))

set_option maxHeartbeats 400000 in
theorem bug33_step5b_get_opk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 r5 : MachineRegs} {rem pa5 sa5 : Nat} {opkFut : BitVec 64}
    {dqOpk dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {chOpk : DirChanges} {opkId : BitVec 32}
    {ourSpkKp : KeyPair} {kpkPub kpkSec : List (BitVec 8)}
    {opkRec : CryptoVerification.RecordCodecs.PreKeyRecord} {ourOpkKp : KeyPair}
    {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ Bug33DecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3280 ≤ rb0.sp.toNat)
    (hrem : 64 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + pops.callStack ≤ rem)
    (hpa5 : 200000 + sops.keyPollPhys ≤ pa5) (hsa5 : 64 + sops.keyPollSlots ≤ sa5)
    (hv_opk : DirValidRead entries oneTimePreKeysDirBytes chOpk (decimalBytes opkId.toNat))
    (hopk : evalGetPreKey entries chOpk opkId = some opkRec)
    (hopk_dec : curveKeyPairDecode opkRec.preKey.publicKey opkRec.preKey.privateKey = .ok ourOpkKp)
    (hsp5 : r5.sp = rb0.sp - 0xcd0#64) (hx0 : r5.x0 = opkFut)
    (hx1 : r5.x1 = pl.atomAddr getPreKeyFutVtAtom.id)
    (hx19 : r5.x19 = a.futPtr) (hx21 : r5.x21 = a.futPtr + 0x370#64)
    (hx24 : r5.x24 = a.cxPtr) (hx26 : r5.x26 = a.futPtr + 0x378#64)
    (hx27 : r5.x27 = a.pollSretPtr) (hx28 : r5.x28 = (rb0.sp - 0xcd0#64) + 0x360#64)
    (hx29 : r5.x29 = rb0.sp - 0x60#64) (hsimd5 : SimdV10To15Eq rb0 r5)
    (hk : ∀ pa6 sa6 (r6 : MachineRegs),
      pa5 - sops.keyPollPhys ≤ pa6 → sa5 - sops.keyPollSlots ≤ sa6 →
      r6.sp = rb0.sp - 0xcd0#64 → r6.x19 = a.futPtr →
      r6.x21 = a.futPtr + 0x370#64 → r6.x24 = a.cxPtr →
      r6.x26 = a.futPtr + 0x378#64 → r6.x27 = a.pollSretPtr →
      r6.x28 = (rb0.sp - 0xcd0#64) + 0x360#64 → r6.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 r6 →
      let spF := rb0.sp - 0xcd0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x35d0#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
         ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
         Bug33PpiEnv pl a ∗
         KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
         KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec ∗
         ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
         ptsToUninit (a.futPtr + 0x470#64) 0x20 ∗
         OptKeyPairAt (a.futPtr + 0x490#64) .full (some ourOpkKp) ∗
         ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
         ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
         ptsToUninit (a.futPtr + 0x4d3#64) 0x2e5 ∗
         DirOwn m.Block a.preKeyStorePtr
           (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsToUninit spF 0xb0 ∗
         ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
         ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
         ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
         ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd0#64) 8 ∗
         ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
         ptsToUninit (spF + 0xe0#64) 0xb80 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa6 sa6 ∗ Keep) post) :
    let spF := rb0.sp - 0xcd0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0880#64)
      (ctx ∗ regsOwn r5 ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [] none ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x54 ∗
       ptsToUninit (a.futPtr + 0x2a4#64) 1 ∗ ptsToUninit (a.futPtr + 0x2a5#64) 3 ∗
       Bug33PpiEnv pl a ∗
       KeyPairAt (a.futPtr + 0x378#64) .full ourSpkKp ∗
       KemKeyPairOwn m.Block (a.futPtr + 0x3b8#64) .full kpkPub kpkSec ∗
       ptsToU64 (a.futPtr + 0x468#64) .full (a.ctPtr + 0x90#64) ∗
       ptsToUninit (a.futPtr + 0x470#64) 0x61 ∗
       ptsToU8 (a.futPtr + 0x4d1#64) .full 1#8 ∗
       ptsToU8 (a.futPtr + 0x4d2#64) .full 0#8 ∗
       ptsToUninit (a.futPtr + 0x4d3#64) 5 ∗
       ptsToU64 (a.futPtr + 0x4d8#64) .full opkFut ∗
       ptsToU64 (a.futPtr + 0x4e0#64) .full (pl.atomAddr getPreKeyFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x4e8#64) 0x2d0 ∗
       BoxedFuture16IdOwn m.Block opkFut a.preKeyStorePtr opkId 0#8 ∗
       DirOwn m.Block a.preKeyStorePtr
         (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id) 17 dqOpk chOpk ∗
       fdCredit 1 ∗ fsEntries dqFs entries ∗
       ptsToUninit spF 0xb0 ∗
       ptsToU64 (spF + 0xb0#64) .full (a.futPtr + 0x378#64) ∗
       ptsToU64 (spF + 0xb8#64) .full a.cxPtr ∗
       ptsToU64 (spF + 0xc0#64) .full (a.futPtr + 0x4d2#64) ∗
       ptsToU64 (spF + 0xc8#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd0#64) 8 ∗
       ptsToU64 (spF + 0xd8#64) .full (a.futPtr + 0x370#64) ∗
       ptsToUninit (spF + 0xe0#64) 0xb80 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap pa5 sa5 ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xcd0#64
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc60 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have ha80_al : (spF + 0xa80#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have ha80_56 : (spF + 0xa80#64).toNat + 56 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have h470_sp : ptsToUninit (a.futPtr + 0x470#64) 0x61 =
      (ptsToUninit (a.futPtr + 0x470#64) 0x20 ∗ ptsToUninit (a.futPtr + 0x490#64) 65) := by
    rw [split_uninit (a.futPtr + 0x470#64) 0x20 65 0x61,
      show (a.futPtr + 0x470#64) + 0x20#64 = a.futPtr + 0x490#64 by bv_omega]
  have hsp_lo : ptsToUninit spF 0xb0 =
      (ptsToUninit spF 0xa0 ∗ ptsToUninit (spF + 0xa0#64) 8 ∗
       ptsToUninit (spF + 0xa8#64) 8) := by
    rw [split_uninit spF 0xa0 0x10 0xb0,
      split_uninit (spF + 0xa0#64) 8 8 0x10,
      show (spF + 0xa0#64) + 8#64 = spF + 0xa8#64 by bv_omega]
  have he0_sp : ptsToUninit (spF + 0xe0#64) 0xb80 =
      (ptsToUninit (spF + 0xe0#64) 8 ∗ ptsToUninit (spF + 0xe8#64) 0x1a8 ∗
       ptsToUninit (spF + 0x290#64) 8 ∗ ptsToUninit (spF + 0x298#64) 1 ∗
       ptsToUninit (spF + 0x299#64) 0x107 ∗ ptsToUninit (spF + 0x3a0#64) 7 ∗
       ptsToUninit (spF + 0x3a7#64) 0x29 ∗ ptsToUninit (spF + 0x3d0#64) 72 ∗
       ptsToUninit (spF + 0x418#64) 0x508 ∗ ptsToUninit (spF + 0x920#64) 56 ∗
       ptsToUninit (spF + 0x958#64) 0x128 ∗ ptsToUninit (spF + 0xa80#64) 56 ∗
       ptsToUninit (spF + 0xab8#64) 0x1a8) := by
    rw [split_uninit (spF + 0xe0#64) 8 0xb78 0xb80,
      show (spF + 0xe0#64) + 8#64 = spF + 0xe8#64 by bv_omega,
      split_uninit (spF + 0xe8#64) 0x1a8 0x9d0 0xb78,
      show (spF + 0xe8#64) + 0x1a8#64 = spF + 0x290#64 by bv_omega,
      split_uninit (spF + 0x290#64) 8 0x9c8 0x9d0,
      show (spF + 0x290#64) + 8#64 = spF + 0x298#64 by bv_omega,
      split_uninit (spF + 0x298#64) 1 0x9c7 0x9c8,
      show (spF + 0x298#64) + 1#64 = spF + 0x299#64 by bv_omega,
      split_uninit (spF + 0x299#64) 0x107 0x8c0 0x9c7,
      show (spF + 0x299#64) + 0x107#64 = spF + 0x3a0#64 by bv_omega,
      split_uninit (spF + 0x3a0#64) 7 0x8b9 0x8c0,
      show (spF + 0x3a0#64) + 7#64 = spF + 0x3a7#64 by bv_omega,
      split_uninit (spF + 0x3a7#64) 0x29 0x890 0x8b9,
      show (spF + 0x3a7#64) + 0x29#64 = spF + 0x3d0#64 by bv_omega,
      split_uninit (spF + 0x3d0#64) 72 0x848 0x890,
      show (spF + 0x3d0#64) + 72#64 = spF + 0x418#64 by bv_omega,
      split_uninit (spF + 0x418#64) 0x508 0x340 0x848,
      show (spF + 0x418#64) + 0x508#64 = spF + 0x920#64 by bv_omega,
      split_uninit (spF + 0x920#64) 56 0x308 0x340,
      show (spF + 0x920#64) + 56#64 = spF + 0x958#64 by bv_omega,
      split_uninit (spF + 0x958#64) 0x128 0x1e0 0x308,
      show (spF + 0x958#64) + 0x128#64 = spF + 0xa80#64 by bv_omega,
      split_uninit (spF + 0xa80#64) 56 0x1a8 0x1e0,
      show (spF + 0xa80#64) + 56#64 = spF + 0xab8#64 by bv_omega]
  sep_rw [Entails.of_eq h470_sp]; sep_rw [Entails.of_eq hsp_lo]; sep_rw [Entails.of_eq he0_sp]
  refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
  refine reaches_with_bug33Mdp bug33MdpWin_0850 0x850 0x30 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  rw [regs_eq_of_fields r5
    { r5 with
      sp := spF, x0 := opkFut, x1 := pl.atomAddr getPreKeyFutVtAtom.id,
      x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hsp5) (h0 := hx0) (h1 := hx1) (h19 := hx19) (h21 := hx21)
    (h24 := hx24) (h26 := hx26) (h27 := hx27) (h28 := hx28) (h29 := hx29)]
  sym_steps to 0x3c; sym_step; sym_bind_regs rPollO
  have hsimdPO : SimdV10To15Eq rb0 rPollO := simdV10To15Eq_upd hsimd5
  refine reaches_blr_call (rb := rPollO) (cap := rem)
    (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
      bug33MdpWin_0850.id 0x850).atomAddr bug33MdpWin_0850.id + 0x40#64)
    (AbiCallOk.mono_ctx (sepConj_elim_right _ _)
      (hs.poll_get_opk_ok (spF + 0xa80#64) opkFut a.preKeyStorePtr opkId
        dqOpk dqFs entries chOpk pa5 sa5))
    hspF_al rfl (by dsimp [getPreKeyPollSpec]; omega)
    (by rw [show rPollO.sp = spF from rfl]
        dsimp only [getPreKeyPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, ha80_al, ha80_56, hv_opk, by omega, by omega⟩, emp_sepConj]
        sep_frame; try exact Entails.rfl) fun rO2 hcsO2 => ?_
  rw [show rPollO.sp = spF from rfl]
  dsimp only [getPreKeyPollSpec]; sym_open_inv as ⟨paO, saO, hpaO, hsaO⟩
  have hsimdO2 : SimdV10To15Eq rb0 rO2 := simdV10To15Eq_step hsimdPO hcsO2
  refine reaches_bupd_sub
    (boxedFut16Id_to_raw m.Block opkFut a.preKeyStorePtr opkId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfut_ne, _, _⟩
  rw [regs_eq_of_fields rO2
    { rO2 with
      sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
      x26 := a.futPtr + 0x378#64, x27 := a.pollSretPtr,
      x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
    (hsp := hcsO2.sp_eq) (h19 := hcsO2.x19_eq) (h21 := hcsO2.x21_eq)
    (h24 := hcsO2.x24_eq) (h26 := hcsO2.x26_eq) (h27 := hcsO2.x27_eq)
    (h28 := hcsO2.x28_eq) (h29 := hcsO2.x29_eq)]
  rw [hopk]
  dsimp only [PollReadyPreKeyResultOwn, PreKeyRecordOwn]; sym_open_inv as ⟨pad4Opk, _, hl4Opk⟩
  refine reaches_apply_sub (unpack_vecU8_full m.Block (spF + 0xa80#64) opkRec.preKey.publicKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPub, pubPtr, hpub_le, hcapPub63, hpub_ne, hpub_bnd⟩
  refine reaches_apply_sub
    (unpack_vecU8_full m.Block ((spF + 0xa80#64) + 24#64) opkRec.preKey.privateKey)
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨capPriv, privPtr, hpriv_le, hcapPriv63, hpriv_ne, hpriv_bnd⟩
  let idBs8 := leBytes32 opkRec.preKey.id ++ pad4Opk
  let wId8 := word64OfBytesLE idBs8 0
  have hid8_eq : leBytes64 wId8 = idBs8 := by
    dsimp only [wId8]
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := idBs8) (off := 0) (by simp [idBs8, hl4Opk])]
    simp [idBs8, hl4Opk]
  have hid8_jn :
      (ptsToU32 ((spF + 0xa80#64) + 48#64) .full opkRec.preKey.id ∗
       ptsTo ((spF + 0xa80#64) + 52#64) .full pad4Opk) =
      ptsToU64 (spF + 0xab0#64) .full wId8 := by
    have hp := (ptsTo_append (addr := (spF + 0xa80#64) + 48#64) (dq := .full)
      (bs1 := leBytes32 opkRec.preKey.id) (bs2 := pad4Opk) (by simp [hl4Opk])).symm
    dsimp only [ptsToU32, ptsToU64]; rw [hid8_eq]
    simpa only [show (leBytes32 opkRec.preKey.id).length = 4 from rfl,
      BitVec.add_assoc, BitVec.reduceAdd] using hp
  sep_rw [Entails.of_eq hid8_jn]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have ⟨hnot2, hnot1⟩ := cap64_not_niche hcapPub63
  sym_steps; sym_branch hbr2; swap
  · exact False.elim (neg2_add2_ne_zero hnot2 (by simpa using hbr2))
  · sym_bind_regs rToCe4
    exit_mdp2_to ctx 0x0ce4#64
    refine reaches_forget_u64 (spF + 0xb0#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xb8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xb0#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_forget_u64 (spF + 0xd8#64) _ (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0xd8#64) 8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_with_fut_vt hs.vt_get_opk (hk := ?_); dsimp only
    refine reaches_with_bug33Mdp bug33MdpWin_0cc0 0xcc0 0x24 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcodeD hvenD => ?_
    have _ := hcodeD
    have hv74 := hvenD bug33MdpWin_0cc0.id 0x74
    have hvb0 := hvenD bug33MdpWin_0cc0.id 0xb0
    have _ := hv74; have _ := hvb0
    sym_steps to 0x58; sym_bind_regs rPreD
    have hsimdPD : SimdV10To15Eq rb0 rPreD :=
      simdV10To15Eq_upd (simdV10To15Eq_upd hsimdO2)
    refine reaches_step_sub ctx bug33MdpWin_0cc0 0xcc0 rPreD spF rem
      (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
        bug33MdpWin_0cc0.id 0xcc0).atomAddr bug33MdpWin_0cc0.id + 0x64#64)
      (by sep_frame; exact Entails.rfl)
      (fun [_] => by
        sym_branch hdz
        · sym_pack_post
        · sym_steps to 0x60; sym_step; sym_bind_regs rCD
          refine reaches_blr_call (rb := rCD) (cap := rem)
            (nextPc := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
              bug33MdpWin_0cc0.id 0xcc0).atomAddr bug33MdpWin_0cc0.id + 0x64#64)
            (AbiCallOk.mono_ctx (sepConj_elim_right _ _) hs.fut_drop_noop_ok)
            hspF_al rfl (by dsimp [noopRetSpec]; omega)
            (by rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]
                sep_frame; exact Entails.rfl) fun rD1 _ => ?_
          rw [show rCD.sp = spF from rfl]; dsimp only [noopRetSpec]; sym_pack_post)
      fun rD hcsD => ?_
    have hsimdD : SimdV10To15Eq rb0 rD := simdV10To15Eq_step hsimdPD hcsD
    rw [regs_eq_of_fields rD
      { rD with
        sp := spF, x19 := a.futPtr, x20 := pl.atomAddr getPreKeyFutVtAtom.id,
        x21 := opkFut, x22 := BitVec.ofNat 64 capPub,
        x23 := BitVec.ofNat 64 opkRec.preKey.publicKey.length,
        x25 := BitVec.ofNat 64 opkRec.preKey.privateKey.length,
        x26 := pubPtr, x27 := a.pollSretPtr, x28 := spF + 0x360#64,
        x29 := rb0.sp - 0x60#64 }
      (hsp := hcsD.sp_eq) (h19 := hcsD.x19_eq) (h20 := hcsD.x20_eq)
      (h21 := hcsD.x21_eq) (h22 := hcsD.x22_eq) (h23 := hcsD.x23_eq)
      (h25 := hcsD.x25_eq) (h26 := hcsD.x26_eq) (h27 := hcsD.x27_eq)
      (h28 := hcsD.x28_eq) (h29 := hcsD.x29_eq)]
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_steps
    sym_call (liftBug33MdpSymOk bug33MdpWin_0cc0 0xcc0
      (ptsTo_drop_future_dealloc m opkFut 16 paO saO hpl hrt hm))
    sym_bind_regs rF; have hcsF := ‹CalleeSavedPreserved _ _›
    have hsimdF : SimdV10To15Eq rb0 rF :=
      simdV10To15Eq_upd (simdV10To15Eq_step hsimdD hcsF)
    sym_steps; sym_branch hbr1
    · exact False.elim (neg1_add1_ne_zero hnot1 (by simpa using hbr1))
    · sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xb0#64)
        (a.futPtr + 0x378#64) a.cxPtr).symm]
      sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0xd8#64)
        (a.futPtr + 0x370#64) (BitVec.ofNat 64 capPriv)).symm]
      have h920_sp : ptsToUninit (spF + 0x920#64) 56 =
          (ptsToUninit (spF + 0x920#64) 8 ∗ ptsToUninit (spF + 0x928#64) 8 ∗
           ptsToUninit (spF + 0x930#64) 8 ∗ ptsToUninit (spF + 0x938#64) 8 ∗
           ptsToUninit (spF + 0x940#64) 8 ∗ ptsToUninit (spF + 0x948#64) 8 ∗
           ptsToUninit (spF + 0x950#64) 8) := by
        rw [split_uninit (spF + 0x920#64) 8 48 56,
          show (spF + 0x920#64) + 8#64 = spF + 0x928#64 by bv_omega,
          split_uninit (spF + 0x928#64) 8 40 48,
          show (spF + 0x928#64) + 8#64 = spF + 0x930#64 by bv_omega,
          split_uninit (spF + 0x930#64) 8 32 40,
          show (spF + 0x930#64) + 8#64 = spF + 0x938#64 by bv_omega,
          split_uninit (spF + 0x938#64) 8 24 32,
          show (spF + 0x938#64) + 8#64 = spF + 0x940#64 by bv_omega,
          split_uninit (spF + 0x940#64) 8 16 24,
          show (spF + 0x940#64) + 8#64 = spF + 0x948#64 by bv_omega,
          split_uninit (spF + 0x948#64) 8 8 16,
          show (spF + 0x948#64) + 8#64 = spF + 0x950#64 by bv_omega]
      sep_rw [Entails.of_eq h920_sp]
      sym_steps to 0xb0
      have hwId8_rw : ptsTo (spF + 0x950#64) .full (leBytes64 wId8) =
          ptsTo ((spF + 0x920#64) + 48#64) .full (leBytes32 opkRec.preKey.id ++ pad4Opk) := by
        rw [hid8_eq]; dsimp only [idBs8]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_rw [Entails.of_eq hwId8_rw]
      refine reaches_apply_sub
        (preKeyRecord_borrow_half m.Block (spF + 0x920#64) (by bv_omega) hl4Opk
          hpub_le hcapPub63 hpub_ne hpub_bnd hpriv_le hcapPriv63 hpriv_ne hpriv_bnd)
        (by dsimp only [ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
            sep_frame; exact Entails.rfl) ?_
      have h3d0_72 : (spF + 0x3d0#64).toNat + 72 ≤ 2 ^ 64 := by bv_omega
      have hst_pkr : pops.callStack ≤ rem := by omega
      sym_call (liftBug33MdpSymOk bug33MdpWin_0cc0 0xcc0
        (hp.pre_key_record_kp_ok (spF + 0x3d0#64) (spF + 0x920#64) (.own Qp.half)
          opkRec.preKey.publicKey opkRec.preKey.privateKey opkRec.preKey.id))
      sym_bind_regs rKp; have hcsKp := ‹CalleeSavedPreserved _ _›
      have hsimdKp : SimdV10To15Eq rb0 rKp :=
        simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimdF) hcsKp)
      refine reaches_preKeyRecord_unborrow m.Block (spF + 0x920#64) hl4Opk
        hpub_le hpub_bnd hpriv_le hpriv_bnd (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa80#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa88#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa90#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa98#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xaa0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xaa8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xab0#64) _ (by sep_frame; exact Entails.rfl) ?_
      rw [hopk_dec]
      dsimp only [CurveKeyPairSerdeResultOwn]; sym_open_inv as ⟨pad7Ok, h3d0_b, hl7Ok⟩
      have hrepack_ok :
          (ptsToU8 (spF + 0x3d0#64) .full 0#8 ∗
           KeyPairAt ((spF + 0x3d0#64) + 1#64) .full ourOpkKp ∗
           ptsTo ((spF + 0x3d0#64) + 65#64) .full pad7Ok) ⊢
          CurveKeyPairSerdeResultOwn m.Block (spF + 0x3d0#64) .full (.ok ourOpkKp) := by
        unfold CurveKeyPairSerdeResultOwn
        refine Entails.trans ?_ (sepExists_intro _ pad7Ok)
        rw [pure_eq_emp ⟨h3d0_b, hl7Ok⟩, emp_sepConj]; exact Entails.rfl
      sym_steps; sym_bind_regs rTo13dc
      exit_mdp2_to ctx 0x13dc#64
      refine reaches_apply_sub hrepack_ok (by dsimp only [ptsToU8, spF]; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_bug33Mdp bug33MdpWin_13dc 0x13dc 0 hven hctx (by decide) rfl
        (by sep_frame; exact Entails.rfl) fun [_] hcode2 hven2 => ?_
      have _ := hcode2
      have hv88 := hven2 bug33MdpWin_13dc.id 0x88
      have hv9c := hven2 bug33MdpWin_13dc.id 0x9c
      have _ := hv88; have _ := hv9c
      refine reaches_bind_framed (by sep_frame; exact Entails.rfl)
        (bug33_copy_opk_13dc ctx m a rb0 rTo13dc spF ourOpkKp ha hsp_lt hspF_al
          rfl rfl rfl (simdV10To15Eq_upd hsimdKp)) fun pc' => ?_
      sym_open_inv as ⟨rD1P, hpc', hspD, h19D, h20D, h21D, h22D, h24D, h26D, h27D, h28D, h29D, hsimdD1P⟩
      rw [hpc']
      rw [regs_eq_of_fields rD1P
        { rD1P with
          sp := spF, x19 := a.futPtr, x20 := BitVec.ofNat 64 capPriv,
          x21 := a.futPtr + 0x370#64, x22 := BitVec.ofNat 64 capPub,
          x24 := a.cxPtr, x26 := pubPtr, x27 := a.pollSretPtr,
          x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hspD) (h19 := h19D) (h20 := h20D) (h21 := h21D) (h22 := h22D)
        (h24 := h24D) (h26 := h26D) (h27 := h27D) (h28 := h28D) (h29 := h29D)]
      sym_bind_regs rD1P'
      refine reaches_cond_dealloc_sub ctx bug33MdpWin_13dc 0x13dc m rD1P' spF
        pubPtr capPub paO saO rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_13dc.id 0x13dc).atomAddr bug33MdpWin_13dc.id + 0x8c#64)
        (by sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_13dc 0x13dc
          capPub hcapPub63 pubPtr paO saO) fun rD1 hcsD1 => ?_
      have hsimdD1 : SimdV10To15Eq rb0 rD1 := simdV10To15Eq_step hsimdD1P hcsD1
      rw [regs_eq_of_fields rD1
        { rD1 with
          sp := spF, x19 := a.futPtr, x20 := BitVec.ofNat 64 capPriv,
          x21 := a.futPtr + 0x370#64, x24 := a.cxPtr, x27 := a.pollSretPtr,
          x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD1.sp_eq) (h19 := hcsD1.x19_eq) (h20 := hcsD1.x20_eq)
        (h21 := hcsD1.x21_eq) (h24 := hcsD1.x24_eq) (h27 := hcsD1.x27_eq)
        (h28 := hcsD1.x28_eq) (h29 := hcsD1.x29_eq)]
      sym_bind_regs rD2P
      refine reaches_cond_dealloc_slot ctx bug33MdpWin_13dc 0x13dc m rD2P spF
        (spF + 0xd0#64) privPtr capPriv paO saO rem
        (pcEnd := (shiftAtomPl pl messageDecryptPrekeyClosureAtom.id
          bug33MdpWin_13dc.id 0x13dc).atomAddr bug33MdpWin_13dc.id + 0xa0#64)
        (by (try dsimp only [ptsToU64]); sep_frame; exact Entails.rfl)
        (fun [_] => by bug33_cond_dealloc m hpl hrt hm bug33MdpWin_13dc 0x13dc
          capPriv hcapPriv63 privPtr paO saO) fun rD2 hcsD2 => ?_
      have hsimdD2 : SimdV10To15Eq rb0 rD2 := simdV10To15Eq_step hsimdD1 hcsD2
      rw [regs_eq_of_fields rD2
        { rD2 with
          sp := spF, x19 := a.futPtr, x21 := a.futPtr + 0x370#64, x24 := a.cxPtr,
          x27 := a.pollSretPtr, x28 := spF + 0x360#64, x29 := rb0.sp - 0x60#64 }
        (hsp := hcsD2.sp_eq) (h19 := hcsD2.x19_eq) (h21 := hcsD2.x21_eq)
        (h24 := hcsD2.x24_eq) (h27 := hcsD2.x27_eq) (h28 := hcsD2.x28_eq)
        (h29 := hcsD2.x29_eq)]
      sym_steps; sym_bind_regs rOut
      exit_mdp2_to ctx 0x35d0#64
      refine reaches_forget_u64 (a.futPtr + 0x4d8#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (a.futPtr + 0x4e0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (a.futPtr + 0x4d3#64) 5 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (a.futPtr + 0x4d3#64) 13 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (a.futPtr + 0x4d3#64) 21 0x2d0 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xa0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xd0#64) _ (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
      refine reaches_forget_u64 (spF + 0xe0#64) _ (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0xa0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit spF 0xa8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 8 0x1a8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x1b0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x1b8 1 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x1b9 0x107 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x2c0 7 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x2c7 0x29 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x2f0 72 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x338 0x508 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x840 56 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x878 0x128 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9a0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9a8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9b0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9b8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9c0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9c8 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9d0 8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0xe0#64) 0x9d8 0x1a8 (by decide) (by sep_frame; exact Entails.rfl) ?_
      exact Reaches.mono_pre
        (by dsimp only [ptsToU64, spF]; sep_cancel)
        (hk paO saO rOut (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdD2))

end BugInjection.Proofs.Computational.Tier1a.Bug33DecryptPrekey2
