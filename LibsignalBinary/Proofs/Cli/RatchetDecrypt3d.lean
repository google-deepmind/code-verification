/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module


public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3c

/-!
# `libsignal_cli_ratchet::decrypt_signal` `save_identity + store_session` Stage (`Cli.RatchetDecrypt3d`)

Proves `dec_save_and_store_from_2188` (`+0x2188 -> +0x250c`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3d

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac CalleeSavedPreserved MachineRegs SepProp SepPersistent StackBelow
  Entails Reaches emp emp_sepConj sepConj_assoc sepConj_mono_left
  regsOwn ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsToUninit_add ptsTo_append fdCredit fsEntries)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn
  RustVecU8Own RustVecVecU8Own IdentityKeyAt PublicKeyAt ProtoSessionData SessionStructureOwn
  OptSessionStructureOwn SessionRecordRawOwn)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (sessionStoreVtAtom identityStoreVtAtom
  saveIdentityFutVtAtom storeSessionFutVtAtom DynFutureVtableLoaded
  dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (saveIdentitySpec saveIdentityPollSpec
  storeSessionSpec storeSessionPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call relocAt_of_relocHead relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Ptr3)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_clean_ctx
  vt_slot_store_session vt_slot_save_identity pollReadyUnit_true pollReadyUnit_false pollReadyBool_some)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd
  simdV10To15Eq_step DecArgSlots DecWakerCtx reaches_pers_extract sepImp_mp_swap
  split_ptsTo_word32 readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  liftDecSymOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (Words36At ptsTo_eq_words36 evalBfiW32
  decWin2288Atom decWin2288Atom_ok DecExitPost dec_drop_pt_and_record_err_at_22cc)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (evalBfiW32_ubfm_lsr8)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3c (decWin2128Atom decWin2128Atom_ok
  decSub_ret_eq decArgSlots_u64 reaches_forget_words36 opt_drop_at_2398 opt_drop_at_2440
  dec_store_ok_from_2468)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

/-! ## 5. `save_identity + store_session` (`+0x2188 -> +0x250c`) -/

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

private theorem drop_poll32_at_2414 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr sessPtr remotePtr w25 : BitVec 64} {rem pa sa : Nat}
    {bs40 : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) (hl40 : bs40.length = 40)
    (hsp : rb.sp = spF) (hx25 : rb.x25 = w25) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x21 = (word32OfBytesLE bs40 0).zeroExtend 64 →
      rOut.x22 = rb.x22 → rOut.x25 = w25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2460#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          Words36At (spF + 0x570#64) (bs40.drop 4) ∗ ptsToUninit (spF + 0x610#64) 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2414#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr storeSessionFutVtAtom.id) ∗
        ptsToUninit (spF + 0x570#64) 36 ∗ ptsToU64 (spF + 0x610#64) .full w25 ∗
        ptsTo (spF + 0x618#64) .full bs40 ∗
        BoxedFuture32Ptr3Own m.Block futPtr sessPtr remotePtr (spF + 0x140#64) 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hrem
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  have h570_sp : ptsToUninit (spF + 0x570#64) 36 =
      (ptsToUninit (spF + 0x570#64) 16 ∗ ptsToUninit (spF + 0x580#64) 16 ∗ ptsToUninit (spF + 0x590#64) 4) := by
    rw [ptsToUninit_add (m := 16) (n := 20) (by decide),
        ptsToUninit_add (addr := (spF + 0x570#64) + 16#64) (m := 16) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h618_sp : ptsTo (spF + 0x618#64) .full bs40 =
      (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE bs40 0) ∗ Words36At (spF + 0x61c#64) (bs40.drop 4)) := by
    rw [split_ptsTo_word32 (spF + 0x618#64) (n := 36) hl40, ptsTo_eq_words36 ((spF + 0x618#64) + 4#64) (by simp [hl40])]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h570_sp, h618_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin2288Atom 0x2288 0x18c hpl hctx decWin2288Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x25 := w25 } := by cases rb; dsimp only at hsp hx25 ⊢; rw [hsp, hx25]
  rw [hr]; sym_steps 11; exit_dec_sub pl ctx 0x2440#64; sym_bind_regs rPreD
  refine opt_drop_at_2440 (rb := rPreD) (rem := rem) hpl hctx hs.fut_drop_noop_ok hsp_al rfl
    (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
  rw [show rPreD.sp = spF from rfl]
  refine reaches_forget_boxed32Ptr3 futPtr sessPtr remotePtr (spF + 0x140#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  refine reaches_with_decSub decWin2288Atom 0x2288 0x1c4 hpl hctx decWin2288Atom_ok rfl fun hsub2 hven2 => ?_
  have _ := hsub2; have _ := hven2 decWin2288Atom.id 0x1d4
  have hrD : rD = { rD with
      sp := spF, x19 := futPtr, x20 := pl.atomAddr storeSessionFutVtAtom.id,
      x21 := (word32OfBytesLE bs40 0).zeroExtend 64, x22 := rb.x22, x25 := w25, x27 := rb.x27, x28 := rb.x28 } := by
    have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
    have p22 := hcsD.x22_eq; have p25 := hcsD.x25_eq; have p27 := hcsD.x27_eq; have p28 := hcsD.x28_eq
    cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p25 p27 p28 ⊢; rw [p0, p19, p20, p21, p22, p25, p27, p28]
  rw [hrD]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
  have hs2 := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsD) ‹CalleeSavedPreserved _ _›
  exit_dec_sub pl ctx 0x2460#64; sym_bind_regs rOut
  refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2f0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x610#64) w25 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE bs40 0)) rfl
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_words36 (spF + 0x61c#64) (bs := bs40.drop 4) (by simp [hl40])
    (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 12 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_cancel)
    (hk rOut rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

set_option maxHeartbeats 400000 in
theorem dec_save_and_store_from_2188 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {dqR dqFs : Dfrac}
    {entries : FsPath → Option FsEntry} {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {peerOpt : Option IdentityKey}
    {sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : 96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hpeer : evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hpa : 2 * 2165000 + sops.pollPhys + sops.sessPollPhys ≤ pa)
    (hsa : 2 * 128 + sops.pollSlots + sops.sessPollSlots ≤ sa)
    (hpa_orig : paOrig ≤ pa - (2 * 2165000 + sops.pollPhys + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa - (2 * 128 + sops.pollSlots + sops.sessPollSlots))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx19 : rb.x19 = (rb0.sp - 3856#64) + 0x2c8#64)
    (hx22 : rb.x22 = (rb0.sp - 3856#64) + 0x2b4#64) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwandOk : ∀ (pa' sa' : Nat) (serBs : List (BitVec 8)), sops.sessEnc [] (some sd'') = some serBs →
      paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
          (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out)
    (hwandErr : ∀ (pa' sa' : Nat) (c2 c3 : DirChanges), sops.sessEnc [] (some sd'') = none →
      paOrig ≤ pa' → saOrig ≤ sa' →
      PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2188#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0xc0 ∗ DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' ∗
        RustVecU8Own m.Block (spF + 0x2b0#64) .full pt ∗
        IdentityKeyAt (spF + 0x2c8#64) .full remoteIk ∗
        ptsToUninit (spF + 0x2e8#64) 0x18 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0xb80 ∗ DecSavedRegs (spF + 0xea0#64) rb0 ∗
        CliAddressRef m.Block remotePtr dqR rName rDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
        DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa sa ∗ Frame)
      (DecExitPost rb0 rem Out) := by
  intro spF; have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have hs610_al : (spF + 0x610#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have hs610_48 : (spF + 0x610#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hpc32 := mallocPhysCost_le_linear 32; have hsc32 := mallocSlotsCost_le_const 32
  have h2e8_sp : ptsToUninit (spF + 0x2e8#64) 0x18 =
      (ptsToUninit (spF + 0x2e8#64) 8 ∗ ptsToUninit (spF + 0x2f0#64) 8 ∗ ptsToUninit (spF + 0x2f8#64) 8) := by
    rw [ptsToUninit_add (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := (spF + 0x2e8#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h320_sp : ptsToUninit (spF + 0x320#64) 0xb80 =
      (ptsToUninit (spF + 0x320#64) 0x220 ∗ ptsToUninit (spF + 0x540#64) 16 ∗
        ptsToUninit (spF + 0x550#64) 16 ∗ ptsToUninit (spF + 0x560#64) 4 ∗
        ptsToUninit (spF + 0x564#64) 12 ∗ ptsToUninit (spF + 0x570#64) 36 ∗
        ptsToUninit (spF + 0x594#64) 0x7c ∗ ptsToUninit (spF + 0x610#64) 48 ∗ ptsToUninit (spF + 0x640#64) 0x860) := by
    rw [ptsToUninit_add (m := 0x220) (n := 0x960) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x220#64) (m := 16) (n := 0x950) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x220#64) + 16#64) (m := 16) (n := 0x940) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 0x220#64) + 16#64) + 16#64) (m := 4) (n := 0x93c) (by decide),
        ptsToUninit_add (addr := ((((spF + 0x320#64) + 0x220#64) + 16#64) + 16#64) + 4#64) (m := 12) (n := 0x930) (by decide),
        ptsToUninit_add (addr := (((((spF + 0x320#64) + 0x220#64) + 16#64) + 16#64) + 4#64) + 12#64) (m := 36) (n := 0x90c) (by decide),
        ptsToUninit_add (addr := ((((((spF + 0x320#64) + 0x220#64) + 16#64) + 16#64) + 4#64) + 12#64) + 36#64) (m := 0x7c) (n := 0x890) (by decide),
        ptsToUninit_add (addr := (((((((spF + 0x320#64) + 0x220#64) + 16#64) + 16#64) + 4#64) + 12#64) + 36#64) + 0x7c#64) (m := 48) (n := 0x860) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h2e8_sp, h320_sp, decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  refine reaches_pers_extract (vt_slot_save_identity hctx) ?_; sym_open_inv as ⟨_⟩
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x128#64) idPtr (pl.atomAddr identityStoreVtAtom.id))]
  refine reaches_with_decSub decWin2128Atom 0x2128 0x060 hpl hctx decWin2128Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rb; dsimp only at hsp hx19 hx22 hx27 hx28 ⊢; rw [hsp, hx19, hx22, hx27, hx28]
  rw [hr]; sym_steps 4; sym_step; sym_bind_regs rCall1
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCall1) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x219c#64)
    (hs.save_identity_ok idPtr remotePtr (spF + 0x2c8#64) pa sa) hspF_al
    (by dsimp only [rCall1]; exact decSub_ret_eq pl decWin2128Atom 0x2128 0x074 0x219c)
    (by dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall1.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]; sep_frame; exact Entails.rfl)
    fun rRet1 hcs1 => ?_
  rw [show rCall1.sp = spF from rfl]
  dsimp only [saveIdentitySpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt1⟩
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2128Atom 0x2128 0x074 hpl hctx decWin2128Atom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2
  have h1_sp := hcs1.sp_eq; have h1_22 := hcs1.x22_eq; have h1_27 := hcs1.x27_eq; have h1_28 := hcs1.x28_eq
  have hr1 : rRet1 = { rRet1 with sp := spF, x1 := pl.atomAddr saveIdentityFutVtAtom.id } := by
    cases rRet1; dsimp only [rCall1] at h1_sp hvt1 ⊢; rw [h1_sp, hvt1]
  rw [hr1]; sym_steps 5; sym_step; sym_bind_regs rPoll1
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rPoll1) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x21b4#64)
    (hs.poll_save_identity_ok (spF + 0x610#64) rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) dqR .full dqFs
      entries chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPoll1]; exact decSub_ret_eq pl decWin2128Atom 0x2128 0x08c 0x21b4)
    (by dsimp only [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [show rPoll1.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hch_peers, hdvr_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet2 hcs2 => ?_
  rw [show rPoll1.sp = spF from rfl]
  dsimp only [saveIdentityPollSpec]; rw [hpeer]; dsimp only
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  rw [pollReadyBool_some]; sym_open_inv as ⟨tail39, _, htail39⟩
  let bRep : BitVec 8 := if (match peerOpt with | some known => known != remoteIk | none => false) then 1#8 else 0#8
  have h618_rep : (ptsToU8 ((spF + 0x610#64) + 8#64) .full bRep ∗ ptsTo ((spF + 0x610#64) + 9#64) .full tail39) =
      (ptsToU32 (spF + 0x618#64) .full (word32OfBytesLE (bRep :: tail39) 0) ∗
        ptsToU128 (spF + 0x61c#64) .full (word128OfBytesLE ((bRep :: tail39).drop 4) 0) ∗
        ptsToU128 (spF + 0x62c#64) .full (word128OfBytesLE ((bRep :: tail39).drop 20) 0) ∗
        ptsToU32 (spF + 0x63c#64) .full (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) := by
    have ha := (ptsTo_append (addr := spF + 0x618#64) (dq := .full) (bs1 := [bRep]) (bs2 := tail39) (by simp [htail39])).symm
    dsimp only [ptsToU8]; simp only [BitVec.add_assoc, BitVec.reduceAdd, List.singleton_append, List.length_singleton] at ha ⊢
    rw [ha, split_ptsTo_word32 (spF + 0x618#64) (n := 36) (by simp [htail39]),
        ptsTo_eq_words36 ((spF + 0x618#64) + 4#64) (by simp [htail39])]
    dsimp only [Words36At]; simp only [List.drop_drop, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
  change _ ∧ _ at *
  refine reaches_apply_sub (Entails.of_eq h618_rep)
    (by dsimp only [bRep]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract hs.vt_save_identity ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2128Atom 0x2128 0x08c hpl hctx decWin2128Atom_ok rfl fun hsub3 _ => ?_
  have _ := hsub3
  have h2_sp := hcs2.sp_eq; have h2_22 := hcs2.x22_eq; have h2_27 := hcs2.x27_eq; have h2_28 := hcs2.x28_eq
  dsimp only [rPoll1, rCall1] at h1_22 h1_27 h1_28 h2_sp h2_22 h2_27 h2_28
  have hr2 : rRet2 = { rRet2 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRet2; dsimp only at h2_sp h2_22 h2_27 h2_28 ⊢; rw [h2_sp, h2_22, h1_22, h2_27, h1_27, h2_28, h1_28]
  rw [hr2]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x236c#64
  refine reaches_with_decSub decWin2288Atom 0x2288 0x0e4 hpl hctx decWin2288Atom_ok rfl fun hsub4 _ => ?_
  have _ := hsub4; sym_steps 11; exit_dec_sub pl ctx 0x2398#64; sym_bind_regs rPreD1
  have hs_chain1 := simdV10To15Eq_upd (simdV10To15Eq_upd
    (simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcs1)) hcs2))
  refine opt_drop_at_2398 (rb := rPreD1) (rem := rem) hpl hctx hs.fut_drop_noop_ok hspF_al rfl
    (by rw [show rPreD1.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD1 hcsD1 => ?_
  rw [show rPreD1.sp = spF from rfl]
  refine reaches_forget_boxed32Ptr3 rRet1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8 (by sep_frame; exact Entails.rfl) fun hfut1_ne => ?_
  have _ := hfut1_ne
  refine reaches_with_decSub decWin2288Atom 0x2288 0x11c hpl hctx decWin2288Atom_ok rfl fun hsub5 hven5 => ?_
  have _ := hsub5; have _ := hven5 decWin2288Atom.id 0x12c; have _ : m.freeStackNeed ≤ rem := by omega
  have hrD1 : rD1 = { rD1 with
      sp := spF, x19 := rRet1.x0, x20 := pl.atomAddr saveIdentityFutVtAtom.id,
      x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    have p0 := hcsD1.sp_eq; have p19 := hcsD1.x19_eq; have p20 := hcsD1.x20_eq
    have p22 := hcsD1.x22_eq; have p25 := hcsD1.x25_eq; have p27 := hcsD1.x27_eq; have p28 := hcsD1.x28_eq
    cases rD1; dsimp only [rPreD1] at p0 p19 p20 p22 p25 p27 p28 ⊢; rw [p0, p19, p20, p22, p25, p27, p28]
  rw [hrD1]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2288Atom 0x2288 (dealloc_no_refund_in_hrm_ctx m rRet1.x0 32 pa1 sa1 hpl hs.runtimeCtx hm))
  have hs_afterD1 := simdV10To15Eq_step (simdV10To15Eq_step hs_chain1 hcsD1) ‹CalleeSavedPreserved _ _›
  sym_steps 1; sym_branch _hneg2_ok
  -- Now at `+0x23c0`: clean `save_identity` temporaries and call `store_session`
  rw [← ptsToU64_pair_eq (spF + 0x128#64)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x118#64) sessPtr (pl.atomAddr sessionStoreVtAtom.id))]
  dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x540#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 4) 0)) rfl
    (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x550#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 20) 0)) rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x560#64) 4 (bs := leBytes32 (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) rfl
    (by dsimp only [ptsToU32]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x610#64) resultOkNeg2Word (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x618#64) 4 (bs := leBytes32 (word32OfBytesLE (bRep :: tail39) 0)) rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x61c#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 4) 0)) rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x62c#64) 16 (bs := leBytes128 (word128OfBytesLE ((bRep :: tail39).drop 20) 0)) rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x63c#64) 4 (bs := leBytes32 (word32OfBytesLE ((bRep :: tail39).drop 36) 0)) rfl
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 8 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 12 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 28 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 44 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_pers_extract (vt_slot_store_session hctx) ?_; sym_open_inv as ⟨_⟩
  sym_steps 4; sym_step; sym_bind_regs rCall2
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCall2) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x23d4#64)
    (hs.store_session_ok sessPtr remotePtr (spF + 0x140#64) pa1 sa1) hspF_al
    (by dsimp only [rCall2]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x14c 0x23d4)
    (by dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]
        rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega,
            pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet3 hcs3 => ?_
  rw [show rCall2.sp = spF from rfl, show spF + BitVec.ofNat 64 (192 + 128) = spF + 0x140#64 by bv_omega]
  dsimp only [storeSessionSpec, ExtDepsStoresSpecs.boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt2⟩
  refine reaches_pers_extract hs.vt_store_session ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin2288Atom 0x2288 0x14c hpl hctx decWin2288Atom_ok rfl fun hsub6 _ => ?_
  have _ := hsub6
  have h3_sp := hcs3.sp_eq; have h3_22 := hcs3.x22_eq; have h3_27 := hcs3.x27_eq; have h3_28 := hcs3.x28_eq
  have hr3 : rRet3 = { rRet3 with sp := spF, x1 := pl.atomAddr storeSessionFutVtAtom.id } := by
    cases rRet3; dsimp only [rCall2] at h3_sp hvt2 ⊢; rw [h3_sp, hvt2]
  rw [hr3]; sym_steps 5; sym_step; sym_bind_regs rPoll2
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  have hrec_in : (RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd'') ⊢
      SessionRecordRawOwn m.Block (spF + 0x140#64) .full [] (some sd'') := by
    dsimp only [SessionRecordRawOwn]; delta OptSessionStructureOwn
    rw [pure_eq_emp (by dsimp only [spF]; bv_omega : (spF + 0x140#64).toNat + 368 ≤ 2 ^ 64), emp_sepConj,
        show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
    exact Entails.rfl
  refine reaches_apply_sub hrec_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_blr_call (rb := rPoll2) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x23ec#64)
    (hs.poll_store_session_ok (spF + 0x610#64) rRet3.x0 sessPtr remotePtr (spF + 0x140#64) dqR .full
      chSess rName rDev [] (some sd'') (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPoll2]; exact decSub_ret_eq pl decWin2288Atom 0x2288 0x164 0x23ec)
    (by dsimp only [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [show rPoll2.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hrName_le, hch_sess, hser_bnd, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRet4 hcs4 => ?_
  rw [show rPoll2.sp = spF from rfl, ← ptsToU64_pair_eq (spF + 0x118#64)]
  have hargs_fold := (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm
  refine reaches_apply_sub (Entails.of_eq hargs_fold) (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [storeSessionPollSpec, SessionRecordRawOwn]
  rw [show (spF + 0x140#64) + 0x18#64 = spF + 0x158#64 by bv_omega]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, _⟩
  have hsd_eq : OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') =
      SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' := by delta OptSessionStructureOwn; rfl
  rw [hsd_eq]
  refine reaches_merge_uninit (spF + 0x2c8#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 0x220 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 0x230 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 0x240 4 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x320#64) 0x244 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  have h4_sp := hcs4.sp_eq; have h4_22 := hcs4.x22_eq; have h4_27 := hcs4.x27_eq; have h4_28 := hcs4.x28_eq
  dsimp only [rPoll2, rCall2] at h3_22 h3_27 h3_28 h4_sp h4_22 h4_27 h4_28
  have hr4 : rRet4 = { rRet4 with sp := spF, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRet4; dsimp only at h4_sp h4_22 h4_27 h4_28 ⊢; rw [h4_sp, h4_22, h3_22, h4_27, h3_27, h4_28, h3_28]
  have hs_chain2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs_afterD1) hcs3)) hcs4
  cases hsess : sops.sessEnc [] (some sd'') with
  | some serBs =>
    dsimp only; rw [pollReadyUnit_true]; sym_open_inv as ⟨tail40, _, htail40⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x164 hpl hctx decWin2288Atom_ok rfl fun hsub7 _ => ?_
    have _ := hsub7; rw [hr4]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x2414#64; sym_bind_regs r2414
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
      (drop_poll32_at_2414 m hs hpl hctx hm hspF_al (by omega) htail40 rfl rfl (simdV10To15Eq_upd hs_chain2)
        fun r2460 q_sp _ q_22 q_25 q_27 q_28 hsF => ?_)
    refine reaches_with_decSub decWin2288Atom 0x2288 0x1d8 hpl hctx decWin2288Atom_ok rfl fun hsub8 _ => ?_
    have _ := hsub8
    have hrF : r2460 = { r2460 with sp := spF, x22 := spF + 0x2b4#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
      cases r2460; dsimp only [r2414] at q_sp q_22 q_25 q_27 q_28 ⊢; rw [q_sp, q_22, q_25, q_27, q_28]
    rw [hrF]; sym_steps 1; sym_branch _hok; exit_dec_sub pl ctx 0x2468#64; sym_bind_regs rOk
    refine reaches_forget_words36 (spF + 0x570#64) (bs := tail40.drop 4) (by simp [htail40]) (by sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x2c8#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x250 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x274 0x7c (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x2f0 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    refine reaches_merge_uninit (spF + 0x320#64) 0x320 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
    exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
      (dec_store_ok_from_2468 m (rb := rOk) (pa := pa2) (sa := sa2)
        (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (sd'' := sd'') (pt := pt)
        (Frame := CliAddressRef m.Block remotePtr dqR rName rDev ∗
          DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
          DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
            (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
          DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
          fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
        hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 rfl rfl rfl rfl (simdV10To15Eq_upd hsF)
        (by refine Entails.trans (by sep_perm) (hwandOk pa2 sa2 serBs hsess (by omega) (by omega))))
  | none =>
    dsimp only; rw [pollReadyUnit_false]
    sep_rw [relocHead_speAny m.Block (spF + 0x610#64) sretPtr hsret_48]
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    refine reaches_with_decSub decWin2288Atom 0x2288 0x164 hpl hctx decWin2288Atom_ok rfl fun hsub7 _ => ?_
    have _ := hsub7; rw [hr4]; sym_steps 2; sym_branch hne3
    · exit_dec_sub pl ctx 0x2414#64; sym_bind_regs r2414
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (drop_poll32_at_2414 m hs hpl hctx hm hspF_al (by omega) hl40 rfl rfl (simdV10To15Eq_upd hs_chain2)
          fun r2460 q_sp q_21 _ q_25 q_27 q_28 hsF => ?_)
      have h594_sp : ptsToUninit (spF + 0x594#64) 0x7c =
          (ptsToUninit (spF + 0x594#64) 12 ∗ ptsToUninit (spF + 0x5a0#64) 16 ∗
            ptsToUninit (spF + 0x5b0#64) 16 ∗ ptsToUninit (spF + 0x5c0#64) 4 ∗ ptsToUninit (spF + 0x5c4#64) 0x4c) := by
        rw [ptsToUninit_add (m := 12) (n := 0x70) (by decide),
            ptsToUninit_add (addr := (spF + 0x594#64) + 12#64) (m := 16) (n := 0x60) (by decide),
            ptsToUninit_add (addr := ((spF + 0x594#64) + 12#64) + 16#64) (m := 16) (n := 0x50) (by decide),
            ptsToUninit_add (addr := (((spF + 0x594#64) + 12#64) + 16#64) + 16#64) (m := 4) (n := 0x4c) (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [h594_sp]; dsimp only [Words36At]
      refine reaches_with_decSub decWin2288Atom 0x2288 0x1d8 hpl hctx decWin2288Atom_ok rfl fun hsub8 _ => ?_
      have _ := hsub8
      have hrF : r2460 = { r2460 with
          sp := spF, x21 := (word32OfBytesLE bs40 0).zeroExtend 64, x25 := wSpe, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
        cases r2460; dsimp only [r2414] at q_sp q_21 q_25 q_27 q_28 ⊢; rw [q_sp, q_21, q_25, q_27, q_28]
      rw [hrF]; sym_steps 1; sym_branch hne2
      · sym_steps 6; exit_dec_sub pl ctx 0x21d8#64
        refine reaches_with_decSub decWin2128Atom 0x2128 0x0b0 hpl hctx decWin2128Atom_ok rfl fun hsub9 _ => ?_
        have _ := hsub9; sym_steps 4; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs rErr
        refine reaches_forget_words36 (spF + 0x570#64) (bs := bs40.drop 4) (by simp [hl40])
          (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x2c8#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x320#64) 0x250 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x320#64) 0x274 12 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x5c4#64) 0x4c 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x5c4#64) 0x7c 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        have hbfi : evalBfiW32 rErr.x21 rErr.x20 = word32OfBytesLE bs40 0 := by
          refine evalBfiW32_ubfm_lsr8 (word32OfBytesLE bs40 0) rfl ?_
          dsimp only [rErr]; rw [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ite_eq_left rfl]
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          by_cases h24 : 8 + i < 32
          · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
              show i < 64 by omega, show 8 + i < 64 by omega, decide_true, Bool.true_and]
          · simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi,
              show i < 64 by omega, show 8 + i < 64 by omega,
              BitVec.getLsbD_of_ge (word32OfBytesLE bs40 0) (8 + i) (by omega),
              decide_true, Bool.true_and]
        have hsd_opt : SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' =
            OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') := by delta OptSessionStructureOwn; rfl
        rw [hsd_opt]
        exact Reaches.mono_pre
          (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]
              simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_perm)
          (dec_drop_pt_and_record_err_at_22cc (rb := rErr) (pa := pa2) (sa := sa2)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (pt := pt) (curr := some sd'') (bs40 := bs40)
            (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
                SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
              CliAddressRef m.Block remotePtr dqR rName rDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 rfl rfl rfl hwSpe.2 hbfi
            (simdV10To15Eq_upd hsF)
            (by rw [show rErr.x25 = wSpe from rfl]
                have hwE := hwandErr pa2 sa2 (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) chSess hsess (by omega) (by omega)
                dsimp only [PollReadyVecResultOwn] at hwE
                let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗
                  DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                  DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                    (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
                  DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                  fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame
                refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                  ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) ∗
                    ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full bs40) -∗
                      SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
                exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                  (Entails.trans (by dsimp only [rest]; sep_perm) hwE)))
      · exfalso; apply hwSpe.1; have heq : wSpe + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2
        dsimp only [resultOkNeg2Word]; bv_omega
    · exfalso; apply hwSpe.2; have heq : wSpe + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hne3; bv_omega


end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3d
