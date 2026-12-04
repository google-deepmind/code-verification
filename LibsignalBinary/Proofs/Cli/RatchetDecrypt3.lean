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
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDecrypt3a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3c
import LibsignalBinary.Proofs.Cli.RatchetDecrypt3d

/-!
# `libsignal_cli_ratchet::decrypt_signal` Store, Trust, & Save Tail (`Cli.RatchetDecrypt3`)

Proves `dec_store_tail_from_07bc` (`+0x07bc -> +0x1ec4 -> +0x1fa8 -> +0x2128 -> +0x236c -> +0x250c`):
`set_session_state`, `Vec<SPE>` drop, `remote_identity_key`, `is_trusted_identity`, `save_identity`,
and `store_session` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetDecrypt3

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
  OptSessionStructureOwn)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (MaxLogOffCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (addressTextBytes CliAddressRef PollReadyVecResultOwn DirOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (decodeIdentityKey)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (identityStoreVtAtom isTrustedIdentityFutVtAtom
  DynFutureVtableLoaded dirUpsert DirValidRead identitiesDirBytes evalPeerIdentity
  PollReadyBoolResultOwn BoxedFuture32TrustOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs (isTrustedIdentitySpec isTrustedIdentityPollSpec)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (decryptSignalAtom mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 dealloc_no_refund_in_hrm_ctx reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (reaches_blr_call relocAt_of_relocHead relocHead_speAny)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_ptsTo_len reaches_forget_u64 reaches_forget_boxed32Trust)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_clean_ctx pollReadyBool_some)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl_atomAddr_self
  shiftAtomPl_symAddr_apply)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt1 (DecSavedRegs SimdV10To15Eq simdV10To15Eq_upd
  simdV10To15Eq_step DecArgSlots DecWakerCtx DecClosureEnv reaches_pers_extract sepImp_mp_swap
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  liftDecSymOk reaches_with_decSub reaches_exit_decSub)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt2a (Words36At ptsTo_eq_words36
  evalBfiW32 evalBitfield_bfi8_bytes DecExitPost dec_drop_pt_and_record_err_at_22cc dec_untrusted_err_at_2288)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3a (DecSpillSlots DecSpeVecOwn)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3c (decWin1fa8Atom decWin1fa8Atom_ok
  decWin2128Atom decWin2128Atom_ok vt_slot_is_trusted_id decSub_ret_eq decArgSlots_u64
  reaches_forget_words36 dec_set_state_and_remote_ik_from_07bc opt_drop_at_215c)
open LibsignalBinary.Proofs.Cli.RatchetDecrypt3d (dec_save_and_store_from_2188)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  readSlice16_leBytes64_pair word64_leBytes64_pair_0 word64_leBytes64_pair_8
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30

section
attribute [local irreducible] RustVecU8Own RustVecVecU8Own SessionStructureOwn OptSessionStructureOwn SignalProtocolErrorAnyOwn

/-! ## 6. Full Store & Trust Pipeline (`dec_store_tail_from_07bc`: `+0x07bc -> +0x250c`) -/

private theorem drop_trust32_at_2128 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {spF futPtr idPtr remotePtr w25 : BitVec 64} {rem pa sa : Nat}
    {b0 b1 b2 b3 : BitVec 8} {rest36 : List (BitVec 8)} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) (hl36 : rest36.length = 36)
    (hsp : rb.sp = spF) (hx25 : rb.x25 = w25) (hsimd : SimdV10To15Eq rb0 rb)
    (hk : ∀ rOut : MachineRegs, rOut.sp = spF → rOut.x19 = rb.x19 → rOut.x21 = b0.zeroExtend 64 →
      rOut.x22 = rb.x22 → rOut.x23 = b3.zeroExtend 64 →
      rOut.x24 = (word16OfBytesLE [b1, b2] 0).zeroExtend 64 →
      rOut.x25 = w25 → rOut.x27 = rb.x27 → rOut.x28 = rb.x28 → SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x217c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗ ptsToUninit (spF + 0x2f0#64) 16 ∗
          Words36At (spF + 0x510#64) rest36 ∗ ptsToUninit (spF + 0x610#64) 48 ∗ m.Heap pa sa ∗ Frame) post) :
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x2128#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToU64 (spF + 0x2f0#64) .full futPtr ∗
        ptsToU64 (spF + 0x2f8#64) .full (pl.atomAddr isTrustedIdentityFutVtAtom.id) ∗
        ptsToUninit (spF + 0x510#64) 36 ∗ ptsToU64 (spF + 0x610#64) .full w25 ∗
        ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) ∗
        BoxedFuture32TrustOwn m.Block futPtr idPtr remotePtr (spF + 0x2c8#64) 1#8 1#8 ∗ m.Heap pa sa ∗ Frame) post := by
  have _ := hrem
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  have h510_sp : ptsToUninit (spF + 0x510#64) 36 =
      (ptsToUninit (spF + 0x510#64) 16 ∗ ptsToUninit (spF + 0x520#64) 16 ∗ ptsToUninit (spF + 0x530#64) 4) := by
    rw [ptsToUninit_add (m := 16) (n := 20) (by decide),
        ptsToUninit_add (addr := (spF + 0x510#64) + 16#64) (m := 16) (n := 4) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h618_sp : ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) =
      (ptsTo (spF + 0x618#64) .full [b0] ∗ ptsTo (spF + 0x619#64) .full [b1, b2] ∗
        ptsTo (spF + 0x61b#64) .full [b3] ∗ Words36At (spF + 0x61c#64) rest36) := by
    change ptsTo (spF + 0x618#64) .full ([b0] ++ ([b1, b2] ++ ([b3] ++ rest36))) = _
    rw [ptsTo_append (dq := .full) (by simp [hl36]), ptsTo_append (dq := .full) (by simp [hl36]), ptsTo_append (dq := .full) (by simp [hl36])]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsTo_eq_words36 (spF + 1564#64) hl36]
  rw [h510_sp, h618_sp]; dsimp only [Words36At]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_decSub decWin2128Atom 0x2128 0x000 hpl hctx decWin2128Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr : rb = { rb with sp := spF, x25 := w25 } := by cases rb; dsimp only at hsp hx25 ⊢; rw [hsp, hx25]
  rw [hr]; sym_steps 13; exit_dec_sub pl ctx 0x215c#64; sym_bind_regs rPreD
  refine opt_drop_at_215c (rb := rPreD) (rem := rem) hpl hctx hs.fut_drop_noop_ok hsp_al rfl
    (by rw [show rPreD.sp = spF from rfl]; sep_frame; exact Entails.rfl) fun rD hcsD => ?_
  rw [show rPreD.sp = spF from rfl]
  refine reaches_forget_boxed32Trust futPtr idPtr remotePtr (spF + 0x2c8#64) 1#8 1#8 (by sep_frame; exact Entails.rfl) fun hfut_ne => ?_
  have _ := hfut_ne
  refine reaches_with_decSub decWin2128Atom 0x2128 0x040 hpl hctx decWin2128Atom_ok rfl fun hsub2 hven2 => ?_
  have _ := hsub2; have _ := hven2 decWin2128Atom.id 0x50
  have hrD : rD = { rD with
      sp := spF, x19 := rb.x19, x20 := futPtr, x21 := b0.zeroExtend 64, x22 := rb.x22,
      x23 := b3.zeroExtend 64, x24 := (word16OfBytesLE [b1, b2] 0).zeroExtend 64,
      x25 := w25, x26 := pl.atomAddr isTrustedIdentityFutVtAtom.id, x27 := rb.x27, x28 := rb.x28 } := by
    have p0 := hcsD.sp_eq; have p19 := hcsD.x19_eq; have p20 := hcsD.x20_eq; have p21 := hcsD.x21_eq
    have p22 := hcsD.x22_eq; have p23 := hcsD.x23_eq; have p24 := hcsD.x24_eq; have p25 := hcsD.x25_eq
    have p26 := hcsD.x26_eq; have p27 := hcsD.x27_eq; have p28 := hcsD.x28_eq
    cases rD; dsimp only [rPreD] at p0 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 ⊢
    rw [p0, p19, p20, p21, p22, p23, p24, p25, p26, p27, p28]
  rw [hrD]; sym_steps 1; sym_branch _hsz32; sym_steps 2
  sym_call (liftDecSymOk decWin2128Atom 0x2128 (dealloc_no_refund_in_hrm_ctx m futPtr 32 pa sa hpl hs.runtimeCtx hm))
  have hs2 := simdV10To15Eq_step (simdV10To15Eq_step (simdV10To15Eq_upd hsimd) hcsD) ‹CalleeSavedPreserved _ _›
  exit_dec_sub pl ctx 0x217c#64; sym_bind_regs rOut
  refine reaches_forget_u64 (spF + 0x2f0#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x2f8#64) _ (by sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x2f0#64) 8 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_u64 (spF + 0x610#64) w25 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x618#64) 1 (bs := [b0]) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x619#64) 2 (bs := [b1, b2]) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo_len (spF + 0x61b#64) 1 (bs := [b3]) rfl (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_words36 (spF + 0x61c#64) (bs := rest36) hl36
    (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 8 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 9 2 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 11 1 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine reaches_merge_uninit (spF + 0x610#64) 12 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  exact Reaches.mono_pre (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]; sep_cancel)
    (hk rOut rfl rfl rfl rfl rfl rfl rfl rfl rfl (simdV10To15Eq_upd hs2))

set_option maxHeartbeats 400000 in
theorem dec_store_tail_from_07bc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr smPtr remotePtr localPtr sessPtr idPtr : BitVec 64} {msgVer32 : BitVec 32}
    {dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges}
    {sd sd'' : ProtoSessionData} {pt : List (BitVec 8)} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3856 ≤ rb0.sp.toNat)
    (hrem : max (160 + m.freeStackNeed) (max pops.callStack (96 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack)) ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hrName_le : rName.length ≤ 8180)
    (hdvr_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : sops.sessSerBounded [] (some sd''))
    (hrik_ne : ¬ sd''.remoteIdentityPublic.isEmpty)
    (hrik_dec : decodeIdentityKey sd''.remoteIdentityPublic = .ok remoteIk)
    (hrik_63 : sd''.remoteIdentityPublic.length < 2 ^ 63)
    (hpa : 3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys ≤ pa)
    (hsa : 3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots ≤ sa)
    (hpa_orig : paOrig ≤ pa - (3 * 2165000 + 2 * sops.pollPhys + sops.sessPollPhys))
    (hsa_orig : saOrig ≤ sa - (3 * 128 + 2 * sops.pollSlots + sops.sessPollSlots))
    (hsp : rb.sp = rb0.sp - 3856#64) (hx27 : rb.x27 = sretPtr)
    (hx28 : rb.x28 = (rb0.sp - 3856#64) + 0xc0#64) (hsimd : SimdV10To15Eq rb0 rb)
    (hwand : match evalPeerIdentity entries chIdPeers rName with
      | none =>
        ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
          PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
            DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
            DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
            DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
            fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
      | some peerOpt =>
        let trusted := match peerOpt with | none => true | some known => known == remoteIk
        if !trusted then
          ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
            PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
              DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
        else
          match sops.sessEnc [] (some sd'') with
          | none =>
            ∀ (pa' sa' : Nat) (c2 c3 : DirChanges), paOrig ≤ pa' → saOrig ≤ sa' →
              PollReadyVecResultOwn m.Block sretPtr none ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗
                fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out
          | some serBs =>
            ∀ (pa' sa' : Nat), paOrig ≤ pa' → saOrig ≤ sa' →
              PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full
                  (dirUpsert chIdPeers rName remoteIk.publicKey.serialize) ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
                fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3856#64
    Reaches onExit (pl.atomAddr decryptSignalAtom.id + 0x07bc#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 48 ∗
        DecSpillSlots spF sretPtr localPtr smPtr msgVer32 ∗
        DecArgSlots spF pl smPtr remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x140#64) .full [] ∗
        OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd) ∗
        ptsToUninit (spF + 0x2b0#64) 0x50 ∗ DecWakerCtx spF pl ∗ ptsToUninit (spF + 0x318#64) 8 ∗
        ptsToUninit (spF + 0x320#64) 0x1b0 ∗ PollReadyVecResultOwn m.Block (spF + 0x4d0#64) (some pt) ∗
        ptsToUninit (spF + 0x500#64) 0xd0 ∗ DecClosureEnv spF smPtr remotePtr ∗
        DecSpeVecOwn m.Block spF false ∗ ptsToUninit (spF + 0x610#64) 0x6b0 ∗
        SessionStructureOwn m.Block (spF + 0xcc0#64) .full sd'' ∗ ptsToUninit (spF + 0xe18#64) 0x88 ∗
        DecSavedRegs (spF + 0xea0#64) rb0 ∗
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
  have hpcNm := mallocPhysCost_le_linear rName.length; have hscNm := mallocSlotsCost_le_const rName.length
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (dec_set_state_and_remote_ik_from_07bc m hproto hpl hctx hs.runtimeCtx hm hspF_al
      (by dsimp only [spF]; bv_omega) (by omega) hrik_ne hrik_dec hrik_63 hsp hx27 hx28 hsimd
      fun r0 s_sp s_0 s_8 s_19 s_22 s_27 s_28 hs0 => ?_)
  have h2e8_sp : ptsToUninit (spF + 0x2e8#64) 0x18 =
      (ptsToUninit (spF + 0x2e8#64) 8 ∗ ptsToUninit (spF + 0x2f0#64) 8 ∗ ptsToUninit (spF + 0x2f8#64) 8) := by
    rw [ptsToUninit_add (m := 8) (n := 16) (by decide),
        ptsToUninit_add (addr := (spF + 0x2e8#64) + 8#64) (m := 8) (n := 8) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h320_sp : ptsToUninit (spF + 0x320#64) 0xb80 =
      (ptsToUninit (spF + 0x320#64) 0x1f0 ∗ ptsToUninit (spF + 0x510#64) 36 ∗
        ptsToUninit (spF + 0x534#64) 0xdc ∗ ptsToUninit (spF + 0x610#64) 48 ∗ ptsToUninit (spF + 0x640#64) 0x860) := by
    rw [ptsToUninit_add (m := 0x1f0) (n := 0x990) (by decide),
        ptsToUninit_add (addr := (spF + 0x320#64) + 0x1f0#64) (m := 36) (n := 0x96c) (by decide),
        ptsToUninit_add (addr := ((spF + 0x320#64) + 0x1f0#64) + 36#64) (m := 0xdc) (n := 0x890) (by decide),
        ptsToUninit_add (addr := (((spF + 0x320#64) + 0x1f0#64) + 36#64) + 0xdc#64) (m := 48) (n := 0x860) (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h2e8_sp, h320_sp, decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr]
  refine reaches_pers_extract (vt_slot_is_trusted_id hctx) ?_; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x074 hpl hctx decWin1fa8Atom_ok rfl fun hsub _ => ?_
  have _ := hsub
  have hr0 : r0 = { r0 with
      sp := spF, x0 := idPtr, x8 := pl.atomAddr identityStoreVtAtom.id,
      x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases r0; dsimp only at s_sp s_0 s_8 s_19 s_22 s_27 s_28 ⊢; rw [s_sp, s_0, s_8, s_19, s_22, s_27, s_28]
  rw [hr0]; sym_steps 4; sym_step; sym_bind_regs rCallT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rCallT) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x2030#64)
    (hs.is_trusted_id_ok idPtr remotePtr (spF + 0x2c8#64) 1#8 pa sa) hspF_al
    (by dsimp only [rCallT]; exact decSub_ret_eq pl decWin1fa8Atom 0x1fa8 0x088 0x2030)
    (by dsimp only [isTrustedIdentitySpec]; omega)
    (by dsimp only [isTrustedIdentitySpec]
        rw [show rCallT.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetT1 hcsT1 => ?_
  rw [show rCallT.sp = spF from rfl]; dsimp only [isTrustedIdentitySpec]; sym_open_inv as ⟨hvtT⟩
  refine reaches_pers_extract hs.vt_is_trusted_id ?_; dsimp only [DynFutureVtableLoaded]; sym_open_inv as ⟨_⟩
  refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x088 hpl hctx decWin1fa8Atom_ok rfl fun hsub2 _ => ?_
  have _ := hsub2
  have t1_sp := hcsT1.sp_eq; have t1_19 := hcsT1.x19_eq; have t1_22 := hcsT1.x22_eq
  have t1_27 := hcsT1.x27_eq; have t1_28 := hcsT1.x28_eq
  have hrT1 : rRetT1 = { rRetT1 with sp := spF, x1 := pl.atomAddr isTrustedIdentityFutVtAtom.id } := by
    cases rRetT1; dsimp only [rCallT] at t1_sp hvtT ⊢; rw [t1_sp, hvtT]
  rw [hrT1]; sym_steps 5; sym_step; sym_bind_regs rPollT
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  refine reaches_blr_call (rb := rPollT) (cap := rem) (nextPc := pl.atomAddr decryptSignalAtom.id + 0x2048#64)
    (hs.poll_is_trusted_id_ok (spF + 0x610#64) rRetT1.x0 idPtr remotePtr (spF + 0x2c8#64) 1#8
      .full dqR .full dqFs entries chIdPeers rName rDev remoteIk (pa - mallocPhysCost 32) (sa - mallocSlotsCost 32))
    hspF_al (by dsimp only [rPollT]; exact decSub_ret_eq pl decWin1fa8Atom 0x1fa8 0x0a0 0x2048)
    (by dsimp only [isTrustedIdentityPollSpec]; omega)
    (by dsimp only [isTrustedIdentityPollSpec]
        rw [show rPollT.sp = spF from rfl, pure_eq_emp ⟨rfl, rfl, hs610_al, hs610_48, hid_80, hrName_le, hdvr_id, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl)
    fun rRetT2 hcsT2 => ?_
  rw [show rPollT.sp = spF from rfl]
  have hargs_fold := (decArgSlots_u64 spF pl smPtr remotePtr localPtr sessPtr idPtr).symm
  refine reaches_apply_sub (Entails.of_eq hargs_fold) (by dsimp only [ptsToU64]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
  dsimp only [isTrustedIdentityPollSpec]; sym_open_inv as ⟨paT, saT, hpaT, hsaT⟩
  have t2_sp := hcsT2.sp_eq; have t2_19 := hcsT2.x19_eq; have t2_22 := hcsT2.x22_eq
  have t2_27 := hcsT2.x27_eq; have t2_28 := hcsT2.x28_eq
  dsimp only [rPollT, rCallT] at t1_19 t1_22 t1_27 t1_28 t2_sp t2_19 t2_22 t2_27 t2_28
  have hrT2 : rRetT2 = { rRetT2 with
      sp := spF, x19 := spF + 0x2c8#64, x22 := spF + 0x2b4#64, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
    cases rRetT2; dsimp only at t2_sp t2_19 t2_22 t2_27 t2_28 ⊢
    rw [t2_sp, t2_19, t1_19, t2_22, t1_22, t2_27, t1_27, t2_28, t1_28]
  have hs_t2 := simdV10To15Eq_step (simdV10To15Eq_upd (simdV10To15Eq_step (simdV10To15Eq_upd hs0) hcsT1)) hcsT2
  cases hpeer : evalPeerIdentity entries chIdPeers rName with
  | none =>
    rw [hpeer] at hwand; dsimp only at hwand
    dsimp only [Option.map, PollReadyBoolResultOwn]
    sep_rw [relocHead_speAny m.Block (spF + 0x610#64) sretPtr hsret_48]
    sym_open_inv as ⟨wSpe, bs40, hwSpe, hl40⟩
    rcases bs40 with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest36⟩⟩⟩⟩
    · simp at hl40
    · simp at hl40
    · simp at hl40
    · simp at hl40
    · have hl36 : rest36.length = 36 := by simp at hl40; omega
      refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x0a0 hpl hctx decWin1fa8Atom_ok rfl fun hsub3 _ => ?_
      have _ := hsub3; rw [hrT2]; sym_steps 2; sym_branch hne3
      · exit_dec_sub pl ctx 0x2128#64; sym_bind_regs r2128
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (drop_trust32_at_2128 m hs hpl hctx hm hspF_al (by omega) hl36 rfl rfl (simdV10To15Eq_upd hs_t2)
            fun r217c q_sp _ q_21 _ q_23 q_24 q_25 q_27 q_28 hsD => ?_)
        have h534_sp : ptsToUninit (spF + 0x534#64) 0xdc =
            (ptsToUninit (spF + 0x534#64) 0x6c ∗ ptsToUninit (spF + 0x5a0#64) 16 ∗
              ptsToUninit (spF + 0x5b0#64) 16 ∗ ptsToUninit (spF + 0x5c0#64) 4 ∗ ptsToUninit (spF + 0x5c4#64) 0x4c) := by
          rw [ptsToUninit_add (m := 0x6c) (n := 0x70) (by decide),
              ptsToUninit_add (addr := (spF + 0x534#64) + 0x6c#64) (m := 16) (n := 0x60) (by decide),
              ptsToUninit_add (addr := ((spF + 0x534#64) + 0x6c#64) + 16#64) (m := 16) (n := 0x50) (by decide),
              ptsToUninit_add (addr := (((spF + 0x534#64) + 0x6c#64) + 16#64) + 16#64) (m := 4) (n := 0x4c) (by decide)]
          simp only [BitVec.add_assoc, BitVec.reduceAdd]
        rw [h534_sp]; dsimp only [Words36At, IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
        refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with
            sp := spF, x21 := b0.zeroExtend 64, x23 := b3.zeroExtend 64,
            x24 := (word16OfBytesLE [b1, b2] 0).zeroExtend 64,
            x25 := wSpe, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          cases r217c; dsimp only [r2128] at q_sp q_21 q_23 q_24 q_25 q_27 q_28 ⊢
          rw [q_sp, q_21, q_23, q_24, q_25, q_27, q_28]
        rw [hrD]; sym_steps 1; sym_branch hne2
        · sym_steps 8; exit_dec_sub pl ctx 0x22cc#64; sym_bind_regs rErr
          refine reaches_forget_words36 (spF + 0x510#64) (bs := rest36) hl36
            (by dsimp only [Words36At, ptsToU32, ptsToU128]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x2c8#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x2c8#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x320#64) 0x1f0 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x320#64) 0x214 0x6c (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x5c4#64) 0x4c 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          refine reaches_merge_uninit (spF + 0x5c4#64) 0x7c 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
          have hbfi : evalBfiW32 rErr.x21 rErr.x20 = word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0 := by
            let h16 := word16OfBytesLE [b1, b2] 0
            have hle16 : leBytes16 h16 = [b1, b2] := by
              simpa using Carbon.Pure.leBytes16_word16OfBytesLE (xs := [b1, b2]) (off := 0) (by simp)
            have hb1 : h16.truncate 8 = b1 := by
              have hh : (leBytes16 h16).head? = some b1 := by rw [hle16]; rfl
              unfold leBytes16 at hh; simp only [List.head?_cons, Option.some.injEq] at hh
              exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hh)
            have hb2 : (h16 >>> 8).truncate 8 = b2 := by
              have hh : (leBytes16 h16).tail.head? = some b2 := by rw [hle16]; rfl
              unfold leBytes16 at hh; simp only [List.tail_cons, List.head?_cons, Option.some.injEq] at hh
              exact BitVec.eq_of_toNat_eq (by simpa using congrArg BitVec.toNat hh)
            have hx20 : rErr.x20.truncate 32 = (((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)).truncate 32) := by
              dsimp only [rErr, h16]
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
                hi, show i < 64 by omega, decide_true, Bool.true_and]
              by_cases h16i : i < 16
              · simp [h16i, show i - 16 < 32 by omega]
              · simp [h16i, show i - 16 < 32 by omega, show i - 16 < 64 by omega]
            have heval : evalBfiW32 rErr.x21 rErr.x20 =
                evalBfiW32 (b0.zeroExtend 64) ((h16.zeroExtend 64) ||| ((b3.zeroExtend 64) <<< 16)) := by
              unfold evalBfiW32; rw [hx20]
            have hw4 : word32OfBytesLE [b0, b1, b2, b3] 0 = word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0 := by
              have hle : leBytes32 (word32OfBytesLE [b0, b1, b2, b3] 0) =
                  leBytes32 (word32OfBytesLE (b0 :: b1 :: b2 :: b3 :: rest36) 0) := by
                rw [Carbon.Pure.leBytes32_word32OfBytesLE (by simp), Carbon.Pure.leBytes32_word32OfBytesLE (by simp [hl36])]
                rfl
              simpa [Carbon.Pure.word32OfBytesLE_leBytes32] using congrArg (fun l => word32OfBytesLE l 0) hle
            rw [heval, evalBitfield_bfi8_bytes b0 h16 b3, hb1, hb2, hw4]
          have hsd_opt : SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' =
              OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') := by delta OptSessionStructureOwn; rfl
          rw [hsd_opt]
          exact Reaches.mono_pre
            (by dsimp only [Words36At, ptsToU32, ptsToU128, spF]
                simp only [BitVec.add_assoc, BitVec.reduceAdd, List.drop_succ_cons, List.drop_zero, Nat.reduceAdd]; sep_perm)
            (dec_drop_pt_and_record_err_at_22cc (rb := rErr) (pa := paT) (sa := saT)
              (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
              (pt := pt) (curr := some sd'') (bs40 := b0 :: b1 :: b2 :: b3 :: rest36)
              (Frame := ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) -∗
                  SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
                CliAddressRef m.Block remotePtr dqR rName rDev ∗
                DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
              hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48 hl40 rfl rfl rfl hwSpe.2 hbfi
              (simdV10To15Eq_upd hsD)
              (by rw [show rErr.x25 = wSpe from rfl]
                  have hwE := hwand paT saT (by omega) (by omega)
                  dsimp only [PollReadyVecResultOwn] at hwE
                  let rest := CliAddressRef m.Block remotePtr dqR rName rDev ∗
                    DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
                    DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
                    DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
                    fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap paT saT ∗ Frame
                  refine Entails.trans (by dsimp only [rest]; sep_perm : _ ⊢
                    ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) ∗
                      ((ptsToU64 sretPtr .full wSpe ∗ ptsTo (sretPtr + 8#64) .full (b0 :: b1 :: b2 :: b3 :: rest36)) -∗
                        SignalProtocolErrorAnyOwn m.Block sretPtr .full)) ∗ rest) ?_
                  exact Entails.trans (sepConj_mono_left rest (sepImp_mp_swap _ _))
                    (Entails.trans (by dsimp only [rest]; sep_perm) hwE)))
        · exfalso; apply hwSpe.1; have heq : wSpe + 2#64 = 0#64 := bne_eq_false_iff_eq.mp hne2
          dsimp only [resultOkNeg2Word]; bv_omega
      · exfalso; apply hwSpe.2; have heq : wSpe + 3#64 = 0#64 := bne_eq_false_iff_eq.mp hne3; bv_omega
  | some peerOpt =>
    dsimp only [Option.map]; rw [pollReadyBool_some]
    sym_open_inv as ⟨tail39, _, htail39⟩
    rcases tail39 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest36⟩⟩⟩
    · simp at htail39
    · simp at htail39
    · simp at htail39
    · have hl36 : rest36.length = 36 := by simp at htail39; omega
      let trusted := match peerOpt with | none => true | some known => known == remoteIk
      rw [hpeer] at hwand; change (if (!trusted) = true then _ else _) at hwand
      let b0 : BitVec 8 := if trusted then 1#8 else 0#8
      have h618_pack : (ptsToU8 ((spF + 0x610#64) + 8#64) .full b0 ∗
          ptsTo ((spF + 0x610#64) + 9#64) .full (b1 :: b2 :: b3 :: rest36)) =
          ptsTo (spF + 0x618#64) .full (b0 :: b1 :: b2 :: b3 :: rest36) := by
        dsimp only [ptsToU8]
        simpa only [List.singleton_append, List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] using
          (ptsTo_append (addr := spF + 0x618#64) (dq := .full) (bs1 := [b0]) (bs2 := b1 :: b2 :: b3 :: rest36) (by simp [hl36])).symm
      change _ ∧ _ at *
      refine reaches_apply_sub (Entails.of_eq h618_pack)
        (by dsimp only [b0, trusted]; simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      refine reaches_with_decSub decWin1fa8Atom 0x1fa8 0x0a0 hpl hctx decWin1fa8Atom_ok rfl fun hsub3 _ => ?_
      have _ := hsub3; rw [hrT2]; sym_steps 2; sym_branch _hne3; exit_dec_sub pl ctx 0x2128#64; sym_bind_regs r2128
      refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
        (drop_trust32_at_2128 m hs hpl hctx hm hspF_al (by omega) hl36 rfl rfl (simdV10To15Eq_upd hs_t2)
          fun r217c q_sp q_19 q_21 q_22 _ _ q_25 q_27 q_28 hsD => ?_)
      refine reaches_forget_words36 (spF + 0x510#64) (bs := rest36) hl36 (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x320#64) 0x1f0 36 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x320#64) 0x214 0xdc (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x320#64) 0x2f0 48 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit (spF + 0x320#64) 0x320 0x860 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
      cases htr : trusted with
      | false =>
        have hb0 : b0 = 0#8 := by dsimp only [b0]; rw [htr]; rfl
        have hnot_tr : (!trusted) = true := by rw [htr]; rfl
        rw [hnot_tr] at hwand; simp only [↓reduceIte] at hwand
        (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
        refine reaches_pers_extract hproto.maxLogOff ?_; dsimp only [MaxLogOffCtx]
        dsimp only [IdentityKeyAt, PublicKeyAt, List.Vector.toList]; sym_open_inv as ⟨_⟩
        refine reaches_forget_ptsTo_len (spF + 0x2c8#64) 32 remoteIk.publicKey.bytes.property (by sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x2c8#64) 32 8 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_merge_uninit (spF + 0x2c8#64) 40 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with sp := spF, x21 := 0#64, x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          rw [hb0] at q_21; cases r217c; dsimp only [r2128] at q_sp q_21 q_25 q_27 q_28 ⊢; rw [q_sp, q_21, q_25, q_27, q_28]; rfl
        rw [hrD, ← shiftAtomPl_symAddr_apply (pl := pl) (parentId := decryptSignalAtom.id) (subId := decWin2128Atom.id) (startOff := 0x2128) (sym := maxLogLevelFilterSym)]
        dsimp only [maxLogLevelFilterSym]; sym_steps 1; sym_branch _hneg2; sym_branch _htbz0; sym_steps 3; sym_branch _hlog_ls
        exit_dec_sub pl ctx 0x2288#64; sym_bind_regs rUntr
        (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
        have hsd_opt : SessionStructureOwn m.Block (spF + 0x158#64) .full sd'' =
            OptSessionStructureOwn m.Block (spF + 0x158#64) .full (some sd'') := by delta OptSessionStructureOwn; rfl
        rw [hsd_opt]
        exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
          (dec_untrusted_err_at_2288 (rb := rUntr) (pa := paT) (sa := saT)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (dqR := dqR) (rName := rName) (rDev := rDev) (pt := pt) (curr := some sd'')
            (Frame := DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
              DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
              DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
              fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame)
            hpl hctx hs.runtime hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_48
            hrem_ne hrem_al hrName_le (by omega) (by omega) rfl rfl rfl (simdV10To15Eq_upd hsD)
            fun pa' sa' hpa' hsa' => Entails.trans (by sep_perm) (hwand pa' sa' (by omega) (by omega)))
      | true =>
        have hb0 : b0 = 1#8 := by dsimp only [b0]; rw [htr]; rfl
        have hnot_tr : (!trusted) = false := by rw [htr]; rfl
        rw [hnot_tr] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
        refine reaches_merge_uninit (spF + 0x2e8#64) 8 16 (by decide) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
        refine reaches_with_decSub decWin2128Atom 0x2128 0x054 hpl hctx decWin2128Atom_ok rfl fun hsub4 _ => ?_
        have _ := hsub4
        have hrD : r217c = { r217c with
            sp := spF, x19 := spF + 0x2c8#64, x21 := 1#64, x22 := spF + 0x2b4#64,
            x25 := resultOkNeg2Word, x27 := sretPtr, x28 := spF + 0xc0#64 } := by
          rw [hb0] at q_21; cases r217c; dsimp only [r2128] at q_sp q_19 q_21 q_22 q_25 q_27 q_28 ⊢
          rw [q_sp, q_19, q_21, q_22, q_25, q_27, q_28]; rfl
        rw [hrD]; sym_steps 1; sym_branch _hneg2; sym_branch _htbz1
        exit_dec_sub pl ctx 0x2188#64; sym_bind_regs rSave
        exact Reaches.mono_pre (by dsimp only [spF]; simp only [Nat.reduceAdd]; sep_perm)
          (dec_save_and_store_from_2188 m hs (rb := rSave) (pa := paT) (sa := saT) (paOrig := paOrig) (saOrig := saOrig)
            (smPtr := smPtr) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
            (dqR := dqR) (dqFs := dqFs) (rDev := rDev) (chIdOwn := chIdOwn)
            (peerOpt := peerOpt) (sd'' := sd'') (pt := pt) (remoteIk := remoteIk) (Frame := Frame)
            hpl hctx hm hsp0 hf_le (by omega) hsret_al hsret_48 hid_80 hrName_le hdvr_id hch_peers hch_sess hser_bnd hpeer
            (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl rfl (simdV10To15Eq_upd hsD)
            (fun pa' sa' serBs hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' hpa' hsa')
            (fun pa' sa' c2 c3 hsess hpa' hsa' => by rw [hsess] at hwand; exact hwand pa' sa' c2 c3 hpa' hsa'))

end

end LibsignalBinary.Proofs.Cli.RatchetDecrypt3
