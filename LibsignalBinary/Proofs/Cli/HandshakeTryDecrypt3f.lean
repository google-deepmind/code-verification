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
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CbcDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.Placement
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol1
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3g

/-!
# `try_decrypt_with_state<Coins>` Stage 4 Post-`spqr::recv` Paths (`Cli.HandshakeTryDecrypt3f`)

Stage 4 post-`spqr::recv` error exits and `+0x5f0..ret` continuation for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved emp ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsToUninit ptsTo_nil regsOwn StackBelow Reaches emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim sepImp_intro sepImp_mp ptsTo_append
  ptsToUninit_add ptsTo_va_bound extract_pers roDataAtomLoaded_noRelocs)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30)
open CryptoGames.AES256 (aes256Dec)
open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (Salt)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress RatchetState TripleRatchet SignalMessage MessageKeys MessageKeyGenerator aesCbcDecrypt)
open CryptoVerification.LibsignalAesCbc (bytesToKey)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error Recv recvKeyToSalt?)
open LibsignalBinary.Generated.Cli (str1_1_off89AtomId str1_1_off2faAtomId
  rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom
  lanon_f338034f43cf1bed19add95adef97012_5Atom lanon_f338034f43cf1bed19add95adef97012_10Atom lanon_f338034f43cf1bed19add95adef97012_54Atom)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn
  RustVecU8Own RustBoxSliceOwn OptBoxSliceOwn OptVecU8Own PublicKeyAt IdentityKeyAt RatchetStateOwn TripleRatchetOwn
  ProtoSessionData SessionStructureOwn ProtocolAddressOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aesDecBadLenErrAtom aesDecFailedErrAtom AesCbcDecResultOwn
  aes256CbcDecryptSpec_frameX16 aes256CbcDecryptSpec_frameX30)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrErrorFmtSym serializeProtocolAddresses MessageKeysAt MessageKeyGenVal
  MessageKeyGenValOwn SpqrErrorBytesMatch SpqrErrorOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol1 (signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (evalMkgGenerateKeys applyTrProto
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  allocFmtFormatInnerStrSpec_frameX16 allocFmtFormatInnerStrSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom pack_rustVecU8Own_full_exact reaches_contradict_false)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo reaches_merge_uninit
  reaches_strip_alloc_pure ofNat64_toNat ofNat64_eq_zero_iff ofNat64_add_one_ne_zero ptsToU64_pair_eq SimdCsEq simdCsEq_upd simdCsEq_v8_15)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (tryDecryptStackNeed)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx td_ctx_rodata5 leBytes64_word64_exact TryDecSavedGprs)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call reaches_with_maxLogOff)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (hrm_dealloc_no_refund_ok absorb_pts leBytes128_eq16)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1 (tryDecInnerNeed TryDecErrPost OptVecBufOwn expose_spqrErrorOwn_to spe_copy_wand
  spe_withString_at_198 pack_spe_byte_at reaches_ct_va_lt_pow64 reaches_aes_err_ro leBytes128_pair_0 leBytes128_pair_16 unpack_optVecU8_16_8
  split_64_4x16 mkg_tail64_eq try_decrypt_err_at_304_with_tr try_decrypt_free_spqr_and_err finish_spqr_zero_at_304)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3g (try_decrypt_commit_ok)

attribute [local simp] freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  allocFmtFormatInnerErrSpec_frameX16 allocFmtFormatInnerErrSpec_frameX30
  allocFmtFormatInnerStrSpec_frameX16 allocFmtFormatInnerStrSpec_frameX30
  aes256CbcDecryptSpec_frameX16 aes256CbcDecryptSpec_frameX30
  mkgGenerateKeysSpec_frameX16 mkgGenerateKeysSpec_frameX30 signalMessageVerifyMacSpec_frameX16 signalMessageVerifyMacSpec_frameX30

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic
macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgt $p $n ($hl)) => `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_mrg $b $q $m $n) =>
    `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by (try simp only [BitVec.add_assoc]); try rfl]; sep_frame; exact Entails.rfl) ?_)

theorem drop_spqrErrorExtra (bs : List (BitVec 8)) : ∀ e : Error,
    (match e with
    | .invalidParams msg => ∃ₛ sPtr : BitVec 64, let msgBytes := msg.toUTF8.data.toList.map fun b => BitVec.ofNat 8 b.toNat
        ⌜bs.extract 8 16 = leBytes64 sPtr ∧ bs.extract 16 24 = leBytes64 (BitVec.ofNat 64 msgBytes.length) ∧ sPtr.toNat + msgBytes.length ≤ 2 ^ 64⌝ ∗ ptsTo sPtr .discarded msgBytes
    | _ => emp) ⊢ emp := fun e => by
  cases e <;> first | exact Entails.rfl | exact sepExists_elim fun _ => pure_sepConj_elim_left fun _ => by sep_cancel

private theorem unpack_spqrErrorOwn (ptr : BitVec 64) (err : Error) : SpqrErrorOwn ptr .full err ⊢
    ∃ₛ (bs16 hi8 : List (BitVec 8)), ⌜bs16.length = 16 ∧ hi8.length = 8⌝ ∗ ptsTo ptr .full bs16 ∗ ptsTo (ptr + 16#64) .full hi8 := by
  dsimp only [SpqrErrorOwn, SpqrErrorBytesMatch]; refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbs, _, _⟩ => ?_
  refine Entails.trans (sepConj_mono_right _ (drop_spqrErrorExtra bs err)) ?_; rw [sepConj_emp]
  let bs16 := bs.take 16; let hi8 := bs.drop 16
  have hb16 : bs16.length = 16 := by simp [bs16, hbs]
  have hh8 : hi8.length = 8 := by simp [hi8, hbs]
  have s := ptsTo_append (addr := ptr) (dq := .full) (bs1 := bs16) (bs2 := hi8) (by simp [hb16, hh8])
  rw [hb16, show ptr + BitVec.ofNat 64 16 = ptr + 16#64 from rfl, List.take_append_drop] at s; rw [s]
  refine Entails.trans ?_ (sepExists_intro _ bs16); refine Entails.trans ?_ (sepExists_intro _ hi8); rw [pure_eq_emp ⟨hb16, hh8⟩, emp_sepConj]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem spqr_err_tail_9b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (rb0 rb : MachineRegs) (sretPtr w0 mkgPtr : BitVec 64) (mkgCap : Nat)
    (tail40 mkgSeed : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (ht40 : tail40.length = 40) (hmkg_le : mkgSeed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgPtr.toNat + mkgCap ≤ 2 ^ 64) (hsp : rb.sp = rb0.sp - 0x5e0#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx24 : rb.x24 = 1#64)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx26 : rb.x26 = w0) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr pa sa KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x9b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 0x10 ∗ ptsToU64 (spF + 0x10#64) .full mkgPtr ∗ ptsToUninit (spF + 0x18#64) 0x10 ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗ ptsToUninit (spF + 0x140#64) 0x58 ∗
        ptsTo (spF + 0x198#64) .full tail40 ∗ ptsToUninit (spF + 0x1c0#64) 0x3c0 ∗
        OptVecBufOwn m.Block mkgPtr mkgCap mkgSeed ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have _ := hmkg_nz; have _ := hmkg_bnd; have hven9dc := hpl.no_veneers tryDecryptWithStateAtom.id 0x9dc
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x24 := 1#64, x25 := spF + 0x190#64, x26 := w0 } := by
    cases rb; dsimp only at hsp hx19 hx20 hx24 hx25 hx26 ⊢; rw [hsp, hx19, hx20, hx24, hx25, hx26]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed, OptVecBufOwn]
  let c0 := tail40.take 8; let c1 := (tail40.drop 8).take 8; let c2 := (tail40.drop 16).take 16; let c3 := tail40.drop 32
  have hc0 : c0.length = 8 := by simp [c0, ht40]
  have hc1 : c1.length = 8 := by simp [c1, ht40]
  have hc2 : c2.length = 16 := by simp [c2, ht40]
  have hc3 : c3.length = 8 := by simp [c3, ht40]
  have htail_eq : tail40 = (c0 ++ c1) ++ (c2 ++ c3) := by
    dsimp only [c0, c1, c2, c3]; rw [show tail40.drop 32 = (tail40.drop 16).drop 16 by rw [List.drop_drop], List.take_append_drop,
      show tail40.drop 16 = (tail40.drop 8).drop 8 by rw [List.drop_drop], List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hs_198 : ptsTo (spF + 0x198#64) .full tail40 =
      (ptsTo (spF + 0x198#64) .full (leBytes64 (word64OfBytesLE c0 0) ++ leBytes64 (word64OfBytesLE c1 0)) ∗
        ptsTo (spF + 0x1a8#64) .full c2 ∗ ptsTo (spF + 0x1b8#64) .full c3) := by
    rw [leBytes64_word64_exact hc0, leBytes64_word64_exact hc1]; conv_lhs => rw [htail_eq]
    have s1 := ptsTo_append (addr := spF + 0x198#64) (dq := .full) (bs1 := c0 ++ c1) (bs2 := c2 ++ c3) (by simp [hc0, hc1, hc2, hc3])
    have s2 := ptsTo_append (addr := spF + 0x1a8#64) (dq := .full) (bs1 := c2) (bs2 := c3) (by simp [hc2, hc3])
    rw [show (c0 ++ c1).length = 16 by simp [hc0, hc1], show (spF + 0x198#64) + 16#64 = spF + 0x1a8#64 by bv_omega] at s1
    rw [hc2, show (spF + 0x1a8#64) + 16#64 = spF + 0x1b8#64 by bv_omega] at s2; rw [s1, s2]
  have hs_140 : ptsToUninit (spF + 0x140#64) 0x58 = (ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsToUninit (spF + 0x168#64) 16 ∗
      ptsToUninit (spF + 0x178#64) 16 ∗ ptsToUninit (spF + 0x188#64) 8 ∗ ptsToUninit (spF + 0x190#64) 8) := by
    rw [show (0x58 : Nat) = 0x28 + (16 + (16 + (8 + 8))) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_198, Entails.of_eq hs_140]; dsimp only [ptsToU64]; sym_steps to 0x9d0
  rw [leBytes64_word64_exact hc0, leBytes64_word64_exact hc1, leBytes128_eq16 hc2, leBytes64_word64_exact hc3]
  have hm_168 : (ptsTo (spF + 0x168#64) .full (c0 ++ c1) ∗ ptsTo (spF + 0x178#64) .full c2 ∗ ptsTo (spF + 0x188#64) .full c3) =
      ptsTo (spF + 0x168#64) .full tail40 := by
    conv_rhs => rw [htail_eq]
    have s1 := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := c0 ++ c1) (bs2 := c2 ++ c3) (by simp [hc0, hc1, hc2, hc3])
    have s2 := ptsTo_append (addr := spF + 0x178#64) (dq := .full) (bs1 := c2) (bs2 := c3) (by simp [hc2, hc3])
    rw [show (c0 ++ c1).length = 16 by simp [hc0, hc1], show (spF + 0x168#64) + 16#64 = spF + 0x178#64 by bv_omega] at s1
    rw [hc2, show (spF + 0x178#64) + 16#64 = spF + 0x188#64 by bv_omega] at s2; rw [s1, s2]
  refine reaches_apply_sub (Entails.of_eq hm_168) (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x190#64) (spF + 0x198#64) 8 16 (simp [hc0, hc1]); r_abs (spF + 0x190#64) (spF + 0x1a8#64) 24 16 (exact hc2)
  r_abs (spF + 0x190#64) (spF + 0x1b8#64) 40 8 (exact hc3); r_mrg (spF + 0x190#64) (spF + 0x1c0#64) 48 0x3c0; sym_branch hmkg0
  · have hc0_m : mkgCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hmkg0
    subst hc0_m; simp only [↓reduceIte, emp_sepConj]; r_abs spF (spF + 0x10#64) 0x10 8 (rfl); r_mrg spF (spF + 0x18#64) 0x18 0x10
    r_abs spF (spF + 0x28#64) 0x28 8 (rfl); r_mrg spF (spF + 0x30#64) 0x30 8; sym_bind_regs rbE
    exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
      (try_decrypt_err_at_304_with_tr m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
        tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl rfl rfl rfl (simdCsEq_v8_15 hsimd) herr_post)
  · have hc_ne : mkgCap ≠ 0 := fun h0 => by subst h0; simp at hmkg0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0x9dc; r_fgt mkgPtr mkgSeed.length (rfl)
    refine reaches_merge_uninit mkgPtr mkgSeed.length (mkgCap - mkgSeed.length) (by omega) (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hmkg_le]; have htn : (BitVec.ofNat 64 mkgCap).toNat = mkgCap := ofNat64_toNat (by omega)
    sym_call (hrm_dealloc_no_refund_ok m mkgPtr mkgCap pa sa hpl hrt hm)
    have hs_fr := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›; sym_steps to 0x304
    r_abs spF (spF + 0x10#64) 0x10 8 (rfl); r_mrg spF (spF + 0x18#64) 0x18 0x10
    r_abs spF (spF + 0x28#64) 0x28 8 (rfl); r_mrg spF (spF + 0x30#64) 0x30 8; sym_bind_regs rbE
    exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
      (try_decrypt_err_at_304_with_tr m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
        tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl rfl rfl rfl (simdCsEq_upd hs_fr rfl) herr_post)

set_option maxHeartbeats 400000 in
theorem try_decrypt_spqr_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (sretPtr mkgPtr : BitVec 64) (mkgCap : Nat) (msgTypeW32 : BitVec 32)
    (err : Error) (mkgSeed : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (herr_bnd : ∀ msg, err ≠ .invalidParams msg)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) (hmkg_le : mkgSeed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63)
    (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgPtr.toNat + mkgCap ≤ 2 ^ 64) (hsp : rb.sp = rb0.sp - 0x5e0#64)
    (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx24 : rb.x24 = 1#64) (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64) (hx28 : rb.x28 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hsimd : SimdCsEq rb0 rb) (herr_post : ∀ pa' sa', pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      ∀ pc', TryDecErrPost m pops rb0 sretPtr pa' sa' KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x828#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x10 ∗ ptsToU64 (spF + 0x10#64) .full mkgPtr ∗ ptsToUninit (spF + 0x18#64) 4 ∗
        ptsToU32 (spF + 0x1c#64) .full msgTypeW32 ∗ ptsToUninit (spF + 0x20#64) 8 ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗ ptsToUninit (spF + 0x140#64) 0x3c8 ∗
        SpqrErrorOwn (spF + 0x508#64) .full err ∗ ptsToUninit (spF + 0x520#64) 0x60 ∗
        OptVecBufOwn m.Block mkgPtr mkgCap mkgSeed ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven874 := hpl.no_veneers tryDecryptWithStateAtom.id 0x874; have hven998 := hpl.no_veneers tryDecryptWithStateAtom.id 0x998
  have hr : rb = { rb with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x24 := 1#64, x25 := spF + 0x190#64, x28 := spF + 0x500#64 } := by
    cases rb; dsimp only at hsp hx29 hx19 hx20 hx24 hx25 hx28 ⊢; rw [hsp, hx29, hx19, hx20, hx24, hx25, hx28]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed, ptsToU32]
  refine reaches_apply_sub (expose_spqrErrorOwn_to (spF + 0x508#64) (spF + 0x400#64) err (by bv_omega)) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bs16, hi8, hbs16, hhi8⟩
  rw [show (spF + 0x508#64) + 16#64 = spF + 0x518#64 by bv_omega, show (spF + 0x400#64) + 16#64 = spF + 0x410#64 by bv_omega]
  have hs_140 : ptsToUninit (spF + 0x140#64) 0x3c8 = (ptsToUninit (spF + 0x140#64) 0x58 ∗ ptsToUninit (spF + 0x198#64) 24 ∗
      ptsToUninit (spF + 0x1b0#64) 16 ∗ ptsToUninit (spF + 0x1c0#64) 0x1f0 ∗ ptsToUninit (spF + 0x3b0#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗
      ptsToUninit (spF + 0x3c0#64) 0x40 ∗ ptsToUninit (spF + 0x400#64) 16 ∗ ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 0xf0) := by
    rw [show (0x3c8 : Nat) = 0x58 + (24 + (16 + (0x1f0 + (8 + (8 + (0x40 + (16 + (8 + 0xf0)))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_140]; sym_steps to 0x838; rw [leBytes128_eq16 hbs16]
  rcases bs16 with _ | ⟨b0, rest15⟩
  · simp at hbs16
  · have hr15 : rest15.length = 15 := by simpa using hbs16
    have hs_400 : ptsTo (spF + 0x400#64) .full (b0 :: rest15) = (ptsTo (spF + 0x400#64) .full [b0] ∗ ptsTo (spF + 0x401#64) .full rest15) := by
      have s := ptsTo_append (addr := spF + 0x400#64) (dq := .full) (bs1 := [b0]) (bs2 := rest15) (by simp [hr15])
      rwa [show ([b0] : List (BitVec 8)).length = 1 from rfl, show (spF + 0x400#64) + 1#64 = spF + 0x401#64 by bv_omega] at s
    sep_rw [Entails.of_eq hs_400]; sym_steps to 0x844; sep_rw [Entails.of_eq hs_400.symm]; rw [leBytes64_word64_exact hhi8]
    refine reaches_apply_sub (by rw [sepConj_comm _ (_ -∗ _)]; exact sepImp_mp _ _ :
      ((ptsTo (spF + 0x400#64) .full (b0 :: rest15) ∗ ptsTo (spF + 0x410#64) .full hi8) ∗
        ((ptsTo (spF + 0x400#64) .full (b0 :: rest15) ∗ ptsTo (spF + 0x410#64) .full hi8) -∗ SpqrErrorOwn (spF + 0x400#64) .full err)) ⊢
        SpqrErrorOwn (spF + 0x400#64) .full err) (by sep_frame; exact Entails.rfl) ?_
    have ⟨h3b0_al, h3b0_bnd, h198_al, h198_bnd⟩ : (spF + 0x3b0#64).toNat % 8 = 0 ∧ (spF + 0x3b0#64).toNat + 16 ≤ 2 ^ 64 ∧ (spF + 0x198#64).toNat % 8 = 0 ∧ (spF + 0x198#64).toNat + 24 ≤ 2 ^ 64 := ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
    sym_branch hb0
    · sym_steps to 0x998; rw [show spF + 0x3b8#64 = (spF + 0x3b0#64) + 8#64 by bv_omega]; sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x3b0#64) (spF + 0x400#64) (pl.symAddr spqrErrorFmtSym))]
      sym_call (pext.alloc_format_inner_err_ok (pl.atomAddr str1_1_off2faAtomId) (spF + 0x3b0#64) (spF + 0x400#64) (spF + 0x198#64) .full err pa sa (Or.inr rfl) (by cases hc : err with | invalidParams msg => exact False.elim (herr_bnd msg hc) | _ => trivial))
      have hs_fmt := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨fmtBytes, pa1, sa1, hpa1, hsa1⟩; sym_steps to 0x9b0
      refine reaches_apply_sub (spe_withString_at_198 m.Block spF sretPtr 1 fmtBytes (leBytes64 (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_54Atom.id) ++ leBytes64 7#64) hsret48 rfl rfl) (by sep_frame; exact Entails.rfl) ?_
      sym_open_inv as ⟨tail40, ht40⟩; refine reaches_apply_sub (unpack_spqrErrorOwn (spF + 0x400#64) err) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨e16, e8, he16, he8⟩; rw [show (spF + 0x400#64) + 16#64 = spF + 0x410#64 by bv_omega]
      r_abs (spF + 0x18#64) (spF + 0x1c#64) 4 4 (simp [leBytes32]); r_mrg (spF + 0x18#64) (spF + 0x20#64) 8 8; r_abs (spF + 0x1c0#64) (spF + 0x3b0#64) 0x1f0 16 (rfl); r_mrg (spF + 0x1c0#64) (spF + 0x3c0#64) 0x200 0x40
      r_abs (spF + 0x1c0#64) (spF + 0x400#64) 0x240 16 (exact he16); r_abs (spF + 0x1c0#64) (spF + 0x410#64) 0x250 8 (exact he8); r_mrg (spF + 0x1c0#64) (spF + 0x418#64) 0x258 0xf0
      r_abs (spF + 0x1c0#64) (spF + 0x508#64) 0x348 16 (simp [hr15]); r_abs (spF + 0x1c0#64) (spF + 0x518#64) 0x358 8 (exact hhi8); r_mrg (spF + 0x1c0#64) (spF + 0x520#64) 0x360 0x60; sym_bind_regs rb9b0
      exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame) (spqr_err_tail_9b0 m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rb9b0 sretPtr (speTagBaseWord + 1#64) mkgPtr mkgCap tail40 mkgSeed tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hmkg_le hmkg_63 hmkg_nz hmkg_bnd rfl rfl rfl (by dsimp [rb9b0]) (by dsimp [rb9b0]) rfl (simdCsEq_upd hs_fmt rfl) (herr_post pa1 sa1 hpa1 hsa1))
    · sym_steps to 0x874; rw [show spF + 0x3b8#64 = (spF + 0x3b0#64) + 8#64 by bv_omega]; sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x3b0#64) (spF + 0x400#64) (pl.symAddr spqrErrorFmtSym))]
      sym_call (pext.alloc_format_inner_err_ok (pl.atomAddr str1_1_off2faAtomId) (spF + 0x3b0#64) (spF + 0x400#64) (spF + 0x198#64) .full err pa sa (Or.inr rfl) (by cases hc : err with | invalidParams msg => exact False.elim (herr_bnd msg hc) | _ => trivial))
      have hs_fmt := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨fmtBytes, pa1, sa1, hpa1, hsa1⟩
      have hs_1b0 : ptsToUninit (spF + 0x1b0#64) 16 = (ptsToUninit (spF + 0x1b0#64) 1 ∗ ptsToUninit (spF + 0x1b1#64) 15) := by rw [show (16 : Nat) = 1 + 15 from rfl, ptsToUninit_add (by decide), show (spF + 0x1b0#64) + 1#64 = spF + 0x1b1#64 by bv_omega]
      sep_rw [Entails.of_eq hs_1b0]; sym_steps to 0x9b0
      refine pack_spe_byte_at m.Block (spF + 0x198#64) (spF + 0x1b0#64) (spF + 0x1b1#64) sretPtr ((BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 msgTypeW32) 0)).truncate 8) fmtBytes (by bv_omega) (by bv_omega) hsret48 (by sep_frame; exact Entails.rfl) fun tail40 ht40 => ?_
      refine reaches_apply_sub (unpack_spqrErrorOwn (spF + 0x400#64) err) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨e16, e8, he16, he8⟩; rw [show (spF + 0x400#64) + 16#64 = spF + 0x410#64 by bv_omega]
      r_abs (spF + 0x18#64) (spF + 0x1c#64) 4 4 (simp [leBytes32]); r_mrg (spF + 0x18#64) (spF + 0x20#64) 8 8; r_abs (spF + 0x1c0#64) (spF + 0x3b0#64) 0x1f0 16 (rfl); r_mrg (spF + 0x1c0#64) (spF + 0x3c0#64) 0x200 0x40
      r_abs (spF + 0x1c0#64) (spF + 0x400#64) 0x240 16 (exact he16); r_abs (spF + 0x1c0#64) (spF + 0x410#64) 0x250 8 (exact he8); r_mrg (spF + 0x1c0#64) (spF + 0x418#64) 0x258 0xf0
      r_abs (spF + 0x1c0#64) (spF + 0x508#64) 0x348 16 (simp [hr15]); r_abs (spF + 0x1c0#64) (spF + 0x518#64) 0x358 8 (exact hhi8); r_mrg (spF + 0x1c0#64) (spF + 0x520#64) 0x360 0x60; sym_bind_regs rb9b0
      exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame) (spqr_err_tail_9b0 m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rb9b0 sretPtr (speTagBaseWord + 24#64) mkgPtr mkgCap tail40 mkgSeed tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hmkg_le hmkg_63 hmkg_nz hmkg_bnd rfl rfl rfl (by dsimp [rb9b0]) (by dsimp [rb9b0]) rfl (simdCsEq_upd hs_fmt rfl) (herr_post pa1 sa1 hpa1 hsa1))

private theorem reaches_drop_discarded {onExit : ProcessOutcome → Prop} {pc a : BitVec 64} {bs : List (BitVec 8)}
    {P R : SepProp} {post : BitVec 64 → SepProp} (hp : P ⊢ ptsTo a .discarded bs ∗ R) (hk : Reaches onExit pc R post) : Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hp (by sep_cancel)) hk

private theorem reaches_with_rodata5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx P R : SepProp} [SepPersistent ctx]
    {pc : BitVec 64} {post : BitVec 64 → SepProp} (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hp : P ⊢ ctx ∗ R)
    (hk : (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id).toNat + 23 ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id) .discarded
        lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes ∗ ctx ∗ R) post) : Reaches onExit pc P post := by
  have hro : ctx ⊢ ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes :=
    Entails.trans (td_ctx_rodata5 hctx) (roDataAtomLoaded_noRelocs rfl (by decide))
  have hbnd : ctx ⊢ ⌜(pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id).toNat + 23 ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_5Atom.id) .discarded lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes := by
    refine Entails.trans hro (Entails.trans (extract_pers (ptsTo_va_bound (by decide))) ?_)
    exact pure_sepConj_elim_left fun hva => pure_sepConj_intro_left (Nat.le_trans hva (by decide : Arm64.USER_VA_LIMIT ≤ 2 ^ 64)) Entails.rfl
  refine Reaches.mono_pre (Entails.trans hp (sepConj_mono_left R (extract_pers hbnd))) ?_
  rw [sepConj_assoc, sepConj_assoc]; exact Reaches.pure_left hk

set_option maxHeartbeats 400000 in
theorem try_decrypt_bad_mac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (rb0 rb : MachineRegs) (sretPtr spqrPtr : BitVec 64) (spqrCap : Nat)
    (msgTypeW32 : BitVec 32) (spqrState : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp)
    (RetPost : BitVec 64 → SepProp) (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : mallocPhysCost 23 ≤ pa) (hsa : mallocSlotsCost 23 ≤ sa) (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64) (hsp : rb.sp = rb0.sp - 0x5e0#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x91c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (spF + 0x10#64) 0x0c ∗
        ptsToU32 (spF + 0x1c#64) .full msgTypeW32 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ ptsToU64 (spF + 0x28#64) .full spqrPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗ ptsToUninit (spF + 0x140#64) 0x440 ∗
        OptVecBufOwn m.Block spqrPtr spqrCap spqrState ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven91c := hpl.no_veneers tryDecryptWithStateAtom.id 0x91c; have hven928 := hpl.no_veneers tryDecryptWithStateAtom.id 0x928
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64 } := by cases rb; dsimp only at hsp hx19 hx20 ⊢; rw [hsp, hx19, hx20]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed, OptVecBufOwn]
  sym_call (rust_no_alloc_shim_in_runtime_ctx hpl.runtime hrt); have hs1 := simdCsEq_call hsimd ‹CalleeSavedPreserved _ _›; sym_steps to 0x928
  have hmax23 : 23 ≤ MAX_MALLOC_REQ := by dsimp [MAX_MALLOC_REQ]; omega
  sym_call (rust_alloc_in_runtime_ctx m pa sa hpl.runtime hrt hm); have hs2 := simdCsEq_call (simdCsEq_upd hs1 rfl) ‹CalleeSavedPreserved _ _›
  rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 23#64)).toNat = 23 from rfl]; sym_branch hoom
  · simp only [beq_iff_eq] at hoom; simp only [hoom, ne_eq, not_true_eq_false, false_and]; exact reaches_contradict_false (by sep_cancel)
  · sym_bind_regs rbA; refine reaches_strip_alloc_pure (o := rbA.x0) (n := 23) (by sep_frame; exact Entails.rfl) fun hbuf_nz _ hbuf_bnd => ?_
    let bufPtr := rbA.x0; refine reaches_with_rodata5 hctx (by sep_frame; exact Entails.rfl) fun hro_va => ?_
    have hs_buf : ptsToUninit bufPtr 23 = (ptsToUninit bufPtr 16 ∗ ptsToUninit (bufPtr + 16#64) 7) := by
      rw [show (23 : Nat) = 16 + 7 from rfl, ptsToUninit_add (by decide), show bufPtr + BitVec.ofNat 64 16 = bufPtr + 16#64 from rfl]
    have hs_140 : ptsToUninit (spF + 0x140#64) 0x440 = (ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsToUninit (spF + 0x168#64) 16 ∗
        ptsToUninit (spF + 0x178#64) 8 ∗ ptsToUninit (spF + 0x180#64) 1 ∗ ptsToUninit (spF + 0x181#64) 15 ∗ ptsToUninit (spF + 0x190#64) 0x3f0) := by
      rw [show (0x440 : Nat) = 0x28 + (16 + (8 + (1 + (15 + 0x3f0)))) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hs_buf, Entails.of_eq hs_140]; dsimp only [bufPtr, rbA]; sym_steps to 0x954; refine reaches_drop_discarded (by sep_frame; exact Entails.rfl) ?_
    let q0Bs := leBytes128 (word128OfBytesLE (Carbon.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes 0 16) 0)
    have hq0_split : ptsTo bufPtr .full q0Bs = (ptsTo bufPtr .full (q0Bs.take 15) ∗ ptsTo (bufPtr + 15#64) .full (q0Bs.drop 15)) := by
      have hq16 : q0Bs.length = 16 := rfl
      have s := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := q0Bs.take 15) (bs2 := q0Bs.drop 15) (by simp [hq16])
      rwa [show (q0Bs.take 15).length = 15 by simp [hq16], show bufPtr + BitVec.ofNat 64 15 = bufPtr + 15#64 from rfl, List.take_append_drop] at s
    sep_rw [Entails.of_eq hq0_split]; r_fgt (bufPtr + 15#64) 1 (rfl)
    refine reaches_merge_uninit (bufPtr + 15#64) 1 7 (by decide) (by rw [show (bufPtr + 15#64) + BitVec.ofNat 64 1 = bufPtr + 16#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_
    dsimp only [ptsToU32, ptsToU64, bufPtr, rbA, Nat.reduceAdd]; sym_steps to 0x968
    let tail8 := leBytes64 (word64OfBytesLE (Carbon.Pure.readSlice lanon_f338034f43cf1bed19add95adef97012_5Atom.bytes 15 8) 0)
    let badBs := q0Bs.take 15 ++ tail8; have hbad23 : badBs.length = 23 := by simp [badBs, q0Bs, tail8]
    have hm_buf : (ptsTo bufPtr .full (q0Bs.take 15) ∗ ptsTo (bufPtr + 15#64) .full tail8) = ptsTo bufPtr .full badBs := by
      have s := ptsTo_append (addr := bufPtr) (dq := .full) (bs1 := q0Bs.take 15) (bs2 := tail8) (by simp [q0Bs, tail8])
      rw [show (q0Bs.take 15).length = 15 from rfl, show bufPtr + BitVec.ofNat 64 15 = bufPtr + 15#64 from rfl] at s; exact s.symm
    have hs_hdr : ptsTo (spF + 0x168#64) .full (leBytes64 23#64 ++ leBytes64 bufPtr) =
        (ptsTo (spF + 0x168#64) .full (leBytes64 23#64) ∗ ptsTo (spF + 0x170#64) .full (leBytes64 bufPtr)) := by
      have s := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := leBytes64 23#64) (bs2 := leBytes64 bufPtr) (by simp)
      rwa [show (leBytes64 23#64).length = 8 from rfl, show (spF + 0x168#64) + 8#64 = spF + 0x170#64 by bv_omega] at s
    refine reaches_apply_sub (Entails.of_eq hm_buf) (by sep_frame; exact Entails.rfl) ?_; sep_rw [Entails.of_eq hs_hdr]
    have hpack_vec : (ptsTo (spF + 0x168#64) .full (leBytes64 23#64) ∗ ptsTo (spF + 0x170#64) .full (leBytes64 bufPtr) ∗
          ptsTo (spF + 0x178#64) .full (leBytes64 23#64) ∗ ptsTo bufPtr .full badBs ∗ m.Block bufPtr 23) ⊢ RustVecU8Own m.Block (spF + 0x168#64) .full badBs := by
      have hp := pack_rustVecU8Own_full_exact (block := m.Block) (hdrPtr := spF + 0x168#64) (bufPtr := bufPtr) (bs := badBs)
        ⟨by bv_omega, Nat.le_refl _, by rw [hbad23]; decide, hbuf_nz, by rw [hbad23]; exact hbuf_bnd⟩ (by rw [hbad23]; decide)
      dsimp only [ptsToU64] at hp; rwa [hbad23, show (spF + 0x168#64) + 8#64 = spF + 0x170#64 by bv_omega, show (spF + 0x168#64) + 16#64 = spF + 0x178#64 by bv_omega] at hp
    refine reaches_apply_sub hpack_vec (by sep_frame; exact Entails.rfl) ?_
    refine pack_spe_byte_at m.Block (spF + 0x168#64) (spF + 0x180#64) (spF + 0x181#64) sretPtr
      ((BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 msgTypeW32) 0)).truncate 8) badBs (by bv_omega) (by bv_omega) hsret48 (by sep_frame; exact Entails.rfl) fun tail40 ht40 => ?_
    r_abs (spF + 0x10#64) (spF + 0x1c#64) 0x0c 4 (simp [leBytes32]); r_mrg (spF + 0x10#64) (spF + 0x20#64) 0x10 8
    have h19 : rbA.x19 = sretPtr := by dsimp [rbA]
    have h20 : rbA.x20 = spF + 0x140#64 := by dsimp [rbA]
    sym_branch hspqr0
    · have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hspqr0
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
        (finish_spqr_zero_at_304 m pops (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) hpl hctx hcode hrt hm rb0 rbE sretPtr
          (speTagBaseWord + 24#64) spqrPtr tail40 tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl h19 h20 rfl (simdCsEq_v8_15 hs2) herr_post)
    · have hc_ne : spqrCap ≠ 0 := fun h0 => by subst h0; simp at hspqr0
      simp only [hc_ne, ↓reduceIte]; sym_bind_regs rb96c
      exact Reaches.mono_pre (by dsimp only [ptsToU64, tryDecInnerNeed]; sep_frame)
        (try_decrypt_free_spqr_and_err m pops (pa - mallocPhysCost 23) (sa - mallocSlotsCost 23) hpl hctx hcode hrt hm rb0 rb96c sretPtr
          (speTagBaseWord + 24#64) spqrPtr spqrCap tail40 spqrState tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hc_ne
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl h19 h20 rfl (simdCsEq_v8_15 hs2) herr_post)

set_option maxHeartbeats 400000 in
theorem try_decrypt_aes_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (sretPtr spqrPtr : BitVec 64) (spqrCap : Nat) (msgTypeW32 : BitVec 32)
    (keyBytes ivBytes ct spqrState : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hpa : pops.callPhys ≤ pa) (hsa : pops.callSlots ≤ sa) (hdec : aesCbcDecrypt aes256Dec (bytesToKey keyBytes) (bytesToBlock ivBytes) ct = none)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pa' sa', pa - pops.callPhys ≤ pa' → sa - pops.callSlots ≤ sa' →
      ∀ pc', TryDecErrPost m pops rb0 sretPtr pa' sa' KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0xa24#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToUninit (spF + 0x10#64) 0x0c ∗
        ptsToU32 (spF + 0x1c#64) .full msgTypeW32 ∗ ptsToUninit (spF + 0x20#64) 8 ∗ ptsToU64 (spF + 0x28#64) .full spqrPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗ ptsToUninit (spF + 0x140#64) 0x290 ∗
        AesCbcDecResultOwn pl m.Block (spF + 0x3d0#64) keyBytes ivBytes ct ∗ ptsToUninit (spF + 0x3e8#64) 0x198 ∗
        OptVecBufOwn m.Block spqrPtr spqrCap spqrState ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hvena64 := hpl.no_veneers tryDecryptWithStateAtom.id 0xa64
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64 } := by cases rb; dsimp only at hsp hx19 hx20 ⊢; rw [hsp, hx19, hx20]
  rw [congrArg regsOwn hr]; dsimp only [AesCbcDecResultOwn, tryDecInnerNeed, OptVecBufOwn]; rw [hdec]; dsimp only [ptsToU64, ptsToU32]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps to 0xa28; sym_branch herr0
  · refine reaches_with_maxLogOff pext.maxLogOff (by sep_frame; exact Entails.rfl) fun hlog_va => ?_
    dsimp only [maxLogLevelFilterSym] at hlog_va ⊢
    have hs_140 : ptsToUninit (spF + 0x140#64) 0x290 = (ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsToUninit (spF + 0x168#64) 16 ∗
        ptsToUninit (spF + 0x178#64) 24 ∗ ptsToUninit (spF + 0x190#64) 0x240) := by
      rw [show (0x290 : Nat) = 0x28 + (16 + (24 + 0x240)) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hs_140]; sym_steps to 0xc98; refine reaches_drop_discarded (by sep_frame; exact Entails.rfl) ?_
    refine reaches_mat_uninit (spF + 0x178#64) 24 (by sep_frame; exact Entails.rfl) fun pad24 hp24 => ?_
    let sPtr := pl.atomAddr lanon_f338034f43cf1bed19add95adef97012_10Atom.id
    let tail40 := (leBytes64 sPtr ++ leBytes64 35#64) ++ pad24; have ht40 : tail40.length = 40 := by simp [tail40, hp24]
    have hm_168 : (ptsTo (spF + 0x168#64) .full (leBytes64 sPtr ++ leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 35#64))) ∗
          ptsTo (spF + 0x178#64) .full pad24) = ptsTo (spF + 0x168#64) .full tail40 := by
      have s := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := leBytes64 sPtr ++ leBytes64 35#64) (bs2 := pad24) (by simp [hp24])
      rw [show (leBytes64 sPtr ++ leBytes64 35#64).length = 16 from rfl, show (spF + 0x168#64) + 16#64 = spF + 0x178#64 by bv_omega] at s; exact s.symm
    refine reaches_apply_sub (Entails.of_eq hm_168) (by sep_frame; exact Entails.rfl) ?_
    have hwand := spe_copy_wand m.Block sretPtr 20 tail40 hsret48 rfl ht40
    r_abs (spF + 0x10#64) (spF + 0x1c#64) 0x0c 4 (simp [leBytes32]); r_mrg (spF + 0x10#64) (spF + 0x20#64) 0x10 8
    r_abs (spF + 0x190#64) (spF + 0x3d0#64) 0x240 8 (rfl); r_abs (spF + 0x190#64) (spF + 0x3d8#64) 0x248 8 (rfl)
    r_abs (spF + 0x190#64) (spF + 0x3e0#64) 0x250 8 (rfl); r_mrg (spF + 0x190#64) (spF + 0x3e8#64) 0x258 0x198; sym_branch hspqr_nz_br
    · have hc_ne : spqrCap ≠ 0 := fun h0 => by subst h0; simp at hspqr_nz_br
      simp only [hc_ne, ↓reduceIte]; sym_bind_regs rb96c
      refine Reaches.mono_pre ?_
        (try_decrypt_free_spqr_and_err m pops pa sa hpl hctx hcode hrt hm rb0 rb96c sretPtr (speTagBaseWord + 20#64)
          spqrPtr spqrCap tail40 spqrState tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hc_ne
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) (herr_post pa sa (by omega) (by omega)))
      dsimp only [ptsToU64, tryDecInnerNeed]; rw [← emp_sepConj (ptsToUninit sretPtr 48)]; exact sepConj_mono_right _ (by sep_rw [hwand]; sep_frame)
    · sym_steps to 0x304; have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspqr_nz_br)
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rbE
      refine Reaches.mono_pre ?_
        (finish_spqr_zero_at_304 m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr (speTagBaseWord + 20#64)
          spqrPtr tail40 tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl rfl rfl rfl (simdCsEq_upd hsimd rfl) (herr_post pa sa (by omega) (by omega)))
      dsimp only [tryDecInnerNeed]; rw [← emp_sepConj (ptsToUninit sretPtr 48)]; exact sepConj_mono_right _ (by sep_rw [hwand]; sep_frame)
  · refine reaches_aes_err_ro pext.aesDecBadLenErr pext.aesDecFailedErr ct fun errPtr errBs hp_eq herr_le64 herr_va => ?_
    rw [hp_eq] at herr0 ⊢; have herr_nz : errPtr ≠ 0#64 := fun h0 => by subst h0; simp at herr0
    have hs_140 : ptsToUninit (spF + 0x140#64) 0x290 = (ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsToUninit (spF + 0x168#64) 24 ∗ ptsToUninit (spF + 0x180#64) 1 ∗ ptsToUninit (spF + 0x181#64) 15 ∗ ptsToUninit (spF + 0x190#64) 16 ∗ ptsToUninit (spF + 0x1a0#64) 0x230) := by
      rw [show (0x290 : Nat) = 0x28 + (24 + (1 + (15 + (16 + 0x230)))) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    have hs_3e8 : ptsToUninit (spF + 0x3e8#64) 0x198 = (ptsToUninit (spF + 0x3e8#64) 0x18 ∗ ptsToUninit (spF + 0x400#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗ ptsToUninit (spF + 0x410#64) 0x170) := by
      rw [show (0x198 : Nat) = 0x18 + (8 + (8 + 0x170)) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
    sep_rw [Entails.of_eq hs_140, Entails.of_eq hs_3e8]; sym_steps to 0xa64
    rw [show spF + 0x408#64 = (spF + 0x400#64) + 8#64 by bv_omega]; sep_rw [Entails.of_eq (ptsToU64_pair_eq (spF + 0x400#64) errPtr (BitVec.ofNat 64 errBs.length))]
    have _ : ctx ∗ ptsTo errPtr .discarded errBs ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl := Entails.trans (Carbon.sepConj_elim_left _ _) hcode
    have _ : ctx ∗ ptsTo errPtr .discarded errBs ⊢ ctx := Carbon.sepConj_elim_left _ _
    have ⟨h190_al, h190_bnd, h400_al, h400_bnd, h168_al, h168_bnd⟩ : (spF + 0x190#64).toNat % 8 = 0 ∧ (spF + 0x190#64).toNat + 16 ≤ 2 ^ 64 ∧ (spF + 0x400#64).toNat % 8 = 0 ∧ (spF + 0x400#64).toNat + 16 ≤ 2 ^ 64 ∧ (spF + 0x168#64).toNat % 8 = 0 ∧ (spF + 0x168#64).toNat + 24 ≤ 2 ^ 64 := ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
    sym_call (pext.alloc_format_inner_str_ok (pl.atomAddr str1_1_off89AtomId) (spF + 0x190#64) (spF + 0x400#64) errPtr (pl.atomAddr rNvXs1i_NtCs2kXltWtc1W_4core3fmtReNtB6_7Display3fmtCsluRIhIFoUaA_23libsignal_cli_handshakeAtom.id) (spF + 0x168#64) .full .discarded errBs pa sa rfl)
    have hs_fmt := simdCsEq_call (simdCsEq_upd hsimd rfl) ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨fmtBytes, pa1, sa1, hpa1, hsa1⟩; sym_steps to 0xa74
    refine reaches_drop_discarded (a := errPtr) (bs := errBs) (by sep_frame; exact Entails.rfl) ?_
    refine pack_spe_byte_at m.Block (spF + 0x168#64) (spF + 0x180#64) (spF + 0x181#64) sretPtr ((BitVec.zeroExtend 64 (word32OfBytesLE (leBytes32 msgTypeW32) 0)).truncate 8) fmtBytes (by bv_omega) (by bv_omega) hsret48 (by sep_frame; exact Entails.rfl) fun tail40 ht40 => ?_
    r_abs (spF + 0x10#64) (spF + 0x1c#64) 0x0c 4 (simp [leBytes32]); r_mrg (spF + 0x10#64) (spF + 0x20#64) 0x10 8
    r_fgt (spF + 0x190#64) 16 (rfl); r_mrg (spF + 0x190#64) (spF + 0x1a0#64) 16 0x230
    r_abs (spF + 0x190#64) (spF + 0x3d0#64) 0x240 8 (rfl); r_abs (spF + 0x190#64) (spF + 0x3d8#64) 0x248 8 (rfl)
    r_abs (spF + 0x190#64) (spF + 0x3e0#64) 0x250 8 (rfl); r_mrg (spF + 0x190#64) (spF + 0x3e8#64) 0x258 0x18
    r_abs (spF + 0x190#64) (spF + 0x400#64) 0x270 16 (rfl)
    r_mrg (spF + 0x190#64) (spF + 0x410#64) 0x280 0x170; sym_branch hspqr_nz_br
    · have hc_ne : spqrCap ≠ 0 := fun h0 => by subst h0; simp at hspqr_nz_br
      simp only [hc_ne, ↓reduceIte]; sym_bind_regs rb96c
      exact Reaches.mono_pre (by dsimp only [ptsToU64, tryDecInnerNeed]; sep_frame)
        (try_decrypt_free_spqr_and_err m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rb96c sretPtr (speTagBaseWord + 24#64)
          spqrPtr spqrCap tail40 spqrState tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hc_ne
          hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl rfl (by dsimp [rb96c]) (by dsimp [rb96c]) rfl (simdCsEq_upd hs_fmt rfl) (herr_post pa1 sa1 hpa1 hsa1))
    · sym_steps to 0x304; have hc0 : spqrCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp (by simpa using hspqr_nz_br)
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rbE
      exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
        (finish_spqr_zero_at_304 m pops pa1 sa1 hpl hctx hcode hrt hm rb0 rbE sretPtr (speTagBaseWord + 24#64)
          spqrPtr tail40 tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl (by dsimp [rbE]) (by dsimp [rbE]) rfl (simdCsEq_upd hs_fmt rfl) (herr_post pa1 sa1 hpa1 hsa1))

private theorem expose_box_slice (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    RustBoxSliceOwn block hdrPtr dq bs ⊢
      ∃ₛ ctPtr : BitVec 64, ⌜bs.length < 2 ^ 63 ∧ ctPtr ≠ 0#64 ∧ ctPtr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo hdrPtr dq (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo ctPtr dq bs ∗
        ((ptsTo hdrPtr dq (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) ∗ ptsTo ctPtr dq bs) -∗ RustBoxSliceOwn block hdrPtr dq bs) := by
  dsimp only [RustBoxSliceOwn]; refine sepExists_elim fun ctPtr => pure_sepConj_elim_left fun ⟨h16, h63, hnz, hbnd⟩ => ?_
  have hs16 : (ptsToU64 hdrPtr dq ctPtr ∗ ptsToU64 (hdrPtr + 8#64) dq (BitVec.ofNat 64 bs.length)) =
      ptsTo hdrPtr dq (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 bs.length)) := by
    have s := (ptsTo_append (addr := hdrPtr) (dq := dq) (bs1 := leBytes64 ctPtr) (bs2 := leBytes64 (BitVec.ofNat 64 bs.length)) (by simp)).symm
    rwa [show (leBytes64 ctPtr).length = 8 from rfl] at s
  have hct0 : (if bs.length = 0 then emp else ptsTo ctPtr dq bs ∗ (if dq = .full then block ctPtr bs.length else emp)) =
      (ptsTo ctPtr dq bs ∗ (if bs.length = 0 then emp else if dq = .full then block ctPtr bs.length else emp)) := by
    by_cases h0 : bs.length = 0
    · rw [List.length_eq_zero_iff.mp h0]; simp [ptsTo_nil]
    · simp [h0]
  refine Entails.trans ?_ (sepExists_intro _ ctPtr); rw [pure_eq_emp ⟨h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_rw [Entails.of_eq hs16]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  refine Entails.trans ?_ (sepExists_intro _ ctPtr); rw [pure_eq_emp ⟨h16, h63, hnz, hbnd⟩, emp_sepConj, hct0]; sep_rw [Entails.of_eq hs16.symm]; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
private theorem try_decrypt_aes_from_68c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (pa1 sa1 : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (sretPtr statePtr smPtr mkgPtr spqrPtr : BitVec 64) (spqrCap : Nat) (msgTypeW32 : BitVec 32) (dqSm : Dfrac)
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (mks : MessageKeys) (spqrOut : Recv)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8))) (RestFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hpa1 : pops.callPhys + mallocPhysCost sm.ciphertext.length ≤ pa1) (hsa1 : pops.callSlots + mallocSlotsCost sm.ciphertext.length ≤ sa1)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb.x21 = statePtr) (hx22 : rb.x22 = smPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x3d0#64) (hx24 : rb.x24 = BitVec.ofNat 64 spqrOut.state.length)
    (hx27 : rb.x27 = (rb0.sp - 0x5e0#64) + 0x38#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none →
      ∀ pa' sa', pa1 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' → sa1 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
        ∀ pc', TryDecErrPost m pops rb0 sretPtr pa' sa'
          (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ AesHwStorageInv pl ∗ RestFrame) pc' ⊢ RetPost pc')
    (hok_post : ∀ pt pa' sa', aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt →
        pa1 - (pops.callPhys + mallocPhysCost sm.ciphertext.length) ≤ pa' → sa1 - (pops.callSlots + mallocSlotsCost sm.ciphertext.length) ≤ sa' →
        let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
        let sd'' := { applyTrProto tr' (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }
        ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SessionStructureOwn m.Block statePtr .full sd'' ∗
            m.Heap pa' sa' ∗ (SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ AesHwStorageInv pl ∗ RestFrame))) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x68c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 (BitVec.ofNat 64 spqrCap)) ∗
        ptsTo (spF + 0x10#64) .full (leBytes64 mkgPtr) ∗ ptsToUninit (spF + 0x18#64) 4 ∗ ptsToU32 (spF + 0x1c#64) .full msgTypeW32 ∗
        ptsToUninit (spF + 0x20#64) 8 ∗ ptsTo (spF + 0x28#64) .full (leBytes64 spqrPtr) ∗ ptsToUninit (spF + 0x30#64) 8 ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x3c0 ∗ ptsTo (spF + 0x500#64) .full (keyToBytes32 mks.cipherKey) ∗
        ptsTo (spF + 0x520#64) .full (keyToBytes32 mks.macKey) ∗ ptsTo (spF + 0x540#64) .full (blockToBytesLE mks.iv) ∗
        ptsToU32 (spF + 0x550#64) .full mks.counter ∗ ptsToUninit (spF + 0x554#64) 0x2c ∗ OptVecBufOwn m.Block spqrPtr spqrCap spqrOut.state ∗
        SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        AesHwStorageInv pl ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa1 sa1 ∗ RestFrame) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have hven6a8 := hpl.no_veneers tryDecryptWithStateAtom.id 0x6a8
  have hr : rb = { rb with sp := spF, x29 := spF + 0x580#64, x19 := sretPtr, x20 := spF + 0x140#64, x21 := statePtr, x22 := smPtr,
                           x23 := spF + 0x3d0#64, x24 := BitVec.ofNat 64 spqrOut.state.length, x27 := spF + 0x38#64 } := by
    cases rb; dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx27 ⊢; rw [hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx27]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed, ptsToU32]
  have hpack_tr2 : (RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
      IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey) ⊢
      TripleRatchetOwn m.Block (spF + 0x38#64) .full { tr with ratchet := rs2 } := by
    dsimp only [TripleRatchetOwn]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  have hs_aes_stk : ptsToUninit (spF + 0x140#64) 0x3c0 = (ptsToUninit (spF + 0x140#64) 0x290 ∗ ptsToUninit (spF + 0x3d0#64) 24 ∗ ptsToUninit (spF + 0x3e8#64) 0x118) := by
    rw [show (0x3c0 : Nat) = 0x290 + (24 + 0x118) from rfl]; (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_aes_stk]; dsimp only [SignalMessageOwn]; sym_open_inv as ⟨smPad7, hsm120, hsmPad7⟩
  refine reaches_apply_sub (expose_box_slice m.Block (smPtr + 0x18#64) dqSm sm.ciphertext) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨ctPtr, hct_lt63, hct_nz, hct_bnd⟩
  refine reaches_ct_va_lt_pow64 (ctPtr := ctPtr) (dq := dqSm) (ct := sm.ciphertext) (by sep_frame; exact Entails.rfl) fun hct_pow64 => ?_
  sym_steps to 0x6a8; rw [show (spF + 0x580#64) - 128#64 = spF + 0x500#64 by bv_omega, show (spF + 0x500#64) + 64#64 = spF + 0x540#64 by bv_omega]
  have haes_stk : 4016 + Nat.max 256 (Nat.max m.mallocStackNeed (Nat.max m.freeStackNeed pops.callStack)) ≤
      4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed := by simp only [Nat.max_eq_max]; omega
  have hk_len : (keyToBytes32 mks.cipherKey).length = 32 := by simp [keyToBytes32]
  have hiv_len : (blockToBytesLE mks.iv).length = 16 := by simp [blockToBytesLE]
  sym_call (pext.aes256_cbc_decrypt_ok (spF + 0x3d0#64) ctPtr (spF + 0x500#64) (spF + 0x540#64) dqSm .full .full sm.ciphertext (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) pa1 sa1)
  have hs_aes := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  have hclose_ct : (ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗ ptsTo ctPtr dqSm sm.ciphertext ∗
      ((ptsTo (smPtr + 0x18#64) dqSm (leBytes64 ctPtr ++ leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗ ptsTo ctPtr dqSm sm.ciphertext) -∗
        RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext)) ⊢ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext := by
    have hc : ∀ (A B W : SepProp), (A ∗ B ∗ W) = (W ∗ (A ∗ B)) := by intros; sep_perm
    rw [hc]; exact sepImp_mp _ _
  refine reaches_apply_sub hclose_ct (by sep_frame; exact Entails.rfl) ?_
  have hrepack_sm : (RustVecU8Own m.Block smPtr dqSm sm.pqRatchet ∗ RustBoxSliceOwn m.Block (smPtr + 0x18#64) dqSm sm.ciphertext ∗
      RustBoxSliceOwn m.Block (smPtr + 0x28#64) dqSm sm.serialized ∗ PublicKeyAt (smPtr + 0x38#64) dqSm sm.senderRatchetKey ∗
      OptBoxSliceOwn m.Block (smPtr + 0x58#64) dqSm smAddrs ∗ ptsToU32 (smPtr + 0x68#64) dqSm sm.counter ∗
      ptsToU32 (smPtr + 0x6c#64) dqSm sm.previousCounter ∗ ptsToU8 (smPtr + 0x70#64) dqSm sm.messageVersion ∗
      ptsTo (smPtr + 0x71#64) dqSm smPad7) ⊢ SignalMessageOwn m.Block smPtr dqSm sm smAddrs := by
    dsimp only [SignalMessageOwn]; refine Entails.trans ?_ (sepExists_intro _ smPad7); rw [pure_eq_emp ⟨hsm120, hsmPad7⟩, emp_sepConj]; exact Entails.rfl
  refine reaches_apply_sub hrepack_sm (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x3e8#64) (spF + 0x500#64) 0x118 32 (exact hk_len); r_abs (spF + 0x3e8#64) (spF + 0x520#64) 0x138 32 (simp [keyToBytes32])
  r_abs (spF + 0x3e8#64) (spF + 0x540#64) 0x158 16 (exact hiv_len); r_abs (spF + 0x3e8#64) (spF + 0x550#64) 0x168 4 (simp [leBytes32]); r_mrg (spF + 0x3e8#64) (spF + 0x554#64) 0x16c 0x2c
  cases hdec : aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext with
  | none =>
    dsimp only [AesCbcDecResultOwn]; rw [hdec]; dsimp only [ptsToU64]; sym_steps to 0x6b4; sym_branch
    r_fgt (spF + 0x10#64) 8 (rfl); r_mrg (spF + 0x10#64) (spF + 0x18#64) 8 4; refine reaches_apply_sub hpack_tr2 (by sep_frame; exact Entails.rfl) ?_
    have hfold_aes : (let p := if sm.ciphertext.length = 0 ∨ sm.ciphertext.length % 16 ≠ 0
        then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64) else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)
      ptsTo (spF + 0x3d0#64) .full (leBytes64 0xffffffffffffffff#64) ∗ ptsTo ((spF + 0x3d0#64) + 8#64) .full (leBytes64 p.1) ∗
        ptsTo ((spF + 0x3d0#64) + 16#64) .full (leBytes64 p.2)) ⊢ AesCbcDecResultOwn pl m.Block (spF + 0x3d0#64) (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) sm.ciphertext := by
      dsimp only [AesCbcDecResultOwn, ptsToU64]; rw [hdec]; dsimp only; exact Entails.rfl
    refine reaches_apply_sub hfold_aes (by dsimp only; sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbAesE
    exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32, tryDecInnerNeed]; sep_frame)
      (try_decrypt_aes_err m F K pops pa2 sa2 hpl hctx hcode hrt hm pext rb0 rbAesE sretPtr spqrPtr spqrCap msgTypeW32
        (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) sm.ciphertext spqrOut.state { tr with ratchet := rs2 }
        (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ AesHwStorageInv pl ∗ RestFrame) _
        hsp_bound hsp_al hsp_top hsret48 (by omega) (by omega) hdec hspqr_le hspqr_63 hspqr_nz hspqr_bnd
        rfl (by dsimp [rbAesE]) (by dsimp [rbAesE]) (simdCsEq_upd hs_aes rfl) (fun pa' sa' hpa' hsa' => herr_post hdec pa' sa' (by omega) (by omega)))
  | some pt =>
    dsimp only [AesCbcDecResultOwn]; rw [hdec]; dsimp only; sym_open_inv as ⟨outPtr, hout_nz, hpt_lt⟩; dsimp only [ptsToU64]; sym_steps to 0x6b4; sym_branch hbr_aes
    · rw [ofNat64_add_one_ne_zero hct_lt63] at hbr_aes; cases hbr_aes
    · r_fgt (spF + 0x10#64) 8 (rfl); r_mrg (spF + 0x10#64) (spF + 0x18#64) 8 4
      r_fgt (spF + 0x1c#64) 4 (simp [leBytes32]); r_mrg (spF + 0x10#64) (spF + 0x1c#64) 12 4; r_mrg (spF + 0x10#64) (spF + 0x20#64) 16 8
      have hfold_aes_ok : (ptsTo (spF + 0x3d0#64) .full (leBytes64 (BitVec.ofNat 64 sm.ciphertext.length)) ∗ ptsTo ((spF + 0x3d0#64) + 8#64) .full (leBytes64 outPtr) ∗
          ptsTo ((spF + 0x3d0#64) + 16#64) .full (leBytes64 (BitVec.ofNat 64 pt.length)) ∗ m.Block outPtr sm.ciphertext.length ∗ ptsTo outPtr .full pt ∗
          ptsToUninit (outPtr + BitVec.ofNat 64 pt.length) (sm.ciphertext.length - pt.length)) ⊢
          AesCbcDecResultOwn pl m.Block (spF + 0x3d0#64) (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) sm.ciphertext := by
        dsimp only [AesCbcDecResultOwn, ptsToU64]; rw [hdec]; dsimp only
        refine Entails.trans ?_ (sepExists_intro _ outPtr); rw [pure_eq_emp ⟨hout_nz, hpt_lt⟩, emp_sepConj]; exact Entails.rfl
      refine reaches_apply_sub hfold_aes_ok (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rb6b8
      exact Reaches.mono_pre (by dsimp only [ptsToU64, OptVecBufOwn, tryDecInnerNeed]; sep_frame)
        (try_decrypt_commit_ok m F K pops pa2 sa2 hpl hctx hcode hrt hm pext rb0 rb6b8 sretPtr statePtr spqrPtr spqrCap rs2 tr.pqrState
          spqrOut.state tr.localIdentityKey tr.remoteIdentityKey (pops.trSessionAfter sd) (keyToBytes32 mks.cipherKey) (blockToBytesLE mks.iv) sm.ciphertext pt
          (SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ AesHwStorageInv pl ∗ RestFrame) _
          hsp_bound hsp_al hsp_top hsret48 (by omega) (by omega) hct_lt63 hdec hspqr_le hspqr_63 hspqr_nz hspqr_bnd
          rfl (by dsimp [rb6b8]) (by dsimp [rb6b8]) (by dsimp [rb6b8]) (by dsimp [rb6b8]) (by dsimp [rb6b8])
          (simdCsEq_upd hs_aes rfl) (fun pa' sa' hpa' hsa' => hok_post pt pa' sa' hdec (by omega) (by omega)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
theorem try_decrypt_stage4_post_spqr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx abortPre : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (rb0 rb : MachineRegs) (sretPtr statePtr senderPtr receiverPtr smPtr mkgPtr spqrPtr : BitVec 64)
    (mkgCap spqrCap : Nat) (pad4W msgTypeW32 : BitVec 32) (dqS dqR dqSm : Dfrac) (tail52 : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (rs2 : RatchetState) (mkg : MessageKeyGenerator) (spqrOut : Recv) (salt : Salt)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (sNm : List (BitVec 8)) (sDv : BitVec 32) (rNm : List (BitVec 8)) (rDv : BitVec 32) (RestFrame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (hsend_nz : senderPtr ≠ 0#64) (ht52 : tail52.length = 52)
    (hmkg_le : mkg.seed.length ≤ mkgCap) (hmkg_63 : mkgCap < 2 ^ 63) (hmkg_nz : mkgPtr ≠ 0#64) (hmkg_bnd : mkgPtr.toNat + mkgCap ≤ 2 ^ 64)
    (hmkg_seed : mkg.seed.length < 2 ^ 61) (hsalt : recvKeyToSalt? spqrOut.key = some salt)
    (hser_some : (serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv).isSome = true) (hct_max : sm.ciphertext.length ≤ MAX_MALLOC_REQ)
    (hsm_ser_lo : 8 ≤ sm.serialized.length) (hsm_ser_hi : sm.serialized.length < 2 ^ 58) (hsm_addrs : smAddrs = sm.addresses)
    (hpa_need : mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length + 2 * pops.callPhys ≤ pa)
    (hsa_need : mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length + 2 * pops.callSlots ≤ sa)
    (hspqr_le : spqrOut.state.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63) (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx29 : rb.x29 = (rb0.sp - 0x5e0#64) + 0x580#64) (hx8 : rb.x8 = BitVec.ofNat 64 spqrCap)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx21 : rb.x21 = statePtr) (hx22 : rb.x22 = smPtr)
    (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64) (hx24 : rb.x24.truncate 32 = 1#32) (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hx26 : rb.x26.truncate 32 = pad4W) (hx27 : rb.x27 = (rb0.sp - 0x5e0#64) + 0x38#64) (hx28 : rb.x28 = (rb0.sp - 0x5e0#64) + 0x500#64) (hsimd : SimdCsEq rb0 rb)
    (herr_post : let mks := evalMkgGenerateKeys F (.seed mkg) salt; let serAddrs := serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv
      (sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = false ∨
        (sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true ∧
          aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = none)) →
      ∀ pa' sa', pa - (mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length + 2 * pops.callPhys) ≤ pa' →
        sa - (mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length + 2 * pops.callSlots) ≤ sa' →
        ∀ pc', TryDecErrPost m pops rb0 sretPtr pa' sa'
          (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
            ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ RestFrame ∗ AesHwStorageInv pl) pc' ⊢ RetPost pc')
    (hok_post : let mks := evalMkgGenerateKeys F (.seed mkg) salt; let serAddrs := serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv
      ∀ pt pa' sa', sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = true →
        aesCbcDecrypt aes256Dec (bytesToKey (keyToBytes32 mks.cipherKey)) (bytesToBlock (blockToBytesLE mks.iv)) sm.ciphertext = some pt →
        pa - (mallocPhysCost 23 + mallocPhysCost sm.ciphertext.length + 2 * pops.callPhys) ≤ pa' →
        sa - (mallocSlotsCost 23 + mallocSlotsCost sm.ciphertext.length + 2 * pops.callSlots) ≤ sa' →
        let tr' : TripleRatchet (List (BitVec 8)) := { tr with ratchet := rs2, pqrState := spqrOut.state }
        let sd'' := { applyTrProto tr' (pops.trSessionAfter sd) with pendingPreKey := none, pendingKyberPreKey := none }
        ∀ pc', (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
          (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SessionStructureOwn m.Block statePtr .full sd'' ∗
            m.Heap pa' sa' ∗ (ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗ ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗
              SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ AesHwStorageInv pl ∗ RestFrame))) ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    let raw64 := (leBytes64 (BitVec.ofNat 64 mkg.seed.length) ++ leBytes32 mkg.counter) ++ tail52
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x5f0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x10 ∗ ptsToU64 (spF + 0x10#64) .full mkgPtr ∗ ptsToUninit (spF + 0x18#64) 4 ∗
        ptsToU32 (spF + 0x1c#64) .full msgTypeW32 ∗ ptsToU64 (spF + 0x20#64) .full receiverPtr ∗
        ptsToU64 (spF + 0x28#64) .full (BitVec.ofNat 64 mkgCap) ∗ ptsToU64 (spF + 0x30#64) .full senderPtr ∗
        RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey ∗
        ptsToUninit (spF + 0x140#64) 0x310 ∗ ptsTo (spF + 0x450#64) .full (raw64.take 16) ∗
        ptsTo (spF + 0x460#64) .full ((raw64.drop 16).take 16) ∗ ptsTo (spF + 0x470#64) .full ((raw64.drop 32).take 16) ∗
        ptsTo (spF + 0x480#64) .full (raw64.drop 48) ∗ ptsToUninit (spF + 0x490#64) 0x70 ∗
        ptsToU64 (spF + 0x500#64) .full (BitVec.ofNat 64 spqrCap) ∗ ptsToU64 (spF + 0x508#64) .full spqrPtr ∗
        ptsToU64 (spF + 0x510#64) .full (BitVec.ofNat 64 spqrOut.state.length) ∗ OptVecU8Own m.Block (spF + 0x518#64) .full spqrOut.key ∗
        ptsToUninit (spF + 0x530#64) 0x50 ∗ OptVecBufOwn m.Block mkgPtr mkgCap mkg.seed ∗ OptVecBufOwn m.Block spqrPtr spqrCap spqrOut.state ∗
        SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
        ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        AesHwStorageInv pl ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ RestFrame) RetPost := by
  intro spF raw64; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have h64 : raw64.length = 64 := by simp [raw64, ht52]
  have hq0 : (raw64.take 16).length = 16 := by simp [h64]
  have hq1 : ((raw64.drop 16).take 16).length = 16 := by simp [h64]
  have hq2 : ((raw64.drop 32).take 16).length = 16 := by simp [h64]
  have hq3 : (raw64.drop 48).length = 16 := by simp [h64]
  have hven64c := hpl.no_veneers tryDecryptWithStateAtom.id 0x64c; have hven670 := hpl.no_veneers tryDecryptWithStateAtom.id 0x670
  have hr : rb = { rb with sp := spF, x29 := spF + 0x580#64, x8 := BitVec.ofNat 64 spqrCap, x19 := sretPtr, x20 := spF + 0x140#64,
                           x21 := statePtr, x22 := smPtr, x23 := spF + 0x500#64, x25 := spF + 0x190#64, x27 := spF + 0x38#64, x28 := spF + 0x500#64 } := by
    cases rb; dsimp only at hsp hx29 hx8 hx19 hx20 hx21 hx22 hx23 hx25 hx27 hx28 ⊢; rw [hsp, hx29, hx8, hx19, hx20, hx21, hx22, hx23, hx25, hx27, hx28]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed]
  refine reaches_apply_sub (unpack_optVecU8_16_8 m.Block spF spqrOut.key hsp_top) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨pqRaw16, pqW2, hpq16⟩
  have hs_sp0 : ptsToUninit spF 0x10 = (ptsToUninit spF 8 ∗ ptsToUninit (spF + 8#64) 8) := by rw [show (0x10 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
  have hs_140 : ptsToUninit (spF + 0x140#64) 0x310 = (ptsToUninit (spF + 0x140#64) 0x50 ∗ ptsToUninit (spF + 0x190#64) 4 ∗
      ptsToUninit (spF + 0x194#64) 4 ∗ ptsToUninit (spF + 0x198#64) 16 ∗ ptsToUninit (spF + 0x1a8#64) 16 ∗ ptsToUninit (spF + 0x1b8#64) 16 ∗
      ptsToUninit (spF + 0x1c8#64) 16 ∗ ptsToUninit (spF + 0x1d8#64) 16 ∗ ptsToUninit (spF + 0x1e8#64) 0x178 ∗ ptsToUninit (spF + 0x360#64) 16 ∗
      ptsToUninit (spF + 0x370#64) 8 ∗ ptsToUninit (spF + 0x378#64) 0xd8) := by
    rw [show (0x310 : Nat) = 0x50 + (4 + (4 + (16 + (16 + (16 + (16 + (16 + (0x178 + (16 + (8 + 0xd8)))))))))) from rfl]
    (repeat rw [ptsToUninit_add (by decide)]); simp only [BitVec.add_assoc]; rfl
  have hs_508 : (ptsToU64 (spF + 0x508#64) .full spqrPtr ∗ ptsToU64 (spF + 0x510#64) .full (BitVec.ofNat 64 spqrOut.state.length)) =
      ptsTo (spF + 0x508#64) .full (leBytes64 spqrPtr ++ leBytes64 (BitVec.ofNat 64 spqrOut.state.length)) := by
    simpa [BitVec.add_assoc] using ptsToU64_pair_eq (spF + 0x508#64) spqrPtr (BitVec.ofNat 64 spqrOut.state.length)
  have hs_450 : (ptsTo (spF + 0x450#64) .full (raw64.take 16) ∗ ptsTo (spF + 0x460#64) .full ((raw64.drop 16).take 16)) =
      ptsTo (spF + 0x450#64) .full (raw64.take 16 ++ (raw64.drop 16).take 16) := by
    have s := (ptsTo_append (addr := spF + 0x450#64) (dq := .full) (bs1 := raw64.take 16) (bs2 := (raw64.drop 16).take 16) (by simp [hq0, hq1])).symm
    rwa [hq0, show (spF + 0x450#64) + 16#64 = spF + 0x460#64 by bv_omega] at s
  have hs_470 : (ptsTo (spF + 0x470#64) .full ((raw64.drop 32).take 16) ∗ ptsTo (spF + 0x480#64) .full (raw64.drop 48)) =
      ptsTo (spF + 0x470#64) .full ((raw64.drop 32).take 16 ++ raw64.drop 48) := by
    have s := (ptsTo_append (addr := spF + 0x470#64) (dq := .full) (bs1 := (raw64.drop 32).take 16) (bs2 := raw64.drop 48) (by simp [hq2, hq3])).symm
    rwa [hq2, show (spF + 0x470#64) + 16#64 = spF + 0x480#64 by bv_omega] at s
  sep_rw [Entails.of_eq hs_sp0, Entails.of_eq hs_140, Entails.of_eq hs_508, Entails.of_eq hs_450, Entails.of_eq hs_470]
  dsimp only [ptsToU64]; sym_steps to 0x64c
  rw [leBytes128_eq16 hpq16, leBytes128_pair_0 hq0 hq1, leBytes128_pair_16 hq0 hq1, leBytes128_pair_0 hq2 hq3, leBytes128_pair_16 hq2 hq3, hx24, hx26]
  have hpack_mkg : (ptsTo (spF + 0x190#64) .full (leBytes32 1#32) ∗ ptsTo (spF + 0x194#64) .full (leBytes32 pad4W) ∗
      ptsTo (spF + 0x198#64) .full (leBytes64 (BitVec.ofNat 64 mkgCap) ++ leBytes64 mkgPtr) ∗ ptsTo (spF + 0x1a8#64) .full (raw64.take 16) ∗
      ptsTo (spF + 0x1b8#64) .full ((raw64.drop 16).take 16) ∗ ptsTo (spF + 0x1c8#64) .full ((raw64.drop 32).take 16) ∗
      ptsTo (spF + 0x1d8#64) .full (raw64.drop 48) ∗ OptVecBufOwn m.Block mkgPtr mkgCap mkg.seed) ⊢ MessageKeyGenValOwn m.Block (spF + 0x190#64) .full (.seed mkg) := by
    have h4 := (split_64_4x16 (spF + 0x1a8#64) h64).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at h4
    have hhdr := (ptsToU64_pair_eq (spF + 0x198#64) (BitVec.ofNat 64 mkgCap) mkgPtr).symm; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hhdr
    sep_rw [Entails.of_eq h4, Entails.of_eq (mkg_tail64_eq spF mkg.seed.length mkg.counter ht52).symm, Entails.of_eq hhdr]
    dsimp only [MessageKeyGenValOwn, RustVecU8Own, OptVecBufOwn, ptsToU32, ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes32 pad4W)); refine Entails.trans ?_ (sepExists_intro _ tail52)
    rw [pure_eq_emp ⟨by bv_omega, by bv_omega, rfl, ht52⟩, emp_sepConj]
    simp only [Carbon.sepExists_sepConj_left, Carbon.sepExists_sepConj_right, BitVec.add_assoc, BitVec.reduceAdd]
    refine Entails.trans ?_ (sepExists_intro _ mkgCap); refine Entails.trans ?_ (sepExists_intro _ mkgPtr)
    rw [pure_eq_emp ⟨by bv_omega, hmkg_le, hmkg_63, hmkg_nz, hmkg_bnd⟩]; simp only [emp_sepConj, ↓reduceIte]; sep_perm
  have hpack_pq : (ptsTo (spF + 0x360#64) .full pqRaw16 ∗ ptsTo (spF + 0x370#64) .full (leBytes64 pqW2) ∗
      ((ptsTo (spF + 0x360#64) .full pqRaw16 ∗ ptsToU64 (spF + 0x370#64) .full pqW2) -∗ OptVecU8Own m.Block (spF + 0x360#64) .full spqrOut.key)) ⊢
      OptVecU8Own m.Block (spF + 0x360#64) .full spqrOut.key := by
    dsimp only [ptsToU64]; have hc : ∀ (A B W : SepProp), (A ∗ B ∗ W) = (W ∗ (A ∗ B)) := by intros; sep_perm
    rw [hc]; exact sepImp_mp _ _
  refine reaches_apply_sub hpack_mkg (by sep_frame; exact Entails.rfl) ?_; refine reaches_apply_sub hpack_pq (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x378#64) (spF + 0x450#64) 0xd8 32 (simp [hq0, hq1]); r_abs (spF + 0x378#64) (spF + 0x470#64) 0xf8 32 (simp [hq2, hq3])
  r_mrg (spF + 0x378#64) (spF + 0x490#64) 0x118 0x70; r_fgt (spF + 0x500#64) 8 (rfl); r_abs (spF + 0x500#64) (spF + 0x508#64) 8 16 (rfl)
  r_abs (spF + 0x500#64) (spF + 0x518#64) 24 16 (exact hpq16); r_abs (spF + 0x500#64) (spF + 0x528#64) 40 8 (rfl); r_mrg (spF + 0x500#64) (spF + 0x530#64) 48 0x50
  have hs_500 : ptsToUninit (spF + 0x500#64) 0x80 = (ptsToUninit (spF + 0x500#64) 0x54 ∗ ptsToUninit (spF + 0x554#64) 0x2c) := by
    rw [show (0x80 : Nat) = 0x54 + 0x2c from rfl, ptsToUninit_add (by decide), show (spF + 0x500#64) + 0x54#64 = spF + 0x554#64 by bv_omega]
  sep_rw [Entails.of_eq hs_500]; rw [show (spF + 0x580#64) - 128#64 = spF + 0x500#64 by bv_omega]
  have h190_al : (spF + 0x190#64).toNat % 8 = 0 ∧ (spF + 0x190#64).toNat + 0x58 ≤ 2 ^ 64 ∧
      (spF + 0x360#64).toNat % 8 = 0 ∧ (spF + 0x360#64).toNat + 24 ≤ 2 ^ 64 ∧ (spF + 0x500#64).toNat + 0x54 ≤ 2 ^ 64 :=
    ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩
  rcases h190_al with ⟨h190_al, h190_bnd, h360_al, h360_bnd, h500_bnd⟩
  have hmkg_k : ∀ mk, MessageKeyGenVal.seed mkg = .keys mk → spqrOut.key = none := fun _ h => nomatch h
  have hmkg_s : ∀ g, MessageKeyGenVal.seed mkg = .seed g → g.seed.length < 2 ^ 61 := by intro g hg; injection hg with hg'; subst hg'; exact hmkg_seed
  sym_call (pext.mkg_generate_keys_ok (spF + 0x190#64) (spF + 0x360#64) (spF + 0x500#64) (.seed mkg) spqrOut.key salt pa sa)
  have hs_gk := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›; sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
  let mks := evalMkgGenerateKeys F (.seed mkg) salt; dsimp only [MessageKeysAt]; sym_open_inv as ⟨_⟩; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs_190 : ptsToUninit (spF + 0x190#64) 0x58 = (ptsToUninit (spF + 0x190#64) 48 ∗ ptsToUninit (spF + 0x1c0#64) 40) := by
    rw [show (0x58 : Nat) = 48 + 40 from rfl, ptsToUninit_add (by decide), show (spF + 0x190#64) + 48#64 = spF + 0x1c0#64 by bv_omega]
  sep_rw [Entails.of_eq hs_190]; sym_steps to 0x670; let serAddrs := serializeProtocolAddresses uuidTryParse sNm sDv rNm rDv
  have hser_iff : senderPtr = 0#64 ↔ serAddrs = none :=
    ⟨fun h0 => False.elim (hsend_nz h0), fun hn => by dsimp only [serAddrs] at hn; rw [hn] at hser_some; simp at hser_some⟩
  have ⟨h190_48, h520_32⟩ : (spF + 0x190#64).toNat + 48 ≤ 2 ^ 64 ∧ (spF + 0x520#64).toNat + 32 ≤ 2 ^ 64 := ⟨by bv_omega, by bv_omega⟩
  sym_call (pext.signal_msg_verify_mac_ok (spF + 0x190#64) smPtr senderPtr receiverPtr (spF + 0x120#64) (spF + 0x100#64) (spF + 0x520#64)
    dqSm .full .full .full sm smAddrs (ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗ ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv)
    serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey pa1 sa1 (fun _ => ⟨dqS, dqR, sNm, rNm, sDv, rDv, rfl, rfl⟩))
  have hs_mac := simdCsEq_call (simdCsEq_upd hs_gk rfl) ‹CalleeSavedPreserved _ _›
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
  generalize hmok : sm.verifyMacWithAddresses F serAddrs tr.remoteIdentityKey tr.localIdentityKey mks.macKey = macOk
  rw [show (if macOk then some true else some false) = some macOk by cases macOk <;> rfl]
  dsimp only [ResultNeg2AnyErrOwn]; sym_open_inv as ⟨pad39, _, _, hp39⟩
  simp only [Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]; dsimp only [ptsToU64, ptsToU8]; sym_steps to 0x680; sym_branch; sym_steps to 0x688
  r_fgt (spF + 0x20#64) 8 (rfl); r_fgt (spF + 0x30#64) 8 (rfl)
  r_abs (spF + 0x140#64) (spF + 0x190#64) 0x50 8 (rfl); r_abs (spF + 0x140#64) (spF + 0x198#64) 0x58 1 (rfl)
  r_abs (spF + 0x140#64) (spF + 0x199#64) 0x59 39 (exact hp39); r_mrg (spF + 0x140#64) (spF + 0x1c0#64) 0x80 40
  r_mrg (spF + 0x140#64) (spF + 0x1e8#64) 0xa8 0x178; r_mrg (spF + 0x140#64) (spF + 0x360#64) 0x220 24; r_mrg (spF + 0x140#64) (spF + 0x378#64) 0x238 0x188
  cases macOk
  · sym_branch; r_fgt (spF + 0x10#64) 8 (rfl); r_mrg (spF + 0x10#64) (spF + 0x18#64) 8 4
    r_abs (spF + 0x140#64) (spF + 0x500#64) 0x3c0 32 (simp [keyToBytes32]); r_abs (spF + 0x140#64) (spF + 0x520#64) 0x3e0 32 (simp [keyToBytes32])
    r_abs (spF + 0x140#64) (spF + 0x540#64) 0x400 16 (simp [blockToBytesLE]); r_abs (spF + 0x140#64) (spF + 0x550#64) 0x410 4 (simp [leBytes32])
    r_mrg (spF + 0x140#64) (spF + 0x554#64) 0x414 0x2c
    have hpack_tr2 : (RatchetStateOwn m.Block (spF + 0x38#64) .full rs2 ∗ RustVecU8Own m.Block (spF + 0xe8#64) .full tr.pqrState ∗
        IdentityKeyAt (spF + 0x100#64) .full tr.localIdentityKey ∗ IdentityKeyAt (spF + 0x120#64) .full tr.remoteIdentityKey) ⊢
        TripleRatchetOwn m.Block (spF + 0x38#64) .full { tr with ratchet := rs2 } := by
      dsimp only [TripleRatchetOwn]; rw [pure_eq_emp (by bv_omega), emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
    refine reaches_apply_sub hpack_tr2 (by sep_frame; exact Entails.rfl) ?_; sym_bind_regs rbMac
    exact Reaches.mono_pre (by dsimp only [ptsToU64, tryDecInnerNeed]; sep_frame)
      (try_decrypt_bad_mac m pops pa2 sa2 hpl hctx hcode hrt hm rb0 rbMac sretPtr spqrPtr spqrCap msgTypeW32 spqrOut.state { tr with ratchet := rs2 }
        (SessionStructureOwn m.Block statePtr .full (pops.trSessionAfter sd) ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
          ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗ RestFrame ∗ AesHwStorageInv pl) _
        hsp_bound hsp_al hsp_top hsret48 (by omega) (by omega) hspqr_le hspqr_63 hspqr_nz hspqr_bnd rfl (by dsimp [rbMac]) (by dsimp [rbMac])
        (simdCsEq_upd hs_mac rfl) (herr_post (Or.inl hmok) (pa2 - mallocPhysCost 23) (sa2 - mallocSlotsCost 23) (by omega) (by omega)))
  · sym_branch; sym_bind_regs rb68c
    exact Reaches.mono_pre (by dsimp only [ptsToU32, tryDecInnerNeed]; sep_frame)
      (try_decrypt_aes_from_68c m F K pops pa2 sa2 hpl hctx hcode hrt hm pext rb0 rb68c sretPtr statePtr smPtr
        mkgPtr spqrPtr spqrCap msgTypeW32 dqSm tr rs2 mks spqrOut sd sm smAddrs
        (ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗ ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ RestFrame) _
        hsp_bound hsp_al hsp_top hsret48 hct_max (by omega) (by omega) hspqr_le hspqr_63 hspqr_nz hspqr_bnd
        rfl (by dsimp [rb68c]) (by dsimp [rb68c]) (by dsimp [rb68c]) (by dsimp [rb68c]) (by dsimp [rb68c])
        (by dsimp [rb68c]) (by dsimp [rb68c]) (by dsimp [rb68c]) (simdCsEq_upd hs_mac rfl)
        (fun hdec pa' sa' hpa' hsa' pc' =>
          Entails.trans (by dsimp only [TryDecErrPost]; exact sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm)))))
            (herr_post (Or.inr ⟨hmok, hdec⟩) pa' sa' (by omega) (by omega) pc'))
        (fun pt pa' sa' hdec hpa' hsa' pc' =>
          Entails.trans (sepConj_mono_right _ (Carbon.sepExists_mono fun _ =>
            sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by sep_perm)))))
            (hok_post pt pa' sa' hmok hdec (by omega) (by omega) pc')))

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f
