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
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Gf16Accel -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b
import LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e

/-!
# `try_decrypt_with_state<Coins>` Stage 4 Error Helpers & `consume_message_key` Exit (`Cli.HandshakeTryDecrypt3f1`)

Defines `SignalProtocolError` packers, shared `spqrOut.state` error
cleanups (`try_decrypt_err_at_304_with_tr`, `try_decrypt_free_spqr_and_err`,
`finish_spqr_zero_at_304`), and `try_decrypt_consume_mk_err` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_nil regsOwn StackBelow Reaches
  emp_sepConj sepConj_emp sepConj_assoc sepConj_comm sepConj_mono_left sepConj_mono_right
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_elim sepExists_mono
  sepImp_intro sepImp_mp ptsTo_append ptsToUninit_add ptsTo_va_bound extract_pers)
open Carbon.ObjLink (ObjDataAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ShaCompress ChainKey TripleRatchet SignalMessage MessageType
  SignalProtocolError)
open CryptoVerification.LibsignalSpqrV1 (MlKem Error spqrDeps spqrHkdfWith recv)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (AesHwStorageInv)
open LibsignalBinary.Proofs.Spqr.Gf16Accel (SpqrOnceStorageInv)
open LibsignalBinary.Proofs.Crypto.Aes.CbcDefs (aesDecBadLenErrAtom aesDecFailedErrAtom)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord isSpeCopyTag isSpeStringTag
  SignalProtocolErrorValOwn SignalProtocolErrorAnyOwn SignalProtocolErrorOwn
  RustVecU8Own OptVecU8Own ChainKeyAt TripleRatchetOwn ProtoSessionData SessionStructureOwn
  ProtocolAddressOwn SignalMessageOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement
  SampleNttExcuseCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (PollReadyVecResultOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (spqrRecvSym SpqrErrorBytesMatch SpqrErrorOwn SpqrRecvResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (spqrRecvSpec_frameX16 spqrRecvSpec_frameX30)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (protocolAddressFmtSym protocolAddressFmtSpec)
open LibsignalBinary.Proofs.Cli.SpqrSendExtSpqrSpecs (step_atom_call26_enter)
open LibsignalBinary.Proofs.Cli.HandshakeBase (tryDecryptWithStateAtom)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (pure_eq_emp reaches_mat_uninit reaches_forget_ptsTo
  reaches_merge_uninit ofNat64_toNat ofNat64_eq_zero_iff
  SimdCsEq simdCsEq_upd simdCsEq_v8_15 RelocAt reloc_ptsTo reloc_pair reloc_vecU8 reloc_niche)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt0 (evalTryDecryptWithState tryDecryptPhysCost
  tryDecryptSlotsCost tryDecryptStackNeed tryDecryptWithStateSpec)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt1 (TryDecryptLoadedCtx
  speOwn_word0_ne_neg2 leBytes64_word64_exact
  TryDecSavedGprs try_decrypt_err_cleanup)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt2 (reaches_apply_sub)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3a (simdCsEq_call)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3b (hrm_dealloc_no_refund_ok absorb_pts leBytes128_eq16)
open LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3e (reaches_prep_tr_for_err_cleanup)

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  spqrRecvSpec_frameX16 spqrRecvSpec_frameX30

local syntax "r_abs" term:max term:max term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_fgt" term:max term:max "(" tacticSeq ")" : tactic
local syntax "r_mrg" term:max term:max term:max term:max : tactic

macro_rules
  | `(tactic| r_abs $b $p $m $n ($hl)) =>
    `(tactic| refine absorb_pts $b $p $m $n (by decide) (by (try simp only [BitVec.add_assoc]); try rfl) (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_fgt $p $n ($hl)) =>
    `(tactic| refine reaches_forget_ptsTo $p $n (by sep_frame; exact Entails.rfl) (by $hl) ?_)
  | `(tactic| r_mrg $b $q $m $n) =>
    `(tactic| refine reaches_merge_uninit $b $m $n (by decide) (by rw [show $b + BitVec.ofNat 64 $m = $q by (try simp only [BitVec.add_assoc]); try rfl]; sep_frame; exact Entails.rfl) ?_)

/-- Inner stack budget below `spF = rb0.sp - 0x5e0` inside `try_decrypt_with_state`. -/
@[expose] def tryDecInnerNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Nat :=
  4016 + 1184 + pops.callStack + m.mallocStackNeed + m.freeStackNeed

/-- Postcondition shape of an error return (`Poll::Ready(Err(_))`) from `try_decrypt_with_state`. -/
@[expose] def TryDecErrPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (rb0 : MachineRegs)
    (sretPtr : BitVec 64) (pa sa : Nat) (KeepPayload : SepProp) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
    (PollReadyVecResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ KeepPayload)

/-- Optional `Vec<u8>` backing allocation `(ptr, cap)` holding `bs` when `cap ≠ 0`. -/
@[expose] def OptVecBufOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) : SepProp :=
  if cap = 0 then emp
  else ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block ptr cap

/-! ## 1. `SignalProtocolError` & `SpqrError` Packers -/

theorem expose_spqrErrorOwn_to (p q : BitVec 64) (err : Error) (hq24 : q.toNat + 0x18 ≤ 2 ^ 64) :
    SpqrErrorOwn p .full err ⊢ ∃ₛ (bs16 hi8 : List (BitVec 8)), ⌜bs16.length = 16 ∧ hi8.length = 8⌝ ∗
      ptsTo p .full bs16 ∗ ptsTo (p + 16#64) .full hi8 ∗ ((ptsTo q .full bs16 ∗ ptsTo (q + 16#64) .full hi8) -∗ SpqrErrorOwn q .full err) := by
  dsimp only [SpqrErrorOwn, SpqrErrorBytesMatch]; refine sepExists_elim fun bs => pure_sepConj_elim_left fun ⟨_, hbm⟩ => ?_
  have hbs : bs.length = 24 := hbm.1; let bs16 := bs.take 16; let hi8 := bs.drop 16
  have hb16 : bs16.length = 16 := by simp [bs16, hbs]
  have hh8 : hi8.length = 8 := by simp [hi8, hbs]
  have sp := ptsTo_append (addr := p) (dq := .full) (bs1 := bs16) (bs2 := hi8) (by simp [hb16, hh8])
  have sq := ptsTo_append (addr := q) (dq := .full) (bs1 := bs16) (bs2 := hi8) (by simp [hb16, hh8])
  rw [hb16, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, List.take_append_drop] at sp
  rw [hb16, show q + BitVec.ofNat 64 16 = q + 16#64 from rfl, List.take_append_drop] at sq; rw [sp, sepConj_assoc]
  refine Entails.trans ?_ (sepExists_intro _ bs16); refine Entails.trans ?_ (sepExists_intro _ hi8)
  rw [pure_eq_emp ⟨hb16, hh8⟩, emp_sepConj]; refine sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro ?_))
  rw [sepConj_comm, ← sq]; refine Entails.trans ?_ (sepExists_intro _ bs); rw [pure_eq_emp ⟨hq24, hbm⟩, emp_sepConj]; exact Entails.rfl

theorem spe_copy_wand (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (tag : Nat) (tail40 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeCopyTag tag = true) (ht40 : tail40.length = 40) :
    emp ⊢ ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
        ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  refine sepImp_intro ?_; rw [emp_sepConj]; dsimp only [SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.copy tag tail40))
  dsimp only [SignalProtocolErrorValOwn]; rw [pure_eq_emp ⟨hsret48, htag, ht40⟩, emp_sepConj]; exact Entails.rfl

private theorem spe_withString_at (block : BitVec 64 → Nat → SepProp)
    (src srcHi sretPtr : BitVec 64) (tag : Nat) (strBytes tail16 : List (BitVec 8))
    (hhi : src + 24#64 = srcHi) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block src .full strBytes ∗ ptsTo srcHi .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) := by
  have hr16 := reloc_ptsTo .full tail16; rw [ht16] at hr16
  have hr40 := reloc_pair (reloc_vecU8 block .full strBytes) hr16 src (sretPtr + 8#64) (by bv_omega)
  dsimp only at hr40
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, hhi, show (sretPtr + 8#64) + 24#64 = sretPtr + 32#64 by bv_omega] at hr40
  refine Entails.trans hr40 (sepExists_mono fun tail40 => pure_sepConj_elim_left fun ht40 =>
    pure_sepConj_intro_left ht40 (sepConj_mono_right _ (sepImp_intro ?_)))
  have hp : ∀ (W W0 T : SepProp), (W ∗ (W0 ∗ T)) = (W0 ∗ (W ∗ T)) := by intros; sep_perm
  rw [hp]; refine Entails.trans (sepConj_mono_right _ (sepImp_mp _ _)) ?_
  dsimp only [SignalProtocolErrorAnyOwn]
  refine Entails.trans ?_ (sepExists_intro _ (.withString tag strBytes tail16))
  dsimp only [SignalProtocolErrorValOwn]
  rw [pure_eq_emp ⟨hsret48, htag, ht16⟩, emp_sepConj, ← sepConj_assoc]; exact Entails.rfl

theorem spe_withString_at_168 (block : BitVec 64 → Nat → SepProp) (spF sretPtr : BitVec 64)
    (tag : Nat) (strBytes tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block (spF + 0x168#64) .full strBytes ∗ ptsTo (spF + 0x180#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo (spF + 0x168#64) .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) :=
  spe_withString_at block (spF + 0x168#64) (spF + 0x180#64) sretPtr tag strBytes tail16 (by bv_omega) hsret48 htag ht16

theorem spe_withString_at_198 (block : BitVec 64 → Nat → SepProp) (spF sretPtr : BitVec 64)
    (tag : Nat) (strBytes tail16 : List (BitVec 8))
    (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64) (htag : isSpeStringTag tag = true) (ht16 : tail16.length = 16) :
    (RustVecU8Own block (spF + 0x198#64) .full strBytes ∗ ptsTo (spF + 0x1b0#64) .full tail16) ⊢
      ∃ₛ tail40 : List (BitVec 8), ⌜tail40.length = 40⌝ ∗ ptsTo (spF + 0x198#64) .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + BitVec.ofNat 64 tag) ∗
          ptsTo (sretPtr + 8#64) .full tail40) -∗ SignalProtocolErrorAnyOwn block sretPtr .full) :=
  spe_withString_at block (spF + 0x198#64) (spF + 0x1b0#64) sretPtr tag strBytes tail16 (by bv_omega) hsret48 htag ht16

theorem pack_spe_byte_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp} (block : BitVec 64 → Nat → SepProp)
    (src srcHi srcPad sretPtr : BitVec 64) (b : BitVec 8) (strBytes : List (BitVec 8))
    (hhi : src + 24#64 = srcHi) (hpad : srcHi + 1#64 = srcPad) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hp : P ⊢ (RustVecU8Own block src .full strBytes ∗ ptsTo srcHi .full [b] ∗ ptsToUninit srcPad 15) ∗ R)
    (hk : ∀ tail40 : List (BitVec 8), tail40.length = 40 →
      Reaches onExit pc ((ptsTo src .full tail40 ∗
        ((ptsToU64 sretPtr .full (speTagBaseWord + 24#64) ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn block sretPtr .full)) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine reaches_mat_uninit srcPad 15 (by sep_frame; exact Entails.rfl) fun pad15 hp15 => ?_
  have hm : (ptsTo srcHi .full [b] ∗ ptsTo srcPad .full pad15) = ptsTo srcHi .full (b :: pad15) := by
    have s := ptsTo_append (addr := srcHi) (dq := .full) (bs1 := [b]) (bs2 := pad15) (by simp [hp15])
    rw [show ([b] : List (BitVec 8)).length = 1 from rfl, show BitVec.ofNat 64 1 = 1#64 from rfl, hpad] at s
    exact s.symm
  refine reaches_apply_sub (Entails.of_eq hm) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub
    (spe_withString_at block src srcHi sretPtr 24 strBytes (b :: pad15) hhi hsret48 rfl (by simp [hp15]))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨tail40, ht40⟩
  exact Reaches.mono_pre (by sep_frame) (hk tail40 ht40)

/-! ## 2. Shared `spqrOut.state` Cleanup (`+0x304` & `+0x96c/+0x9d8 -> +0x304`) -/

theorem try_decrypt_err_at_304_with_tr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr w0 : BitVec 64) (tail40 : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (ht40 : tail40.length = 40) (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx26 : rb.x26 = w0) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr pa sa KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 0x38 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
        ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsTo (spF + 0x168#64) .full tail40 ∗
        ptsToUninit (spF + 0x190#64) 0x3f0 ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF
  refine reaches_prep_tr_for_err_cleanup spF tr hsp_top (by sep_frame; exact Entails.rfl) ?_
  r_mrg (spF + 0x100#64) (spF + 0x140#64) 0x40 0x28
  exact Reaches.mono_post herr_post (Reaches.mono_pre (by sep_frame)
    (try_decrypt_err_cleanup m pops pa sa hpl hctx hcode hrt hm rb0 rb sretPtr w0 tail40
      (tr.ratchet.receiverChains.map .ofReceiverChain) tr.pqrState KeepPayload
      hsp_bound hsp_al hsret48 ht40 hsp hx19 hx20 hx26 hsimd))

set_option maxHeartbeats 400000 in
/-- Frees non-empty `spqrOut.state` (`+0x96c/+0x9d8 -> +0x304`) and enters `try_decrypt_err_cleanup`. -/
theorem try_decrypt_free_spqr_and_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr w0 spqrPtr : BitVec 64) (spqrCap : Nat)
    (tail40 spqrState : List (BitVec 8)) (tr : TripleRatchet (List (BitVec 8)))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (ht40 : tail40.length = 40) (hspqr_ne : spqrCap ≠ 0)
    (hspqr_le : spqrState.length ≤ spqrCap) (hspqr_63 : spqrCap < 2 ^ 63)
    (hspqr_nz : spqrPtr ≠ 0#64) (hspqr_bnd : spqrPtr.toNat + spqrCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx1 : rb.x1 = BitVec.ofNat 64 spqrCap)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64)
    (hx26 : rb.x26 = w0) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr pa sa KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x96c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 8 ∗ ptsToU64 (spF + 8#64) .full (BitVec.ofNat 64 spqrCap) ∗
        ptsToUninit (spF + 0x10#64) 0x18 ∗ ptsToU64 (spF + 0x28#64) .full spqrPtr ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
        ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsTo (spF + 0x168#64) .full tail40 ∗
        ptsToUninit (spF + 0x190#64) 0x3f0 ∗
        ptsTo spqrPtr .full spqrState ∗
        ptsToUninit (spqrPtr + BitVec.ofNat 64 spqrState.length) (spqrCap - spqrState.length) ∗
        m.Block spqrPtr spqrCap ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have _ := hspqr_ne; have _ := hspqr_nz; have _ := hspqr_bnd
  have hven9dc := hpl.no_veneers tryDecryptWithStateAtom.id 0x9dc
  have hr : rb = { rb with sp := spF, x1 := BitVec.ofNat 64 spqrCap,
                           x19 := sretPtr, x20 := spF + 0x140#64, x26 := w0 } := by
    cases rb; dsimp only at hsp hx1 hx19 hx20 hx26 ⊢; rw [hsp, hx1, hx19, hx20, hx26]
  rw [congrArg regsOwn hr]; dsimp only [ptsToU64, tryDecInnerNeed]; sym_steps to 0x9dc
  r_fgt spqrPtr spqrState.length (rfl)
  refine reaches_merge_uninit spqrPtr spqrState.length (spqrCap - spqrState.length) (by omega)
    (by sep_frame; exact Entails.rfl) ?_
  rw [Nat.add_sub_of_le hspqr_le]
  have htn : (BitVec.ofNat 64 spqrCap).toNat = spqrCap := ofNat64_toNat (by omega)
  sym_call (hrm_dealloc_no_refund_ok m spqrPtr spqrCap pa sa hpl hrt hm)
  have hs_fr := simdCsEq_call (simdCsEq_upd hsimd rfl) ‹CalleeSavedPreserved _ _›
  sym_steps to 0x304
  r_abs spF (spF + 8#64) 8 8 (rfl); r_mrg spF (spF + 0x10#64) 0x10 0x18
  r_abs spF (spF + 0x28#64) 0x28 8 (rfl); r_mrg spF (spF + 0x30#64) 0x30 8; sym_bind_regs rbE
  exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
    (try_decrypt_err_at_304_with_tr m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
      tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl rfl rfl rfl (simdCsEq_upd hs_fr rfl) herr_post)

theorem finish_spqr_zero_at_304 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr w0 spqrPtr : BitVec 64) (tail40 : List (BitVec 8))
    (tr : TripleRatchet (List (BitVec 8))) (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (ht40 : tail40.length = 40) (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx26 : rb.x26 = w0) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr pa sa KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x304#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
          SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
        ptsToUninit spF 8 ∗ ptsTo (spF + 8#64) .full (leBytes64 0#64) ∗
        ptsToUninit (spF + 0x10#64) 0x18 ∗ ptsTo (spF + 0x28#64) .full (leBytes64 spqrPtr) ∗
        ptsToUninit (spF + 0x30#64) 8 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
        ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsTo (spF + 0x168#64) .full tail40 ∗
        ptsToUninit (spF + 0x190#64) 0x3f0 ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF
  r_abs spF (spF + 8#64) 8 8 (rfl); r_mrg spF (spF + 0x10#64) 0x10 0x18
  r_abs spF (spF + 0x28#64) 0x28 8 (rfl); r_mrg spF (spF + 0x30#64) 0x30 8
  exact Reaches.mono_pre (by sep_frame)
    (try_decrypt_err_at_304_with_tr m pops pa sa hpl hctx hcode hrt hm rb0 rb sretPtr w0 tail40
      tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 hsp hx19 hx20 hx26 hsimd herr_post)

/-! ## 3. `consume_message_key` Error Exit (`+0x47c..+0x4ac -> +0x304`) -/

set_option maxHeartbeats 400000 in
theorem try_decrypt_consume_mk_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (pops : CliProtocolModelOps)
    (pa sa : Nat) (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ TryDecryptLoadedCtx pl)
    (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (rb0 rb : MachineRegs) (sretPtr fmtPtr : BitVec 64) (fmtCap : Nat) (fmtBytes : List (BitVec 8))
    (err : SignalProtocolError) (tr : TripleRatchet (List (BitVec 8)))
    (KeepPayload : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_bound : 1504 ≤ rb0.sp.toNat) (hsp_al : (rb0.sp - 0x5e0#64).toNat % 16 = 0)
    (hsp_top : (rb0.sp - 0x5e0#64).toNat + 1504 ≤ 2 ^ 64) (hsret48 : sretPtr.toNat + 48 ≤ 2 ^ 64)
    (hfmt_le : fmtBytes.length ≤ fmtCap) (hfmt_63 : fmtCap < 2 ^ 63)
    (hfmt_nz : fmtPtr ≠ 0#64) (hfmt_bnd : fmtPtr.toNat + fmtCap ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 0x5e0#64) (hx19 : rb.x19 = sretPtr)
    (hx20 : rb.x20 = (rb0.sp - 0x5e0#64) + 0x140#64) (hx23 : rb.x23 = (rb0.sp - 0x5e0#64) + 0x500#64)
    (hx25 : rb.x25 = (rb0.sp - 0x5e0#64) + 0x190#64)
    (hx27 : rb.x27 = fmtPtr) (hx28 : rb.x28 = BitVec.ofNat 64 fmtCap) (hsimd : SimdCsEq rb0 rb)
    (herr_post : ∀ pc', TryDecErrPost m pops rb0 sretPtr pa sa KeepPayload pc' ⊢ RetPost pc') :
    let spF := rb0.sp - 0x5e0#64
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x47c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
        ptsToUninit spF 0x38 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
        ptsToUninit (spF + 0x140#64) 0x58 ∗ SignalProtocolErrorOwn m.Block (spF + 0x198#64) .full err ∗
        ptsToUninit (spF + 0x1c8#64) 0x3b8 ∗ OptVecBufOwn m.Block fmtPtr fmtCap fmtBytes ∗
        TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
  intro spF; rw [show rb0.sp - 1504#64 = spF from rfl] at *
  have _ := hfmt_nz; have _ := hfmt_bnd
  have hven4a4 := hpl.no_veneers tryDecryptWithStateAtom.id 0x4a4
  have hr : rb = { rb with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x23 := spF + 0x500#64,
                           x25 := spF + 0x190#64, x27 := fmtPtr, x28 := BitVec.ofNat 64 fmtCap } := by
    cases rb; dsimp only at hsp hx19 hx20 hx23 hx25 hx27 hx28 ⊢; rw [hsp, hx19, hx20, hx23, hx25, hx27, hx28]
  rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed, OptVecBufOwn]
  refine reaches_apply_sub (speOwn_word0_ne_neg2 hsret48) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, tail40, ht40, hw0_ne⟩
  let t0 := tail40.take 8; let t1 := (tail40.drop 8).take 16; let t2 := tail40.drop 24
  have ht0 : t0.length = 8 := by simp [t0, ht40]
  have ht1 : t1.length = 16 := by simp [t1, ht40]
  have ht2 : t2.length = 16 := by simp [t2, ht40]
  have ht_eq : tail40 = t0 ++ (t1 ++ t2) := by
    dsimp only [t0, t1, t2]
    rw [show tail40.drop 24 = (tail40.drop 8).drop 16 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  have hs_198 : (ptsToU64 (spF + 0x198#64) .full w0 ∗ ptsTo ((spF + 0x198#64) + 8#64) .full tail40) =
      (ptsTo (spF + 0x198#64) .full (leBytes64 w0 ++ leBytes64 (word64OfBytesLE t0 0)) ∗
        ptsTo (spF + 0x1a8#64) .full t1 ∗ ptsTo (spF + 0x1b8#64) .full t2) := by
    dsimp only [ptsToU64]; rw [leBytes64_word64_exact ht0, show (spF + 0x198#64) + 8#64 = spF + 0x1a0#64 by bv_omega]
    conv_lhs => rw [ht_eq]
    have s0 := (ptsTo_append (addr := spF + 0x198#64) (dq := .full) (bs1 := leBytes64 w0) (bs2 := t0) (by simp [ht0])).symm
    have s1 := ptsTo_append (addr := spF + 0x1a0#64) (dq := .full) (bs1 := t0) (bs2 := t1 ++ t2) (by simp [ht0, ht1, ht2])
    have s2 := ptsTo_append (addr := spF + 0x1a8#64) (dq := .full) (bs1 := t1) (bs2 := t2) (by simp [ht1, ht2])
    rw [show (leBytes64 w0).length = 8 from rfl, show (spF + 0x198#64) + 8#64 = spF + 0x1a0#64 by bv_omega] at s0
    rw [ht0, show (spF + 0x1a0#64) + 8#64 = spF + 0x1a8#64 by bv_omega] at s1
    rw [ht1, show (spF + 0x1a8#64) + 16#64 = spF + 0x1b8#64 by bv_omega] at s2
    rw [s1, s2, ← sepConj_assoc, ← sepConj_assoc, s0]; sep_perm
  have hs_140 : ptsToUninit (spF + 0x140#64) 0x58 =
      (ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsToUninit (spF + 0x168#64) 8 ∗
        ptsToUninit (spF + 0x170#64) 32 ∗ ptsToUninit (spF + 0x190#64) 8) := by
    rw [show (0x58 : Nat) = 0x28 + (8 + (32 + 8)) from rfl]; repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  have hs_1c8 : ptsToUninit (spF + 0x1c8#64) 0x3b8 =
      (ptsToUninit (spF + 0x1c8#64) 0x338 ∗ ptsToUninit (spF + 0x500#64) 32 ∗ ptsToUninit (spF + 0x520#64) 0x60) := by
    rw [show (0x3b8 : Nat) = 0x338 + (32 + 0x60) from rfl]; repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  sep_rw [Entails.of_eq hs_198, Entails.of_eq hs_140, Entails.of_eq hs_1c8]
  sym_steps to 0x494
  rw [leBytes64_word64_exact ht0, leBytes128_eq16 ht1, leBytes128_eq16 ht2]
  have hm_168 : (ptsTo (spF + 0x168#64) .full t0 ∗ ptsTo (spF + 0x170#64) .full (t1 ++ t2)) =
      ptsTo (spF + 0x168#64) .full tail40 := by
    conv_rhs => rw [ht_eq]
    have s := ptsTo_append (addr := spF + 0x168#64) (dq := .full) (bs1 := t0) (bs2 := t1 ++ t2) (by simp [ht0, ht1, ht2])
    rw [ht0, show (spF + 0x168#64) + 8#64 = spF + 0x170#64 by bv_omega] at s; exact s.symm
  refine reaches_apply_sub (Entails.of_eq hm_168) (by sep_frame; exact Entails.rfl) ?_
  r_abs (spF + 0x190#64) (spF + 0x198#64) 8 16 (simp [ht0])
  r_abs (spF + 0x190#64) (spF + 0x1a8#64) 24 16 (exact ht1)
  r_abs (spF + 0x190#64) (spF + 0x1b8#64) 40 16 (exact ht2)
  r_mrg (spF + 0x190#64) (spF + 0x1c8#64) 56 0x338
  r_abs (spF + 0x190#64) (spF + 0x500#64) 0x370 32 (simp [ht1, ht2])
  r_mrg (spF + 0x190#64) (spF + 0x520#64) 0x390 0x60
  have hafter_fmt : ∀ (rbA : MachineRegs),
      rbA.sp = spF → rbA.x19 = sretPtr → rbA.x20 = spF + 0x140#64 → rbA.x26 = w0 → SimdCsEq rb0 rbA →
      Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x4a8#64)
        (ctx ∗ regsOwn rbA ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit sretPtr 48 ∗
          ((ptsToU64 sretPtr .full w0 ∗ ptsTo (sretPtr + 8#64) .full tail40) -∗
            SignalProtocolErrorAnyOwn m.Block sretPtr .full) ∗
          ptsToUninit spF 0x38 ∗ TripleRatchetOwn m.Block (spF + 0x38#64) .full tr ∗
          ptsToUninit (spF + 0x140#64) 0x28 ∗ ptsTo (spF + 0x168#64) .full tail40 ∗
          ptsToUninit (spF + 0x190#64) 0x3f0 ∗ TryDecSavedGprs spF rb0 ∗ m.Heap pa sa ∗ KeepPayload) RetPost := by
    intro rbA ha_sp ha_19 ha_20 ha_26 ha_simd
    have hrA : rbA = { rbA with sp := spF, x19 := sretPtr, x20 := spF + 0x140#64, x26 := w0 } := by
      cases rbA; dsimp only at ha_sp ha_19 ha_20 ha_26 ⊢; rw [ha_sp, ha_19, ha_20, ha_26]
    rw [congrArg regsOwn hrA]; sym_steps to 0x4ac; sym_branch hcmn
    · sym_bind_regs rbE
      exact Reaches.mono_pre (by sep_frame)
        (try_decrypt_err_at_304_with_tr m pops pa sa hpl hctx hcode hrt hm rb0 rbE sretPtr w0 tail40
          tr KeepPayload RetPost hsp_bound hsp_al hsp_top hsret48 ht40 rfl rfl rfl rfl (simdCsEq_upd ha_simd rfl) herr_post)
    · exfalso; simp at hcmn; exact hw0_ne (by bv_omega)
  sym_branch hfmt0
  · have hc0 : fmtCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hfmt0
    subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rbA
    exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame) (hafter_fmt rbA rfl rfl rfl rfl (simdCsEq_v8_15 hsimd))
  · have hc_ne : fmtCap ≠ 0 := fun h0 => by subst h0; simp at hfmt0
    simp only [hc_ne, ↓reduceIte]; sym_steps to 0x4a4
    r_fgt fmtPtr fmtBytes.length (rfl)
    refine reaches_merge_uninit fmtPtr fmtBytes.length (fmtCap - fmtBytes.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [Nat.add_sub_of_le hfmt_le]
    have htn : (BitVec.ofNat 64 fmtCap).toNat = fmtCap := ofNat64_toNat (by omega)
    sym_call (hrm_dealloc_no_refund_ok m fmtPtr fmtCap pa sa hpl hrt hm)
    have hs_fr := simdCsEq_call (simdCsEq_v8_15 hsimd) ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbA
    exact Reaches.mono_pre (by dsimp only [tryDecInnerNeed]; sep_frame)
      (hafter_fmt rbA rfl (by dsimp [rbA]) (by dsimp [rbA]) (by dsimp [rbA]) hs_fr)

/-! ## 4. Stage 4 Exit Postconditions, Layout Packers, & `spqr::recv` Call Bridge -/

/-- Bundled `<ProtocolAddress as Display>::fmt` `AbiCallOk` hypothesis. -/
@[expose] def ProtocolAddrFmtOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) : Prop :=
  ∀ addrPtr fmtPtr strPtr vtPtr dqAddr nameBytes dev32 pa sa,
    AbiCallOk onExit (pl.symAddr protocolAddressFmtSym) ctx
      (protocolAddressFmtSpec pl m.Heap m.Block addrPtr fmtPtr strPtr vtPtr dqAddr
        nameBytes dev32 pa sa pops.callPhys pops.callSlots pops.callStack)

/-- Bundled `spqr::recv` `.panic` -> `abortPre` divergence contract (`CliExtStoresSpqr.spqr_recv_panic`). -/
@[expose] def SpqrRecvPanicOk (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) : Prop :=
  ∀ rb stPtr msgPtr sretPtr dqSt dqMsg stBs msgBs pa sa cap,
    rb.sp.toNat % 16 = 0 → pops.callStack ≤ cap → rb.x0 = stPtr → rb.x1 = msgPtr → rb.x8 = sretPtr →
    stPtr ≠ 0#64 → stPtr.toNat % 8 = 0 → stPtr.toNat + 24 ≤ 2 ^ 64 →
    msgPtr ≠ 0#64 → msgPtr.toNat % 8 = 0 → msgPtr.toNat + 24 ≤ 2 ^ 64 →
    sretPtr ≠ 0#64 → sretPtr.toNat % 8 = 0 → sretPtr.toNat + 0x30 ≤ 2 ^ 64 →
    stBs.length ≤ 300000 → pops.trPqrValid stBs → msgBs.length ≤ 2097152 →
    (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true →
    pops.spqrRecvTerminates stBs msgBs → pops.spqrRecvPhys ≤ pa → pops.spqrRecvSlots ≤ sa →
    Reaches onExit (pl.symAddr spqrRecvSym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 0x30 ∗
        RustVecU8Own m.Block stPtr dqSt stBs ∗ RustVecU8Own m.Block msgPtr dqMsg msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗ abortPre) (fun _ => ⌜False⌝)

/-- Full exit postcondition of `tryDecryptWithStateSpec` from an arbitrary inner path. -/
@[expose] def TryDecExitPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps)
    (abortPre : SepProp) (rb0 : MachineRegs)
    (sretPtr statePtr senderPtr receiverPtr smPtr nextPtr : BitVec 64) (dqS dqR dqSm dqTape : Dfrac)
    (sd : ProtoSessionData) (sm : SignalMessage) (smAddrs : Option (List (BitVec 8)))
    (msgType : MessageType) (sessType : BitVec 64) (sNm : List (BitVec 8)) (sDv : BitVec 32)
    (rNm : List (BitVec 8)) (rDv : BitVec 32) (tape : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
    StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
    (tryDecryptWithStateSpec m F K pops abortPre sretPtr statePtr senderPtr receiverPtr
      smPtr nextPtr dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape
      physAvail slotsAvail).post rb0 rb'

theorem errPost_to_exitPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre : SepProp} {rb0 : MachineRegs}
    {sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' : BitVec 64} {dqS dqR dqSm dqTape : Dfrac}
    {sd sdErr : ProtoSessionData} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {msgType : MessageType} {sessType : BitVec 64} {sNm : List (BitVec 8)} {sDv : BitVec 32}
    {rNm : List (BitVec 8)} {rDv : BitVec 32} {tape tp' : List (BitVec 8)} {physAvail slotsAvail pa' sa' : Nat}
    (herr : evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape = .err)
    (hpa : physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa')
    (hsa : slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa') (pc' : BitVec 64) :
    TryDecErrPost m pops rb0 sretPtr pa' sa'
      (SessionStructureOwn m.Block statePtr .full sdErr ∗ ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
        ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
        CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl) pc' ⊢
    TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape physAvail slotsAvail pc' := by
  dsimp only [TryDecErrPost, TryDecExitPost, tryDecryptWithStateSpec]; rw [herr]; dsimp only
  refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ sdErr); refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp'); rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

theorem okPost_to_exitPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {abortPre : SepProp} {rb0 : MachineRegs}
    {sretPtr statePtr senderPtr receiverPtr smPtr nextPtr np' : BitVec 64} {dqS dqR dqSm dqTape : Dfrac}
    {sd sd'' : ProtoSessionData} {sm : SignalMessage} {smAddrs : Option (List (BitVec 8))}
    {msgType : MessageType} {sessType : BitVec 64} {sNm : List (BitVec 8)} {sDv : BitVec 32}
    {rNm : List (BitVec 8)} {rDv : BitVec 32} {tape tp' pt : List (BitVec 8)} {physAvail slotsAvail pa' sa' : Nat}
    (hok : evalTryDecryptWithState F K pops sd sm msgType sNm sDv rNm rDv tape = .ok (pt, sd''))
    (hpa : physAvail - tryDecryptPhysCost pops sm.ciphertext.length ≤ pa')
    (hsa : slotsAvail - tryDecryptSlotsCost pops sm.ciphertext.length ≤ sa') (pc' : BitVec 64) :
    (⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
      StackBelow rb0.sp (tryDecryptStackNeed m pops) ∗
      (PollReadyVecResultOwn m.Block sretPtr (some pt) ∗ SessionStructureOwn m.Block statePtr .full sd'' ∗
        m.Heap pa' sa' ∗ (ProtocolAddressOwn m.Block senderPtr dqS sNm sDv ∗
          ProtocolAddressOwn m.Block receiverPtr dqR rNm rDv ∗ SignalMessageOwn m.Block smPtr dqSm sm smAddrs ∗
          AesHwStorageInv pl ∗ (CoinsState pl dqTape np' tp' ∗ SpqrOnceStorageInv pl)))) ⊢
    TryDecExitPost m F K pops abortPre rb0 sretPtr statePtr senderPtr receiverPtr smPtr nextPtr
      dqS dqR dqSm dqTape sd sm smAddrs msgType sessType sNm sDv rNm rDv tape physAvail slotsAvail pc' := by
  dsimp only [TryDecExitPost, tryDecryptWithStateSpec, CliHwStorageInv]; rw [hok]; dsimp only
  refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine Entails.trans ?_ (sepExists_intro _ np'); refine Entails.trans ?_ (sepExists_intro _ tp')
  rw [pure_eq_emp ⟨hpa, hsa⟩, emp_sepConj]; sep_perm

theorem leBytes128_pair_0 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 0) = a := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]; simp [ha]

theorem leBytes128_pair_16 {a b : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16) :
    leBytes128 (word128OfBytesLE (a ++ b) 16) = b := by
  rw [Carbon.Pure.leBytes128_word128OfBytesLE (by simp [ha, hb])]; simp [ha, hb]

private theorem reloc_optVecU8 (block : BitVec 64 → Nat → SepProp) (dq : Dfrac)
    (opt : Option (List (BitVec 8))) : RelocAt (fun p => OptVecU8Own block p dq opt) dq 24 := by
  cases opt with | none => exact reloc_niche dq 16 | some bs => exact reloc_vecU8 block dq bs

theorem unpack_optVecU8_16_8 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (opt : Option (List (BitVec 8))) (htop : spF.toNat + 1504 ≤ 2 ^ 64) :
    OptVecU8Own block (spF + 0x518#64) .full opt ⊢
      ∃ₛ (raw16 : List (BitVec 8)) (w2 : BitVec 64), ⌜raw16.length = 16⌝ ∗
        ptsTo (spF + 0x518#64) .full raw16 ∗ ptsToU64 (spF + 0x528#64) .full w2 ∗
        ((ptsTo (spF + 0x360#64) .full raw16 ∗ ptsToU64 (spF + 0x370#64) .full w2) -∗
          OptVecU8Own block (spF + 0x360#64) .full opt) := by
  refine Entails.trans (reloc_optVecU8 block .full opt (spF + 0x518#64) (spF + 0x360#64) (by bv_omega)) ?_
  refine sepExists_elim fun raw => pure_sepConj_elim_left fun h24 => ?_
  let raw16 := raw.take 16; let raw8 := raw.drop 16
  have h16 : raw16.length = 16 := by simp [raw16, h24]
  have h8 : raw8.length = 8 := by simp [raw8, h24]
  have hraw : raw = raw16 ++ leBytes64 (word64OfBytesLE raw8 0) := by
    rw [leBytes64_word64_exact h8]; exact (List.take_append_drop 16 raw).symm
  have hs_src := ptsTo_append (addr := spF + 0x518#64) (dq := .full)
    (bs1 := raw16) (bs2 := leBytes64 (word64OfBytesLE raw8 0)) (by simp [h16])
  have hs_dst := (ptsTo_append (addr := spF + 0x360#64) (dq := .full)
    (bs1 := raw16) (bs2 := leBytes64 (word64OfBytesLE raw8 0)) (by simp [h16])).symm
  rw [h16, show (spF + 0x518#64) + 16#64 = spF + 0x528#64 by bv_omega, ← hraw] at hs_src
  rw [h16, show (spF + 0x360#64) + 16#64 = spF + 0x370#64 by bv_omega, ← hraw] at hs_dst
  dsimp only [ptsToU64]; rw [hs_src]
  refine Entails.trans ?_ (sepExists_intro _ raw16)
  refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE raw8 0))
  rw [pure_eq_emp h16, emp_sepConj, sepConj_assoc]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepImp_intro (by rw [hs_dst]; exact sepImp_mp _ _)))

theorem pack_chainKey_2d0 (spF : BitVec 64) (ck : ChainKey) (htop : spF.toNat + 1504 ≤ 2 ^ 64) :
    (ptsTo (spF + 0x2d0#64) .full ((keyToBytes32 ck.key).take 16) ∗
      ptsTo (spF + 0x2e0#64) .full (((keyToBytes32 ck.key).drop 16).take 4) ∗
      ptsTo (spF + 0x2e4#64) .full ((keyToBytes32 ck.key).drop 20 ++ leBytes32 ck.index)) ⊢
    ChainKeyAt (spF + 0x2d0#64) .full ck := by
  have hk32 : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  have s_hi := ptsTo_append (addr := spF + 0x2e4#64) (dq := .full)
    (bs1 := (keyToBytes32 ck.key).drop 20) (bs2 := leBytes32 ck.index) (by simp [hk32])
  rw [show ((keyToBytes32 ck.key).drop 20).length = 12 by simp [hk32],
      show (spF + 0x2e4#64) + 12#64 = spF + 0x2f0#64 by bv_omega] at s_hi
  have s_mid := (ptsTo_append (addr := spF + 0x2e0#64) (dq := .full)
    (bs1 := ((keyToBytes32 ck.key).drop 16).take 4) (bs2 := (keyToBytes32 ck.key).drop 20) (by simp [hk32])).symm
  have hd20 : (keyToBytes32 ck.key).drop 20 = ((keyToBytes32 ck.key).drop 16).drop 4 := by rw [List.drop_drop]
  rw [show (((keyToBytes32 ck.key).drop 16).take 4).length = 4 by simp [hk32],
      show (spF + 0x2e0#64) + 4#64 = spF + 0x2e4#64 by bv_omega,
      show ((keyToBytes32 ck.key).drop 16).take 4 ++ (keyToBytes32 ck.key).drop 20 =
        (keyToBytes32 ck.key).drop 16 by rw [hd20, List.take_append_drop]] at s_mid
  have s_lo := (ptsTo_append (addr := spF + 0x2d0#64) (dq := .full)
    (bs1 := (keyToBytes32 ck.key).take 16) (bs2 := (keyToBytes32 ck.key).drop 16) (by simp [hk32])).symm
  rw [show ((keyToBytes32 ck.key).take 16).length = 16 by simp [hk32],
      show (spF + 0x2d0#64) + 16#64 = spF + 0x2e0#64 by bv_omega, List.take_append_drop] at s_lo
  dsimp only [ChainKeyAt, ptsToU32]
  rw [pure_eq_emp (by bv_omega), emp_sepConj, show (spF + 0x2d0#64) + 0x20#64 = spF + 0x2f0#64 by bv_omega, s_hi]
  sep_rw [Entails.of_eq s_mid, Entails.of_eq s_lo]; exact Entails.rfl

theorem unpack_vecU8_at (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (ptr : BitVec 64),
        ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full ptr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ OptVecBufOwn block ptr cap bs := by
  dsimp only [RustVecU8Own, OptVecBufOwn]
  refine sepExists_mono fun cap => sepExists_mono fun ptr => pure_sepConj_elim_left fun ⟨_, h1, h2, h3, h4⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ ?_
  simp only [↓reduceIte]; exact Entails.rfl

theorem vecU8_expose_slice (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64)
    (bs : List (BitVec 8)) :
    RustVecU8Own block hdrPtr .full bs ⊢
      ∃ₛ (cap : Nat) (bufPtr : BitVec 64),
        ⌜bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo bufPtr .full bs ∗
        (ptsTo bufPtr .full bs -∗ OptVecBufOwn block bufPtr cap bs) := by
  dsimp only [RustVecU8Own, OptVecBufOwn]
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun ⟨_, hle, hc63, hnz, hbnd⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap); refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  rw [pure_eq_emp ⟨hle, hc63, hnz, hbnd⟩, emp_sepConj]
  by_cases hc0 : cap = 0
  · subst hc0; have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; simp only [↓reduceIte]
    have hw : emp ⊢ ptsTo bufPtr .full [] ∗ (ptsTo bufPtr .full [] -∗ emp) := by
      conv_rhs => enter [1]; rw [ptsTo_nil]
      rw [emp_sepConj]; refine sepImp_intro ?_; rw [emp_sepConj, ptsTo_nil]; exact Entails.rfl
    sep_rw [hw]; sep_perm
  · simp only [hc0, ↓reduceIte]
    have hw : (ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ⊢
        (ptsTo bufPtr .full bs -∗ (ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap)) :=
      sepImp_intro (by sep_perm)
    sep_rw [hw]; sep_perm

theorem split_64_4x16 (p : BitVec 64) {bs : List (BitVec 8)} (h64 : bs.length = 64) :
    ptsTo p .full bs =
      (ptsTo p .full (bs.take 16) ∗ ptsTo (p + 16#64) .full ((bs.drop 16).take 16) ∗
        ptsTo (p + 32#64) .full ((bs.drop 32).take 16) ∗ ptsTo (p + 48#64) .full (bs.drop 48)) := by
  have heq : bs = bs.take 16 ++ ((bs.drop 16).take 16 ++ ((bs.drop 32).take 16 ++ bs.drop 48)) := by
    rw [show bs.drop 48 = (bs.drop 32).drop 16 by rw [List.drop_drop], List.take_append_drop,
        show bs.drop 32 = (bs.drop 16).drop 16 by rw [List.drop_drop], List.take_append_drop, List.take_append_drop]
  conv_lhs => rw [heq]
  have s1 := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16)
    (bs2 := (bs.drop 16).take 16 ++ ((bs.drop 32).take 16 ++ bs.drop 48)) (by simp [h64])
  have s2 := ptsTo_append (addr := p + 16#64) (dq := .full) (bs1 := (bs.drop 16).take 16)
    (bs2 := (bs.drop 32).take 16 ++ bs.drop 48) (by simp [h64])
  have s3 := ptsTo_append (addr := p + 32#64) (dq := .full) (bs1 := (bs.drop 32).take 16)
    (bs2 := bs.drop 48) (by simp [h64])
  rw [show (bs.take 16).length = 16 by simp [h64]] at s1
  rw [show ((bs.drop 16).take 16).length = 16 by simp [h64], show (p + 16#64) + 16#64 = p + 32#64 by bv_omega] at s2
  rw [show ((bs.drop 32).take 16).length = 16 by simp [h64], show (p + 32#64) + 16#64 = p + 48#64 by bv_omega] at s3
  rw [s1, s2, s3]

theorem mkg_tail64_eq (spF : BitVec 64) (len : Nat) (ctr : BitVec 32)
    {tail52 : List (BitVec 8)} (ht52 : tail52.length = 52) :
    (ptsToU64 (spF + 0x1a8#64) .full (BitVec.ofNat 64 len) ∗
      ptsToU32 (spF + 0x1b0#64) .full ctr ∗ ptsTo (spF + 0x1b4#64) .full tail52) =
    ptsTo (spF + 0x1a8#64) .full ((leBytes64 (BitVec.ofNat 64 len) ++ leBytes32 ctr) ++ tail52) := by
  dsimp only [ptsToU64, ptsToU32]
  have s1 := (ptsTo_append (addr := spF + 0x1a8#64) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 len)) (bs2 := leBytes32 ctr) (by simp)).symm
  have s2 := (ptsTo_append (addr := spF + 0x1a8#64) (dq := .full)
    (bs1 := leBytes64 (BitVec.ofNat 64 len) ++ leBytes32 ctr) (bs2 := tail52) (by simp [ht52])).symm
  rw [show (leBytes64 (BitVec.ofNat 64 len)).length = 8 from rfl, show (spF + 0x1a8#64) + 8#64 = spF + 0x1b0#64 by bv_omega] at s1
  rw [show (leBytes64 (BitVec.ofNat 64 len) ++ leBytes32 ctr).length = 12 from rfl, show (spF + 0x1a8#64) + 12#64 = spF + 0x1b4#64 by bv_omega] at s2
  rw [← sepConj_assoc, s1, s2]

theorem reaches_ct_va_lt_pow64 {onExit : ProcessOutcome → Prop} {pc ctPtr : BitVec 64}
    {dq : Dfrac} {ct : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo ctPtr dq ct ∗ R)
    (hk : ctPtr.toNat + ct.length < 2 ^ 64 → Reaches onExit pc (ptsTo ctPtr dq ct ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  by_cases hne : ct = []
  · subst hne; exact hk (by simpa using ctPtr.isLt)
  · have hbnd : ptsTo ctPtr dq ct ⊢ ⌜ctPtr.toNat + ct.length < 2 ^ 64⌝ ∗ ptsTo ctPtr dq ct :=
      Entails.trans (extract_pers (ptsTo_va_bound hne))
        (pure_sepConj_elim_left fun hva =>
          pure_sepConj_intro_left (Nat.lt_of_le_of_lt hva (by decide : Arm64.USER_VA_LIMIT < 2 ^ 64)) Entails.rfl)
    refine Reaches.mono_pre (sepConj_mono_left R hbnd) ?_
    rw [sepConj_assoc]; exact Reaches.pure_left hk

private theorem reaches_ro_atom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (hro_ctx : ctx ⊢ RODataAtomLoaded atom pl) (hrel : atom.relocs = []) (hsz : atom.bytes.length = atom.size) (hne : atom.bytes ≠ [])
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 → Reaches onExit pc (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ R) post) :
    Reaches onExit pc (ctx ∗ R) post := by
  have hdup := Entails.trans (sepConj_mono_left R (Entails.of_eq (Carbon.pers_dup ctx)))
    (Entails.trans (by sep_perm) (sepConj_mono_right ctx (sepConj_mono_left R (Entails.trans hro_ctx (roDataAtomLoaded_noRelocs hrel hsz)))))
  refine Reaches.mono_pre hdup ?_
  have hbnd := Entails.trans (extract_pers (ptsTo_va_bound (addr := pl.atomAddr atom.id) (dq := .discarded) hne))
    (pure_sepConj_elim_left fun hva => pure_sepConj_intro_left (Nat.le_of_lt (Nat.lt_of_le_of_lt hva (by decide : Arm64.USER_VA_LIMIT < 2 ^ 64))) Entails.rfl)
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_left R hbnd)) ?_
  exact Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

theorem reaches_aes_err_ro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hbad : ctx ⊢ RODataAtomLoaded aesDecBadLenErrAtom pl) (hfail : ctx ⊢ RODataAtomLoaded aesDecFailedErrAtom pl) (ct : List (BitVec 8))
    (hk : ∀ (errPtr : BitVec 64) (errBs : List (BitVec 8)),
      (if ct.length = 0 ∨ ct.length % 16 ≠ 0 then (pl.atomAddr aesDecBadLenErrAtom.id, 51#64) else (pl.atomAddr aesDecFailedErrAtom.id, 17#64)) =
        (errPtr, BitVec.ofNat 64 errBs.length) → errBs.length ≤ 64 → errPtr.toNat + errBs.length ≤ 2 ^ 64 →
      Reaches onExit pc (ctx ∗ ptsTo errPtr .discarded errBs ∗ R) post) : Reaches onExit pc (ctx ∗ R) post := by
  by_cases hc : ct.length = 0 ∨ ct.length % 16 ≠ 0
  · exact reaches_ro_atom aesDecBadLenErrAtom hbad rfl rfl (by decide) fun hva => hk _ _ (by simp only [hc, ↓reduceIte]; exact Prod.ext rfl (show 51#64 = BitVec.ofNat 64 aesDecBadLenErrAtom.bytes.length by decide)) (by decide) hva
  · exact reaches_ro_atom aesDecFailedErrAtom hfail rfl rfl (by decide) fun hva => hk _ _ (by simp only [hc, ↓reduceIte]; exact Prod.ext rfl (show 17#64 = BitVec.ofNat 64 aesDecFailedErrAtom.bytes.length by decide)) (by decide) hva

set_option maxRecDepth 16384 in
theorem try_decrypt_spqr_call_5e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) (F : ShaCompress) (K : MlKem)
    (pops : CliProtocolModelOps) (abortPre : SepProp) (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded tryDecryptWithStateAtom pl)
    (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hspqr_panic : SpqrRecvPanicOk onExit pl ctx m F K pops abortPre)
    (rb : MachineRegs) (spF smPtr : BitVec 64) (dqSm : Dfrac)
    (stBs msgBs : List (BitVec 8)) (isPanic : Bool) (Frame : SepProp) (RetPost : BitVec 64 → SepProp)
    (hsp_al : spF.toNat % 16 = 0) (hsp_top : spF.toNat + 1504 ≤ 2 ^ 64)
    (hsm_nz : smPtr ≠ 0#64) (hsm_al : smPtr.toNat % 8 = 0) (hsm_24 : smPtr.toNat + 24 ≤ 2 ^ 64)
    (hst_len : stBs.length ≤ 300000) (hst_val : pops.trPqrValid stBs) (hmsg_len : msgBs.length ≤ 2097152)
    (hpa : pops.spqrRecvPhys ≤ pa) (hsa : pops.spqrRecvSlots ≤ sa)
    (hsp : rb.sp = spF) (hx0 : rb.x0 = spF + 0xe8#64) (hx1 : rb.x1 = smPtr) (hx8 : rb.x8 = spF + 0x500#64)
    (hpan_eq : (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = isPanic)
    (hok : ¬ (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true → pops.spqrRecvTerminates stBs msgBs →
      ∀ (rb' : MachineRegs) (pa' sa' : Nat), CalleeSavedPreserved rb rb' → rb'.sp = spF →
        pa - pops.spqrRecvPhys ≤ pa' → sa - pops.spqrRecvSlots ≤ sa' →
        Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x5e4#64)
          (ctx ∗ regsOwn rb' ∗ StackBelow spF (tryDecInnerNeed m pops) ∗
            SpqrRecvResultOwn m.Block (spF + 0x500#64) .full (recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs) ∗
            RustVecU8Own m.Block (spF + 0xe8#64) .full stBs ∗
            RustVecU8Own m.Block smPtr dqSm msgBs ∗ SpqrOnceStorageInv pl ∗ m.Heap pa' sa' ∗ Frame) RetPost) :
    Reaches onExit (pl.atomAddr tryDecryptWithStateAtom.id + 0x5e0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (tryDecInnerNeed m pops) ∗ ptsToUninit (spF + 0x500#64) 0x30 ∗
        RustVecU8Own m.Block (spF + 0xe8#64) .full stBs ∗ RustVecU8Own m.Block smPtr dqSm msgBs ∗
        SpqrOnceStorageInv pl ∗ m.Heap pa sa ∗
        (if isPanic then abortPre else emp) ∗ Frame) RetPost := by
  have hven5e0 := hpl.no_veneers tryDecryptWithStateAtom.id 0x5e0
  have he8_nz : spF + 0xe8#64 ≠ 0#64 := by intro h0; have := congrArg BitVec.toNat h0; bv_omega
  have he8_al : (spF + 0xe8#64).toNat % 8 = 0 := by bv_omega
  have he8_24 : (spF + 0xe8#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have h500_nz : spF + 0x500#64 ≠ 0#64 := by intro h0; have := congrArg BitVec.toNat h0; bv_omega
  have h500_al : (spF + 0x500#64).toNat % 8 = 0 := by bv_omega
  have h500_30 : (spF + 0x500#64).toNat + 0x30 ≤ 2 ^ 64 := by bv_omega
  have hstk : pops.callStack ≤ tryDecInnerNeed m pops := by dsimp [tryDecInnerNeed]; omega
  by_cases hterm : pops.spqrRecvTerminates stBs msgBs
  · cases isPanic with
    | true =>
      simp only [↓reduceIte]
      refine step_atom_call26_enter (atom := tryDecryptWithStateAtom) (off := 0x5e0)
        (r := { offset := 0x5e0, kind := .call26, target := .sym spqrRecvSym false, addend := 0 })
        hcode (by decide) rfl rfl rfl hven5e0 (by decide) (by decide) ?_
      let rbS := { rb with x30 := (pl.atomAddr tryDecryptWithStateAtom.id + BitVec.ofNat 64 0x5e0) + 4#64 }
      have hspS : rbS.sp.toNat % 16 = 0 := by dsimp [rbS]; rw [hsp]; exact hsp_al
      have hcall := hspqr_panic rbS (spF + 0xe8#64) smPtr (spF + 0x500#64) .full dqSm stBs msgBs pa sa
        (tryDecInnerNeed m pops) hspS hstk hx0 hx1 hx8 he8_nz he8_al he8_24 hsm_nz hsm_al hsm_24
        h500_nz h500_al h500_30 hst_len hst_val hmsg_len hpan_eq hterm hpa hsa
      change Reaches onExit (pl.symAddr spqrRecvSym) _ _; rw [show rbS.sp = spF from hsp] at hcall
      exact Reaches.mono_post (fun _ => pure_sepConj_elim_left False.elim)
        (Reaches.mono_pre (by sep_perm) (Reaches.frame Frame hcall))
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]
      have hnp : !(recv (spqrDeps F K) (spqrHkdfWith F) stBs msgBs).isPanic = true := by simp [hpan_eq]
      have hr : rb = { rb with sp := spF, x0 := spF + 0xe8#64, x1 := smPtr, x8 := spF + 0x500#64 } := by
        cases rb; dsimp only at hsp hx0 hx1 hx8 ⊢; rw [hsp, hx0, hx1, hx8]
      rw [congrArg regsOwn hr]; dsimp only [tryDecInnerNeed]
      sym_call (pext.spqr_recv_ok (spF + 0xe8#64) smPtr (spF + 0x500#64) .full dqSm stBs msgBs pa sa)
      rcases ‹CalleeSavedPreserved _ _› with
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      sym_open_inv as ⟨pa', sa', hpa', hsa'⟩; sym_bind_regs rb'
      have hcs0 : CalleeSavedPreserved rb rb' :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      refine Reaches.mono_pre ?_ (hok (by simp [hpan_eq]) hterm rb' pa' sa' hcs0 rfl hpa' hsa')
      dsimp only [tryDecInnerNeed]; sep_perm
  · refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ (Entails.of_eq (Carbon.pers_dup ctx))) (Entails.trans (Entails.of_eq (sepConj_assoc ctx ctx _)) (sepConj_mono_right ctx (sepConj_mono_left _ pext.excuseCtx)))) ?_
    have hp_ex : ∀ (C E G S : SepProp), (C ∗ E ∗ G ∗ S) = (C ∗ G ∗ (E ∗ S)) := by intros; sep_perm
    rw [hp_ex]
    refine step_atom_call26_enter (atom := tryDecryptWithStateAtom) (off := 0x5e0)
      (r := { offset := 0x5e0, kind := .call26, target := .sym spqrRecvSym false, addend := 0 })
      hcode (by decide) rfl rfl rfl hven5e0 (by decide) (by decide) ?_
    let rbS := { rb with x30 := (pl.atomAddr tryDecryptWithStateAtom.id + BitVec.ofNat 64 0x5e0) + 4#64 }
    have hspS : rbS.sp.toNat % 16 = 0 := by dsimp [rbS]; rw [hsp]; exact hsp_al
    have hcall := pext.spqr_recv_stuck rbS (spF + 0xe8#64) smPtr (spF + 0x500#64) .full dqSm stBs msgBs pa sa
      (tryDecInnerNeed m pops) hspS hstk hx0 hx1 hx8 he8_nz he8_al he8_24 hsm_nz hsm_al hsm_24
      h500_nz h500_al h500_30 hst_len hst_val hmsg_len hterm hpa hsa
    change Reaches onExit (pl.symAddr spqrRecvSym) _ _; rw [show rbS.sp = spF from hsp] at hcall
    refine Reaches.bind
      (Reaches.mono_pre (by sep_perm) (Reaches.frame (SampleNttExcuseCtx onExit pl ∗ (if isPanic then abortPre else emp) ∗ Frame) hcall))
      fun _ => reaches_of_sampleNttStuck (pl := pl) (by sep_frame; exact Entails.rfl)

end LibsignalBinary.Proofs.Cli.HandshakeTryDecrypt3f1
