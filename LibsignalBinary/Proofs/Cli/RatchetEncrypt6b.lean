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
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetClone0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.RatchetEncrypt6a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` `some none` Branch & PreKey Sub-Steps (`Cli.RatchetEncrypt6b`)

Proves `encrypt_unack_some_none_branch` (`+0x34c..+0x3a8`), `step_714_to_7e8`, `step_7e8_to_89c`,
and `encrypt_opt_map_kyber_89c` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt6b

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved Dfrac Entails MachineRegs Qp Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_right sepExists_elim sepExists_intro sepImp_intro)
open Carbon.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress IdentityKey OutgoingTripleRatchet)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 spqrDeps spqrHkdfWith sendPanicsB)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Runtime.Defs (TimespecVal)
open LibsignalBinary.Proofs.Protocol.Placement (maxLogLevelFilterSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecVecU8Own IdentityKeyAt ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn OptKyberPayloadOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (UnackItemsResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (DirValidRead identitiesDirBytes sessionStoreVtAtom identityStoreVtAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (otrEncryptCoinsAtom coinsTapePad otrEncryptPure otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30 CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code ratchetEncFinish mallocPhysCost_le_linear mallocSlotsCost_le_const)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq simdCsEq_step pure_eq_emp ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_forget_ptsTo reaches_merge_uninit OptKyberSrcOwn optMapKyberPhysCost optMapKyberSlotsCost optMapKyberSpec_frameX16 optMapKyberSpec_frameX30 opt_map_kyber_atom_ok)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 split_ptsTo_word64 reaches_ptsTo_lt_pow64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 reaches_apply_sub EncryptLocals EncryptPollSlots)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_pers_extract reaches_clean_ctx)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptExitPost)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt6a (reaches_otr_encrypt_at_entry reaches_forget_u32 split_tail84_unack add_2592000_pos otr_panic_or_ok_split EncryptEvalHwand encrypt_unack_some_none_post_otr)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)
attribute [local irreducible] CliHwStorageInv

attribute [local simp] readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  optMapKyberSpec_frameX16 optMapKyberSpec_frameX30 otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30

/-! ## 1. Layout & Arithmetic Helpers -/

theorem otrSessionAfter_props {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (sd : ProtoSessionData) :
    (pops.otrSessionAfter sd).localRegistrationId = sd.localRegistrationId ∧
    pops.unackEval (pops.otrSessionAfter sd) = pops.unackEval sd ∧
    (pops.otrSessionAfter sd).pendingPreKey = sd.pendingPreKey := by
  rcases hproto.otr_session_after_eq sd with h | h <;> rw [h]; · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, hproto.unackEval_clear_pqr sd, rfl⟩

theorem add_off (p a b c : BitVec 64) (h : a + b = c := by rfl) : (p + a) + b = p + c := by rw [BitVec.add_assoc, h]

theorem truncate32_zeroExtend64 (v : BitVec 32) : BitVec.truncate 32 (BitVec.zeroExtend 64 v) = v := by bv_omega

theorem reaches_step_bl_call26 {onExit : ProcessOutcome → Prop} (atom : CodeAtom) {pl : LinkPlacement}
    {ctx Frame : SepProp} [SepPersistent ctx] (off : Nat) (targetId : Carbon.ObjLink.AtomId) {nextPc : BitVec 64}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hven : pl.veneerAt atom.id off = none)
    (hrel : Carbon.ObjLink.relocSiteAt atom.relocs off = some ⟨off, .call26, .atom targetId 0, 0⟩ := by decide)
    (hnot_pair : Carbon.ObjLink.isStandaloneRelocOffset atom off = true := by decide)
    (hw0 : word32OfBytesLE atom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hnext : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64 = nextPc := by rw [BitVec.add_assoc]; rfl)
    (hcont : Reaches onExit (pl.atomAddr targetId) (ctx ∗ regsOwn { rb with x30 := nextPc } ∗ Frame) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ Frame) post := by
  refine reaches_pers_extract (Entails.trans hcode (Carbon.ObjLink.codeAtomLoaded_word_singleReloc hrel hnot_pair halign_atom)) ?_
  sym_open_inv as ⟨wElf, hsr, halign⟩
  have hsr' := (Carbon.ObjLink.singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hsr
  simp only [Carbon.ObjLink.singleRelocRealizesWord, Carbon.ObjLink.LinkPlacement.isUndefWeakTarget,
    Carbon.ObjLink.LinkPlacement.resolveTarget_zero, Carbon.ObjLink.LinkPlacement.targetBase,
    hven, Option.getD_none, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    Carbon.ObjLink.branchInRangeBV_iff, beq_iff_eq, BitVec.add_zero] at hsr'
  rcases hsr' with ⟨hrange, rfl⟩
  exact Reaches.mono_pre (by sep_perm) (Carbon.ReachesAt.to_reaches
    (Carbon.ReachesAt.frame (ctx ∗ Frame) (Carbon.ReachesAt.of_evalPureInstr halign (Carbon.decode_branchWord_bl hw0 hrange) (Carbon.evalPureInstr?_branch_bl _ (pl.atomAddr targetId) rb)))
    (Reaches.mono_pre (by rw [hnext]; sep_perm) hcont))

set_option maxRecDepth 100000 in
theorem reaches_step_bl_otr (off : Nat) (nextPc : BitVec 64) {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx Frame : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hoff : off = 0x3a4 ∨ off = 0x8dc) (hcode : ctx ⊢ CodeAtomLoaded encryptAtom pl) (hven : pl.veneerAt encryptAtom.id off = none)
    (hcont : Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id) (ctx ∗ regsOwn { rb with x30 := nextPc } ∗ Frame) post)
    (hnext : (pl.atomAddr encryptAtom.id + BitVec.ofNat 64 off) + 4#64 = nextPc := by rw [BitVec.add_assoc]; rfl) :
    Reaches onExit (pl.atomAddr encryptAtom.id + BitVec.ofNat 64 off) (ctx ∗ regsOwn rb ∗ Frame) post := by
  rcases hoff with rfl | rfl <;> exact reaches_step_bl_call26 encryptAtom _ otrEncryptCoinsAtom.id hcode hven (hnext := hnext) (hcont := hcont)

theorem split_u64_zero_u32_pair (p : BitVec 64) : ptsToU64 p .full 0#64 = (ptsToU32 p .full 0#32 ∗ ptsToU32 (p + 4#64) .full 0#32) := by
  dsimp only [ptsToU64, ptsToU32]; have h := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [show (leBytes32 0#32).length = 4 from rfl, show leBytes32 0#32 ++ leBytes32 0#32 = leBytes64 0#64 from rfl] at h; exact h

theorem tvSec_ult_bound {tvSec : BitVec 64} (h0 : 0 ≤ tvSec.toInt) (hlt : tvSec.toInt + 2592000 < 2 ^ 63) :
    tvSec.ult 0x7fffffffffd87300#64 = true ∧ TimespecVal.Ge ⟨tvSec, 0#32⟩ ⟨0#64, 0#32⟩ := by
  have h1 := tvSec.toInt_eq_toNat_cond; have h2 := tvSec.isLt; have htn : tvSec.toNat + 2592000 < 2 ^ 63 := by split at h1 <;> omega
  refine ⟨by rw [BitVec.ult_eq_decide, decide_eq_true_eq, show (0x7fffffffffd87300#64 : BitVec 64).toNat = 2 ^ 63 - 2592000 by decide]; omega, ?_⟩
  dsimp only [TimespecVal.Ge]; by_cases hz : tvSec = 0#64; · exact Or.inr ⟨hz, Nat.zero_le _⟩
  · have hne : tvSec.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq h); exact Or.inl (by rw [BitVec.toInt_zero]; split at h1 <;> omega)

theorem uninit_192_split (p : BitVec 64) :
    ptsToUninit p 192 = (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗ ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗ ptsToUninit (p + 0x50#64) 16 ∗
      ptsToUninit (p + 0x60#64) 16 ∗ ptsToUninit (p + 0x70#64) 16 ∗ ptsToUninit (p + 0x80#64) 16 ∗ ptsToUninit (p + 0x90#64) 16 ∗ ptsToUninit (p + 0xa0#64) 16 ∗ ptsToUninit (p + 0xb0#64) 16) := by
  rw [ptsToUninit_add (m := 16) (n := 176) (by decide), ptsToUninit_add (addr := p + 0x10#64) (m := 16) (n := 160) (by decide), add_off p 0x10#64 16#64 0x20#64, ptsToUninit_add (addr := p + 0x20#64) (m := 16) (n := 144) (by decide), add_off p 0x20#64 16#64 0x30#64,
    ptsToUninit_add (addr := p + 0x30#64) (m := 16) (n := 128) (by decide), add_off p 0x30#64 16#64 0x40#64, ptsToUninit_add (addr := p + 0x40#64) (m := 16) (n := 112) (by decide), add_off p 0x40#64 16#64 0x50#64,
    ptsToUninit_add (addr := p + 0x50#64) (m := 16) (n := 96) (by decide), add_off p 0x50#64 16#64 0x60#64, ptsToUninit_add (addr := p + 0x60#64) (m := 16) (n := 80) (by decide), add_off p 0x60#64 16#64 0x70#64,
    ptsToUninit_add (addr := p + 0x70#64) (m := 16) (n := 64) (by decide), add_off p 0x70#64 16#64 0x80#64, ptsToUninit_add (addr := p + 0x80#64) (m := 16) (n := 48) (by decide), add_off p 0x80#64 16#64 0x90#64,
    ptsToUninit_add (addr := p + 0x90#64) (m := 16) (n := 32) (by decide), add_off p 0x90#64 16#64 0xa0#64, ptsToUninit_add (addr := p + 0xa0#64) (m := 16) (n := 16) (by decide), add_off p 0xa0#64 16#64 0xb0#64]

/-! ## 2. `unackEval = some none` Branch (`+0x34c..+0x3a8`) -/

private theorem forget_unack_580_to_600 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (spF : BitVec 64) {w0 w4 w24 w60 w890 : BitVec 32} {w8 w16 : BitVec 64} {b28 b44 b64 b870 : List (BitVec 8)}
    {post : BitVec 64 → SepProp} (h28 : b28.length = 16) (h44 : b44.length = 16) (h64 : b64.length = 24) (h870 : b870.length = 32)
    (hperm : P ⊢ (ptsToU32 (spF + 0x580#64) .full w0 ∗ ptsToU32 (spF + 0x584#64) .full w4 ∗ ptsToU64 (spF + 0x588#64) .full w8 ∗
      ptsToU64 (spF + 0x590#64) .full w16 ∗ ptsToU32 (spF + 0x598#64) .full w24 ∗ ptsTo (spF + 0x59c#64) .full b28 ∗
      ptsTo (spF + 0x5ac#64) .full b44 ∗ ptsToU32 (spF + 0x5bc#64) .full w60 ∗ ptsTo ((spF + 0x580#64) + 0x40#64) .full b64 ∗
      ptsToUninit (spF + 0x5d8#64) 0x298 ∗ ptsTo (spF + 0x870#64) .full b870 ∗ ptsToU32 (spF + 0x890#64) .full w890 ∗
      ptsToUninit (spF + 0x894#64) 0x2ec) ∗ R)
    (hk : Reaches onExit pc (ptsToUninit (spF + 0x580#64) 120 ∗ ptsToUninit (spF + 0x5f8#64) 0x588 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_forget_u32 (spF + 0x580#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u32 (spF + 0x584#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 (spF + 0x588#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_u64 (spF + 0x590#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u32 (spF + 0x598#64) _ (by sep_frame; exact Entails.rfl) (reaches_forget_ptsTo (spF + 0x59c#64) 16 (by sep_frame; exact Entails.rfl) h28
        (reaches_forget_ptsTo (spF + 0x5ac#64) 16 (by sep_frame; exact Entails.rfl) h44 (reaches_forget_u32 (spF + 0x5bc#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo (spF + 0x5c0#64) 24 (by sep_frame; exact Entails.rfl) h64 (reaches_forget_ptsTo (spF + 0x870#64) 32 (by sep_frame; exact Entails.rfl) h870
            (reaches_forget_u32 (spF + 0x890#64) _ (by sep_frame; exact Entails.rfl) ?_))))))))))
  refine reaches_merge_uninit (spF + 0x580#64) 4 4 (by decide) (by rw [show (spF + 0x580#64) + 4#64 = spF + 0x584#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 8 8 (by decide) (by rw [show (spF + 0x580#64) + 8#64 = spF + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit (spF + 0x580#64) 16 8 (by decide) (by rw [show (spF + 0x580#64) + 16#64 = spF + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 24 4 (by decide) (by rw [show (spF + 0x580#64) + 24#64 = spF + 0x598#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit (spF + 0x580#64) 28 16 (by decide) (by rw [show (spF + 0x580#64) + 28#64 = spF + 0x59c#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 44 16 (by decide) (by rw [show (spF + 0x580#64) + 44#64 = spF + 0x5ac#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (spF + 0x580#64) 60 4 (by decide) (by rw [show (spF + 0x580#64) + 60#64 = spF + 0x5bc#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 64 24 (by decide) (by rw [show (spF + 0x580#64) + 64#64 = spF + 0x5c0#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (spF + 0x580#64) 88 0x298 (by decide) (by rw [show (spF + 0x580#64) + 88#64 = spF + 0x5d8#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 0x2f0 32 (by decide) (by rw [show (spF + 0x580#64) + 0x2f0#64 = spF + 0x870#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (spF + 0x580#64) 0x310 4 (by decide) (by rw [show (spF + 0x580#64) + 0x310#64 = spF + 0x890#64 by bv_omega]; sep_frame; exact Entails.rfl) (reaches_merge_uninit (spF + 0x580#64) 0x314 0x2ec (by decide) (by rw [show (spF + 0x580#64) + 0x314#64 = spF + 0x894#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))))))))))
  simp only [Nat.reduceAdd]; rw [ptsToUninit_add (m := 120) (n := 0x588) (by decide), show (spF + 0x580#64) + 120#64 = spF + 0x5f8#64 by bv_omega, sepConj_assoc]; exact hk

set_option maxHeartbeats 400000 in
theorem encrypt_unack_some_none_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa sa paOrig saOrig : Nat}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack + sops.otrStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0)
    (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64) (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : ∀ sm otr', otrEncryptPure F K otr ptext none (coinsTapePad tape) = .ok (sm, otr') → sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpan_dom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 → sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨ ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true))
    (hpa : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length ≤ pa) (hsa : 320 + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length ≤ sa)
    (hpa_orig : paOrig ≤ pa - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys + sops.otrPhys ptext.length)) (hsa_orig : saOrig ≤ sa - (320 + sops.sessPollSlots + 2 * sops.pollSlots + sops.otrSlots ptext.length))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx23 : rb.x23 = (rb0.sp - 3040#64) + 0x58#64) (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64)
    (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64) (hx27 : rb.x27 = (rb0.sp - 3040#64) + 0xc0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : (otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)) = false →
      EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (if otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) then .panic
       else match otrEncryptPure F K otr ptext none (coinsTapePad tape) with | .error _ => .err | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    let isPan := otr.senderChainKey.index == BitVec.allOnes 32 || sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) (some none) ∗ ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ ptsTo ptPtr dqPt ptext ∗
        CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ m.Heap pa sa ∗
        (if isPan then abortPre else fsEntries dqFs entries) ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x3a4; have _ := hcode; have _ := hven; intro spF isPan
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨tail84, _, htail84⟩
  refine reaches_apply_sub (split_tail84_unack (spF + 0x580#64) htail84) (by sep_frame; exact Entails.rfl) ?_
  have h0_sp : ptsToUninit spF 0x50 = (ptsToUninit spF 0x38 ∗ ptsToUninit (spF + 0x38#64) 8 ∗ ptsToUninit (spF + 0x40#64) 16) := by
    rw [ptsToUninit_add (m := 0x38) (n := 24) (by decide), ptsToUninit_add (addr := spF + 0x38#64) (m := 8) (n := 16) (by decide), add_off spF 0x38#64 8#64 0x40#64]
  have h5d8_sp : ptsToUninit (spF + 0x5d8#64) 0x5a8 =
      (ptsToUninit (spF + 0x5d8#64) 0x298 ∗ ptsToUninit (spF + 0x870#64) 32 ∗ ptsToUninit (spF + 0x890#64) 4 ∗ ptsToUninit (spF + 0x894#64) 0x2ec) := by
    rw [ptsToUninit_add (m := 0x298) (n := 0x310) (by decide), add_off spF 0x5d8#64 0x298#64 0x870#64,
      ptsToUninit_add (addr := spF + 0x870#64) (m := 32) (n := 0x2f0) (by decide), add_off spF 0x870#64 32#64 0x890#64,
      ptsToUninit_add (addr := spF + 0x890#64) (m := 4) (n := 0x2ec) (by decide), add_off spF 0x890#64 4#64 0x894#64]
  refine reaches_apply_sub (Entails.of_eq h0_sp) (by sep_frame; exact Entails.rfl) (reaches_apply_sub (Entails.of_eq h5d8_sp) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x23 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x27 := spF + 0xc0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx23 hx25 hx26 hx27 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx23, hx25, hx26, hx27, hx28, hx29]
  rw [hr]; dsimp only [EncryptLocals, spF]; sym_steps
  refine reaches_step_bl_otr 0x3a4 (pl.atomAddr encryptAtom.id + 0x3a8#64) (Or.inl rfl) hcode hven ?_; sym_bind_regs rCall
  refine reaches_apply_sub (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 3040#64) + 0x40#64) _ _).symm)
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  refine forget_unack_580_to_600 (rb0.sp - 3040#64) rfl rfl ?_ rfl (by sep_frame; exact Entails.rfl) ?_; · simp [htail84]
  have hpan_sp := otr_panic_or_ok_split (sops := sops) (tape := tape) hpan_dom; let spF0 := rb0.sp - 3040#64
  have hsimd_c : SimdCsEq rb0 rCall := by dsimp only [SimdCsEq, rCall]; exact hsimd
  have hsp_al : rCall.sp.toNat % 16 = 0 := by change (rb0.sp - 3040#64).toNat % 16 = 0; clear * - hsp0 hf_le; bv_omega
  have h580_al : (spF0 + 0x580#64).toNat % 8 = 0 := by dsimp only [spF0]; clear * - hsp0 hf_le; bv_omega
  have h580_120 : (spF0 + 0x580#64).toNat + 120 ≤ 2 ^ 64 := by dsimp only [spF0]; clear * - hf_le; bv_omega
  have h288_al : (spF0 + 0x288#64).toNat % 8 = 0 := by dsimp only [spF0]; clear * - hsp0 hf_le; bv_omega
  have h288_200 : (spF0 + 0x288#64).toNat + 200 ≤ 2 ^ 64 := by dsimp only [spF0]; clear * - hf_le; bv_omega
  refine Reaches.mono_pre ?_ (reaches_otr_encrypt_at_entry (m := m) (rb := rCall) (cap := rem) (pa := pa) (sa := sa)
    (sretPtr := spF0 + 0x580#64) (selfPtr := spF0 + 0x288#64) (ptPtr := ptPtr) (localAddrOptPtr := 0#64) (remoteAddrPtr := remotePtr)
    (nextPtr := nextPtr) (dqPt := dqPt) (dqTape := dqTape) (addrOwn := emp) (PostOnly := fsEntries dqFs entries) (serializedAddrs := none) (isPanic := isPan)
    (Frame := ptsToUninit sretPtr 248 ∗ ptsToUninit spF0 0x38 ∗ ptsToU64 (spF0 + 0x38#64) .full (spF0 + 0x288#64) ∗
      ptsToU64 (spF0 + 0x40#64) .full (spF0 + 0x350#64) ∗ ptsToU64 (spF0 + 0x48#64) .full (spF0 + 0xc0#64) ∗ ptsToU64 (spF0 + 0x50#64) .full (spF0 + 0x128#64) ∗
      EncryptLocals pl spF0 ptPtr (BitVec.ofNat 64 ptext.length) remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF0 + 0x110#64) .full [] ∗
      SessionStructureOwn m.Block (spF0 + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF0 + 0x280#64) .full (spF0 + 0x128#64) ∗
      IdentityKeyAt (spF0 + 0x350#64) .full remoteIk ∗ ptsToUninit (spF0 + 0x370#64) 248 ∗ EncryptPollSlots spF0 1#8 futPtr0 futVt0 wakerVt ∗
      ptsToUninit (spF0 + 0x4a0#64) 216 ∗ ptsToUninit (spF0 + 0x578#64) 8 ∗ ptsToUninit (spF0 + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF0 + 0xb80#64) rb0 ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗
      DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗ fdCredit 1 ∗ Frame)
    hproto hs hsp_al (by omega) rfl rfl rfl rfl rfl rfl h580_al h580_120 h288_al h288_200 hpt_lt hpqr_le (by omega) (by omega) (Or.inl ⟨rfl, rfl, rfl⟩)
    (by rcases hpan_sp with ⟨hp1, hp2⟩ | ⟨hp1, hi_ne, hpf⟩
        · exact Or.inl ⟨hp1, hp2⟩
        · refine Or.inr ⟨hp1, hi_ne, hpf, fun rb' pa' sa' hcs hpa' hsa' => ?_⟩
          have hwand := hwand hp1; rw [hp1] at hwand; simp only [Bool.false_eq_true, ↓reduceIte] at hwand
          rw [show rCall.x30 = pl.atomAddr encryptAtom.id + 0x3a8#64 from rfl, show rCall.sp = spF0 from rfl]
          refine Reaches.mono_pre ?_ (encrypt_unack_some_none_post_otr (rb := rb') (pa' := pa') (sa' := sa') (paOrig := paOrig) (saOrig := saOrig) (ptLen := BitVec.ofNat 64 ptext.length) (nextPtr := nextPtr) (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (Frame := Frame)
            hpl hctx hm hproto hs hsp0 hf_le (by omega) hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd
            (by omega) (by omega) (by omega) (by omega) hcs.sp_eq hcs.x19_eq hcs.x20_eq hcs.x25_eq hcs.x26_eq hcs.x28_eq hcs.x29_eq (simdCsEq_step hsimd_c hcs) hwand)
          dsimp only [spF0]; simp only [emp_sepConj]; sep_cancel))
  rw [show rCall.sp = spF0 from rfl]; dsimp only [EncryptLocals, spF0, isPan]; simp only [BitVec.add_assoc, BitVec.reduceAdd, emp_sepConj]; sep_cancel

/-! ## 3. PreKey Prep Sub-Steps (`+0x714..+0x8cc`) -/

set_option maxHeartbeats 400000 in
theorem encrypt_opt_map_kyber_89c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {SliceBorrow Frame : SepProp} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {wCtPtr wCtLen wKpk : BitVec 64} {dqCt : Dfrac} {kpkId : Option (BitVec 32)} {kyberCtOpt : Option (List (BitVec 8))}
    {post : BitVec 64 → SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ Runtime.Spec.RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (_hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 64 + m.mallocStackNeed ≤ rem)
    (hct_le : ∀ bs, kyberCtOpt = some bs → bs.length ≤ 65536)
    (hwKpk0 : wKpk.getLsbD 0 = kpkId.isSome) (hwKpkHi : ∀ id, kpkId = some id → (wKpk >>> 32).truncate 32 = id)
    (hct_n : kyberCtOpt = none → wCtPtr = 0#64 ∧ SliceBorrow = emp)
    (hct_s : ∀ ctBs, kyberCtOpt = some ctBs → wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)
    (hpa : 1200000 ≤ pa) (hsa : 64 ≤ sa)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx8 : rb.x8 = 0#64) (hx23 : rb.x23 = wCtPtr) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ (rb8 : MachineRegs) (pa1 sa1 : Nat), CalleeSavedPreserved rb rb8 → SimdCsEq rb0 rb8 →
      pa - 1200000 ≤ pa1 → sa - 64 ≤ sa1 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x8cc#64)
        (ctx ∗ regsOwn rb8 ∗ StackBelow (rb0.sp - 3040#64) rem ∗
          ptsToUninit ((rb0.sp - 3040#64) + 0x18#64) 8 ∗ ptsToUninit ((rb0.sp - 3040#64) + 0x28#64) 8 ∗
          ptsToUninit ((rb0.sp - 3040#64) + 0x580#64) 24 ∗
          OptKyberPayloadOwn m.Block ((rb0.sp - 3040#64) + 0x8a0#64) .full
            (match kpkId, kyberCtOpt with | some id, some bs => some ⟨id, bs⟩ | _, _ => none) ∗
          SliceBorrow ∗ m.Heap pa1 sa1 ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x89c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗
        ptsToU64 (spF + 0x18#64) .full wCtLen ∗ ptsToU64 (spF + 0x28#64) .full wKpk ∗
        ptsToUninit (spF + 0x580#64) 4 ∗ ptsToUninit (spF + 0x584#64) 4 ∗
        ptsToUninit (spF + 0x588#64) 8 ∗ ptsToUninit (spF + 0x590#64) 8 ∗
        ptsToUninit (spF + 0x8a0#64) 24 ∗ SliceBorrow ∗ m.Heap pa sa ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have hven := hpl.no_veneers encryptAtom.id 0x8c8; have _ := hcode; have _ := hven; intro spF
  have hs8a0 : ((rb0.sp - 3040#64) + 0x8a0#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have hp0 : optMapKyberPhysCost none ≤ pa := Nat.zero_le _; have hs0 : optMapKyberSlotsCost none ≤ sa := Nat.zero_le _
  have hr : rb = ({ rb with sp := spF, x8 := 0#64, x23 := wCtPtr }) := by cases rb; dsimp only at hsp hx8 hx23 ⊢; rw [hsp, hx8, hx23]
  rw [hr]; dsimp only [spF]; sym_branch hcbz23
  · have hkc_n : kyberCtOpt = none := by cases hkc : kyberCtOpt with | none => rfl | some bs => exact False.elim ((hct_s bs hkc).1 (beq_iff_eq.mp hcbz23))
    sym_steps to 0x8c8; sym_bind_regs rPre
    have hcsPre : CalleeSavedPreserved rb rPre := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpack0 : ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full 0#64 = OptKyberSrcOwn ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none := by
      dsimp only [OptKyberSrcOwn]; rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]
    refine reaches_apply_sub (Entails.of_eq hpack0) (by sep_frame; exact Entails.rfl) ?_
    sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none pa sa hpl hctx hrt hm)
    sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
    have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
    dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map, Nat.sub_zero]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x18#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x28#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl) ?_))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 4 4 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 4#64 = (rb0.sp - 3040#64) + 0x584#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 16#64 = (rb0.sp - 3040#64) + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))
    refine Reaches.mono_pre ?_ (hcont rb8 pa sa hcs8 (simdCsEq_step hsimd hcs8) (by omega) (by omega))
    rw [hkc_n]; cases kpkId <;> { dsimp only; simp only [Nat.reduceAdd]; sep_cancel }
  · have ⟨ctBs, hkc_s⟩ : ∃ bs, kyberCtOpt = some bs := by cases hkc : kyberCtOpt with | none => exact False.elim ((beq_eq_false_iff_ne.mp hcbz23) (hct_n hkc).1) | some bs => exact ⟨bs, rfl⟩
    rcases hct_s ctBs hkc_s with ⟨hwne, hwbnd, hwlen, hsb_eq⟩; have hbs65 : ctBs.length ≤ 65536 := hct_le ctBs hkc_s
    sym_steps to 0x8a4; sym_branch htbz9
    · have hkpk_n : kpkId = none := by cases hk : kpkId with | none => rfl | some id => rw [hk] at htbz9; simp at htbz9
      sym_steps to 0x8c8; sym_bind_regs rPre
      have hcsPre : CalleeSavedPreserved rb rPre := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hpack0 : ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full 0#64 = OptKyberSrcOwn ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none := by
        dsimp only [OptKyberSrcOwn]; rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]
      refine reaches_apply_sub (Entails.of_eq hpack0) (by sep_frame; exact Entails.rfl) ?_
      sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt none pa sa hpl hctx hrt hm)
      sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
      have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      dsimp only [OptKyberSrcOwn, optMapKyberPhysCost, optMapKyberSlotsCost, Option.map, Nat.sub_zero]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x18#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x28#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl) ?_))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 4 4 (by decide) (by rw [add_off _ 0x580#64 4#64 0x584#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by rw [add_off _ 0x580#64 8#64 0x588#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [add_off _ 0x580#64 16#64 0x590#64]; sep_frame; exact Entails.rfl) ?_))
      refine Reaches.mono_pre ?_ (hcont rb8 pa sa hcs8 (simdCsEq_step hsimd hcs8) (by omega) (by omega)); rw [hkpk_n]; simp only [Nat.reduceAdd]; sep_cancel
    · have ⟨id, hkpk_s⟩ : ∃ id, kpkId = some id := by cases hk : kpkId with | none => rw [hk] at htbz9; simp at htbz9 | some id => exact ⟨id, rfl⟩
      have hid_eq := hwKpkHi id hkpk_s; have hpc := mallocPhysCost_le_linear ctBs.length; have hsc := mallocSlotsCost_le_const ctBs.length
      have hmax : ctBs.length ≤ MAX_MALLOC_REQ := by dsimp only [MAX_MALLOC_REQ]; omega
      have hps_s : optMapKyberPhysCost (some (id, wCtPtr, ctBs)) ≤ pa := by dsimp only [optMapKyberPhysCost]; split <;> omega
      have hss_s : optMapKyberSlotsCost (some (id, wCtPtr, ctBs)) ≤ sa := by dsimp only [optMapKyberSlotsCost]; split <;> omega
      sym_steps to 0x8c8; sym_bind_regs rPre
      have hcsPre : CalleeSavedPreserved rb rPre := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hpackS : (ptsToU32 ((rb0.sp - 3040#64) + 0x580#64) .full ((wKpk >>> 32).truncate 32) ∗
          ptsToU64 ((rb0.sp - 3040#64) + 0x588#64) .full wCtPtr ∗ ptsToU64 ((rb0.sp - 3040#64) + 0x590#64) .full wCtLen ∗ SliceBorrow) ⊢
          OptKyberSrcOwn ((rb0.sp - 3040#64) + 0x580#64) .full dqCt (some (id, wCtPtr, ctBs)) := by
        dsimp only [OptKyberSrcOwn]; rw [hsb_eq, hwlen, hid_eq, pure_eq_emp ⟨hwne, hwbnd, hmax⟩, emp_sepConj]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
      refine reaches_apply_sub hpackS (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
      sym_call (opt_map_kyber_atom_ok m ((rb0.sp - 3040#64) + 0x8a0#64) ((rb0.sp - 3040#64) + 0x580#64) .full dqCt (some (id, wCtPtr, ctBs)) pa sa hpl hctx hrt hm)
      sym_bind_regs rb8; have hcs := ‹CalleeSavedPreserved rPre _›
      have hcs8 : CalleeSavedPreserved rb rb8 := ⟨rfl, rfl, rfl, rfl, hx23.symm, rfl, rfl, rfl, rfl, rfl, rfl, hsp.symm, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
      dsimp only [OptKyberSrcOwn, Option.map]; sym_open_inv; simp only [BitVec.add_assoc, BitVec.reduceAdd]
      refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x18#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x28#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_u32 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl) ?_))))
      refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 4 4 (by decide) (by rw [add_off _ 0x580#64 4#64 0x584#64]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 8 (by decide) (by rw [add_off _ 0x580#64 8#64 0x588#64]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 16 8 (by decide) (by rw [add_off _ 0x580#64 16#64 0x590#64]; sep_frame; exact Entails.rfl) ?_))
      refine Reaches.mono_pre ?_ (hcont rb8 (pa - optMapKyberPhysCost (some (id, wCtPtr, ctBs))) (sa - optMapKyberSlotsCost (some (id, wCtPtr, ctBs))) hcs8 (simdCsEq_step hsimd hcs8) (by dsimp only [optMapKyberPhysCost]; split <;> omega) (by dsimp only [optMapKyberSlotsCost]; split <;> omega))
      rw [hkpk_s, hkc_s, hsb_eq]; simp only [Nat.reduceAdd]; sep_cancel

theorem encryptLocals_borrow_f0_f8 (pl : LinkPlacement) (spF ptPtr ptLen remotePtr localPtr sessPtr idPtr : BitVec 64) :
    EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ⊢
      (ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) ∗
      ((ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) -∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr) := by
  let R : SepProp :=
    ptsToU64 (spF + 0x58#64) .full 0#64 ∗ ptsToU32 (spF + 0x60#64) .full 0#32 ∗
    ptsToUninit (spF + 0x64#64) 4 ∗ ptsToU64 (spF + 0x68#64) .full ptPtr ∗
    ptsToU64 (spF + 0x70#64) .full ptLen ∗ ptsToU64 (spF + 0x78#64) .full remotePtr ∗
    ptsToU64 (spF + 0x80#64) .full localPtr ∗ ptsToU64 (spF + 0x88#64) .full sessPtr ∗
    ptsToU64 (spF + 0x90#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
    ptsToU64 (spF + 0x98#64) .full idPtr ∗ ptsToU64 (spF + 0xa0#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
    ptsToU64 (spF + 0xa8#64) .full (spF + 0xb6f#64) ∗ ptsToU64 (spF + 0xb0#64) .full ptPtr ∗
    ptsToU64 (spF + 0xb8#64) .full ptLen ∗ ptsToU64 (spF + 0xc0#64) .full remotePtr ∗
    ptsToU64 (spF + 0xc8#64) .full localPtr ∗ ptsToU64 (spF + 0xd0#64) .full sessPtr ∗
    ptsToU64 (spF + 0xd8#64) .full (pl.atomAddr sessionStoreVtAtom.id) ∗
    ptsToU64 (spF + 0xe0#64) .full idPtr ∗ ptsToU64 (spF + 0xe8#64) .full (pl.atomAddr identityStoreVtAtom.id) ∗
    ptsToUninit (spF + 0xfc#64) 4 ∗ ptsToU64 (spF + 0x100#64) .full (spF + 0xb6f#64) ∗
    ptsToU64 (spF + 0x108#64) .full remotePtr
  have h1 : EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ⊢
      (ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) ∗ R := by
    dsimp only [EncryptLocals, R]; sep_perm
  have h2 : R ∗ (ptsToU64 (spF + 0xf0#64) .full 0#64 ∗ ptsToU32 (spF + 0xf8#64) .full 0#32) ⊢
      EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr := by
    dsimp only [EncryptLocals, R]; sep_perm
  exact Entails.trans h1 (sepConj_mono_right _ (sepImp_intro h2))

private def enc714Atom : CodeAtom :=
  { id := { unit := "__enc_sub", idx := 0x714 }, align := 4,
    relocs := [{ offset := 0x1c, kind := .adrpHi21, target := .sym maxLogLevelFilterSym false, addend := 0 }],
    bytes := [
      0xb940fbe8#32, 0xf9407be9#32, 0x6b08003f#32, 0x1a9f27e8#32,
      0xeb09001f#32, 0x1a9fa7e9#32, 0x1a890109#32, 0x90000008#32, 0x360005a9#32 ].flatMap leBytes32 }
set_option maxRecDepth 100000 in
private theorem enc714Atom_ok : checkSubCodeAtom encryptAtom enc714Atom 0x714 = true := by decide

private theorem eval_cset_730 {t tvSec : BitVec 64}
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) :
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (if (tvSec + 2592000#64 == 0#64) = true then t
      else
        BitVec.zeroExtend 64 (BitVec.truncate 32
          (if (0#64 : BitVec 64).sle (tvSec + 2592000#64) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
          else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)))) = 0#64 := by
  have ⟨hp1, hp2⟩ := add_2592000_pos htv0 htv_lt
  have hsle : (0#64 : BitVec 64).sle (tvSec + 2592000#64) = true := by
    rw [BitVec.sle_eq_not_slt, hp1]; exact Bool.not_false
  rw [beq_eq_false_iff_ne.mpr hp2, hsle]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.setWidth_zero]

private theorem step_714_partB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Frame : SepProp} {rb0 r730 : MachineRegs} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl)
    (hsp : r730.sp = rb0.sp - 3040#64) (hx9 : r730.x9 = 0#64) (hsimd : SimdCsEq rb0 r730)
    (hcont : ∀ r7e8 : MachineRegs,
      r7e8.sp = rb0.sp - 3040#64 → r7e8.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) →
      r7e8.x19 = r730.x19 → r7e8.x20 = r730.x20 → r7e8.x22 = r730.x22 → r7e8.x23 = r730.x23 →
      r7e8.x24 = r730.x24 → r7e8.x25 = r730.x25 → r7e8.x26 = r730.x26 → r7e8.x28 = r730.x28 → r7e8.x29 = r730.x29 → SimdCsEq rb0 r7e8 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
        (ctx ∗ regsOwn r7e8 ∗ Frame) post) :
    Reaches onExit ((shiftAtomPl pl encryptAtom.id enc714Atom.id 0x714).atomAddr enc714Atom.id + 0x1c#64)
      (ctx ∗ regsOwn r730 ∗ Frame) post := by
  let plSub := shiftAtomPl pl encryptAtom.id enc714Atom.id 0x714
  have hsub : ctx ⊢ CodeAtomLoaded enc714Atom plSub := Entails.trans (ctx_encrypt_code hctx) (codeAtomLoaded_subAtom enc714Atom_ok)
  refine reaches_pers_extract hsub ?_
  have hr730 : r730 = { r730 with sp := rb0.sp - 3040#64, x9 := 0#64 } := by
    cases r730; dsimp only at hsp hx9 ⊢; rw [hsp, hx9]
  rw [hr730]; sym_steps to 0xd4; sym_bind_regs r7e8
  have hpc7e8 : plSub.atomAddr enc714Atom.id + 0xd4#64 = pl.atomAddr encryptAtom.id + 0x7e8#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]; bv_omega
  rw [hpc7e8]
  exact Reaches.mono_pre (by sep_cancel)
    (hcont r7e8 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r7e8]; exact hsimd))

theorem step_714_to_7e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Frame : SepProp} {rb0 rb : MachineRegs} {tvSec z64 : BitVec 64} {z32 : BitVec 32} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (htv0 : 0 ≤ tvSec.toInt) (htv_lt : tvSec.toInt + 2592000 < 2 ^ 63) (hz64 : z64 = 0#64) (hz32 : z32 = 0#32)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx0 : rb.x0 = tvSec + 2592000#64) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r7e8 : MachineRegs,
      r7e8.sp = rb0.sp - 3040#64 → r7e8.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) →
      r7e8.x19 = rb.x19 → r7e8.x20 = rb.x20 → r7e8.x22 = rb.x22 → r7e8.x23 = rb.x23 →
      r7e8.x24 = rb.x24 → r7e8.x25 = rb.x25 → r7e8.x26 = rb.x26 → r7e8.x28 = rb.x28 → r7e8.x29 = rb.x29 → SimdCsEq rb0 r7e8 →
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
        (ctx ∗ regsOwn r7e8 ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full z64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full z32 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x714#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full z64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full z32 ∗ Frame) post := by
  subst hz64 hz32
  have _ := hsp0; have _ := hf_le
  let plSub := shiftAtomPl pl encryptAtom.id enc714Atom.id 0x714
  have hsub : ctx ⊢ CodeAtomLoaded enc714Atom plSub := Entails.trans (ctx_encrypt_code hctx) (codeAtomLoaded_subAtom enc714Atom_ok)
  refine reaches_pers_extract hsub ?_
  rw [show pl.atomAddr encryptAtom.id + 0x714#64 = plSub.atomAddr enc714Atom.id from (shiftAtomPl_atomAddr_self pl encryptAtom.id enc714Atom.id 0x714).symm]
  have hr : rb = { rb with sp := rb0.sp - 3040#64, x0 := tvSec + 2592000#64 } := by cases rb; dsimp only at hsp hx0 ⊢; rw [hsp, hx0]
  rw [hr]; sym_steps to 0x1c
  sym_generalize_regs r730 keeping [sp, x9, x19, x20, x22, x23, x24, x25, x26, x28, x29, v8, v9, v10, v11, v12, v13, v14, v15]
    as [hsp7, hx9_raw, g19, g20, g22, g23, g24, g25, g26, g28, g29, gv8, gv9, gv10, gv11, gv12, gv13, gv14, gv15]
  have hsimd7 : SimdCsEq rb0 r730 := by
    obtain ⟨e8, e9, e10, e11, e12, e13, e14, e15⟩ := hsimd
    exact ⟨congrArg (·.truncate 64) gv8 |>.trans e8, congrArg (·.truncate 64) gv9 |>.trans e9,
      congrArg (·.truncate 64) gv10 |>.trans e10, congrArg (·.truncate 64) gv11 |>.trans e11,
      congrArg (·.truncate 64) gv12 |>.trans e12, congrArg (·.truncate 64) gv13 |>.trans e13,
      congrArg (·.truncate 64) gv14 |>.trans e14, congrArg (·.truncate 64) gv15 |>.trans e15⟩
  refine Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
    (step_714_partB (r730 := r730) (Frame := ptsToU64 ((rb0.sp - 3040#64) + 0xf0#64) .full 0#64 ∗ ptsToU32 ((rb0.sp - 3040#64) + 0xf8#64) .full 0#32 ∗ Frame)
      hctx hsp7 (hx9_raw.trans (eval_cset_730 htv0 htv_lt)) hsimd7 fun r7e8 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 =>
      hcont r7e8 a1 a2 (a3.trans g19) (a4.trans g20) (a5.trans g22) (a6.trans g23)
        (a7.trans g24) (a8.trans g25) (a9.trans g26) (a10.trans g28) (a11.trans g29) a12)

theorem step_7e8_to_89c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {Frame : SepProp} {rb0 rb : MachineRegs} {regId : BitVec 32} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hmaxLog : ctx ⊢ Protocol.DefsSpecsWire.MaxLogOffCtx pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx8 : rb.x8 = Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym)) (hsimd : SimdCsEq rb0 rb)
    (hcont : ∀ r89c : MachineRegs,
      r89c.sp = rb0.sp - 3040#64 → r89c.x19 = rb.x19 → r89c.x20 = rb.x20 → r89c.x22 = rb.x22 →
      r89c.x23 = rb.x23 → r89c.x24 = rb.x24 → r89c.x25 = rb.x25 → r89c.x26 = rb.x26 →
      r89c.x27 = (rb0.sp - 3040#64) + 0xc0#64 → r89c.x28 = rb.x28 → r89c.x29 = rb.x29 → SimdCsEq rb0 r89c →
      let spF := rb0.sp - 3040#64
      Reaches onExit (pl.atomAddr encryptAtom.id + 0x89c#64)
        (ctx ∗ regsOwn r89c ∗ ptsToU32 (spF + 0x14#64) .full regId ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
          ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x7e8#64)
      (ctx ∗ regsOwn rb ∗ ptsToUninit (spF + 0x14#64) 4 ∗ ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗
        ptsToU32 (spF + 0x27c#64) (.own Qp.half) regId ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ Frame) post := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; have _ := hsp0; have _ := hf_le; intro spF
  refine reaches_pers_extract hmaxLog ?_; dsimp only [Protocol.DefsSpecsWire.MaxLogOffCtx]
  refine reaches_ptsTo_lt_pow64 (ptr := pl.symAddr maxLogLevelFilterSym) (bs := leBytes64 0#64) (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) fun hlog_va => ?_
  have hr : rb = { rb with sp := rb0.sp - 3040#64, x8 := Arm64.Obj.pageOf (pl.symAddr maxLogLevelFilterSym) } := by cases rb; dsimp only at hsp hx8 ⊢; rw [hsp, hx8]
  rw [hr]; dsimp only [maxLogLevelFilterSym, spF] at hlog_va ⊢; sym_steps to 0x89c; sym_bind_regs r89c
  (apply reaches_clean_ctx ctx; (case h => infer_instance); (case hdup => sep_cancel))
  exact Reaches.mono_pre (by dsimp only [ptsToU64, ptsToU32]; sep_cancel)
    (hcont r89c rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r89c]; exact hsimd))

theorem unack_ct_words (spF : BitVec 64) (dqCt : Dfrac) (SliceBorrow : SepProp)
    (kyberCtOpt : Option (List (BitVec 8))) (ctSlice : Option (BitVec 64 × List (BitVec 8)))
    (hslice_rel : kyberCtOpt.casesOn (ctSlice = none ∧ SliceBorrow = emp) (fun bs => ∃ p, ctSlice = some (p, bs) ∧ SliceBorrow = ptsTo p dqCt bs)) :
    (ctSlice.casesOn (∃ₛ tail8 : List (BitVec 8), ⌜tail8.length = 8⌝ ∗ ptsToU64 (spF + 0x5c0#64) .full 0#64 ∗ ptsTo (spF + 0x5c8#64) .full tail8)
      (fun (ctPtr, ctBs) => ⌜ctPtr ≠ 0#64 ∧ ctBs.length < 2 ^ 63 ∧ ctPtr.toNat + ctBs.length ≤ 2 ^ 64⌝ ∗ ptsToU64 (spF + 0x5c0#64) .full ctPtr ∗ ptsToU64 (spF + 0x5c8#64) .full (BitVec.ofNat 64 ctBs.length))) ⊢
      ∃ₛ wCtPtr wCtLen : BitVec 64, ⌜kyberCtOpt.casesOn (wCtPtr = 0#64 ∧ SliceBorrow = emp) (fun ctBs => wCtPtr ≠ 0#64 ∧ wCtPtr.toNat + ctBs.length ≤ 2 ^ 64 ∧ wCtLen = BitVec.ofNat 64 ctBs.length ∧ SliceBorrow = ptsTo wCtPtr dqCt ctBs)⌝ ∗
        ptsToU64 (spF + 0x5c0#64) .full wCtPtr ∗ ptsToU64 (spF + 0x5c8#64) .full wCtLen := by
  rcases kyberCtOpt with _ | ctBs
  · rcases hslice_rel with ⟨hcs_n, hsb⟩; subst hcs_n; dsimp only; refine sepExists_elim fun tail8 => pure_sepConj_elim_left fun hl8 => ?_
    rw [split_ptsTo_word64 (spF + 0x5c8#64) (n := 0) hl8, show tail8.drop 8 = [] by apply List.eq_nil_of_length_eq_zero; simp [hl8], Carbon.ptsTo_nil, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE tail8 0))
    exact pure_sepConj_intro_left ⟨rfl, hsb⟩ Entails.rfl
  · rcases hslice_rel with ⟨ctPtr, hcs_s, hsb⟩; subst hcs_s; dsimp only; refine pure_sepConj_elim_left fun ⟨hne, _, hbnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ ctPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 ctBs.length))
    exact pure_sepConj_intro_left ⟨hne, hbnd, rfl, hsb⟩ Entails.rfl

end LibsignalBinary.Proofs.Cli.RatchetEncrypt6b
