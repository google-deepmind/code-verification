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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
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
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt4
import LibsignalBinary.Proofs.Cli.RatchetEncrypt5a
import GeneratedLean.CliAtoms

/-!
# `libsignal_cli_ratchet::encrypt` OTR Bridge & Non-PreKey Branches (`Cli.RatchetEncrypt6a`)

Proves `reaches_otr_encrypt_at_entry`, unacknowledged-prekey byte/word splitters, and the `none` /
`some none` post-OTR branches for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048

public section

namespace LibsignalBinary.Proofs.Cli.RatchetEncrypt6a

open Arm64
open Arm64.Process (ProcessOutcome)
open Carbon (CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow emp emp_sepConj fdCredit fsEntries ptsTo ptsToU128 ptsToU32 ptsToU64 ptsToUninit ptsToUninit_add ptsTo_append pure_sepConj_elim_left pure_sepConj_intro_left regsOwn sepConj sepConj_assoc sepConj_emp sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro sepImp_mp)
open Carbon.ObjLink (LinkPlacement)
open CryptoGames.LibsignalSession (ShaCompress PublicKey IdentityKey OutgoingTripleRatchet)
open CryptoGames.LibsignalSessionApi (KyberPayload)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1 spqrDeps spqrHkdfWith sendPanicsB)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord SignalProtocolErrorAnyOwn SignalMessageOwn SignalMessageResultOwn RustVecVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData SessionStructureOwn OutgoingTripleRatchetOwn)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.HrmSpecs (DirChanges HrmEval)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement CliHrmLoadedCtx reaches_of_sampleNttStuck)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressOwn CliAddressRef OptPreKeyIdAt CiphertextMessageVal CiphertextMessageOwn PollReadyCiphertextResultOwn DirOwn CliHwStorageInv)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocolLayout (serializeProtocolAddresses UnackItemsResultOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol (CliProtocolModelOps CliExtProtocol)
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 (applyOtrProto)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (DirValidRead identitiesDirBytes)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr (OtrValidAddrs otrEncryptCoinsAtom coinsTapePad spqrSendTapeAfter spqrSendNextPtrAfter otrEncryptPure otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30 CliStoresSpqrOps CliExtStoresSpqr)
open LibsignalBinary.Proofs.Cli.RatchetDefs (encryptAtom ctx_encrypt_code aesHwStorageInv_of_ptsTo ratchetEncFinish)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (SimdCsEq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1 (SavedRegs96 IsVecCapWord split_ptsTo_word64 split_ptsTo_word128 reaches_materialize_uninit reaches_ptsTo_lt_pow64 reaches_blr_call relocHead_speAny relocHead_signalMessage)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2 (speOwn_to_any spe_copy_tag_own reaches_forget_ptsTo_len reaches_forget_u64)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3 (readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16 ptsToU128_pair_eq reaches_apply_sub OptOtrSlotOwn EncryptLocals EncryptPollSlots encrypt_cleanup_err)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt4 (reaches_pers_extract cliAddressOwn_as_ref sepImp_mp_swap split_ptsTo_40_off8)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5a (split_ptsTo_48_hdr split_ptsTo_112)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt5 (EncryptFinishCore EncryptExitPost encrypt_trust_and_finish)
open LibsignalBinary.Generated.Cli (cst8Atom lanon_003f00a79e91920624d59726495b7b90_51Atom)

attribute [local simp]
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16
  otrEncryptCoinsSpec_frameX16 otrEncryptCoinsSpec_frameX30
attribute [local irreducible] CliHwStorageInv

/-! ## 1. `otr_encrypt_coins` Entry Bridge & Word/Slice Helpers -/

theorem reaches_otr_encrypt_at_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre addrOwn PostOnly Frame : SepProp} {rb : MachineRegs} {cap pa sa : Nat}
    {sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr : BitVec 64}
    {dqPt dqTape : Dfrac} {otr : OutgoingTripleRatchet (List (BitVec 8))}
    {ptext : List (BitVec 8)} {serializedAddrs : Option (List (BitVec 8))} {tape : List (BitVec 8)}
    {isPanic : Bool} {post : BitVec 64 → SepProp}
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp : rb.sp.toNat % 16 = 0) (hstk : sops.otrStack ≤ cap)
    (hx0 : rb.x0 = sretPtr) (hx1 : rb.x1 = selfPtr) (hx2 : rb.x2 = ptPtr) (hx3 : rb.x3 = BitVec.ofNat 64 ptext.length)
    (hx4 : rb.x4 = localAddrOptPtr) (hx5 : rb.x5 = remoteAddrPtr)
    (hsr_al : sretPtr.toNat % 8 = 0) (hsr_120 : sretPtr.toNat + 120 ≤ 2 ^ 64)
    (hsf_al : selfPtr.toNat % 8 = 0) (hsf_200 : selfPtr.toNat + 200 ≤ 2 ^ 64)
    (hpt_lt : ptext.length < 2 ^ 30) (hpqr_le : otr.pqrState.length ≤ 300000)
    (hpa : sops.otrPhys ptext.length ≤ pa) (hsa : sops.otrSlots ptext.length ≤ sa)
    (haddr : OtrValidAddrs m.Block localAddrOptPtr remoteAddrPtr serializedAddrs addrOwn)
    (hpan_or_ok : (isPanic = true ∧ (sops.otrPqrValid otr.pqrState ∧
        (sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
          (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
            (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧ otr.senderChainKey.index = BitVec.allOnes 32))))) ∨
      (isPanic = false ∧
        (sops.otrPqrValid otr.pqrState ∧ otr.senderChainKey.index ≠ BitVec.allOnes 32) ∧
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false ∧
        ∀ (rb' : MachineRegs) (pa' sa' : Nat), CalleeSavedPreserved rb rb' →
          pa - sops.otrPhys ptext.length ≤ pa' → sa - sops.otrSlots ptext.length ≤ sa' →
          Reaches onExit rb.x30
            (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
              (match otrEncryptPure F K otr ptext serializedAddrs (coinsTapePad tape) with
               | .ok (sm, otr') => SignalMessageResultOwn m.Block sretPtr .full (.ok (sm, serializedAddrs)) ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr'
               | .error err => SignalMessageResultOwn m.Block sretPtr .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr) ∗
              ptsTo ptPtr dqPt ptext ∗ addrOwn ∗ CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
                (spqrSendTapeAfter F K otr.pqrState tape) ∗ CliHwStorageInv pl ∗ m.Heap pa' sa' ∗ PostOnly ∗ Frame) post)) :
    Reaches onExit (pl.atomAddr otrEncryptCoinsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit sretPtr 120 ∗ OutgoingTripleRatchetOwn m.Block selfPtr .full otr ∗
        ptsTo ptPtr dqPt ptext ∗ addrOwn ∗ CoinsState pl dqTape nextPtr tape ∗ CliHwStorageInv pl ∗ m.Heap pa sa ∗
        (if isPanic then abortPre else PostOnly) ∗ Frame) post := by
  refine reaches_ptsTo_lt_pow64 (ptr := ptPtr) (bs := ptext) (by sep_frame; exact Entails.rfl) fun hpt_pow => ?_
  have hvalid : sops.otrPqrValid otr.pqrState := by rcases hpan_or_ok with ⟨_, hv, _⟩ | ⟨_, ⟨hv, _⟩, _, _⟩ <;> exact hv
  by_cases hterm : sops.spqrSendTerminates otr.pqrState (coinsTapePad tape)
  · rcases hpan_or_ok with ⟨hisPanic, _, hpan⟩ | ⟨hisPanic, ⟨_, hidx_ne⟩, hpan_f, hcont⟩
    · rw [hisPanic]; simp only [↓reduceIte]
      have hcall := hs.otr_encrypt_coins_panic rb sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
        dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa cap haddr hsp hstk hx0 hx1 hx2 hx3 hx4 hx5
        hsr_al hsr_120 hsf_al hsf_200 hpt_pow hpt_lt hpqr_le hvalid hterm (hpan hterm) hpa hsa
      exact Reaches.mono_post (fun _ => pure_sepConj_elim_left False.elim)
        (Reaches.mono_pre (by sep_perm) (Reaches.frame Frame hcall))
    · rw [hisPanic]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine reaches_blr_call (rb := rb) (cap := cap) (nextPc := rb.x30)
        (Frame := PostOnly ∗ Frame)
        (hs.otr_encrypt_coins_ok sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr dqPt dqTape otr ptext addrOwn serializedAddrs tape pa sa haddr)
        hsp rfl hstk
        (by dsimp only [ExtDepsStoresSpqr.otrEncryptCoinsSpec]
            rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hx5, hsr_al, hsr_120, hsf_al, hsf_200, hpt_pow, hpt_lt, hpqr_le, hvalid, hidx_ne, hterm, hpan_f, hpa, hsa⟩, emp_sepConj]
            sep_frame)
        fun rb' hcs => ?_
      dsimp only [ExtDepsStoresSpqr.otrEncryptCoinsSpec]
      sym_open_inv as ⟨pa', sa', aesSt, hpa', hsa', haes⟩
      refine reaches_apply_sub (aesHwStorageInv_of_ptsTo haes) (by sep_frame; exact Entails.rfl) ?_
      refine Reaches.mono_pre (by unfold CliHwStorageInv; cases otrEncryptPure F K otr ptext serializedAddrs (coinsTapePad tape) with | error _ => dsimp only; sep_perm | ok v => rcases v with ⟨_, _⟩; dsimp only; sep_perm) (hcont rb' pa' sa' hcs hpa' hsa')
  · refine Reaches.mono_pre (by sep_perm) (reaches_pers_extract hproto.excuseCtx ?_)
    have hcall := hs.otr_encrypt_coins_stuck rb sretPtr selfPtr ptPtr localAddrOptPtr remoteAddrPtr nextPtr
      dqPt dqTape otr ptext addrOwn tape pa sa cap hsp hstk hx0 hx1 hx2 hx3 hx4 hx5
      hsr_al hsr_120 hsf_al hsf_200 hpt_pow hpt_lt hpqr_le hvalid hterm hpa hsa
    refine Reaches.bind
      (Reaches.mono_pre (by sep_perm) (Reaches.frame (ExtDepsPlacement.SampleNttExcuseCtx onExit pl ∗ (if isPanic then abortPre else PostOnly) ∗ Frame) hcall))
      fun _ => reaches_of_sampleNttStuck (pl := pl) (by sep_frame; exact Entails.rfl)

@[expose] def ratchetEncFromUnack
    (F : ShaCompress) (K : MlKem) (pops : CliProtocolModelOps) (sops : CliStoresSpqrOps)
    (entries : FsPath → Option FsEntry) (ptext : List (BitVec 8))
    (rName : List (BitVec 8)) (rDev : BitVec 8) (lName : List (BitVec 8)) (lDev : BitVec 8)
    (chIdOwn chIdPeers chSess : DirChanges) (tape : List (BitVec 8))
    (sd : ProtoSessionData) (otr : OutgoingTripleRatchet (List (BitVec 8))) (remoteIk : IdentityKey) :
    HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges) :=
  let padded := coinsTapePad tape
  match pops.unackEval sd with
  | none => .err
  | some none =>
    if otr.senderChainKey.index == BitVec.allOnes 32 ||
        sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then
      .panic
    else
      match otrEncryptPure F K otr ptext none padded with
      | .error _ => .err
      | .ok (sm, otr') =>
        ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr'
  | some (some (opkId, kpkId, tvSec, _tvNsec, bk, kyberCtOpt, spkId)) =>
    if (tvSec + 2592000#64).slt 0#64 then .err
    else
      let kyberOpt : Option KyberPayload :=
        match kpkId, kyberCtOpt with
        | some id, some bs => some ⟨id, bs⟩
        | _, _ => none
      let serAddrs :=
        serializeProtocolAddresses uuidTryParse lName (lDev.zeroExtend 32) rName (rDev.zeroExtend 32)
      if otr.senderChainKey.index == BitVec.allOnes 32 ||
          sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState padded then
        .panic
      else
        match otrEncryptPure F K otr ptext serAddrs padded with
        | .error _ => .err
        | .ok (sm, otr') =>
          match pops.pksmBuild otr'.sessionVersion sd.localRegistrationId
              opkId spkId kyberOpt bk otr'.localIdentityKey sm with
          | .error _ => .err
          | .ok pm =>
            ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.preKey pm serAddrs) remoteIk otr'

theorem split_ptsTo_word32 (p : BitVec 64) {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = 4 + n) (hbnd : 4 + n ≤ 2 ^ 64 := by decide) :
    ptsTo p .full bs = (ptsToU32 p .full (word32OfBytesLE bs 0) ∗ ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have hbs : bs = bs.take 4 ++ bs.drop 4 := (List.take_append_drop 4 bs).symm
  have hle : leBytes32 (word32OfBytesLE bs 0) = bs.take 4 := by
    rw [Carbon.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero]
  have happ := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 4) (bs2 := bs.drop 4) (by simp [hl]; omega)
  unfold ptsToU32; rw [← hbs, show (bs.take 4).length = 4 by simp [hl], ← hle] at happ; exact happ

theorem isVecCapWord_add_one_ne_zero {w : BitVec 64} (hw : IsVecCapWord w) : w + 1#64 ≠ 0#64 := by
  have h1 := hw.1; unfold Protocol.DefsLayout.vecNoneNicheWord at h1; bv_omega

theorem reaches_forget_u32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (v : BitVec 32) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 addr .full v ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) :
    Reaches onExit pc P post :=
  reaches_forget_ptsTo_len addr 4 rfl hperm hk

theorem reaches_forget_idKey32 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (addr : BitVec 64) (ik : IdentityKey) {post : BitVec 64 → SepProp}
    (hperm : P ⊢ IdentityKeyAt addr .full ik ∗ R) (hk : Reaches onExit pc (ptsToUninit addr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_; dsimp only [IdentityKeyAt, PublicKeyAt]; simp only [sepConj_assoc]
  exact Reaches.pure_left fun _ => reaches_forget_ptsTo_len addr 32 (by simp) Entails.rfl hk

theorem split_tail84_unack (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 84) :
    ptsTo (p + 4#64) .full bs ⊢
      ptsToU32 (p + 4#64) .full (word32OfBytesLE bs 0) ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 4) 0) ∗
      ptsToU64 (p + 0x10#64) .full (word64OfBytesLE (bs.drop 12) 0) ∗
      ptsToU32 (p + 0x18#64) .full (word32OfBytesLE (bs.drop 20) 0) ∗
      ptsToU128 (p + 0x1c#64) .full (word128OfBytesLE (bs.drop 24) 0) ∗
      ptsToU128 (p + 0x2c#64) .full (word128OfBytesLE (bs.drop 40) 0) ∗
      ptsToU32 (p + 0x3c#64) .full (word32OfBytesLE (bs.drop 56) 0) ∗
      ptsTo (p + 0x40#64) .full (bs.drop 60) := by
  rw [split_ptsTo_word32 (p + 4#64) (n := 80) hl,
    split_ptsTo_word64 ((p + 4#64) + 4#64) (n := 72) (by simp [hl]),
    split_ptsTo_word64 (((p + 4#64) + 4#64) + 8#64) (n := 64) (by simp [hl]),
    split_ptsTo_word32 ((((p + 4#64) + 4#64) + 8#64) + 8#64) (n := 60) (by simp [hl]),
    split_ptsTo_word128 (((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) (n := 44) (by simp [hl]),
    split_ptsTo_word128 ((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) (n := 28) (by simp [hl]),
    split_ptsTo_word32 (((((((p + 4#64) + 4#64) + 8#64) + 8#64) + 4#64) + 16#64) + 16#64) (n := 24) (by simp [hl])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem optPreKeyId_as_u32_pair (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢
      ∃ₛ wId : BitVec 32,
        ⌜(match opt with | none => True | some id => wId = id)⌝ ∗
        ptsToU32 p .full (if opt.isSome then 1#32 else 0#32) ∗
        ptsToU32 (p + 4#64) .full wId := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    rw [split_ptsTo_word32 (p + 4#64) (n := 0) hl4]
    have hnil : tail4.drop 4 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl4]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ (word32OfBytesLE tail4 0))
    rw [pure_eq_emp trivial, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ id)
    rw [pure_eq_emp rfl, emp_sepConj]; exact Entails.rfl

theorem optPreKeyId_as_u64 (p : BitVec 64) (opt : Option (BitVec 32)) :
    OptPreKeyIdAt p .full opt ⊢
      ∃ₛ w : BitVec 64,
        ⌜w.getLsbD 0 = opt.isSome ∧ (∀ id, opt = some id → (w >>> 32).truncate 32 = id)⌝ ∗
        ptsToU64 p .full w := by
  cases opt with
  | none =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine sepExists_elim fun tail4 => pure_sepConj_elim_left fun ⟨_, hl4⟩ => ?_
    have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 0#32) (bs2 := tail4) (by simp [hl4])).symm
    rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl] at hm
    dsimp only [ptsToU32]
    rw [hm, split_ptsTo_word64 p (n := 0) (by simp [hl4])]
    have hnil : (leBytes32 0#32 ++ tail4).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hl4]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
    have hb0 : (word64OfBytesLE (leBytes32 0#32 ++ tail4) 0).getLsbD 0 = false := by
      unfold Arm64.leBytes32 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
      simp only [List.cons_append, List.getD_cons_zero, BitVec.getLsbD_append,
        show (0 : Nat) < 32 by decide, show (0 : Nat) < 8 by decide, ↓reduceIte]; decide
    refine Entails.trans ?_ (sepExists_intro _ (word64OfBytesLE (leBytes32 0#32 ++ tail4) 0))
    rw [pure_eq_emp ⟨hb0, fun _ h => by cases h⟩, emp_sepConj]; exact Entails.rfl
  | some id =>
    dsimp only [OptPreKeyIdAt, Option.isSome]
    refine pure_sepConj_elim_left fun _ => ?_
    have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 1#32) (bs2 := leBytes32 id) (by simp)).symm
    rw [show BitVec.ofNat 64 (leBytes32 1#32).length = 4#64 from rfl] at hm
    dsimp only [ptsToU32]
    rw [hm, split_ptsTo_word64 p (n := 0) (by simp)]
    have hnil : (leBytes32 1#32 ++ leBytes32 id).drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
    have hw_eq : word64OfBytesLE (leBytes32 1#32 ++ leBytes32 id) 0 = id ++ 1#32 := by
      unfold Arm64.word64OfBytesLE
      simp only [Nat.zero_add, Carbon.word32OfBytesLE_append_leBytes32_four,
        Carbon.word32OfBytesLE_append_leBytes32_zero, Carbon.word32OfBytesLE_leBytes32]
    rw [hw_eq]
    have hb1 : (id ++ 1#32).getLsbD 0 = true := by
      simp only [BitVec.getLsbD_append, show (0 : Nat) < 32 by decide, ↓reduceIte]; rfl
    have hhi : ((id ++ 1#32) >>> 32).truncate 32 = id := by
      ext i hi
      simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, show ¬ (32 + i < 32) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    refine Entails.trans ?_ (sepExists_intro _ (id ++ 1#32))
    rw [pure_eq_emp ⟨hb1, fun _ h => Option.some.inj h ▸ hhi⟩, emp_sepConj]; exact Entails.rfl

theorem join_pad4_pubkey_36 (p : BitVec 64) {pad4 : List (BitVec 8)} (hpad4 : pad4.length = 4) (bk : PublicKey) :
    (ptsTo p .full pad4 ∗ PublicKeyAt (p + 4#64) .full bk) ⊢
      ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0) := by
  dsimp only [PublicKeyAt]; refine sepConj_mono_right _ (pure_sepConj_elim_left fun _ => Entails.rfl) |>.trans ?_
  have hm := (ptsTo_append (addr := p) (dq := .full) (bs1 := pad4) (bs2 := bk.bytes.toList) (by simp [hpad4])).symm
  rw [show BitVec.ofNat 64 pad4.length = 4#64 by simp [hpad4]] at hm
  rw [hm, split_ptsTo_word128 p (n := 20) (by simp [hpad4]),
    split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hpad4]),
    split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hpad4])]
  have hnil : (((pad4 ++ bk.bytes.toList).drop 16).drop 16).drop 4 = [] := by
    apply List.eq_nil_of_length_eq_zero; simp [hpad4]
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem split_pad4_pubkey_36 (p : BitVec 64) {pad4 : List (BitVec 8)} (hpad4 : pad4.length = 4) (bk : PublicKey) :
    (ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
      ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
      ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0)) ⊢
      ptsTo p .full pad4 ∗
      ptsToU128 (p + 4#64) .full (word128OfBytesLE bk.bytes.toList 0) ∗
      ptsToU128 (p + 20#64) .full (word128OfBytesLE (bk.bytes.toList.drop 16) 0) := by
  have heq : ptsTo p .full (pad4 ++ bk.bytes.toList) =
      (ptsToU128 p .full (word128OfBytesLE (pad4 ++ bk.bytes.toList) 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE ((pad4 ++ bk.bytes.toList).drop 16) 0) ∗
       ptsToU32 (p + 32#64) .full (word32OfBytesLE ((pad4 ++ bk.bytes.toList).drop 32) 0)) := by
    rw [split_ptsTo_word128 p (n := 20) (by simp [hpad4]),
      split_ptsTo_word128 (p + 16#64) (n := 4) (by simp [hpad4]),
      split_ptsTo_word32 ((p + 16#64) + 16#64) (n := 0) (by simp [hpad4])]
    have hnil : (((pad4 ++ bk.bytes.toList).drop 16).drop 16).drop 4 = [] := by
      apply List.eq_nil_of_length_eq_zero; simp [hpad4]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]; simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]
  rw [← heq, ptsTo_append (addr := p) (dq := .full) (bs1 := pad4) (bs2 := bk.bytes.toList) (by simp [hpad4]),
    show BitVec.ofNat 64 pad4.length = 4#64 by simp [hpad4],
    split_ptsTo_word128 (p + 4#64) (n := 16) (by simp),
    split_ptsTo_word128 ((p + 4#64) + 16#64) (n := 0) (by simp)]
  have hnil2 : (bk.bytes.toList.drop 16).drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp
  rw [hnil2, Carbon.ptsTo_nil, sepConj_emp]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem pubkey_eq_u128_pair (p : BitVec 64) (pk : PublicKey) (hbnd : p.toNat + 32 ≤ 2 ^ 64) :
    PublicKeyAt p .full pk =
      (ptsToU128 p .full (word128OfBytesLE pk.bytes.toList 0) ∗
       ptsToU128 (p + 16#64) .full (word128OfBytesLE (pk.bytes.toList.drop 16) 0)) := by
  dsimp only [PublicKeyAt]; rw [pure_eq_emp hbnd, emp_sepConj,
    split_ptsTo_word128 p (n := 16) (by simp), split_ptsTo_word128 (p + 16#64) (n := 0) (by simp)]
  have hnil : (pk.bytes.toList.drop 16).drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp
  rw [hnil, Carbon.ptsTo_nil, sepConj_emp]

theorem add_2592000_pos {tvSec : BitVec 64} (h0 : 0 ≤ tvSec.toInt) (hlt : tvSec.toInt + 2592000 < 2 ^ 63) :
    (tvSec + 2592000#64).slt 0#64 = false ∧ tvSec + 2592000#64 ≠ 0#64 := by
  have h1 := tvSec.toInt_eq_toNat_cond; have h2 := (tvSec + 2592000#64).toInt_eq_toNat_cond; have h3 := tvSec.isLt
  have hadd : (tvSec + 2592000#64).toNat = tvSec.toNat + 2592000 := by
    rw [BitVec.toNat_add, show (2592000#64 : BitVec 64).toNat = 2592000 from rfl, Nat.mod_eq_of_lt (by split at h1 <;> omega)]
  rw [BitVec.slt_eq_decide]; simp only [decide_eq_false_iff_not, not_lt, BitVec.toInt_zero]
  exact ⟨by split at h1 <;> split at h2 <;> omega, fun heq => by have h := congrArg BitVec.toNat heq; simp only [BitVec.toNat_ofNat] at h; omega⟩

theorem otr_panic_or_ok_split {F : ShaCompress} {K : MlKem} {sops : CliStoresSpqrOps}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {tape : List (BitVec 8)}
    (hdom : sops.otrPqrValid otr.pqrState ∧ (otr.senderChainKey.index = BitVec.allOnes 32 →
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
      ((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true)) :
    let panB := otr.senderChainKey.index == BitVec.allOnes 32 ||
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape)
    (panB = true ∧ (sops.otrPqrValid otr.pqrState ∧ (sops.spqrSendTerminates otr.pqrState (coinsTapePad tape) →
      (sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true ∨
        (((spqrV1 F K).send otr.pqrState (coinsTapePad tape)).isSome = true ∧
          otr.senderChainKey.index = BitVec.allOnes 32))))) ∨
    (panB = false ∧ (sops.otrPqrValid otr.pqrState ∧ otr.senderChainKey.index ≠ BitVec.allOnes 32) ∧
      sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false) := by
  intro panB; by_cases hp : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = true
  · left; exact ⟨by dsimp only [panB]; rw [hp, Bool.or_true], hdom.1, fun _ => Or.inl hp⟩
  · have hpf : sendPanicsB (spqrDeps F K) (spqrHkdfWith F) otr.pqrState (coinsTapePad tape) = false := Bool.eq_false_iff.mpr hp
    by_cases hi : otr.senderChainKey.index = BitVec.allOnes 32
    · exact Or.inl ⟨by dsimp only [panB]; simp [hi], hdom.1, fun _ => Or.inr ⟨(hdom.2 hi).resolve_left hp, hi⟩⟩
    · have hif : (otr.senderChainKey.index == BitVec.allOnes 32) = false := beq_false_of_ne hi
      exact Or.inr ⟨by dsimp only [panB]; rw [hif, hpf]; rfl, ⟨hdom.1, hi⟩, hpf⟩

/-! ## 2. `unackEval = none` (`+0x34c -> +0x464`) & `unackEval = some none` Post-OTR (`+0x3a8..+0xa8c`) -/

set_option maxHeartbeats 400000 in
theorem encrypt_unack_none_branch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {rb0 rb : MachineRegs} {rem pa sa : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {sdCur : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {Frame Out : SepProp}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 96 + m.freeStackNeed ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : PollReadyCiphertextResultOwn m.Block sretPtr none ∗ m.Heap pa sa ∗ Frame ⊢ Out) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x34c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x50 ∗
        ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗ EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗
        RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗ SessionStructureOwn m.Block (spF + 0x128#64) .full sdCur ∗
        ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        UnackItemsResultOwn (spF + 0x580#64) none ∗ ptsToUninit (spF + 0x5d8#64) 0x5a8 ∗
        SavedRegs96 (spF + 0xb80#64) rb0 ∗ m.Heap pa sa ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF; unfold EncryptExitPost
  dsimp only [UnackItemsResultOwn]; sym_open_inv as ⟨pad4, tail64, sPtr, sBs, _, hpad4, htail64, _, _, _⟩
  have h5d8_sp : ptsToUninit (spF + 0x5d8#64) 0x5a8 =
      (ptsToUninit (spF + 0x5d8#64) 0x3f8 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗
       ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0xd8) := by
    rw [ptsToUninit_add (m := 0x3f8) (n := 0x1b0) (by decide), show (spF + 0x5d8#64) + 0x3f8#64 = spF + 0x9d0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), show (spF + 0x9d0#64) + 16#64 = spF + 0x9e0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), show (spF + 0x9e0#64) + 8#64 = spF + 0x9e8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), show (spF + 0x9e8#64) + 192#64 = spF + 0xaa8#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h5d8_sp) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_materialize_uninit (spF + 0x9d0#64) 16 (by sep_frame; exact Entails.rfl) fun pad16 hpad16 => ?_
  refine reaches_materialize_uninit (spF + 0x9e0#64) 8 (by sep_frame; exact Entails.rfl) fun pad8 hpad8 => ?_
  have hp9d0 : ptsTo (spF + 0x9d0#64) .full pad16 = ptsToU128 (spF + 0x9d0#64) .full (word128OfBytesLE pad16 0) := by
    rw [split_ptsTo_word128 (spF + 0x9d0#64) (n := 0) hpad16]
    have hnil : pad16.drop 16 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hpad16]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  have hp9e0 : ptsTo (spF + 0x9e0#64) .full pad8 = ptsToU64 (spF + 0x9e0#64) .full (word64OfBytesLE pad8 0) := by
    rw [split_ptsTo_word64 (spF + 0x9e0#64) (n := 0) hpad8]
    have hnil : pad8.drop 8 = [] := by apply List.eq_nil_of_length_eq_zero; simp [hpad8]
    rw [hnil, Carbon.ptsTo_nil, sepConj_emp]
  refine reaches_apply_sub (Entails.of_eq hp9d0) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq hp9e0) (by sep_frame; exact Entails.rfl) ?_)
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64 }) := by
    cases rb; dsimp only at hsp hx19 hx26 hx28 ⊢; rw [hsp, hx19, hx26, hx28]
  rw [hr]; dsimp only [spF]; sym_steps to 0x474
  refine reaches_forget_idKey32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x350#64) 32 248 (by decide)
      (by rw [show ((rb0.sp - 3040#64) + 0x350#64) + 32#64 = (rb0.sp - 3040#64) + 0x370#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u32 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x584#64) 4 hpad4 (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x598#64) 64 htail64 (by sep_frame; exact Entails.rfl) ?_))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 4 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 12 4 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 12#64 = (rb0.sp - 3040#64) + 0x584#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 16#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 24#64 = (rb0.sp - 3040#64) + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 64 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 32#64 = (rb0.sp - 3040#64) + 0x598#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 96 0x3f8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 96#64 = (rb0.sp - 3040#64) + 0x5d8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))))
  sym_bind_regs r474; simp only [Nat.reduceAdd]
  let bs40 := leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length) ++ pad16 ++ pad8
  have hl40 : bs40.length = 40 := by simp [bs40, hpad16, hpad8]
  have hb40_0 : word64OfBytesLE bs40 0 = sPtr := by
    rw [show bs40 = leBytes64 sPtr ++ (leBytes64 (BitVec.ofNat 64 sBs.length) ++ pad16 ++ pad8) by simp [bs40, List.append_assoc],
      RatchetEncrypt3.word64OfBytesLE_append_prefix (by simp), Carbon.Pure.word64OfBytesLE_leBytes64]
  have hb40_8 : word64OfBytesLE (bs40.drop 8) 0 = BitVec.ofNat 64 sBs.length := by
    rw [show bs40.drop 8 = leBytes64 (BitVec.ofNat 64 sBs.length) ++ (pad16 ++ pad8) by simp [bs40, List.drop_append, List.append_assoc],
      RatchetEncrypt3.word64OfBytesLE_append_prefix (by simp), Carbon.Pure.word64OfBytesLE_leBytes64]
  have hb40_16 : word128OfBytesLE (bs40.drop 16) 0 = word128OfBytesLE pad16 0 := by
    have hd16 : bs40.drop 16 = pad16 ++ pad8 := by
      rw [show bs40 = (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length)) ++ (pad16 ++ pad8) by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp), List.drop_eq_nil_of_le (by simp), List.nil_append]
    have hle : leBytes128 (word128OfBytesLE (bs40.drop 16) 0) = leBytes128 (word128OfBytesLE pad16 0) := by
      rw [hd16, Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hpad16, hpad8]), Carbon.Pure.leBytes128_word128OfBytesLE (by simp [hpad16])]
      simp only [List.drop_zero, List.take_append_of_le_length (by simp [hpad16] : 16 ≤ pad16.length)]
    simpa only [Carbon.Pure.word128OfBytesLE_leBytes128] using congrArg (fun bs => word128OfBytesLE bs 0) hle
  have hb40_32 : word64OfBytesLE (bs40.drop 32) 0 = word64OfBytesLE pad8 0 := by
    have hd32 : bs40.drop 32 = pad8 := by
      rw [show bs40 = (leBytes64 sPtr ++ leBytes64 (BitVec.ofNat 64 sBs.length) ++ pad16) ++ pad8 by simp [bs40, List.append_assoc],
        List.drop_append_of_le_length (by simp [hpad16]), List.drop_eq_nil_of_le (by simp [hpad16]), List.nil_append]
    rw [hd32]
  have hspe : (ptsToU64 (sretPtr + 8#64) .full r474.x27 ∗ ptsTo (sretPtr + 16#64) .full bs40) ∗ emp ⊢
      SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full := by
    have hx27_eq : r474.x27 = speTagBaseWord + BitVec.ofNat 64 20 := by dsimp only [r474, speTagBaseWord]; decide
    rw [sepConj_emp, hx27_eq, show sretPtr + 16#64 = (sretPtr + 8#64) + 8#64 by bv_omega]
    exact spe_copy_tag_own m.Block (sretPtr + 8#64) 20 (by bv_omega) (by decide) hl40
  exact Reaches.mono_pre (by rw [← hb40_16, ← hb40_32]; dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb := r474) (pa := pa) (sa := sa) (ptPtr := ptPtr) (ptLen := ptLen)
      (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr) (futPtr := futPtr0) (futVt := futVt0)
      (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64) (sdCur := sdCur) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := emp) (Frame := ptsTo sPtr .discarded sBs ∗ Frame) hpl hctx hrt hm hsp0 hf_le hrem hsret_al hsret_248 hl40
      rfl rfl rfl rfl hb40_0.symm hb40_8.symm (by dsimp only [SimdCsEq, r474]; exact hsimd) hspe
      (Entails.trans (by sep_cancel) hwand))

@[expose] def EncryptEvalHwand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (paOrig saOrig : Nat)
    (sretPtr ptPtr remotePtr localPtr sessPtr idPtr : BitVec 64)
    (dqPt dqR dqL dqFs dqTape : Dfrac) (entries : FsPath → Option FsEntry)
    (ptext rName lName : List (BitVec 8)) (rDev lDev : BitVec 8)
    (Frame Out : SepProp)
    (ev : HrmEval (CiphertextMessageVal × DirChanges × DirChanges × DirChanges)) : Prop :=
  match ev with
  | .panic => False
  | .err => ∀ (pa2 sa2 : Nat) (c1 c2 c3 : DirChanges) (np' : BitVec 64) (tp' : List (BitVec 8)), paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr none ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out
  | .ok (cmOut, c1, c2, c3) => ∀ (pa2 sa2 : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)), paOrig ≤ pa2 → saOrig ≤ sa2 →
      PollReadyCiphertextResultOwn m.Block sretPtr (some cmOut) ∗ ptsTo ptPtr dqPt ptext ∗
      CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
      DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗
      DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out

theorem rejoin_finish_hwand {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {m : MallocngIface onExit pl}
    {sretPtr ptPtr remotePtr localPtr sessPtr idPtr np' : BitVec 64} {dqPt dqR dqL dqFs dqTape : Dfrac}
    {entries : FsPath → Option FsEntry} {ptext rName lName tp' : List (BitVec 8)} {rDev lDev : BitVec 8}
    {c1 c2 c3 : DirChanges} {pa2 sa2 : Nat} {res : Option CiphertextMessageVal} {Frame Out : SepProp}
    (hq : PollReadyCiphertextResultOwn m.Block sretPtr res ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame ⊢ Out) :
    PollReadyCiphertextResultOwn m.Block sretPtr res ∗ CliAddressRef m.Block remotePtr dqR rName rDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ ((CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ Frame) ⊢ Out := by
  refine Entails.trans (by sep_perm : _ ⊢ ((CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗ CliAddressRef m.Block remotePtr dqR rName rDev) ∗ (PollReadyCiphertextResultOwn m.Block sretPtr res ∗ ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗ DirOwn m.Block idPtr 1#64 0 .full c1 ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full c2 ∗ DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full c3 ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa2 sa2 ∗ Frame)) ?_
  exact Entails.trans (sepConj_mono_left _ (sepImp_mp _ _)) (Entails.trans (by sep_perm) hq)

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_some_none_err_arm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey} {err : CryptoGames.LibsignalSession.SignalProtocolError}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hpa' : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out .err) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        (SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr) ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx28, hx29]
  rw [hr]; unfold EncryptExitPost; dsimp only [SignalMessageResultOwn]
  sym_open_inv as ⟨tail64, _, hl64⟩
  have hsret48 : (sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  refine reaches_apply_sub (Entails.trans speOwn_to_any
    (relocHead_speAny m.Block (spF + 0x588#64) (sretPtr + 8#64) hsret48))
    (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨wSpe, bs40, _, hl40⟩
  refine reaches_apply_sub (split_ptsTo_40_off8 (spF + 0x588#64) hl40) (by sep_frame; exact Entails.rfl) ?_
  have h5f8_sp : ptsToUninit (spF + 0x5f8#64) 0x588 =
      (ptsToUninit (spF + 0x5f8#64) 0x3d8 ∗ ptsToUninit (spF + 0x9d0#64) 16 ∗ ptsToUninit (spF + 0x9e0#64) 8 ∗
       ptsToUninit (spF + 0x9e8#64) 192 ∗ ptsToUninit (spF + 0xaa8#64) 0x58 ∗ ptsToUninit (spF + 0xb00#64) 16 ∗
       ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 0x68) := by
    rw [ptsToUninit_add (m := 0x3d8) (n := 0x1b0) (by decide), show (spF + 0x5f8#64) + 0x3d8#64 = spF + 0x9d0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9d0#64) (m := 16) (n := 0x1a0) (by decide), show (spF + 0x9d0#64) + 16#64 = spF + 0x9e0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e0#64) (m := 8) (n := 0x198) (by decide), show (spF + 0x9e0#64) + 8#64 = spF + 0x9e8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x9e8#64) (m := 192) (n := 0xd8) (by decide), show (spF + 0x9e8#64) + 192#64 = spF + 0xaa8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0xaa8#64) (m := 0x58) (n := 0x80) (by decide), show (spF + 0xaa8#64) + 0x58#64 = spF + 0xb00#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0xb00#64) (m := 16) (n := 0x70) (by decide), show (spF + 0xb00#64) + 16#64 = spF + 0xb10#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0xb10#64) (m := 8) (n := 0x68) (by decide), show (spF + 0xb10#64) + 8#64 = spF + 0xb18#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h5f8_sp) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [spF]; sym_steps to 0x474
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x38#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x40#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x48#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_merge_uninit (rb0.sp - 3040#64) 0x38 8 (by decide) (by sep_frame; exact Entails.rfl)
          (reaches_merge_uninit (rb0.sp - 3040#64) 0x40 8 (by decide) (by sep_frame; exact Entails.rfl)
            (reaches_merge_uninit (rb0.sp - 3040#64) 0x48 8 (by decide) (by sep_frame; exact Entails.rfl) ?_)))))
  refine reaches_forget_idKey32 ((rb0.sp - 3040#64) + 0x350#64) remoteIk (by sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x350#64) 32 248 (by decide)
      (by rw [show ((rb0.sp - 3040#64) + 0x350#64) + 32#64 = (rb0.sp - 3040#64) + 0x370#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)
  refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x588#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x590#64) _ (by sep_frame; exact Entails.rfl)
        (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x598#64) _ (by sep_frame; exact Entails.rfl)
          (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5a0#64) 16 rfl (by dsimp only [ptsToU128]; sep_frame; exact Entails.rfl)
            (reaches_forget_u64 ((rb0.sp - 3040#64) + 0x5b0#64) _ (by sep_frame; exact Entails.rfl)
              (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x5b8#64) 64 hl64 (by sep_frame; exact Entails.rfl) ?_))))))
  refine reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by sep_frame; exact Entails.rfl)
    (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 8 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 8#64 = (rb0.sp - 3040#64) + 0x580#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 16 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 16#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 24 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 24#64 = (rb0.sp - 3040#64) + 0x590#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 32 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 32#64 = (rb0.sp - 3040#64) + 0x598#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 40 16 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 40#64 = (rb0.sp - 3040#64) + 0x5a0#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 56 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 56#64 = (rb0.sp - 3040#64) + 0x5b0#64 by bv_omega]; sep_frame; exact Entails.rfl)
              (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 64 64 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 64#64 = (rb0.sp - 3040#64) + 0x5b8#64 by bv_omega]; sep_frame; exact Entails.rfl)
                (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x578#64) 128 0x3d8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x578#64) + 128#64 = (rb0.sp - 3040#64) + 0x5f8#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_)))))))
  refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x58 16 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xaa8#64) + 0x58#64 = (rb0.sp - 3040#64) + 0xb00#64 by bv_omega]; sep_frame; exact Entails.rfl)
    (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x68 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xaa8#64) + 0x68#64 = (rb0.sp - 3040#64) + 0xb10#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0xaa8#64) 0x70 0x68 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0xaa8#64) + 0x70#64 = (rb0.sp - 3040#64) + 0xb18#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))
  sym_bind_regs r474; simp only [Nat.reduceAdd]
  exact Reaches.mono_pre (by dsimp only [OptOtrSlotOwn, ptsToU128, ptsToU64]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_cancel)
    (encrypt_cleanup_err (m := m) (rb0 := rb0) (rb := r474) (rem := rem) (pa := pa') (sa := sa') (sretPtr := sretPtr)
      (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
      (futPtr := futPtr0) (futVt := futVt0) (wakerVt := wakerVt) (w280 := (rb0.sp - 3040#64) + 0x128#64)
      (sdCur := pops.otrSessionAfter sd) (otrOpt := some otr) (bs40 := bs40)
      (SpeHeap := (ptsToU64 (sretPtr + 8#64) .full wSpe ∗ ptsTo (sretPtr + 16#64) .full bs40) -∗ SignalProtocolErrorAnyOwn m.Block (sretPtr + 8#64) .full)
      (Frame := ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ Frame) (Out := Out)
      hpl hctx hs.runtimeCtx hm hsp0 hf_le (by omega) hsret_al hsret_248 hl40
      rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, r474]; exact hsimd)
      (by rw [show r474.x27 = wSpe from rfl]; exact sepImp_mp_swap _ _)
      (Entails.trans (by sep_perm)
        (hwand pa' sa' chIdOwn chIdPeers chSess (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape)
          (spqrSendTapeAfter F K otr.pqrState tape) (by omega) (by omega))))

set_option maxHeartbeats 400000 in
private theorem encrypt_unack_some_none_ok_arm {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData}
    {otr otr' : OutgoingTripleRatchet (List (BitVec 8))} {sm : CryptoGames.LibsignalSession.SignalMessage} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64)
    (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64) (hser_bnd : sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa' : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        (SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, none)) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr') ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  have hcode := ctx_encrypt_code hctx; have _ := hcode; intro spF
  have hr : rb = ({ rb with sp := spF, x19 := sretPtr, x20 := spF + 0x58#64, x25 := spF + 0x580#64, x26 := spF + 0x9d0#64, x28 := spF + 0x4a0#64, x29 := spF + 0xb80#64 }) := by
    cases rb; dsimp only at hsp hx19 hx20 hx25 hx26 hx28 hx29 ⊢; rw [hsp, hx19, hx20, hx25, hx26, hx28, hx29]
  rw [hr]; dsimp only [SignalMessageResultOwn]
  refine reaches_apply_sub (relocHead_signalMessage m.Block sm none (spF + 0x580#64) (spF + 0x378#64) (by dsimp only [spF]; bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨w0, bs112, hw0, hl112⟩
  have hw0_ne := isVecCapWord_add_one_ne_zero hw0
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_112 (spF + 0x588#64) hl112)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_apply_sub (Entails.of_eq (split_ptsTo_48_hdr (spF + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide))) (by sep_frame; exact Entails.rfl) ?_
  have h370_sp : ptsToUninit (spF + 0x370#64) 248 =
      (ptsToUninit (spF + 0x370#64) 8 ∗ ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 8 ∗
       ptsToUninit (spF + 0x388#64) 8 ∗ ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 16 ∗
       ptsToUninit (spF + 0x3a8#64) 8 ∗ ptsToUninit (spF + 0x3b0#64) 32 ∗
       ptsToUninit (spF + 0x3d0#64) 32 ∗ ptsToUninit (spF + 0x3f0#64) 120) := by
    rw [ptsToUninit_add (m := 8) (n := 240) (by decide), show (spF + 0x370#64) + 8#64 = spF + 0x378#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x378#64) (m := 8) (n := 232) (by decide), show (spF + 0x378#64) + 8#64 = spF + 0x380#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x380#64) (m := 8) (n := 224) (by decide), show (spF + 0x380#64) + 8#64 = spF + 0x388#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x388#64) (m := 8) (n := 216) (by decide), show (spF + 0x388#64) + 8#64 = spF + 0x390#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x390#64) (m := 8) (n := 208) (by decide), show (spF + 0x390#64) + 8#64 = spF + 0x398#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x398#64) (m := 16) (n := 192) (by decide), show (spF + 0x398#64) + 16#64 = spF + 0x3a8#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x3a8#64) (m := 8) (n := 184) (by decide), show (spF + 0x3a8#64) + 8#64 = spF + 0x3b0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x3b0#64) (m := 32) (n := 152) (by decide), show (spF + 0x3b0#64) + 32#64 = spF + 0x3d0#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0x3d0#64) (m := 32) (n := 120) (by decide), show (spF + 0x3d0#64) + 32#64 = spF + 0x3f0#64 by bv_omega]
  have h5f8_sp : ptsToUninit (spF + 0x5f8#64) 0x588 =
      (ptsToUninit (spF + 0x5f8#64) 0x508 ∗ ptsToUninit (spF + 0xb00#64) 16 ∗ ptsToUninit (spF + 0xb10#64) 8 ∗ ptsToUninit (spF + 0xb18#64) 0x68) := by
    rw [ptsToUninit_add (m := 0x508) (n := 0x80) (by decide), show (spF + 0x5f8#64) + 0x508#64 = spF + 0xb00#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0xb00#64) (m := 16) (n := 0x70) (by decide), show (spF + 0xb00#64) + 16#64 = spF + 0xb10#64 by bv_omega,
      ptsToUninit_add (addr := spF + 0xb10#64) (m := 8) (n := 0x68) (by decide), show (spF + 0xb10#64) + 8#64 = spF + 0xb18#64 by bv_omega]
  refine reaches_apply_sub (Entails.of_eq h370_sp) (by sep_frame; exact Entails.rfl)
    (reaches_apply_sub (Entails.of_eq h5f8_sp) (by sep_frame; exact Entails.rfl) ?_)
  refine reaches_materialize_uninit (spF + 0x3f0#64) 120 (by sep_frame; exact Entails.rfl) fun tail120 htail120 => ?_
  dsimp only [spF]; sym_steps to 0x3d0; sym_branch hcmn
  · exact False.elim (hw0_ne (beq_iff_eq.mp hcmn))
  · sym_steps to 0xa8c
    refine reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x3b0#64) _ _).symm)
      (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq (ptsToU128_pair_eq ((rb0.sp - 3040#64) + 0x3d0#64) _ _).symm)
        (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl) ?_)
    have hdst48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x380#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hdst112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x380#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hdst48 hdst112
    refine reaches_apply_sub (Entails.of_eq hdst48) (by simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hdst112) (by sep_frame; exact Entails.rfl) ?_)
    have hcm_pack : (ptsToU64 ((rb0.sp - 3040#64) + 0x370#64) .full (-9223372036854775808#64) ∗
        (ptsToU64 ((rb0.sp - 3040#64) + 0x378#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x380#64) .full bs112) ∗
        ((ptsToU64 ((rb0.sp - 3040#64) + 0x378#64) .full w0 ∗ ptsTo ((rb0.sp - 3040#64) + 0x380#64) .full bs112) -∗
          SignalMessageOwn m.Block ((rb0.sp - 3040#64) + 0x378#64) .full sm none) ∗
        ptsTo ((rb0.sp - 3040#64) + 0x3f0#64) .full tail120) ⊢
        CiphertextMessageOwn m.Block ((rb0.sp - 3040#64) + 0x370#64) .full (.signal sm none) := by
      dsimp only [CiphertextMessageOwn]
      refine Entails.trans ?_ (sepExists_intro _ tail120)
      rw [pure_eq_emp ⟨by bv_omega, htail120⟩, emp_sepConj,
        show ((rb0.sp - 3040#64) + 0x370#64) + 8#64 = (rb0.sp - 3040#64) + 0x378#64 by bv_omega,
        show ((rb0.sp - 3040#64) + 0x370#64) + 0x80#64 = (rb0.sp - 3040#64) + 0x3f0#64 by bv_omega]
      have htag_eq : (-9223372036854775808#64 : BitVec 64) = speTagBaseWord := by dsimp only [speTagBaseWord]; decide
      rw [htag_eq]; refine sepConj_mono_right _ ?_; rw [← sepConj_assoc]; exact sepConj_mono_left _ (sepImp_mp_swap _ _)
    refine reaches_apply_sub hcm_pack (by simp only [sepConj_assoc]; sep_frame; exact Entails.rfl) ?_
    have hsrc48 := (split_ptsTo_48_hdr ((rb0.sp - 3040#64) + 0x588#64) (bs := bs112.take 48) (by rw [List.length_take, hl112]; decide)).symm
    have hsrc112 := (split_ptsTo_112 ((rb0.sp - 3040#64) + 0x588#64) hl112).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsrc48 hsrc112
    refine reaches_apply_sub (Entails.of_eq hsrc48) (by sep_frame; exact Entails.rfl)
      (reaches_apply_sub (Entails.of_eq hsrc112) (by sep_frame; exact Entails.rfl) ?_)
    refine reaches_forget_u64 ((rb0.sp - 3040#64) + 0x580#64) _ (by sep_frame; exact Entails.rfl)
      (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0x588#64) 112 hl112 (by sep_frame; exact Entails.rfl)
        (reaches_forget_ptsTo_len ((rb0.sp - 3040#64) + 0xb00#64) 16 rfl (by sep_frame; exact Entails.rfl)
          (reaches_forget_u64 ((rb0.sp - 3040#64) + 0xb10#64) _ (by sep_frame; exact Entails.rfl) ?_)))
    refine reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 8 112 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 8#64 = (rb0.sp - 3040#64) + 0x588#64 by bv_omega]; sep_frame; exact Entails.rfl)
      (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 120 0x508 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 120#64 = (rb0.sp - 3040#64) + 0x5f8#64 by bv_omega]; sep_frame; exact Entails.rfl)
        (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x580 16 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x580#64 = (rb0.sp - 3040#64) + 0xb00#64 by bv_omega]; sep_frame; exact Entails.rfl)
          (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x590 8 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x590#64 = (rb0.sp - 3040#64) + 0xb10#64 by bv_omega]; sep_frame; exact Entails.rfl)
            (reaches_merge_uninit ((rb0.sp - 3040#64) + 0x580#64) 0x598 0x68 (by decide) (by rw [show ((rb0.sp - 3040#64) + 0x580#64) + 0x598#64 = (rb0.sp - 3040#64) + 0xb18#64 by bv_omega]; sep_frame; exact Entails.rfl) ?_))))
    refine reaches_apply_sub (cliAddressOwn_as_ref m.Block remotePtr dqR rName rDev) (by sep_frame; exact Entails.rfl) ?_
    sym_bind_regs rA8c; simp only [Nat.reduceAdd]
    exact Reaches.mono_pre (by dsimp only [EncryptFinishCore]; sep_cancel)
      (encrypt_trust_and_finish (m := m) (rb0 := rb0) (rb := rA8c) (rem := rem) (pa0 := pa') (sa0 := sa') (paOrig := paOrig) (saOrig := saOrig)
        (sretPtr := sretPtr) (ptPtr := ptPtr) (ptLen := ptLen) (remotePtr := remotePtr) (localPtr := localPtr) (sessPtr := sessPtr) (idPtr := idPtr)
        (futPtr0 := futPtr0) (futVt0 := futVt0) (wakerVt := wakerVt) (sd := sd) (otr' := otr') (remoteIk := remoteIk) (cm := .signal sm none)
        (Frame := (CliAddressRef m.Block remotePtr dqR rName rDev -∗ CliAddressOwn m.Block remotePtr dqR rName rDev) ∗
          ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
          CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
          CliHwStorageInv pl ∗ Frame) (Out := Out)
        hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess hser_bnd
        hpa' hsa' hpa_orig hsa_orig rfl rfl rfl rfl rfl rfl (by dsimp only [SimdCsEq, rA8c]; exact hsimd)
        (by cases hfin : ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr' with
            | panic => rw [hfin] at hwand; exact hwand
            | err =>
              rw [hfin] at hwand; intro pa2 sa2 c1 c2 c3 hpa2 hsa2
              exact rejoin_finish_hwand (hwand pa2 sa2 c1 c2 c3 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa2 hsa2)
            | ok val =>
              rcases val with ⟨cmOut, c1, c2, c3⟩; rw [hfin] at hwand; intro pa2 sa2 hpa2 hsa2
              exact rejoin_finish_hwand (hwand pa2 sa2 (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) hpa2 hsa2)))

theorem encrypt_unack_some_none_post_otr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps} {sops : CliStoresSpqrOps}
    {abortPre Frame Out : SepProp} {rb0 rb : MachineRegs} {rem pa' sa' paOrig saOrig : Nat}
    {sretPtr ptPtr ptLen remotePtr localPtr sessPtr idPtr nextPtr futPtr0 futVt0 wakerVt : BitVec 64}
    {dqPt dqR dqL dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry} {ptext rName lName : List (BitVec 8)} {rDev lDev : BitVec 8}
    {chIdOwn chIdPeers chSess : DirChanges} {tape : List (BitVec 8)} {sd : ProtoSessionData} {otr : OutgoingTripleRatchet (List (BitVec 8))} {remoteIk : IdentityKey}
    (hpl : CliHrmPlacement pl) (hctx : ctx ⊢ CliHrmLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hproto : CliExtProtocol onExit pl ctx m F K pops abortPre) (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3040 ≤ rb0.sp.toNat) (hrem : 256 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_248 : sretPtr.toNat + 248 ≤ 2 ^ 64) (hrem_ne : remotePtr ≠ 0#64) (hrem_al : remotePtr.toNat % 8 = 0) (hid_80 : idPtr.toNat + 80 ≤ 2 ^ 64)
    (hrName_le : rName.length ≤ 8180) (hval_id : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hch_peers : chIdPeers.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hser_bnd : ∀ sm otr', otrEncryptPure F K otr ptext none (coinsTapePad tape) = .ok (sm, otr') → sops.sessSerBounded [] (some (applyOtrProto otr' sd)))
    (hpa' : 5430000 + sops.sessPollPhys + 2 * sops.pollPhys ≤ pa') (hsa' : 320 + sops.sessPollSlots + 2 * sops.pollSlots ≤ sa')
    (hpa_orig : paOrig ≤ pa' - (5430000 + sops.sessPollPhys + 2 * sops.pollPhys)) (hsa_orig : saOrig ≤ sa' - (320 + sops.sessPollSlots + 2 * sops.pollSlots))
    (hsp : rb.sp = rb0.sp - 3040#64) (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = (rb0.sp - 3040#64) + 0x58#64)
    (hx25 : rb.x25 = (rb0.sp - 3040#64) + 0x580#64) (hx26 : rb.x26 = (rb0.sp - 3040#64) + 0x9d0#64)
    (hx28 : rb.x28 = (rb0.sp - 3040#64) + 0x4a0#64) (hx29 : rb.x29 = (rb0.sp - 3040#64) + 0xb80#64) (hsimd : SimdCsEq rb0 rb)
    (hwand : EncryptEvalHwand m paOrig saOrig sretPtr ptPtr remotePtr localPtr sessPtr idPtr dqPt dqR dqL dqFs dqTape entries ptext rName lName rDev lDev Frame Out
      (match otrEncryptPure F K otr ptext none (coinsTapePad tape) with | .error _ => .err | .ok (sm, otr') => ratchetEncFinish sops entries rName rDev chIdOwn chIdPeers chSess [] sd (.signal sm none) remoteIk otr')) :
    let spF := rb0.sp - 3040#64
    Reaches onExit (pl.atomAddr encryptAtom.id + 0x3a8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF rem ∗ ptsToUninit sretPtr 248 ∗ ptsToUninit spF 0x38 ∗
        ptsToU64 (spF + 0x38#64) .full (spF + 0x288#64) ∗ ptsToU64 (spF + 0x40#64) .full (spF + 0x350#64) ∗
        ptsToU64 (spF + 0x48#64) .full (spF + 0xc0#64) ∗ ptsToU64 (spF + 0x50#64) .full (spF + 0x128#64) ∗
        EncryptLocals pl spF ptPtr ptLen remotePtr localPtr sessPtr idPtr ∗ RustVecVecU8Own m.Block (spF + 0x110#64) .full [] ∗
        SessionStructureOwn m.Block (spF + 0x128#64) .full (pops.otrSessionAfter sd) ∗ ptsToU64 (spF + 0x280#64) .full (spF + 0x128#64) ∗
        (match otrEncryptPure F K otr ptext none (coinsTapePad tape) with
         | .ok (sm, otr') => SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.ok (sm, none)) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr'
         | .error err => SignalMessageResultOwn m.Block (spF + 0x580#64) .full (.error err) ∗ OutgoingTripleRatchetOwn m.Block (spF + 0x288#64) .full otr) ∗
        IdentityKeyAt (spF + 0x350#64) .full remoteIk ∗ ptsToUninit (spF + 0x370#64) 248 ∗
        EncryptPollSlots spF 1#8 futPtr0 futVt0 wakerVt ∗ ptsToUninit (spF + 0x4a0#64) 216 ∗ ptsToUninit (spF + 0x578#64) 8 ∗
        ptsToUninit (spF + 0x5f8#64) 0x588 ∗ SavedRegs96 (spF + 0xb80#64) rb0 ∗
        ptsTo ptPtr dqPt ptext ∗ CliAddressOwn m.Block remotePtr dqR rName rDev ∗ CliAddressOwn m.Block localPtr dqL lName lDev ∗
        DirOwn m.Block idPtr 1#64 0 .full chIdOwn ∗ DirOwn m.Block (idPtr + 40#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id) 10 .full chIdPeers ∗
        DirOwn m.Block sessPtr (pl.atomAddr cst8Atom.id) 8 .full chSess ∗
        CoinsState pl dqTape (spqrSendNextPtrAfter F K nextPtr otr.pqrState tape) (spqrSendTapeAfter F K otr.pqrState tape) ∗
        CliHwStorageInv pl ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗ m.Heap pa' sa' ∗ Frame)
      (EncryptExitPost rb0 rem Out) := by
  intro spF; cases hotr : otrEncryptPure F K otr ptext none (coinsTapePad tape) with
  | error err => rw [hotr] at hwand; exact encrypt_unack_some_none_err_arm hpl hctx hm hs hsp0 hf_le hrem hsret_al hsret_248 hpa' hsa' hpa_orig hsa_orig hsp hx19 hx20 hx25 hx26 hx28 hx29 hsimd hwand
  | ok pair => rcases pair with ⟨sm, otr'⟩; rw [hotr] at hwand; exact encrypt_unack_some_none_ok_arm hpl hctx hm hproto hs hsp0 hf_le hrem hsret_al hsret_248 hrem_ne hrem_al hid_80 hrName_le hval_id hch_peers hch_sess (hser_bnd sm otr' hotr) hpa' hsa' hpa_orig hsa_orig hsp hx19 hx20 hx25 hx26 hx28 hx29 hsimd hwand

end LibsignalBinary.Proofs.Cli.RatchetEncrypt6a
