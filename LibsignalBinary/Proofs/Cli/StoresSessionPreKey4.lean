/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.RecordCodecs.Proto
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.VDec.CliV5StoresGetOpkPollDecomp
import GeneratedLean.VDec.CliV5StoresGetSpkPollDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `OneTimePreKeyFiles::get_pre_key` & `SignedPreKeyFiles::get_signed_pre_key` Poll Proofs (`Cli.StoresSessionPreKey4`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::get_pre_key::{closure#0}` and
`SignedPreKeyFiles::get_signed_pre_key::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp fdCredit fsTreeOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoVerification.RecordCodecs (PreKeyRecord SignedPreKeyRecordStructure KyberPreKeyRecord)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word speTagBaseWord
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos KyberPreKeyResultOwn)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS DIR_GET_PHYS DIR_GET_SLOTS
  DECODE_SPK_PHYS DECODE_SPK_SLOTS DirValidRead dirGetOpt spkDecodeSteps SpkFileBounded
  PreKeyRecordResultOwn PollReadyPreKeyResultOwn PollReadySignedPreKeyResultOwn BoxedFuture16IdOwn
  decimalSpec decodeKyberPreKeySpec dirGetSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (preKeyRecordDeserializeSym preKeyRecordDeserializeSpec
  CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (getPreKeyPollAtom getSignedPreKeyPollAtom
  dirGetOpt_length_le_file_cap headRelocatable_speAnyOwn headRelocatable_preKeyRecordOwn
  headRelocatable_signedPreKeyRecordStructureOwn dropGlueSpeCopyWordSpec
  cli_drop_glue_spe_copy_word_ok leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (ptsTo_split40 ptsTo_split48 ptsTo_split80
  speOwn_to_any spe_copy_tag_own cmn_neg2_ne cmn_neg1_ne)

open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch aapcs64CallConv aapcs64Sret FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret mkV4SretSpec)
open GeneratedLean.VDec.CliV5StoresGetOpkPollDecomp (cliStoresGetOpkPoll_l2 cliStoresGetOpkPoll_cc
  cliStoresGetOpkPoll_ccTable cliStoresGetOpkPoll_hints cliStoresGetOpkPoll_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresGetSpkPollDecomp (cliStoresGetSpkPoll_l2 cliStoresGetSpkPoll_cc
  cliStoresGetSpkPoll_ccTable cliStoresGetSpkPoll_hints cliStoresGetSpkPoll_lowerSoundWith)

private def symAddrOfHints (hints : Arm64AtomHints) (pl : LinkPlacement)
    (entry : BitVec 64) (s : SymId) : BitVec 64 :=
  match hints.callees.find? (·.sym == s) with
  | some d => pl.resolveTarget d.target d.addend
  | none =>
    match hints.syms.find? (·.sym == s) with
    | some d => pl.resolveTarget d.target d.addend
    | none =>
      match hints.dataRefs.find? (·.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => entry

private abbrev regsOfGprList : List (BitVec 64) → MachineRegs
  | [] => default
  | [x0] => { (default : MachineRegs) with x0 }
  | [x0, x1] => { (default : MachineRegs) with x0, x1 }
  | [x0, x1, x2] => { (default : MachineRegs) with x0, x1, x2 }
  | [x0, x1, x2, x3] => { (default : MachineRegs) with x0, x1, x2, x3 }
  | _ => default

private abbrev abiToV4Gpr (ccId nArgs nRets : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) (regsOfGprList rs))

private abbrev abiToV4Sret (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun sret xs => abi.pre { regsOfGprList xs with x8 := sret })
    (fun sret xs => abi.post { regsOfGprList xs with x8 := sret } default)

private theorem bupd_forget_vec_data
    (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (hle : bs.length ≤ cap) (hbnd : cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit buf cap :=
  AtomSep.IPM.ptsTo_reclaim_vec_prefix hle hbnd

private theorem bupd_forget_u64 (p v : BitVec 64) : ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := by
  simpa [ptsToU64] using AtomSep.ptsTo_uninit_of_full p (leBytes64 v)

private theorem bupd_reset_dir_get_slot (p w0 w1 w2 w3 : BitVec 64) (pad16 : List (BitVec 8))
    (nRest : Nat) (hpad : pad16.length = 16) (hsz : 48 + nRest ≤ 2 ^ 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16 ∗ ptsToUninit (p + 48#64) nRest) ⊢
      |==> ptsToUninit p (48 + nRest) := by
  have heq : ptsToUninit p (48 + nRest) =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) nRest) := by
    rw [ptsToUninit_add hsz, show p + BitVec.ofNat 64 48 = p + 48#64 from rfl]
    have ha := ptsToUninit_add (addr := p) (m := 32) (n := 16) (by decide)
    have hb := ptsToUninit_add (addr := p) (m := 16) (n := 16) (by decide)
    have hc := ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)
    have hd := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 8) (by decide)
    change (ptsToUninit p (32 + 16) ∗ _) = _
    rw [ha, show p + BitVec.ofNat 64 32 = p + 32#64 from rfl,
      show (32 : Nat) = 16 + 16 from rfl, hb, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl,
      show (16 : Nat) = 8 + 8 from rfl, hc, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl,
      hd, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sepConj_assoc]
  rw [heq]
  have hp16 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    rw [← hpad]; exact AtomSep.ptsTo_uninit_of_full (p + 32#64) pad16
  have hstep := LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 p w0)
    (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 (p + 8#64) w1)
      (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 (p + 16#64) w2)
        (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 (p + 24#64) w3)
          (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono hp16 (AtomSep.bupd_intro (ptsToUninit (p + 48#64) nRest))))))
  exact Entails.trans (by sep_perm) (Entails.trans hstep (AtomSep.bupd_mono (by sep_perm)))

private theorem val_encodeLE_w128_decodeLE {xs : List (BitVec 8)} (hx : xs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 xs) = xs := by
  simpa [Val.encodeLE, Val.decodeLE] using leBytes128_word128_exact hx

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd

private theorem fuse_split40_sret16 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 24) 0)))) ⊢
      ptsTo (p + 16#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 16#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

private theorem fuse_split48_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    (ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 24) 0))) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 32) 0)))) ⊢
      ptsTo (p + 8#64) .full bs := by
  have h48 := (ptsTo_split48 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h48
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h48; exact Entails.of_eq h48

private theorem fuse_split80_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 80) :
    (ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 24) 0))) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 32) 0))) ∗
      ptsTo (p + 56#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 48) 0))) ∗
      ptsTo (p + 72#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 64) 0)))) ⊢
      ptsTo (p + 8#64) .full bs := by
  have h80 := (ptsTo_split80 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h80
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h80; exact Entails.of_eq h80

private theorem spe_copy_tag_40_sret8 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (tag : Nat) (tagWord : BitVec 64) {w1 w2 w3 : BitVec 64} {bs16 : List (BitVec 8)}
    (hp : (p + 8#64).toNat + 48 ≤ 2 ^ 64) (htag : tag = 13 ∨ tag = 14)
    (htw : speTagBaseWord + BitVec.ofNat 64 tag = tagWord) (h16 : bs16.length = 16) :
    (ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 tagWord)) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 w1)) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 w2)) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 w3)) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16))) ⊢
      SignalProtocolErrorAnyOwn block (p + 8#64) .full := by
  subst htw; rw [val_encodeLE_w128_decodeLE h16]
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  have h1 := (ptsTo_append_full (p + 16#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp))).symm
  have h2 := (ptsTo_append_full (p + 16#64) (leBytes64 w1 ++ leBytes64 w2) (leBytes64 w3) (hb (by simp))).symm
  have h3 := (ptsTo_append_full (p + 16#64) ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) bs16 (hb (by simp [h16]))).symm
  rw [show (leBytes64 w1).length = 8 from rfl, show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h1
  rw [show (leBytes64 w1 ++ leBytes64 w2).length = 16 from rfl, show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3).length = 24 from rfl, show (p + 16#64) + BitVec.ofNat 64 24 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h3
  change (ptsTo (p + 8#64) .full (leBytes64 _) ∗ ptsTo (p + 16#64) .full (leBytes64 w1) ∗
    ptsTo (p + 24#64) .full (leBytes64 w2) ∗ ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full bs16) ⊢ _
  sep_rw [h1]; sep_rw [h2]; sep_rw [h3]
  have hbs : (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ bs16).length = 40 := by simp [h16]
  rcases htag with rfl | rfl
  · have h := spe_copy_tag_own block (p + 8#64) 13 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h
    exact Entails.trans (by sep_perm) h
  · have h := spe_copy_tag_own block (p + 8#64) 14 hp (by decide) hbs
    unfold ptsToU64 at h; rw [show (p + 8#64) + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h
    exact Entails.trans (by sep_perm) h

private theorem pack_pk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option PreKeyRecord) (hopt : opt = none) (hp : p.toNat + 56 ≤ 2 ^ 64) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full) ⊢
      PollReadyPreKeyResultOwn block p opt := by
  subst hopt; unfold PollReadyPreKeyResultOwn ptsToU64; exact pure_sepConj_intro_left hp (by sep_perm)

private theorem pack_spk_err (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (opt : Option SignedPreKeyRecordStructure) {bs16a bs16b : List (BitVec 8)}
    (hopt : opt = none) (hp : p.toNat + 88 ≤ 2 ^ 64) (ha : bs16a.length = 16) (hb : bs16b.length = 16) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗ SignalProtocolErrorAnyOwn block (p + 8#64) .full ∗
      ptsTo (p + 56#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16a)) ∗
      ptsTo (p + 72#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16b))) ⊢
      PollReadySignedPreKeyResultOwn block p opt := by
  subst hopt; rw [val_encodeLE_w128_decodeLE ha, val_encodeLE_w128_decodeLE hb]
  have h1 := (ptsTo_append_full (p + 56#64) bs16a bs16b (by omega)).symm
  rw [ha, show (p + 56#64) + BitVec.ofNat 64 16 = p + 72#64 by rw [BitVec.add_assoc]; rfl] at h1
  sep_rw [h1]; unfold PollReadySignedPreKeyResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (bs16a ++ bs16b))
  exact pure_sepConj_intro_left ⟨hp, by simp [ha, hb]⟩ (by sep_perm)

/-! ## 1. `OneTimePreKeyFiles::get_pre_key::{closure#0}` -/

public section

@[expose] def getPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option PreKeyRecord :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => (PreKeyRecord.deserialize (b :: bs)).toOption
  | _ => none

@[expose] def getPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8)))
    (id : BitVec 32) (physAvail slotsAvail codecPhys codecSlots : Nat) : AbiSpec where
  stackNeed := 33024 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 56 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ DirValidRead tree dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + codecPhys ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 56 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadyPreKeyResultOwn m.Block sretPtr (getPreKeyOpt tree.entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗
    ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + codecPhys))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + codecSlots))

#derive_abi_frames getPreKeyPollSpec

end

private abbrev getOpkPollSym : SymId := 7

private def getOpkPollProg : MidProg :=
  MidProg.empty.add getOpkPollSym
    { fn := cliStoresGetOpkPoll_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresGetOpkPoll_hints.frameSize cliStoresGetOpkPoll_hints.chunks }

private def getOpkPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def getOpkPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => getOpkPollMaxCalleeStack m
  | 1 => getOpkPollMaxCalleeStack m
  | 2 => getOpkPollMaxCalleeStack m
  | 3 => m.freeStackNeed
  | 4 => 32
  | 7 => 256 + getOpkPollMaxCalleeStack m
  | _ => 0

private def getOpkPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (keyCodecPhys keyCodecSlots : Nat) : arm64V4Arch.EnvCtx where
  symAddr := symAddrOfHints cliStoresGetOpkPoll_hints pl (pl.atomAddr getPreKeyPollAtom.id)
  callConvs := cliStoresGetOpkPoll_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ sretPtr id pa sa,
      sp = abiToV4Gpr 1 2 0 (decimalSpec m sretPtr id pa sa)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ sretPtr slicePtr dq bs pa sa,
      sp = abiToV4Sret 3 2 (preKeyRecordDeserializeSpec m sretPtr slicePtr dq bs pa sa keyCodecPhys keyCodecSlots)) ∨
    (s = 3 ∧ cId = 4 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 4 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) ∨
    (s = 4 ∧ cId = 5 ∧ ∃ ptr w0,
      sp = abiToV4Gpr 5 1 1 (dropGlueSpeCopyWordSpec ptr w0))

private theorem ptsToUninit_160_opk_split (p : BitVec 64) :
    ptsToUninit p 160 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 16 ∗
        ptsToUninit (p + 48#64) 8 ∗ ptsToUninit (p + 56#64) 24 ∗ ptsToUninit (p + 80#64) 16 ∗
        ptsToUninit (p + 96#64) 8 ∗ ptsToUninit (p + 104#64) 48 ∗ ptsToUninit (p + 152#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 144) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 128) (by decide)
  have h3 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 112) (by decide)
  have h4 := ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 104) (by decide)
  have h5 := ptsToUninit_add (addr := p + 56#64) (m := 24) (n := 80) (by decide)
  have h6 := ptsToUninit_add (addr := p + 80#64) (m := 16) (n := 64) (by decide)
  have h7 := ptsToUninit_add (addr := p + 96#64) (m := 8) (n := 56) (by decide)
  have h8 := ptsToUninit_add (addr := p + 104#64) (m := 48) (n := 8) (by decide)
  change ptsToUninit p (16 + 144) = _
  conv_lhs =>
    rw [h1, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, show (144 : Nat) = 16 + 128 from rfl, h2,
      show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (128 : Nat) = 16 + 112 from rfl, h3,
      show (p + 32#64) + BitVec.ofNat 64 16 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
      show (112 : Nat) = 8 + 104 from rfl, h4,
      show (p + 48#64) + BitVec.ofNat 64 8 = p + 56#64 by rw [BitVec.add_assoc]; rfl,
      show (104 : Nat) = 24 + 80 from rfl, h5,
      show (p + 56#64) + BitVec.ofNat 64 24 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
      show (80 : Nat) = 16 + 64 from rfl, h6,
      show (p + 80#64) + BitVec.ofNat 64 16 = p + 96#64 by rw [BitVec.add_assoc]; rfl,
      show ptsToUninit (p + 96#64) 64 = ptsToUninit (p + 96#64) (8 + 56) from rfl, h7,
      show (p + 96#64) + BitVec.ofNat 64 8 = p + 104#64 by rw [BitVec.add_assoc]; rfl,
      show ptsToUninit (p + 104#64) 56 = ptsToUninit (p + 104#64) (48 + 8) from rfl, h8,
      show (p + 104#64) + BitVec.ofNat 64 48 = p + 152#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsToUninit_56_sret_split (p : BitVec 64) :
    ptsToUninit p 56 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 48) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 40) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 32) (by decide)
  have h4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 24) (by decide)
  have h5 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 16) (by decide)
  change ptsToUninit p (8 + 48) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (48 : Nat) = 8 + 40 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (40 : Nat) = 8 + 32 from rfl, h3,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (32 : Nat) = 8 + 24 from rfl, h4,
    show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show (24 : Nat) = 8 + 16 from rfl, h5,
    show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl]

private theorem getOpkPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) :
    Arm64ProgLinked onExit ctx getOpkPollProg (getOpkPollExt m keyCodecPhys keyCodecSlots)
      (getOpkPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded getPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getPreKeyPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getPreKeyPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExt : Arm64ExtSound onExit ctx (getOpkPollExt m keyCodecPhys keyCodecSlots) (getOpkPollStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, sr, id, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, dp, pp, np, dqd, dqp, dqn, dqf, tr, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, slp, dq, bs, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, w0, rfl⟩
    · have hlu : cliStoresGetOpkPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 (getOpkPollStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getOpkPollExt m keyCodecPhys keyCodecSlots).symAddr 0 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by
        simp only [decimalSpec, getOpkPollStackOf, getOpkPollMaxCalleeStack]
        exact Nat.add_le_add (by decide) (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.decimal_ok sr id pa sa)
    · have hlu : cliStoresGetOpkPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 4 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 4 0 (getOpkPollStackOf m 1) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getOpkPollExt m keyCodecPhys keyCodecSlots).symAddr 1 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirGetSpec, getOpkPollStackOf, getOpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_get_ok sr dp pp np dqd dqp dqn dqf tr db ch nm pa sa)
    · have hlu : cliStoresGetOpkPoll_ccTable.lookup 3 = some (aapcs64Sret 2) := by decide
      have hc : c = aapcs64Sret 2 := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (getOpkPollStackOf m 2) .sysv :=
        Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getOpkPollExt m keyCodecPhys keyCodecSlots).symAddr 2 = pl.symAddr preKeyRecordDeserializeSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_sret (by simp [preKeyRecordDeserializeSpec, getOpkPollStackOf, getOpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hext.pre_key_record_deserialize_ok sr slp dq bs pa sa)
    · have hlu : cliStoresGetOpkPoll_ccTable.lookup 4 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (getOpkPollStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getOpkPollExt m keyCodecPhys keyCodecSlots).symAddr 3 = pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [freeBlockNoRefundSpec, getOpkPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    · have hlu : cliStoresGetOpkPoll_ccTable.lookup 5 = some (aapcs64CallConv 1 1 0 0 false) := by decide
      have hc : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 1 1 (getOpkPollStackOf m 4) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getOpkPollExt m keyCodecPhys keyCodecSlots).symAddr 4 =
          pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by change 32 ≤ 32; decide)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cli_drop_glue_spe_copy_word_ok hctx ptr w0)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliStoresGetOpkPoll_cc)
    (show cliStoresGetOpkPoll_ccTable.lookup 0 = some cliStoresGetOpkPoll_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine cliStoresGetOpkPoll_lowerSoundWith onExit pl ctx envCtx (getOpkPollMaxCalleeStack m)
    (fun d => getOpkPollStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [cliStoresGetOpkPoll_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    · exact Nat.le_trans (by decide : 32 ≤ 32768) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [cliStoresGetOpkPoll_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [cliStoresGetOpkPoll_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

set_option hygiene false in
local macro "get_opk_v5_prologue" : tactic => `(tactic| (
  let ext : arm64V4Arch.EnvCtx := getOpkPollExt m keyCodecPhys keyCodecSlots
  have hLinked := getOpkPoll_hLinked hpl hctx hext hintra
  let spec := getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots
  refine abiCallOk_of_wpProgCall_sret_first (P := getOpkPollProg) (ext := ext) (tp := 0#64)
    (stackOf := getOpkPollStackOf m) (flavor := .sysv) (sym := getOpkPollSym) (ccId := 0)
    (cc := cliStoresGetOpkPoll_cc) (nArgs := 1) hLinked
    (show cliStoresGetOpkPoll_ccTable.lookup 0 = some cliStoresGetOpkPoll_cc by decide)
    (by simp [getPreKeyPollSpec, getOpkPollStackOf, getOpkPollMaxCalleeStack]; omega)
    (fun sr xs => spec.pre { regsOfGprList xs with x8 := sr })
    (fun sr xs => spec.post { regsOfGprList xs with x8 := sr } default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  dsimp only [spec, getPreKeyPollSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hsret, hpath, hvread, hphys, hslots⟩
  unfold BoxedFuture16IdOwn
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hfut_ne, hfut_al, hfut_bnd⟩
  prog_inline
  intro ab _
  sep_rw [Entails.of_eq ((ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliStoresGetOpkPoll_l2.allocas ab).trans
    (ProofLib.Arm64.V4.allocaRes_singleton _ ab))]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hab56 : (ab 0 + 56#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 56 < _; omega)]; change (ab 0).toNat + 56 + 24 ≤ _; omega
  have hab104 : (ab 0 + 104#64).toNat + 56 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 104 < _; omega)]; change (ab 0).toNat + 104 + 56 ≤ _; omega
  have hab112 : (ab 0 + 112#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 112 < _; omega)]; change (ab 0).toNat + 112 + 48 ≤ _; omega
  have hsret8 : (sr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sr.toNat + 8 < _; omega)]; change sr.toNat + 8 + 48 ≤ _; omega
  sep_rw [Entails.of_eq (ptsToUninit_160_opk_split (ab 0))]
  sep_rw [Entails.of_eq (ptsToUninit_56_sret_split sr)]
  prog_steps_block
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 56#64, id, physAvail, slotsAvail, rfl⟩ :
    ext.calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 56#64) id physAvail slotsAvail))) => _
  · exact ⟨rfl, by simp, hab56, by omega, by omega⟩
  let nm := decimalBytes id.toNat
  let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capD bufD,
    ⌜(ab 0 + 56#64).toNat + 24 ≤ 2 ^ 64 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 ((ab 0 + 56#64) + 8#64) .full bufD ∗
    ptsToU64 ((ab 0 + 56#64) + 16#64) .full (BitVec.ofNat 64 nm.length) ∗
    (if capD = 0 then emp else ptsTo bufD .full nm ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capD
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufD
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; dsimp only [nm] at hleD; omega
  have hcapD_eq0_false : (BitVec.ofNat 64 capD == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
  have hcapD_ne0_true : (BitVec.ofNat 64 capD != 0#64) = true := by simp [bne, hcapD_eq0_false]
  conv_lhs => simp only [hcapD_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 56#64) + 8#64 = ab 0 + 64#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 56#64) + 16#64 = ab 0 + 72#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  prog_ext_call! (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 104#64, selfPtr, pathPtr, bufD, dqDir, dqPath, .full, dqFs, tree, dirBytes, changed, nm, p1, s1, rfl⟩ :
    ext.calls 1 2 (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 104#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs tree dirBytes changed nm p1 s1))) => _
  · exact ⟨rfl, rfl, rfl, rfl, by omega, hpath, by dsimp only [nm] at hleD ⊢; omega, hvread, by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩
  have hok_cmn : (resultOkNeg2Word + 2#64 != 0#64) = false := by decide
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + keyCodecPhys)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + keyCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp only [p2, p1, pEnd]; omega) (by dsimp only [s2, s1, sEnd]; omega)))

set_option maxHeartbeats 800000 in
private theorem get_pre_key_poll_no_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hno : ∀ b bs, dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) ≠ some (b :: bs)) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_opk_v5_prologue
  cases hget : dirGetOpt tree.entries dirBytes changed nm with
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 104#64) (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
      ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
        (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
      ptsToU64 (ab 0 + 104#64) .full w0 ∗ ptsTo ((ab 0 + 104#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro w0
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro bsTail
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro Hspe
    conv_lhs => rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spe⟩
    have hsp40 := ptsTo_split40 ((ab 0 + 104#64) + 8#64) htail_len
    rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl] at hsp40
    conv_lhs => rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hsp40]
    prog_steps_block
    have hcmn_true : (w0 + 2#64 != 0#64) = true := by simp [cmn_neg2_ne hw0_ne]
    conv_rhs => simp only [hcmn_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
      (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
        ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
        ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
        ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
        ptsToU64 (ab 0 + 104#64) .full w0 ∗
        ptsToU64 (ab 0 + 112#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
        ptsToU64 (ab 0 + 128#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (ab 0 + 136#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToUninit (ab 0 + 152#64) 8 ∗
        ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
        ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
        ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
        Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      prog_steps_block
      wp_erased_enter_l2; prog_steps_block
      prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
          ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
          ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
          ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
          ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
          ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗ Hspe) ⊢
          PollReadyPreKeyResultOwn m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) := by
        sep_rw [fuse_split40_sret16 sr htail_len]
        have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
            SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
          have h1 := hrec_spe (sr + 8#64) hsret8
          rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1; exact h1
        sep_rw [hspe]
        exact Entails.trans (by sep_perm)
          (pack_pk_err m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) (by unfold getPreKeyOpt; rw [hget]) hsret)
      sep_rw [hres]; sep_rw [hmono2]
      refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
      sep_cancel
  | some bytes =>
    cases bytes with
    | cons b0 bsRest => exact False.elim (hno b0 bsRest hget)
    | nil =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
        ⌜(ab 0 + 104#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
        ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block ((ab 0 + 104#64) + 8#64) .full [] ∗
        ptsTo ((ab 0 + 104#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad16
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
      conv_lhs => rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 104#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl]
      unfold RustVecU8Own
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
        ⌜(ab 0 + 112#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 112#64) + 8#64) .full bufB ∗
        ptsToU64 ((ab 0 + 112#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
        (if capB = 0 then emp else ptsTo bufB .full [] ∗
          (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (capB - ([] : List (BitVec 8)).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro capB
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bufB
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
      conv_lhs => rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
      by_cases hcB : capB = 0
      · subst hcB; conv_lhs => simp only [List.length_nil, ↓reduceIte]
        prog_steps_block
        conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        rename_i bs32 hbs32
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗
            ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
            ptsTo (ab 0 + 32#64) .full bs32 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
            ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 112#64) .full 0#64 ∗ ptsToU64 (ab 0 + 120#64) .full bufB ∗ ptsToU64 (ab 0 + 128#64) .full 0#64 ∗
            ptsTo (ab 0 + 136#64) .full pad16 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [show (18446744073709551615#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          wp_erased_enter_l2; prog_steps_block
          wp_erased_enter_l2; prog_steps_block
          prog_reclaim
          rename_i bs0 hbs0
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          sep_rw [spe_copy_tag_40_sret8 m.Block sr 13 0x800000000000000d#64 hsret8 (Or.inl rfl) (by decide) hbs0]
          sep_rw [pack_pk_err m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) (by unfold getPreKeyOpt; rw [hget]) hsret]
          sep_rw [hmono2]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel
      · conv_lhs => simp only [List.length_nil, hcB, ↓reduceIte]
        have hcapB_eq0_false : (BitVec.ofNat 64 capB == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro h; exact hcB ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
        prog_steps_block
        conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        rename_i bs32 hbs32
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
          (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗
            ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
            ptsTo (ab 0 + 32#64) .full bs32 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
            ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 120#64) .full bufB ∗ ptsToU64 (ab 0 + 128#64) .full 0#64 ∗
            ptsTo (ab 0 + 136#64) .full pad16 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB [] hleB (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
            (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
            (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
            (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsToUninit (ab 0) 16 ∗
              ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
              ptsTo (ab 0 + 32#64) .full bs32 ∗ ptsToUninit (ab 0 + 48#64) 8 ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
              ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
              ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
              ptsToUninit (ab 0 + 96#64) 8 ∗
              ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 120#64) .full bufB ∗ ptsToU64 (ab 0 + 128#64) .full 0#64 ∗
              ptsTo (ab 0 + 136#64) .full pad16 ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            prog_steps_block
            conv_rhs => simp only [show (18446744073709551615#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]
            wp_erased_enter_l2; prog_steps_block
            wp_erased_enter_l2; prog_steps_block
            wp_erased_enter_l2; prog_steps_block
            prog_reclaim
            rename_i bs0 hbs0
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            sep_rw [spe_copy_tag_40_sret8 m.Block sr 13 0x800000000000000d#64 hsret8 (Or.inl rfl) (by decide) hbs0]
            sep_rw [pack_pk_err m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) (by unfold getPreKeyOpt; rw [hget]) hsret]
            sep_rw [hmono2]
            refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
            sep_cancel

set_option maxHeartbeats 800000 in
private theorem get_pre_key_poll_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest)) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  get_opk_v5_prologue
  rw [show dirGetOpt tree.entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
    ⌜(ab 0 + 104#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
    ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗
    RustVecU8Own m.Block ((ab 0 + 104#64) + 8#64) .full (b0 :: bsRest) ∗
    ptsTo ((ab 0 + 104#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro pad16
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
  conv_lhs => rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 104#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
    ⌜(ab 0 + 112#64).toNat + 24 ≤ 2 ^ 64 ∧ (b0 :: bsRest).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 112#64) + 8#64) .full bufB ∗
    ptsToU64 ((ab 0 + 112#64) + 16#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
    (if capB = 0 then emp else ptsTo bufB .full (b0 :: bsRest) ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capB
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufB
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  have hcapB_eq0_false : (BitVec.ofNat 64 capB == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
  have hlenB_eq0_false : (BitVec.ofNat 64 (b0 :: bsRest).length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h
    have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using h)
    simp at this
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  conv_lhs => simp only [hcapB_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  conv_rhs => simp only [hlenB_eq0_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  let Fpk : SepProp :=
    ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗
    ptsToUninit (ab 0 + 48#64) 8 ∗
    ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
    ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
    ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
    ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
    ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
    ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
    ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
    ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
    ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ ctx
  refine ProofLib.Arm64.V5.arm64WpProgOps_call_ext_bupd (P := getOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
    (spec := abiToV4Sret 3 2 (preKeyRecordDeserializeSpec m (ab 0 + 104#64) bufB .full (b0 :: bsRest) p2 s2 keyCodecPhys keyCodecSlots))
    (F := Fpk) rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 104#64, bufB, .full, b0 :: bsRest, p2, s2, rfl⟩) ?_ ?_
  · change _ ⊢ |==> ((preKeyRecordDeserializeSpec m (ab 0 + 104#64) bufB .full (b0 :: bsRest) p2 s2 keyCodecPhys keyCodecSlots).pre
      { (default : MachineRegs) with x0 := bufB, x1 := BitVec.ofNat 64 (b0 :: bsRest).length, x8 := ab 0 + 104#64 } ∗ Fpk)
    dsimp only [preKeyRecordDeserializeSpec, Fpk]
    have hreset := bupd_reset_dir_get_slot (ab 0 + 104#64) resultOkNeg2Word (BitVec.ofNat 64 capB) bufB
      (BitVec.ofNat 64 (b0 :: bsRest).length) pad16 8 hpad16 (by decide)
    rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 104#64) + 16#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 104#64) + 24#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 104#64) + 32#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 104#64) + 48#64 = ab 0 + 152#64 by rw [BitVec.add_assoc]; rfl] at hreset
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 104#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 112#64) .full (BitVec.ofNat 64 capB) ∗
        ptsToU64 (ab 0 + 120#64) .full bufB ∗ ptsToU64 (ab 0 + 128#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
        ptsTo (ab 0 + 136#64) .full pad16 ∗ ptsToUninit (ab 0 + 152#64) 8) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono hreset Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
    · sep_perm
    · exact ⟨rfl, rfl, rfl, hab104, by simp at hleB ⊢; omega, hlen_fc, by dsimp only [p2, p1]; omega, by dsimp only [s2, s1]; omega⟩
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · change ((∃ₛ paP saP,
        ⌜p2 - keyCodecPhys ≤ paP ∧ s2 - keyCodecSlots ≤ saP⌝ ∗
        PreKeyRecordResultOwn m.Block (ab 0 + 104#64) (PreKeyRecord.deserialize (b0 :: bsRest)) ∗
        ptsTo bufB .full (b0 :: bsRest) ∗ m.Heap paP saP) ∗ Fpk) ⊢ _
      dsimp only [Fpk, List.reverse_nil, List.nil_append]
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro paP
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro saP
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨hpaP, hsaP⟩
      sep_rw [m.Heap_mono (phys := paP) (slots := saP) (phys' := pEnd) (slots' := sEnd)
        (by dsimp only [p2, p1, pEnd]; omega) (by dsimp only [s2, s1, sEnd]; omega)]
      cases hpk : PreKeyRecord.deserialize (b0 :: bsRest) with
      | error err =>
        dsimp only [PreKeyRecordResultOwn]
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜(ab 0 + 104#64).toNat + 56 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0 + 104#64) .full vecNoneNicheWord ∗
            LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorOwn m.Block ((ab 0 + 104#64) + 8#64) .full err) ∗ _) ?_
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; intro _
        conv_lhs => rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl]
        sep_rw [speOwn_to_any]
        sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 112#64) hab112]
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
          ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
            (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
          ptsToU64 (ab 0 + 112#64) .full w0 ∗ ptsTo ((ab 0 + 112#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro w0
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro bsTail
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro Hspe
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨_, htail_len, hrec_spe⟩
        have hsp40 := ptsTo_split40 ((ab 0 + 112#64) + 8#64) htail_len
        rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 120#64) + 8#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 120#64) + 16#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 120#64) + 24#64 = ab 0 + 144#64 by rw [BitVec.add_assoc]; rfl] at hsp40
        conv_lhs => rw [show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl]
        sep_rw [Entails.of_eq hsp40]
        have hneg1_ne : (vecNoneNicheWord + 1#64 != 0#64) = false := by decide
        prog_steps_block
        conv_rhs => simp only [hneg1_ne, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
          (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU64 (ab 0 + 104#64) .full vecNoneNicheWord ∗
            ptsToU64 (ab 0 + 112#64) .full w0 ∗
            ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE bsTail 0) ∗
            ptsToU64 (ab 0 + 128#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
            ptsToU64 (ab 0 + 136#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
            ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [hcapD_ne0_true, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
            (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
            (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
            (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
              ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
              ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
              ptsToUninit (ab 0 + 48#64) 8 ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
              ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
              ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 8 ∗
              ptsToU64 (ab 0 + 104#64) .full vecNoneNicheWord ∗
              ptsToU64 (ab 0 + 112#64) .full w0 ∗
              ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 128#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 136#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            prog_steps_block
            wp_erased_enter_l2; prog_steps_block
            clear hpaP hsaP
            prog_reclaim
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
                ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
                ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
                ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
                ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
                ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗ Hspe) ⊢
                PollReadyPreKeyResultOwn m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) := by
              sep_rw [fuse_split40_sret16 sr htail_len]
              have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
                  SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
                have h1 := hrec_spe (sr + 8#64) hsret8
                rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1; exact h1
              sep_rw [hspe]
              exact Entails.trans (by sep_perm)
                (pack_pk_err m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) (by unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; rfl) hsret)
            sep_rw [hres]
            refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
            sep_cancel
      | ok rec =>
        dsimp only [PreKeyRecordResultOwn]
        sep_rw [headRelocatable_preKeyRecordOwn m.Block rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id (ab 0 + 104#64) hab104]
        refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hpk,
          ⌜w0 ≠ vecNoneNicheWord ∧ bsTail.length = 48 ∧
            (∀ dst : BitVec 64, dst.toNat + 56 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hpk) ⊢ LibsignalBinary.Proofs.Protocol.DefsLayout.PreKeyRecordOwn m.Block dst .full rec.preKey.publicKey rec.preKey.privateKey rec.preKey.id)⌝ ∗
          ptsToU64 (ab 0 + 104#64) .full w0 ∗ ptsTo ((ab 0 + 104#64) + 8#64) .full bsTail ∗ Hpk) ∗ _) ?_
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro w0
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro bsTail
        conv_lhs => rw [AtomSep.sepExists_sepConj_left]
        apply sepExists_elim; intro Hpk
        conv_lhs => rw [sepConj_assoc]
        apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_pk⟩
        have hsp48 := ptsTo_split48 ((ab 0 + 104#64) + 8#64) htail_len
        rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 112#64) + 8#64 = ab 0 + 120#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 112#64) + 16#64 = ab 0 + 128#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 112#64) + 24#64 = ab 0 + 136#64 by rw [BitVec.add_assoc]; rfl,
          show (ab 0 + 112#64) + 32#64 = ab 0 + 144#64 by rw [BitVec.add_assoc]; rfl] at hsp48
        conv_lhs => rw [show (ab 0 + 104#64) + 8#64 = ab 0 + 112#64 by rw [BitVec.add_assoc]; rfl]
        sep_rw [Entails.of_eq hsp48]
        have hcmn1_ne : (w0 + 1#64 != 0#64) = true := by simp [cmn_neg1_ne hw0_ne]
        have hcmn1_eq : (w0 + 1#64 == 0#64) = false := by
          rw [Bool.eq_false_iff]; intro h; exact cmn_neg1_ne hw0_ne (by simpa using h)
        prog_steps_block
        conv_rhs => simp only [hcmn1_ne, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
          (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗
            ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsToUninit (ab 0 + 48#64) 8 ∗
            ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsToUninit (ab 0 + 96#64) 8 ∗
            ptsToU64 (ab 0 + 104#64) .full w0 ∗
            ptsToU64 (ab 0 + 112#64) .full (word64OfBytesLE bsTail 0) ∗
            ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
            ptsToU64 (ab 0 + 128#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
            ptsToU64 (ab 0 + 136#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
            ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            Hpk ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getOpkPollProg) (ext := ext) (sym := 3) (cc := 4)
            (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
            (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
            (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsToUninit (ab 0) 16 ∗
              ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
              ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
              ptsToUninit (ab 0 + 48#64) 8 ∗
              ptsToU64 (ab 0 + 56#64) .full (BitVec.ofNat 64 capD) ∗
              ptsToU64 (ab 0 + 64#64) .full bufD ∗ ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 nm.length) ∗
              ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
              ptsToUninit (ab 0 + 96#64) 8 ∗
              ptsToU64 (ab 0 + 104#64) .full w0 ∗
              ptsToU64 (ab 0 + 112#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 120#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 128#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU64 (ab 0 + 136#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
              ptsToU128 (ab 0 + 144#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              Hpk ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            prog_steps_block
            conv_rhs => simp only [hcmn1_eq, Bool.false_eq_true, ↓reduceIte]
            wp_erased_enter_l2; prog_steps_block
            prog_ext_call! (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, ab 0 + 104#64, 0x800000000000000d#64, rfl⟩ :
              ext.calls 4 5 (abiToV4Gpr 5 1 1 (dropGlueSpeCopyWordSpec (ab 0 + 104#64) 0x800000000000000d#64))) => _
            intro rets
            cases rets with
            | nil => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
            | cons r0 rest =>
              cases r0 with
              | int w v =>
                cases w with
                | w64 =>
                  cases rest with
                  | nil =>
                    dsimp only [abiToV4Gpr, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, dropGlueSpeCopyWordSpec,
                      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
                    prog_steps_block
                    wp_erased_enter_l2; prog_steps_block
                    clear hpaP hsaP
                    prog_reclaim
                    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                    have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
                        ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
                        ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
                        ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
                        ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 24) 0))) ∗
                        ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗ Hpk) ⊢
                        PollReadyPreKeyResultOwn m.Block sr (getPreKeyOpt tree.entries dirBytes changed id) := by
                      sep_rw [fuse_split48_sret8 sr htail_len]
                      unfold getPreKeyOpt; rw [hget]; dsimp only; rw [hpk]; dsimp only [Except.toOption, PollReadyPreKeyResultOwn]
                      exact Entails.trans (by sep_perm) (hrec_pk sr hsret)
                    sep_rw [hres]
                    refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
                      (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
                    sep_cancel
                  | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
                | _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
              | _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
    · change (⌜False⌝ ∗ Fpk) ⊢ _
      exact pure_sepConj_elim_left False.elim

public theorem one_time_pre_key_files_get_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getPreKeyPollAtom.id) ctx
      (getPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail keyCodecPhys keyCodecSlots) := by
  cases hget : dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_pre_key_poll_no_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail (by simp [hget])
  | some bytes =>
    cases bytes with
    | nil => exact get_pre_key_poll_no_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail (by simp [hget])
    | cons b0 bsRest => exact get_pre_key_poll_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id b0 bsRest physAvail slotsAvail hget

/-! ## 2. `SignedPreKeyFiles::get_signed_pre_key::{closure#0}` -/

public section

@[expose] def getSignedPreKeyOpt (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) : Option SignedPreKeyRecordStructure :=
  match dirGetOpt entries dirBytes changed (decimalBytes id.toNat) with
  | some (b :: bs) => match KyberPreKeyRecord.deserialize (b :: bs) with | .ok rec => some rec.signedPreKey | .error _ => none
  | _ => none

@[expose] def getSignedPreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 12672 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 88 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead tree dirBytes changed nm ∧ SpkFileBounded tree.entries dirBytes changed nm ∧
      DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS ≤ physAvail ∧
      DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 88 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    PollReadySignedPreKeyResultOwn m.Block sretPtr (getSignedPreKeyOpt tree.entries dirBytes changed id) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS))
      (slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS))

#derive_abi_frames getSignedPreKeyPollSpec

end

private abbrev getSpkPollSym : SymId := 7

private def getSpkPollProg : MidProg :=
  MidProg.empty.add getSpkPollSym
    { fn := cliStoresGetSpkPoll_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresGetSpkPoll_hints.frameSize cliStoresGetSpkPoll_hints.chunks }

private def getSpkPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  12288 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def getSpkPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => getSpkPollMaxCalleeStack m
  | 1 => getSpkPollMaxCalleeStack m
  | 2 => getSpkPollMaxCalleeStack m
  | 3 => m.freeStackNeed
  | 4 => 32
  | 7 => 384 + getSpkPollMaxCalleeStack m
  | _ => 0

private def getSpkPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : arm64V4Arch.EnvCtx where
  symAddr := symAddrOfHints cliStoresGetSpkPoll_hints pl (pl.atomAddr getSignedPreKeyPollAtom.id)
  callConvs := cliStoresGetSpkPoll_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ sretPtr id pa sa,
      sp = abiToV4Gpr 1 2 0 (decimalSpec m sretPtr id pa sa)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ sretPtr slicePtr dq bs pa sa, bs ≠ [] ∧
      sp = abiToV4Gpr 3 3 0 (decodeKyberPreKeySpec m sretPtr slicePtr dq bs pa sa)) ∨
    (s = 3 ∧ cId = 3 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) ∨
    (s = 4 ∧ cId = 4 ∧ ∃ ptr w0,
      sp = abiToV4Gpr 4 1 1 (dropGlueSpeCopyWordSpec ptr w0))

private theorem ptsToUninit_288_spk_split (p : BitVec 64) :
    ptsToUninit p 288 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 16 ∗
        ptsToUninit (p + 32#64) 16 ∗ ptsToUninit (p + 48#64) 16 ∗ ptsToUninit (p + 64#64) 16 ∗
        ptsToUninit (p + 80#64) 16 ∗ ptsToUninit (p + 96#64) 16 ∗ ptsToUninit (p + 112#64) 16 ∗
        ptsToUninit (p + 128#64) 8 ∗ ptsToUninit (p + 136#64) 24 ∗ ptsToUninit (p + 160#64) 16 ∗
        ptsToUninit (p + 176#64) 8 ∗ ptsToUninit (p + 184#64) 48 ∗ ptsToUninit (p + 232#64) 40 ∗
        ptsToUninit (p + 272#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 280) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 272) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 256) (by decide)
  have h4 := ptsToUninit_add (addr := p + 32#64) (m := 16) (n := 240) (by decide)
  have h5 := ptsToUninit_add (addr := p + 48#64) (m := 16) (n := 224) (by decide)
  have h6 := ptsToUninit_add (addr := p + 64#64) (m := 16) (n := 208) (by decide)
  have h7 := ptsToUninit_add (addr := p + 80#64) (m := 16) (n := 192) (by decide)
  have h8 := ptsToUninit_add (addr := p + 96#64) (m := 16) (n := 176) (by decide)
  have h9 := ptsToUninit_add (addr := p + 112#64) (m := 16) (n := 160) (by decide)
  have h10 := ptsToUninit_add (addr := p + 128#64) (m := 8) (n := 152) (by decide)
  have h11 := ptsToUninit_add (addr := p + 136#64) (m := 24) (n := 128) (by decide)
  have h12 := ptsToUninit_add (addr := p + 160#64) (m := 16) (n := 112) (by decide)
  have h13 := ptsToUninit_add (addr := p + 176#64) (m := 8) (n := 104) (by decide)
  have h14 := ptsToUninit_add (addr := p + 184#64) (m := 48) (n := 56) (by decide)
  have h15 := ptsToUninit_add (addr := p + 232#64) (m := 40) (n := 16) (by decide)
  change ptsToUninit p (8 + 280) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (280 : Nat) = 8 + 272 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (272 : Nat) = 16 + 256 from rfl, h3,
    show (p + 16#64) + BitVec.ofNat 64 16 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show (256 : Nat) = 16 + 240 from rfl, h4,
    show (p + 32#64) + BitVec.ofNat 64 16 = p + 48#64 by rw [BitVec.add_assoc]; rfl,
    show (240 : Nat) = 16 + 224 from rfl, h5,
    show (p + 48#64) + BitVec.ofNat 64 16 = p + 64#64 by rw [BitVec.add_assoc]; rfl,
    show (224 : Nat) = 16 + 208 from rfl, h6,
    show (p + 64#64) + BitVec.ofNat 64 16 = p + 80#64 by rw [BitVec.add_assoc]; rfl,
    show (208 : Nat) = 16 + 192 from rfl, h7,
    show (p + 80#64) + BitVec.ofNat 64 16 = p + 96#64 by rw [BitVec.add_assoc]; rfl,
    show (192 : Nat) = 16 + 176 from rfl, h8,
    show (p + 96#64) + BitVec.ofNat 64 16 = p + 112#64 by rw [BitVec.add_assoc]; rfl,
    show (176 : Nat) = 16 + 160 from rfl, h9,
    show (p + 112#64) + BitVec.ofNat 64 16 = p + 128#64 by rw [BitVec.add_assoc]; rfl,
    show (160 : Nat) = 8 + 152 from rfl, h10,
    show (p + 128#64) + BitVec.ofNat 64 8 = p + 136#64 by rw [BitVec.add_assoc]; rfl,
    show (152 : Nat) = 24 + 128 from rfl, h11,
    show (p + 136#64) + BitVec.ofNat 64 24 = p + 160#64 by rw [BitVec.add_assoc]; rfl,
    show (128 : Nat) = 16 + 112 from rfl, h12,
    show (p + 160#64) + BitVec.ofNat 64 16 = p + 176#64 by rw [BitVec.add_assoc]; rfl,
    show (112 : Nat) = 8 + 104 from rfl, h13,
    show (p + 176#64) + BitVec.ofNat 64 8 = p + 184#64 by rw [BitVec.add_assoc]; rfl,
    show (104 : Nat) = 48 + 56 from rfl, h14,
    show (p + 184#64) + BitVec.ofNat 64 48 = p + 232#64 by rw [BitVec.add_assoc]; rfl,
    show (56 : Nat) = 40 + 16 from rfl, h15,
    show (p + 232#64) + BitVec.ofNat 64 40 = p + 272#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsToUninit_88_sret_split (p : BitVec 64) :
    ptsToUninit p 88 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗
        ptsToUninit (p + 56#64) 16 ∗ ptsToUninit (p + 72#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 56) (n := 32) (by decide)
  have h2 := ptsToUninit_add (addr := p + 56#64) (m := 16) (n := 16) (by decide)
  change ptsToUninit p (56 + 32) = _
  rw [h1, show p + BitVec.ofNat 64 56 = p + 56#64 from rfl, show (32 : Nat) = 16 + 16 from rfl, h2,
    show (p + 56#64) + BitVec.ofNat 64 16 = p + 72#64 by rw [BitVec.add_assoc]; rfl, ptsToUninit_56_sret_split p]
  simp only [sepConj_assoc]

private theorem getSpkPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) :
    Arm64ProgLinked onExit ctx getSpkPollProg (getSpkPollExt m) (getSpkPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded getSignedPreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded getSignedPreKeyPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers getSignedPreKeyPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExt : Arm64ExtSound onExit ctx (getSpkPollExt m) (getSpkPollStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, sr, id, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, dp, pp, np, dqd, dqp, dqn, dqf, tr, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, slp, dq, bs, pa, sa, hne, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, w0, rfl⟩
    · have hlu : cliStoresGetSpkPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 (getSpkPollStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getSpkPollExt m).symAddr 0 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by
        simp only [decimalSpec, getSpkPollStackOf, getSpkPollMaxCalleeStack]
        exact Nat.add_le_add (by decide) (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.decimal_ok sr id pa sa)
    · have hlu : cliStoresGetSpkPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 4 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 4 0 (getSpkPollStackOf m 1) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getSpkPollExt m).symAddr 1 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirGetSpec, getSpkPollStackOf, getSpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_get_ok sr dp pp np dqd dqp dqn dqf tr db ch nm pa sa)
    · have hlu : cliStoresGetSpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (getSpkPollStackOf m 2) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getSpkPollExt m).symAddr 2 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores20decode_kyber_pre_keyAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [decodeKyberPreKeySpec, getSpkPollStackOf, getSpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.decode_kyber_pre_key_ok sr slp dq bs pa sa hne)
    · have hlu : cliStoresGetSpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (getSpkPollStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getSpkPollExt m).symAddr 3 = pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [freeBlockNoRefundSpec, getSpkPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    · have hlu : cliStoresGetSpkPoll_ccTable.lookup 4 = some (aapcs64CallConv 1 1 0 0 false) := by decide
      have hc : c = aapcs64CallConv 1 1 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 1 1 (getSpkPollStackOf m 4) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (getSpkPollExt m).symAddr 4 =
          pl.atomAddr LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Proofs.Cli.StoresDrop1.cliDropGlueSpeAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by change 32 ≤ 32; decide)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (cli_drop_glue_spe_copy_word_ok hctx ptr w0)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliStoresGetSpkPoll_cc)
    (show cliStoresGetSpkPoll_ccTable.lookup 0 = some cliStoresGetSpkPoll_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine cliStoresGetSpkPoll_lowerSoundWith onExit pl ctx envCtx (getSpkPollMaxCalleeStack m)
    (fun d => getSpkPollStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [cliStoresGetSpkPoll_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    · exact Nat.le_trans (by decide : 32 ≤ 12288) (Nat.le_add_right _ _)
    · exact Nat.zero_le _
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [cliStoresGetSpkPoll_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [cliStoresGetSpkPoll_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

set_option hygiene false in
local macro "get_spk_v5_prologue" : tactic => `(tactic| (
  let ext : arm64V4Arch.EnvCtx := getSpkPollExt m
  have hLinked := getSpkPoll_hLinked hpl hctx hext hintra
  let spec := getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_sret_first (P := getSpkPollProg) (ext := ext) (tp := 0#64)
    (stackOf := getSpkPollStackOf m) (flavor := .sysv) (sym := getSpkPollSym) (ccId := 0)
    (cc := cliStoresGetSpkPoll_cc) (nArgs := 1) hLinked
    (show cliStoresGetSpkPoll_ccTable.lookup 0 = some cliStoresGetSpkPoll_cc by decide)
    (by simp [getSignedPreKeyPollSpec, getSpkPollStackOf, getSpkPollMaxCalleeStack]; omega)
    (fun sr xs => spec.pre { regsOfGprList xs with x8 := sr })
    (fun sr xs => spec.post { regsOfGprList xs with x8 := sr } default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  dsimp only [spec, getSignedPreKeyPollSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hsret, hpath, hvread, hspk_bnd, hphys, hslots⟩
  unfold BoxedFuture16IdOwn
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hfut_ne, hfut_al, hfut_bnd⟩
  prog_inline
  intro ab _
  sep_rw [Entails.of_eq ((ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliStoresGetSpkPoll_l2.allocas ab).trans
    (ProofLib.Arm64.V4.allocaRes_singleton _ ab))]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 288 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hab136 : (ab 0 + 136#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 136 < _; omega)]; change (ab 0).toNat + 136 + 24 ≤ _; omega
  have hab184 : (ab 0 + 184#64).toNat + 88 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 184 < _; omega)]; change (ab 0).toNat + 184 + 88 ≤ _; omega
  have hab192 : (ab 0 + 192#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 192 < _; omega)]; change (ab 0).toNat + 192 + 48 ≤ _; omega
  have hsret8 : (sr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sr.toNat + 8 < _; omega)]; change sr.toNat + 8 + 48 ≤ _; omega
  sep_rw [Entails.of_eq (ptsToUninit_288_spk_split (ab 0))]
  sep_rw [Entails.of_eq (ptsToUninit_88_sret_split sr)]
  prog_steps_block
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 136#64, id, physAvail, slotsAvail, rfl⟩ :
    ext.calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 136#64) id physAvail slotsAvail))) => _
  · exact ⟨rfl, by simp, hab136, by omega, by omega⟩
  let nm := decimalBytes id.toNat
  let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capD bufD,
    ⌜(ab 0 + 136#64).toNat + 24 ≤ 2 ^ 64 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 ((ab 0 + 136#64) + 8#64) .full bufD ∗
    ptsToU64 ((ab 0 + 136#64) + 16#64) .full (BitVec.ofNat 64 nm.length) ∗
    (if capD = 0 then emp else ptsTo bufD .full nm ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capD
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufD
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleD, h63D, hneD, hbufD⟩
  have hcapD_ne : capD ≠ 0 := by have := decimalBytes_length_pos id.toNat; dsimp only [nm] at hleD; omega
  have hcapD_eq0_false : (BitVec.ofNat 64 capD == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hcapD_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
  conv_lhs => simp only [hcapD_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 136#64) + 8#64 = ab 0 + 144#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 136#64) + 16#64 = ab 0 + 152#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  prog_ext_call! (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 184#64, selfPtr, pathPtr, bufD, dqDir, dqPath, .full, dqFs, tree, dirBytes, changed, nm, p1, s1, rfl⟩ :
    ext.calls 1 2 (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 184#64) selfPtr pathPtr bufD dqDir dqPath .full dqFs tree dirBytes changed nm p1 s1))) => _
  · exact ⟨rfl, rfl, rfl, rfl, by omega, hpath, by dsimp only [nm] at hleD ⊢; omega, hvread, by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩
  have hok_cmn : (resultOkNeg2Word + 2#64 != 0#64) = false := by decide
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (DECIMAL_PHYS + DIR_GET_PHYS + DECODE_SPK_PHYS)
  let sEnd := slotsAvail - (DECIMAL_SLOTS + DIR_GET_SLOTS + DECODE_SPK_SLOTS)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp only [p2, p1, pEnd]; omega) (by dsimp only [s2, s1, sEnd]; omega)))

set_option maxHeartbeats 800000 in
private theorem get_signed_pre_key_poll_no_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (physAvail slotsAvail : Nat) (hno : ∀ b bs, dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) ≠ some (b :: bs)) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail) := by
  get_spk_v5_prologue
  cases hget : dirGetOpt tree.entries dirBytes changed nm with
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 184#64) (by omega)]
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
      ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
        (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
      ptsToU64 (ab 0 + 184#64) .full w0 ∗ ptsTo ((ab 0 + 184#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro w0
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro bsTail
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro Hspe
    conv_lhs => rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spe⟩
    have hsp40 := ptsTo_split40 ((ab 0 + 184#64) + 8#64) htail_len
    rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 192#64) + 24#64 = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl] at hsp40
    conv_lhs => rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hsp40]
    prog_steps_block
    have hcmn_true : (w0 + 2#64 != 0#64) = true := by simp [cmn_neg2_ne hw0_ne]
    conv_rhs => simp only [hcmn_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    wp_erased_enter_l2; prog_steps_block
    conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
      (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
        ptsToUninit (ab 0 + 32#64) 16 ∗
        ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
        ptsToUninit (ab 0 + 64#64) 16 ∗ ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
        ptsToUninit (ab 0 + 112#64) 16 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
        ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
        ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 8 ∗
        ptsToU64 (ab 0 + 184#64) .full w0 ∗
        ptsToU64 (ab 0 + 192#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (ab 0 + 200#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
        ptsToU64 (ab 0 + 208#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (ab 0 + 216#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
        ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
        ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
        ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
        ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
        Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      prog_steps_block
      wp_erased_enter_l2; prog_steps_block
      prog_reclaim
      rename_i bs16 hbs16 bs32 hbs32
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
          ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
          ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
          ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
          ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
          ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          ptsTo (sr + 56#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
          ptsTo (sr + 72#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16)) ∗ Hspe) ⊢
          PollReadySignedPreKeyResultOwn m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) := by
        sep_rw [fuse_split40_sret16 sr htail_len]
        have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
            SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
          have h1 := hrec_spe (sr + 8#64) hsret8
          rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1; exact h1
        sep_rw [hspe]
        exact Entails.trans (by sep_perm)
          (pack_spk_err m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) (by unfold getSignedPreKeyOpt; rw [hget]) hsret hbs32 hbs16)
      sep_rw [hres]; sep_rw [hmono2]
      refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
      sep_cancel
  | some bytes =>
    cases bytes with
    | cons b0 bsRest => exact False.elim (hno b0 bsRest hget)
    | nil =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
        ⌜(ab 0 + 184#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
        ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block ((ab 0 + 184#64) + 8#64) .full [] ∗
        ptsTo ((ab 0 + 184#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad16
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
      conv_lhs => rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 184#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl]
      unfold RustVecU8Own
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
        ⌜(ab 0 + 192#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 192#64) + 8#64) .full bufB ∗
        ptsToU64 ((ab 0 + 192#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
        (if capB = 0 then emp else ptsTo bufB .full [] ∗
          (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (capB - ([] : List (BitVec 8)).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro capB
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bufB
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
      conv_lhs => rw [show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl]
      by_cases hcB : capB = 0
      · subst hcB; conv_lhs => simp only [List.length_nil, ↓reduceIte]
        prog_steps_block
        conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        rename_i bs112 hbs112 _ _
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
            ptsTo (ab 0 + 112#64) .full bs112 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
            ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
            ptsToUninit (ab 0 + 176#64) 8 ∗
            ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 192#64) .full 0#64 ∗ ptsToU64 (ab 0 + 200#64) .full bufB ∗ ptsToU64 (ab 0 + 208#64) .full 0#64 ∗
            ptsTo (ab 0 + 216#64) .full pad16 ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [show (18446744073709551615#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          wp_erased_enter_l2; prog_steps_block
          wp_erased_enter_l2; prog_steps_block
          prog_reclaim
          rename_i bs16 hbs16 bs48 hbs48 bs32 hbs32
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          sep_rw [spe_copy_tag_40_sret8 m.Block sr 14 0x800000000000000e#64 hsret8 (Or.inr rfl) (by decide) hbs48]
          sep_rw [pack_spk_err m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) (by unfold getSignedPreKeyOpt; rw [hget]) hsret hbs32 hbs16]
          sep_rw [hmono2]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel
      · conv_lhs => simp only [List.length_nil, hcB, ↓reduceIte]
        have hcapB_ne0_true : (BitVec.ofNat 64 capB != 0#64) = true := by
          have h0 : (BitVec.ofNat 64 capB == 0#64) = false := by
            rw [Bool.eq_false_iff]; intro h; exact hcB ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
          simp [bne, h0]
        prog_steps_block
        conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapB_ne0_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        rename_i bs112 hbs112
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
          (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
            ptsTo (ab 0 + 112#64) .full bs112 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
            ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
            ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
            ptsToUninit (ab 0 + 176#64) 8 ∗
            ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 200#64) .full bufB ∗ ptsToU64 (ab 0 + 208#64) .full 0#64 ∗
            ptsTo (ab 0 + 216#64) .full pad16 ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB [] hleB (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
            (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
            (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
            (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
              ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
              ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
              ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
              ptsTo (ab 0 + 112#64) .full bs112 ∗ ptsToUninit (ab 0 + 128#64) 8 ∗
              ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
              ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
              ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs112)) ∗
              ptsToUninit (ab 0 + 176#64) 8 ∗
              ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 200#64) .full bufB ∗ ptsToU64 (ab 0 + 208#64) .full 0#64 ∗
              ptsTo (ab 0 + 216#64) .full pad16 ∗ ptsToUninit (ab 0 + 232#64) 40 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
              ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            prog_steps_block
            conv_rhs => simp only [show (18446744073709551615#64 + 1#64 == 0#64) = true by decide, ↓reduceIte]
            wp_erased_enter_l2; prog_steps_block
            wp_erased_enter_l2; prog_steps_block
            wp_erased_enter_l2; prog_steps_block
            prog_reclaim
            rename_i bs16 hbs16 bs48 hbs48 bs32 hbs32
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            sep_rw [spe_copy_tag_40_sret8 m.Block sr 14 0x800000000000000e#64 hsret8 (Or.inr rfl) (by decide) hbs48]
            sep_rw [pack_spk_err m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) (by unfold getSignedPreKeyOpt; rw [hget]) hsret hbs32 hbs16]
            sep_rw [hmono2]
            refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
            sep_cancel

set_option maxHeartbeats 800000 in
private theorem get_signed_pre_key_poll_deser_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {sessDec : _} {sessEnc : _}
    {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64)
    (dqDir dqPath dqFs : Dfrac) (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32)
    (b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) = some (b0 :: bsRest)) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail) := by
  get_spk_v5_prologue
  rw [show dirGetOpt tree.entries dirBytes changed nm = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
    ⌜(ab 0 + 184#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
    ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗
    RustVecU8Own m.Block ((ab 0 + 184#64) + 8#64) .full (b0 :: bsRest) ∗
    ptsTo ((ab 0 + 184#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro pad16
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
  conv_lhs => rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 184#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
    ⌜(ab 0 + 192#64).toNat + 24 ≤ 2 ^ 64 ∧ (b0 :: bsRest).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 192#64) + 8#64) .full bufB ∗
    ptsToU64 ((ab 0 + 192#64) + 16#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
    (if capB = 0 then emp else ptsTo bufB .full (b0 :: bsRest) ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capB
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufB
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  have hcapB_eq0_false : (BitVec.ofNat 64 capB == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
  have hlenB_eq0_false : (BitVec.ofNat 64 (b0 :: bsRest).length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h
    have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using h)
    simp at this
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  have hspk_steps : spkDecodeSteps (b0 :: bsRest).length .empty (b0 :: bsRest) ≤ 5 := hspk_bnd (b0 :: bsRest) hget
  conv_lhs => simp only [hcapB_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  conv_rhs => simp only [hlenB_eq0_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 2) (cc := 3)
    (nArgs := 3) (xs := [ab 0 + 184#64, bufB, BitVec.ofNat 64 (b0 :: bsRest).length])
    (preFn := fun xs => (decodeKyberPreKeySpec m (ab 0 + 184#64) bufB .full (b0 :: bsRest) p2 s2).pre (regsOfGprList xs))
    (postFn := fun xs rs => (decodeKyberPreKeySpec m (ab 0 + 184#64) bufB .full (b0 :: bsRest) p2 s2).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
      ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗ ptsToUninit (ab 0 + 64#64) 16 ∗
      ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗ ptsToUninit (ab 0 + 112#64) 16 ∗
      ptsToUninit (ab 0 + 128#64) 8 ∗
      ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
      ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
      ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
      ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 8 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
      ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
      ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
      ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
      ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
      ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
      ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
      DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
    rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 184#64, bufB, .full, b0 :: bsRest, p2, s2, nofun, rfl⟩)
    (by dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; simp) rfl ?_ ?_
  · dsimp only [decodeKyberPreKeySpec, regsOfGprList]
    have hreset := bupd_reset_dir_get_slot (ab 0 + 184#64) resultOkNeg2Word (BitVec.ofNat 64 capB) bufB
      (BitVec.ofNat 64 (b0 :: bsRest).length) pad16 40 hpad16 (by decide)
    rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 184#64) + 16#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 184#64) + 24#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 184#64) + 32#64 = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 184#64) + 48#64 = ab 0 + 232#64 by rw [BitVec.add_assoc]; rfl] at hreset
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 184#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 192#64) .full (BitVec.ofNat 64 capB) ∗
        ptsToU64 (ab 0 + 200#64) .full bufB ∗ ptsToU64 (ab 0 + 208#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
        ptsTo (ab 0 + 216#64) .full pad16 ∗ ptsToUninit (ab 0 + 232#64) 40) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono hreset Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
    · sep_perm
    · exact ⟨rfl, rfl, rfl, hab184, by simp at hleB ⊢; omega, hlen_fc, hspk_steps, by dsimp only [p2, p1]; omega, by dsimp only [s2, s1]; omega⟩
  · dsimp only [decodeKyberPreKeySpec, regsOfGprList]
    have hp_eq : p2 - DECODE_SPK_PHYS = pEnd := by dsimp only [p2, p1, pEnd]; omega
    have hs_eq : s2 - DECODE_SPK_SLOTS = sEnd := by dsimp only [s2, s1, sEnd]; omega
    conv_lhs => rw [hp_eq, hs_eq]
    cases hspk : KyberPreKeyRecord.deserialize (b0 :: bsRest) with
    | error err =>
      dsimp only [KyberPreKeyResultOwn]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ tail32,
        ⌜(ab 0 + 184#64).toNat + 88 ≤ 2 ^ 64 ∧ tail32.length = 32⌝ ∗
        ptsToU64 (ab 0 + 184#64) .full vecNoneNicheWord ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.SignalProtocolErrorOwn m.Block ((ab 0 + 184#64) + 8#64) .full err ∗
        ptsTo ((ab 0 + 184#64) + 56#64) .full tail32) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro tail32
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, ht32⟩
      conv_lhs => rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 184#64) + 56#64 = ab 0 + 240#64 by rw [BitVec.add_assoc]; rfl]
      sep_rw [speOwn_to_any]
      sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 192#64) hab192]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
        ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
          (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
        ptsToU64 (ab 0 + 192#64) .full w0 ∗ ptsTo ((ab 0 + 192#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro w0
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bsTail
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro Hspe
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, htail_len, hrec_spe⟩
      have hsp40 := ptsTo_split40 ((ab 0 + 192#64) + 8#64) htail_len
      rw [show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 200#64) + 8#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 200#64) + 16#64 = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 200#64) + 24#64 = ab 0 + 224#64 by rw [BitVec.add_assoc]; rfl] at hsp40
      conv_lhs => rw [show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl]
      sep_rw [Entails.of_eq hsp40]
      have hneg1_eq : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
      prog_steps_block
      conv_rhs => simp only [hneg1_eq, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
        (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
        (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
        (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
          ptsToUninit (ab 0 + 32#64) 16 ∗
          ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
          ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          ptsToUninit (ab 0 + 128#64) 8 ∗
          ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
          ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 8 ∗
          ptsToU64 (ab 0 + 184#64) .full vecNoneNicheWord ∗
          ptsToU64 (ab 0 + 192#64) .full w0 ∗
          ptsToU64 (ab 0 + 200#64) .full (word64OfBytesLE bsTail 0) ∗
          ptsToU64 (ab 0 + 208#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
          ptsToU64 (ab 0 + 216#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
          ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
          ptsTo (ab 0 + 240#64) .full tail32 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
          ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
          ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
          ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
          ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
          Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 16 ∗
            ptsToUninit (ab 0 + 32#64) 16 ∗
            ptsTo (ab 0 + 48#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsToUninit (ab 0 + 80#64) 16 ∗ ptsToUninit (ab 0 + 96#64) 16 ∗
            ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsToUninit (ab 0 + 128#64) 8 ∗
            ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsToUninit (ab 0 + 160#64) 16 ∗ ptsToUninit (ab 0 + 176#64) 8 ∗
            ptsToU64 (ab 0 + 184#64) .full vecNoneNicheWord ∗
            ptsToU64 (ab 0 + 192#64) .full w0 ∗
            ptsToU64 (ab 0 + 200#64) .full (word64OfBytesLE bsTail 0) ∗
            ptsToU64 (ab 0 + 208#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
            ptsToU64 (ab 0 + 216#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
            ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
            ptsTo (ab 0 + 240#64) .full tail32 ∗ ptsToUninit (ab 0 + 272#64) 16 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          wp_erased_enter_l2; prog_steps_block
          clear hp_eq hs_eq hsp40
          prog_reclaim
          rename_i bs16 hbs16 bs32 hbs32
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
              ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
              ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
              ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
              ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
              ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
              ptsTo (sr + 56#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs32)) ∗
              ptsTo (sr + 72#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16)) ∗ Hspe) ⊢
              PollReadySignedPreKeyResultOwn m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) := by
            sep_rw [fuse_split40_sret16 sr htail_len]
            have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
                SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
              have h1 := hrec_spe (sr + 8#64) hsret8
              rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1; exact h1
            sep_rw [hspe]
            exact Entails.trans (by sep_perm)
              (pack_spk_err m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id)
                (by unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]) hsret hbs32 hbs16)
          sep_rw [hres]
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel
    | ok rec =>
      dsimp only [KyberPreKeyResultOwn]
      sep_rw [headRelocatable_signedPreKeyRecordStructureOwn m.Block rec.signedPreKey (ab 0 + 184#64) hab184]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspk,
        ⌜w0 ≠ vecNoneNicheWord ∧ bsTail.length = 80 ∧
          (∀ dst : BitVec 64, dst.toNat + 88 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspk) ⊢ LibsignalBinary.Proofs.Cli.ParseDefs.SignedPreKeyRecordStructureOwn m.Block dst .full rec.signedPreKey)⌝ ∗
        ptsToU64 (ab 0 + 184#64) .full w0 ∗ ptsTo ((ab 0 + 184#64) + 8#64) .full bsTail ∗ Hspk) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro w0
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bsTail
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro Hspk
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spk⟩
      have hsp80 := ptsTo_split80 ((ab 0 + 184#64) + 8#64) htail_len
      rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 8#64 = ab 0 + 200#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 16#64 = ab 0 + 208#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 24#64 = ab 0 + 216#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 32#64 = ab 0 + 224#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 48#64 = ab 0 + 240#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 192#64) + 64#64 = ab 0 + 256#64 by rw [BitVec.add_assoc]; rfl] at hsp80
      conv_lhs => rw [show (ab 0 + 184#64) + 8#64 = ab 0 + 192#64 by rw [BitVec.add_assoc]; rfl]
      sep_rw [Entails.of_eq hsp80]
      have hcmn1_eq : (w0 + 1#64 == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h; exact cmn_neg1_ne hw0_ne (by simpa using h)
      prog_steps_block
      conv_rhs => simp only [hcmn1_eq, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
        (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
        (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
        (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
          ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
          ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
          ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 48) 0))) ∗
          ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 64) 0))) ∗
          ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
          ptsToUninit (ab 0 + 128#64) 8 ∗
          ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
          ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
          ptsToUninit (ab 0 + 176#64) 8 ∗
          ptsToU64 (ab 0 + 184#64) .full w0 ∗
          ptsToU64 (ab 0 + 192#64) .full (word64OfBytesLE bsTail 0) ∗
          ptsToU64 (ab 0 + 200#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
          ptsToU64 (ab 0 + 208#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
          ptsToU64 (ab 0 + 216#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
          ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
          ptsToU128 (ab 0 + 240#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
          ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
          ptsToUninit (ab 0 + 272#64) 16 ∗
          ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
          ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
          ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
          ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
          Hspk ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        prog_steps_block
        conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := getSpkPollProg) (ext := ext) (sym := 3) (cc := 3)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 8 ∗
            ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
            ptsToUninit (ab 0 + 16#64) 16 ∗ ptsToUninit (ab 0 + 32#64) 16 ∗ ptsToUninit (ab 0 + 48#64) 16 ∗
            ptsTo (ab 0 + 64#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsTo (ab 0 + 80#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 48) 0))) ∗
            ptsTo (ab 0 + 96#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 64) 0))) ∗
            ptsTo (ab 0 + 112#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsToUninit (ab 0 + 128#64) 8 ∗
            ptsToU64 (ab 0 + 136#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 144#64) .full bufD ∗ ptsToU64 (ab 0 + 152#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo (ab 0 + 160#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
            ptsToUninit (ab 0 + 176#64) 8 ∗
            ptsToU64 (ab 0 + 184#64) .full w0 ∗
            ptsToU64 (ab 0 + 192#64) .full (word64OfBytesLE bsTail 0) ∗
            ptsToU64 (ab 0 + 200#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
            ptsToU64 (ab 0 + 208#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
            ptsToU64 (ab 0 + 216#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
            ptsToU128 (ab 0 + 224#64) .full (word128OfBytesLE (bsTail.drop 32) 0) ∗
            ptsToU128 (ab 0 + 240#64) .full (word128OfBytesLE (bsTail.drop 48) 0) ∗
            ptsToU128 (ab 0 + 256#64) .full (word128OfBytesLE (bsTail.drop 64) 0) ∗
            ptsToUninit (ab 0 + 272#64) 16 ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 8 ∗ ptsToUninit (sr + 40#64) 16 ∗
            ptsToUninit (sr + 56#64) 16 ∗ ptsToUninit (sr + 72#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            Hspk ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          conv_rhs => simp only [hcmn1_eq, Bool.false_eq_true, ↓reduceIte]
          wp_erased_enter_l2; prog_steps_block
          clear hp_eq hs_eq hsp80
          prog_ext_call! (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, ab 0 + 184#64, 0x800000000000000e#64, rfl⟩ :
            ext.calls 4 4 (abiToV4Gpr 4 1 1 (dropGlueSpeCopyWordSpec (ab 0 + 184#64) 0x800000000000000e#64))) => _
          intro rets
          cases rets with
          | nil => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
          | cons r0 rest =>
            cases r0 with
            | int w v =>
              cases w with
              | w64 =>
                cases rest with
                | nil =>
                  dsimp only [abiToV4Gpr, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, dropGlueSpeCopyWordSpec,
                    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
                  prog_steps_block
                  wp_erased_enter_l2; prog_steps_block
                  wp_erased_enter_l2; prog_steps_block
                  prog_reclaim
                  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
                  have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
                      ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
                      ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
                      ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
                      ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 24) 0))) ∗
                      ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 32) 0))) ∗
                      ptsTo (sr + 56#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 48) 0))) ∗
                      ptsTo (sr + 72#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 64) 0))) ∗ Hspk) ⊢
                      PollReadySignedPreKeyResultOwn m.Block sr (getSignedPreKeyOpt tree.entries dirBytes changed id) := by
                    sep_rw [fuse_split80_sret8 sr htail_len]
                    unfold getSignedPreKeyOpt; rw [hget]; dsimp only; rw [hspk]; dsimp only [PollReadySignedPreKeyResultOwn]
                    exact Entails.trans (by sep_perm) (hrec_spk sr hsret)
                  sep_rw [hres]
                  refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
                    (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
                  sep_cancel
                | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
              | _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim
            | _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim

public theorem signed_pre_key_files_get_signed_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : _} {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    {allowDirPut : Prop} (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqDir dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr getSignedPreKeyPollAtom.id) ctx
      (getSignedPreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail) := by
  cases hget : dirGetOpt tree.entries dirBytes changed (decimalBytes id.toNat) with
  | none => exact get_signed_pre_key_poll_no_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail (by simp [hget])
  | some bytes =>
    cases bytes with
    | nil => exact get_signed_pre_key_poll_no_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id physAvail slotsAvail (by simp [hget])
    | cons b0 bsRest => exact get_signed_pre_key_poll_deser_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr dqDir dqPath dqFs tree dirBytes changed id b0 bsRest physAvail slotsAvail hget

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey4
