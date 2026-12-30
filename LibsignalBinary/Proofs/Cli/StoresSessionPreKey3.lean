/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ParseDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDefs
public import LibsignalBinary.Proofs.Cli.StoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import GeneratedLean.VDec.CliV5StoresRmOpkPollDecomp
import GeneratedLean.VDec.CliV5StoresLoadSessPollDecomp
import LibsignalBinary.Proofs.Common.FastSep

/-!
# `OneTimePreKeyFiles::remove_pre_key` & `SessionFiles::load_session` Poll Proofs (`Cli.StoresSessionPreKey3`)

Proves the `0-sorry` `AbiCallOk` contracts for `OneTimePreKeyFiles::remove_pre_key::{closure#0}`
and `SessionFiles::load_session::{closure#0}` in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
open scoped LibsignalBinary.Proofs.Common.FastSep

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac MachineRegs SepProp SepPersistent Entails emp fdCredit fsTreeOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add
  sepConj_assoc sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyAtom memcpyUninitSpec memcpy_uninit_sym_ok)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord resultOkNeg2Word
  SignalProtocolErrorAnyOwn ResultNeg2AnyErrOwn RustVecU8Own ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP)
open LibsignalBinary.Proofs.Cli.ParseDefs (decimalBytes decimalBytes_length_pos addressTextBytes CliAddressRef)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement freeBlockNoRefundSpec
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.StoresDefs (DECIMAL_PHYS DECIMAL_SLOTS ADDR_TEXT_PHYS ADDR_TEXT_SLOTS
  DIR_GET_PHYS DIR_GET_SLOTS DirValidRead dirGetOpt dirUpsert
  SessionRecordDeserResultOwn PollReadyUnitResultOwn LoadSessionPollResultOwn
  BoxedFuture16IdOwn BoxedFuture24AddrOwn decimalSpec addressTextSpec dirGetSpec dirPutStringSpec)
open LibsignalBinary.Proofs.Cli.StoresSpecs (sessionRecordDeserializeSym sessionRecordDeserializeSpec
  CliStoresPlacement CliStoresCodeCtxPart1 CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (loadSessionPollAtom removePreKeyPollAtom
  dirGetOpt_length_le_file_cap headRelocatable_speAnyOwn leBytes64_word64_exact leBytes128_word128_exact)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (headRelocatable_sessionRecordRawOwn
  ptsTo_split40 ptsTo_split48 empty_vec_hdr_to_own addressTextBytes_length_pos
  cmn_neg2_ne cmn_neg1_ne)

open ProofLib.V4 (SymId CallConvId Val V4CallSpec wpBlockTerm)
open ProofLib.Arm64.V4 (Arm64Loc Arm64EnvCtx Arm64AtomHints arm64V4Arch aapcs64CallConv aapcs64Sret FrameChunksAbLayout)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Core.V5 (MidProg)
open ProofLib.Arm64.V5 (Arm64ExtSound Arm64ProgLinked arm64ProgLinked_empty arm64ProgLinked_add
  abiCallOk_of_wpProgCall_sret_first fnSpecAt_of_abiCallOk_gpr fnSpecAt_of_abiCallOk_sret mkV4SretSpec)
open GeneratedLean.VDec.CliV5StoresRmOpkPollDecomp (cliStoresRmOpkPoll_l2 cliStoresRmOpkPoll_cc
  cliStoresRmOpkPoll_ccTable cliStoresRmOpkPoll_hints cliStoresRmOpkPoll_lowerSoundWith)
open GeneratedLean.VDec.CliV5StoresLoadSessPollDecomp (cliStoresLoadSessPoll_l2 cliStoresLoadSessPoll_cc
  cliStoresLoadSessPoll_ccTable cliStoresLoadSessPoll_hints cliStoresLoadSessPoll_lowerSoundWith)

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

private theorem bupd_forget_ptsTo (p : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (h : bs.length = n) :
    ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst h; exact AtomSep.ptsTo_uninit_of_full p bs

private theorem bupd_forget_vecHdr24 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have heq : ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
    change ptsToUninit p (8 + 16) = _
    rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (16 : Nat) = 8 + 8 from rfl, h2,
      show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl]
  rw [heq]
  exact Entails.trans (by sep_perm)
    (Entails.trans (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 p a)
      (LibsignalBinary.Proofs.Common.AtomSepHoareBase.bupd_sepConj_mono (bupd_forget_u64 (p + 8#64) b) (bupd_forget_u64 (p + 16#64) c)))
      (AtomSep.bupd_mono (by sep_perm)))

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

private theorem val_encodeLE_w64_decodeLE {xs : List (BitVec 8)} (hx : xs.length = 8) :
    Val.encodeLE .w64 (Val.decodeLE .w64 xs) = xs := by
  simpa [Val.encodeLE, Val.decodeLE] using leBytes64_word64_exact hx

private theorem ptsTo_append_full (p : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (hbnd : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo p .full (bs1 ++ bs2) = (ptsTo p .full bs1 ∗ ptsTo (p + BitVec.ofNat 64 bs1.length) .full bs2) :=
  ptsTo_append (addr := p) (dq := .full) (bs1 := bs1) (bs2 := bs2) hbnd

private theorem pack_unit_ok_40 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    {w1 w2 w3 : BitVec 64} {bs16 : List (BitVec 8)} (hp : p.toNat + 48 ≤ 2 ^ 64) (h16 : bs16.length = 16) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
      ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 w1)) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 w2)) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 w3)) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16))) ⊢
      PollReadyUnitResultOwn block p true := by
  rw [val_encodeLE_w128_decodeLE h16]
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 40 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  have h1 := (ptsTo_append_full (p + 8#64) (leBytes64 w1) (leBytes64 w2) (hb (by simp))).symm
  have h2 := (ptsTo_append_full (p + 8#64) (leBytes64 w1 ++ leBytes64 w2) (leBytes64 w3) (hb (by simp))).symm
  have h3 := (ptsTo_append_full (p + 8#64) ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) bs16 (hb (by simp [h16]))).symm
  rw [show (leBytes64 w1).length = 8 from rfl, show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h1
  rw [show (leBytes64 w1 ++ leBytes64 w2).length = 16 from rfl, show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show ((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3).length = 24 from rfl, show (p + 8#64) + BitVec.ofNat 64 24 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h3
  change (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗ ptsTo (p + 8#64) .full (leBytes64 w1) ∗
    ptsTo (p + 16#64) .full (leBytes64 w2) ∗ ptsTo (p + 24#64) .full (leBytes64 w3) ∗ ptsTo (p + 32#64) .full bs16) ⊢ _
  sep_rw [h1]; sep_rw [h2]; sep_rw [h3]
  unfold PollReadyUnitResultOwn ptsToU64; simp only [↓reduceIte]
  apply Entails.trans _ (sepExists_intro _ (((leBytes64 w1 ++ leBytes64 w2) ++ leBytes64 w3) ++ bs16))
  exact pure_sepConj_intro_left ⟨hp, by simp [h16]⟩ (by sep_perm)

private theorem fuse_split40_sret8 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 40) :
    (ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bs 0))) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 8) 0))) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bs.drop 16) 0))) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bs.drop 24) 0)))) ⊢
      ptsTo (p + 8#64) .full bs := by
  have h40 := (ptsTo_split40 (p + 8#64) h).symm; unfold ptsToU64 ptsToU128 at h40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40; exact Entails.of_eq h40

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

private theorem pack_load_none_48 (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (res : Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)))
    {w0 : BitVec 64} {bs8 : List (BitVec 8)} {w2 w3 : BitVec 64} {bs16 u : List (BitVec 8)}
    (hres : res = some none) (hp : p.toNat + 368 ≤ 2 ^ 64) (h8 : bs8.length = 8) (h16 : bs16.length = 16) (hu : u.length = 312) :
    (ptsTo p .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
      ptsTo (p + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
      ptsTo (p + 16#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 bs8)) ∗
      ptsTo (p + 24#64) .full (Val.encodeLE .w64 (.int .w64 w2)) ∗
      ptsTo (p + 32#64) .full (Val.encodeLE .w64 (.int .w64 w3)) ∗
      ptsTo (p + 40#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16)) ∗
      ptsTo (p + 56#64) .full u) ⊢ LoadSessionPollResultOwn block p res := by
  subst hres
  rw [val_encodeLE_w64_decodeLE h8, val_encodeLE_w128_decodeLE h16]
  have hb : ∀ {a b : List (BitVec 8)}, a.length + b.length ≤ 360 → a.length + b.length ≤ 2 ^ 64 := fun h => by omega
  have h1 := (ptsTo_append_full (p + 8#64) (leBytes64 w0) bs8 (hb (by simp [h8]))).symm
  have h2 := (ptsTo_append_full (p + 8#64) (leBytes64 w0 ++ bs8) (leBytes64 w2) (hb (by simp [h8]))).symm
  have h3 := (ptsTo_append_full (p + 8#64) ((leBytes64 w0 ++ bs8) ++ leBytes64 w2) (leBytes64 w3) (hb (by simp [h8]))).symm
  have h4 := (ptsTo_append_full (p + 8#64) (((leBytes64 w0 ++ bs8) ++ leBytes64 w2) ++ leBytes64 w3) bs16 (hb (by simp [h8, h16]))).symm
  let b48 := (((leBytes64 w0 ++ bs8) ++ leBytes64 w2) ++ leBytes64 w3) ++ bs16
  have hb48 : b48.length = 48 := by simp [b48, h8, h16]
  have h5 := (ptsTo_append_full (p + 8#64) b48 u (hb (by omega))).symm
  rw [show (leBytes64 w0).length = 8 from rfl, show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl] at h1
  rw [show (leBytes64 w0 ++ bs8).length = 16 by simp [h8], show (p + 8#64) + BitVec.ofNat 64 16 = p + 24#64 by rw [BitVec.add_assoc]; rfl] at h2
  rw [show ((leBytes64 w0 ++ bs8) ++ leBytes64 w2).length = 24 by simp [h8], show (p + 8#64) + BitVec.ofNat 64 24 = p + 32#64 by rw [BitVec.add_assoc]; rfl] at h3
  rw [show (((leBytes64 w0 ++ bs8) ++ leBytes64 w2) ++ leBytes64 w3).length = 32 by simp [h8], show (p + 8#64) + BitVec.ofNat 64 32 = p + 40#64 by rw [BitVec.add_assoc]; rfl] at h4
  rw [hb48, show (p + 8#64) + BitVec.ofNat 64 48 = p + 56#64 by rw [BitVec.add_assoc]; rfl] at h5
  change (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full (leBytes64 w0) ∗
    ptsTo (p + 16#64) .full bs8 ∗ ptsTo (p + 24#64) .full (leBytes64 w2) ∗
    ptsTo (p + 32#64) .full (leBytes64 w3) ∗ ptsTo (p + 40#64) .full bs16 ∗ ptsTo (p + 56#64) .full u) ⊢ _
  sep_rw [h1]; sep_rw [h2]; sep_rw [h3]; sep_rw [h4]; sep_rw [h5]
  unfold LoadSessionPollResultOwn ptsToU64
  apply Entails.trans _ (sepExists_intro _ (b48 ++ u))
  exact pure_sepConj_intro_left ⟨hp, by simp [hb48, hu]⟩ (by sep_perm)

/-! ## 1. `OneTimePreKeyFiles::remove_pre_key::{closure#0}` -/

public section

@[expose] def removePreKeyPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 8800 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧
      DirValidRead tree dirBytes changed nm ∧ growReq ≤ MAX_MALLOC_REQ ∧
      2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys ≤ physAvail ∧
      2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 48 ∗ BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    let growReq := 48 * rawVecGrowOneCap changed.length
    let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
    let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
    let nm := decimalBytes id.toNat
    (match dirGetOpt tree.entries dirBytes changed nm with
     | none => PollReadyUnitResultOwn m.Block sretPtr false ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some [] => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed
     | some (_ :: _) => PollReadyUnitResultOwn m.Block sretPtr true ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full (dirUpsert changed nm [])) ∗
    BoxedFuture16IdOwn m.Block pinBoxPtr selfPtr id 1#8 ∗ ptsTo pathPtr dqPath dirBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
      (slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots))

#derive_abi_frames removePreKeyPollSpec

end

private abbrev rmOpkPollSym : SymId := 6

private def rmOpkPollProg : MidProg :=
  MidProg.empty.add rmOpkPollSym
    { fn := cliStoresRmOpkPoll_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresRmOpkPoll_hints.frameSize cliStoresRmOpkPoll_hints.chunks }

private def rmOpkPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def rmOpkPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => rmOpkPollMaxCalleeStack m
  | 1 => rmOpkPollMaxCalleeStack m
  | 2 => m.freeStackNeed
  | 3 => rmOpkPollMaxCalleeStack m
  | 6 => 192 + rmOpkPollMaxCalleeStack m
  | _ => 0

private def rmOpkPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : arm64V4Arch.EnvCtx where
  symAddr := symAddrOfHints cliStoresRmOpkPoll_hints pl (pl.atomAddr removePreKeyPollAtom.id)
  callConvs := cliStoresRmOpkPoll_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ sretPtr id pa sa,
      sp = abiToV4Gpr 1 2 0 (decimalSpec m sretPtr id pa sa)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 3 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed)) ∨
    (s = 3 ∧ cId = 3 ∧ ∃ dirPtr pathPtr keyPtr valPtr pathLen ch nm v pa sa,
      sp = abiToV4Gpr 3 3 0 (dirPutStringSpec m dirPtr pathPtr keyPtr valPtr pathLen ch nm v pa sa))

private theorem ptsToUninit_96_rm_split (p : BitVec 64) :
    ptsToUninit p 96 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 48 ∗ ptsToUninit (p + 72#64) 24) := by
  have h1 := ptsToUninit_add (addr := p) (m := 16) (n := 80) (by decide)
  have h2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 72) (by decide)
  have h3 := ptsToUninit_add (addr := p + 24#64) (m := 48) (n := 24) (by decide)
  change ptsToUninit p (16 + 80) = _
  rw [h1, show p + BitVec.ofNat 64 16 = p + 16#64 from rfl, show (80 : Nat) = 8 + 72 from rfl, h2,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (72 : Nat) = 48 + 24 from rfl, h3,
    show (p + 24#64) + BitVec.ofNat 64 48 = p + 72#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsToUninit_48_w8_split (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  have h4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  change ptsToUninit p (8 + 40) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (40 : Nat) = 8 + 32 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (32 : Nat) = 8 + 24 from rfl, h3,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (24 : Nat) = 8 + 16 from rfl, h4,
    show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl]

private theorem rmOpkPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m) :
    Arm64ProgLinked onExit ctx rmOpkPollProg (rmOpkPollExt m) (rmOpkPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded removePreKeyPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded removePreKeyPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers removePreKeyPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExt : Arm64ExtSound onExit ctx (rmOpkPollExt m) (rmOpkPollStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, sr, id, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, dp, pp, np, dqd, dqp, dqn, dqf, tr, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dp, pp, kp, vp, plen, ch, nm, v, pa, sa, rfl⟩
    · have hlu : cliStoresRmOpkPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 (rmOpkPollStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (rmOpkPollExt m).symAddr 0 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores7decimalAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by
        simp only [decimalSpec, rmOpkPollStackOf, rmOpkPollMaxCalleeStack]
        exact Nat.add_le_add (by decide) (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
          Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
            Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)⟩) (Nat.le_max_right _ _)⟩))
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.decimal_ok sr id pa sa)
    · have hlu : cliStoresRmOpkPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 4 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 4 0 (rmOpkPollStackOf m 1) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (rmOpkPollExt m).symAddr 1 = pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirGetSpec, rmOpkPollStackOf, rmOpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_get_ok sr dp pp np dqd dqp dqn dqf tr db ch nm pa sa)
    · have hlu : cliStoresRmOpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (rmOpkPollStackOf m 2) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (rmOpkPollExt m).symAddr 2 = pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [freeBlockNoRefundSpec, rmOpkPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
    · have hlu : cliStoresRmOpkPoll_ccTable.lookup 3 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (rmOpkPollStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (rmOpkPollExt m).symAddr 3 = pl.atomAddr LibsignalBinary.Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putNtNtCshlmZ2E5RoO1_5alloc6string6StringEB7Atom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirPutStringSpec, rmOpkPollStackOf, rmOpkPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_put_string_ok trivial dp pp kp vp plen ch nm v pa sa)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliStoresRmOpkPoll_cc)
    (show cliStoresRmOpkPoll_ccTable.lookup 0 = some cliStoresRmOpkPoll_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine cliStoresRmOpkPoll_lowerSoundWith onExit pl ctx envCtx (rmOpkPollMaxCalleeStack m)
    (fun d => rmOpkPollStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [cliStoresRmOpkPoll_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [cliStoresRmOpkPoll_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [cliStoresRmOpkPoll_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

set_option maxHeartbeats 800000 in
public theorem one_time_pre_key_files_remove_pre_key_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr pinBoxPtr selfPtr pathPtr : BitVec 64) (dqPath dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (id : BitVec 32) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr removePreKeyPollAtom.id) ctx
      (removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs tree dirBytes changed id physAvail slotsAvail) := by
  let ext : arm64V4Arch.EnvCtx := rmOpkPollExt m
  have hLinked := rmOpkPoll_hLinked hpl hctx hext hintra
  let spec := removePreKeyPollSpec m sretPtr pinBoxPtr selfPtr pathPtr dqPath dqFs tree dirBytes changed id physAvail slotsAvail
  refine abiCallOk_of_wpProgCall_sret_first (P := rmOpkPollProg) (ext := ext) (tp := 0#64)
    (stackOf := rmOpkPollStackOf m) (flavor := .sysv) (sym := rmOpkPollSym) (ccId := 0)
    (cc := cliStoresRmOpkPoll_cc) (nArgs := 1) hLinked
    (show cliStoresRmOpkPoll_ccTable.lookup 0 = some cliStoresRmOpkPoll_cc by decide)
    (by simp [removePreKeyPollSpec, rmOpkPollStackOf, rmOpkPollMaxCalleeStack]; omega)
    (fun sr xs => spec.pre { regsOfGprList xs with x8 := sr })
    (fun sr xs => spec.post { regsOfGprList xs with x8 := sr } default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  dsimp only [spec, removePreKeyPollSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hsret, hpath, hvread, hgrow, hphys, hslots⟩
  unfold BoxedFuture16IdOwn
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hfut_ne, hfut_al, hfut_bnd⟩
  prog_inline
  intro ab _
  sep_rw [Entails.of_eq ((ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliStoresRmOpkPoll_l2.allocas ab).trans
    (ProofLib.Arm64.V4.allocaRes_singleton _ ab))]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 96 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hab24 : (ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 24 < _; omega)]; change (ab 0).toNat + 24 + 48 ≤ _; omega
  have hab72 : (ab 0 + 72#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 72 < _; omega)]; change (ab 0).toNat + 72 + 24 ≤ _; omega
  sep_rw [Entails.of_eq (ptsToUninit_96_rm_split (ab 0))]
  sep_rw [Entails.of_eq (ptsToUninit_48_w8_split sr)]
  prog_steps_block
  wp_erased_enter_l2; prog_steps_block
  prog_ext_call! (Or.inl ⟨rfl, rfl, ab 0 + 72#64, id, physAvail, slotsAvail, rfl⟩ :
    ext.calls 0 1 (abiToV4Gpr 1 2 0 (decimalSpec m (ab 0 + 72#64) id physAvail slotsAvail))) => _
  · exact ⟨rfl, by simp, hab72, by omega, by omega⟩
  let nm := decimalBytes id.toNat
  let p1 := physAvail - DECIMAL_PHYS; let s1 := slotsAvail - DECIMAL_SLOTS
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capD bufD,
    ⌜(ab 0 + 72#64).toNat + 24 ≤ 2 ^ 64 ∧ nm.length ≤ capD ∧ capD < 2 ^ 63 ∧ bufD ≠ 0#64 ∧ bufD.toNat + capD ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 ((ab 0 + 72#64) + 8#64) .full bufD ∗
    ptsToU64 ((ab 0 + 72#64) + 16#64) .full (BitVec.ofNat 64 nm.length) ∗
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
  conv_lhs => rw [show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  prog_ext_call! (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 24#64, selfPtr, pathPtr, bufD, .full, dqPath, .full, dqFs, tree, dirBytes, changed, nm, p1, s1, rfl⟩ :
    ext.calls 1 2 (abiToV4Gpr 2 4 0 (dirGetSpec m (ab 0 + 24#64) selfPtr pathPtr bufD .full dqPath .full dqFs tree dirBytes changed nm p1 s1))) => _
  · refine ⟨rfl, rfl, rfl, rfl, hab24, hpath, by dsimp only [nm] at hleD ⊢; omega, hvread, by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩
  have hok_cmn : (resultOkNeg2Word + 2#64 != 0#64) = false := by decide
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let growReq := 48 * rawVecGrowOneCap changed.length
  let putPhys := Nat.max (mallocPhysCost 192) (reallocPhysCost growReq)
  let putSlots := Nat.max (mallocSlotsCost 192) (reallocSlotsCost growReq)
  have hmono_idle := m.Heap_mono (phys := p2) (slots := s2)
    (phys' := physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys))
    (slots' := slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots))
    (by dsimp only [p2, p1, putPhys]; omega) (by dsimp only [s2, s1, putSlots]; omega)
  cases hget : dirGetOpt tree.entries dirBytes changed nm with
  | none =>
    dsimp only [ResultNeg2AnyErrOwn]
    sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 24#64) hab24]
    refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
      ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
        (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
      ptsToU64 (ab 0 + 24#64) .full w0 ∗ ptsTo ((ab 0 + 24#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro w0
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro bsTail
    conv_lhs => rw [AtomSep.sepExists_sepConj_left]
    apply sepExists_elim; intro Hspe
    conv_lhs => rw [sepConj_assoc]
    apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spe⟩
    have hsp40 := ptsTo_split40 ((ab 0 + 24#64) + 8#64) htail_len
    rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 32#64) + 24#64 = ab 0 + 56#64 by rw [BitVec.add_assoc]; rfl] at hsp40
    conv_lhs => rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl]
    sep_rw [Entails.of_eq hsp40]
    prog_steps_block
    have hcmn_true : (w0 + 2#64 != 0#64) = true := by simp [cmn_neg2_ne hw0_ne]
    conv_rhs => simp only [hcmn_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
      (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
        ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToU64 (ab 0 + 24#64) .full w0 ∗
        ptsToU64 (ab 0 + 32#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (ab 0 + 40#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
        ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (ab 0 + 56#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
        ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
        ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
        ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
        ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
        Hspe ∗ DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
      rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      prog_steps_block
      prog_reclaim
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      have hunit : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
          ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
          ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
          ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
          ptsTo (sr + 32#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗ Hspe) ⊢
          PollReadyUnitResultOwn m.Block sr false := by
        sep_rw [fuse_split40_sret8 sr htail_len]
        unfold PollReadyUnitResultOwn; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (by sep_perm) (hrec_spe sr hsret)
      sep_rw [hunit]; sep_rw [hmono_idle]
      refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
        (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
      sep_cancel
  | some bytes =>
    cases bytes with
    | nil =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
        ⌜(ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
        ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block ((ab 0 + 24#64) + 8#64) .full [] ∗
        ptsTo ((ab 0 + 24#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad16
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
      conv_lhs => rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 24#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 56#64 by rw [BitVec.add_assoc]; rfl]
      unfold RustVecU8Own
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
        ⌜(ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 32#64) + 8#64) .full bufB ∗
        ptsToU64 ((ab 0 + 32#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
        (if capB = 0 then emp else ptsTo bufB .full [] ∗
          (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (capB - ([] : List (BitVec 8)).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro capB
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bufB
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
      conv_lhs => rw [show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by rw [BitVec.add_assoc]; rfl]
      by_cases hcB : capB = 0
      · subst hcB; conv_lhs => simp only [List.length_nil, ↓reduceIte]
        prog_steps_block
        conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        wp_erased_enter_l2; prog_steps_block
        conv_rhs => simp only [hcapD_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 32#64) .full 0#64 ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗ ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
            ptsTo (ab 0 + 56#64) .full pad16 ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          prog_reclaim
          rename_i bs16 hbs16
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          sep_rw [pack_unit_ok_40 m.Block sr hsret hbs16]; sep_rw [hmono_idle]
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
        conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
          (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗ ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
            ptsTo (ab 0 + 56#64) .full pad16 ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, p2, s2, rfl⟩) rfl rfl ?_ ?_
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
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
            (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
            (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
            (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
              ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗ ptsToU64 (ab 0 + 48#64) .full 0#64 ∗
              ptsTo (ab 0 + 56#64) .full pad16 ∗
              ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
              ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
          · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
            prog_steps_block
            prog_reclaim
            rename_i bs16 hbs16
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            sep_rw [pack_unit_ok_40 m.Block sr hsret hbs16]; sep_rw [hmono_idle]
            refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
            sep_cancel
    | cons b0 bsRest =>
      dsimp only [ResultNeg2AnyErrOwn]
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
        ⌜(ab 0 + 24#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
        ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
        RustVecU8Own m.Block ((ab 0 + 24#64) + 8#64) .full (b0 :: bsRest) ∗
        ptsTo ((ab 0 + 24#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro pad16
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
      conv_lhs => rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 24#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 56#64 by rw [BitVec.add_assoc]; rfl]
      unfold RustVecU8Own
      refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
        ⌜(ab 0 + 32#64).toNat + 24 ≤ 2 ^ 64 ∧ (b0 :: bsRest).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
        ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 32#64) + 8#64) .full bufB ∗
        ptsToU64 ((ab 0 + 32#64) + 16#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
        (if capB = 0 then emp else ptsTo bufB .full (b0 :: bsRest) ∗
          (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro capB
      conv_lhs => rw [AtomSep.sepExists_sepConj_left]
      apply sepExists_elim; intro bufB
      conv_lhs => rw [sepConj_assoc]
      apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
      have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
      have hlenB_eq0_false : (BitVec.ofNat 64 (b0 :: bsRest).length == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h
        have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using h)
        simp at this
      have hcapB_eq0_false : (BitVec.ofNat 64 capB == 0#64) = false := by
        rw [Bool.eq_false_iff]; intro h; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
      conv_lhs => simp only [hcapB_ne, ↓reduceIte]
      conv_lhs => rw [show (ab 0 + 32#64) + 8#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl,
        show (ab 0 + 32#64) + 16#64 = ab 0 + 48#64 by rw [BitVec.add_assoc]; rfl]
      prog_steps_block
      conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      conv_rhs => simp only [hlenB_eq0_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
        (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
        (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
        (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗
          ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
          ptsTo (ab 0 + 56#64) .full pad16 ∗
          ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
          ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
          ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length) ∗ m.Block bufD capD ∗
          ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
          ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
          ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
          ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
          DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
        rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufB, capB, p2, s2, rfl⟩) rfl rfl ?_ ?_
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
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 2) (cc := 3)
          (nArgs := 3) (xs := [bufD, BitVec.ofNat 64 capD, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufD capD p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
            ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗
            ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
            ptsTo (ab 0 + 56#64) .full pad16 ∗
            ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗
            ptsToU64 (ab 0 + 80#64) .full bufD ∗ ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length) ∗
            ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
            ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
            ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
            ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
            DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
            openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
          rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, bufD, capD, p2, s2, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufD .full nm ∗ ptsToUninit (bufD + BitVec.ofNat 64 nm.length) (capD - nm.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufD capD nm hleD (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneD⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 0) (cc := 1)
            (nArgs := 2) (xs := [ab 0 + 72#64, BitVec.zeroExtend 64 id])
            (preFn := fun xs => (decimalSpec m (ab 0 + 72#64) id p2 s2).pre (regsOfGprList xs))
            (postFn := fun xs rs => (decimalSpec m (ab 0 + 72#64) id p2 s2).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
              ptsToU64 (ab 0 + 24#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 32#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 40#64) .full bufB ∗
              ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
              ptsTo (ab 0 + 56#64) .full pad16 ∗
              ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
              ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
              ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
              ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
              DirOwn m.Block selfPtr pathPtr dirBytes.length .full changed ∗ ptsTo pathPtr dqPath dirBytes ∗
              openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
            rfl (Or.inl ⟨rfl, rfl, ab 0 + 72#64, id, p2, s2, rfl⟩)
            (by dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; simp)
            rfl ?_ ?_
          · dsimp only [decimalSpec, regsOfGprList]
            have hfh := bupd_forget_vecHdr24 (ab 0 + 72#64) (BitVec.ofNat 64 capD) bufD (BitVec.ofNat 64 nm.length)
            rw [show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 by rw [BitVec.add_assoc]; rfl] at hfh
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capD) ∗ ptsToU64 (ab 0 + 80#64) .full bufD ∗
                ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 nm.length)) ∗ _) ?_
            refine Entails.trans (AtomSep.sepConj_mono hfh Entails.rfl) ?_
            refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
            refine Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
            exact ⟨rfl, by simp, hab72, by dsimp only [p2, p1]; omega, by dsimp only [s2, s1]; omega⟩
          · dsimp only [decimalSpec, regsOfGprList]
            let p3 := p2 - DECIMAL_PHYS; let s3 := s2 - DECIMAL_SLOTS
            prog_steps_block
            have hev := empty_vec_hdr_to_own m.Block (ab 0 + 24#64) (by omega)
            rw [show (ab 0 + 24#64) + 8#64 = ab 0 + 32#64 by rw [BitVec.add_assoc]; rfl,
              show (ab 0 + 24#64) + 16#64 = ab 0 + 40#64 by rw [BitVec.add_assoc]; rfl] at hev
            have hev' : (ptsTo (ab 0 + 24#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
                ptsTo (ab 0 + 32#64) .full (Val.encodeLE .w64 (.int .w64 1#64)) ∗
                ptsTo (ab 0 + 40#64) .full (Val.encodeLE .w64 (.int .w64 0#64))) ⊢
                RustVecU8Own m.Block (ab 0 + 24#64) .full [] := hev
            sep_rw [hev']
            have hp3 : putPhys ≤ p3 := by dsimp only [p3, p2, p1, putPhys, growReq]; omega
            have hs3 : putSlots ≤ s3 := by dsimp only [s3, s2, s1, putSlots, growReq]; omega
            refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := rmOpkPollProg) (ext := ext) (sym := 3) (cc := 3)
              (nArgs := 3) (xs := [selfPtr, ab 0 + 72#64, ab 0 + 24#64])
              (preFn := fun xs => (dirPutStringSpec m selfPtr pathPtr (ab 0 + 72#64) (ab 0 + 24#64)
                dirBytes.length changed nm [] p3 s3).pre (regsOfGprList xs))
              (postFn := fun xs rs => (dirPutStringSpec m selfPtr pathPtr (ab 0 + 72#64) (ab 0 + 24#64)
                dirBytes.length changed nm [] p3 s3).post (regsOfGprList xs) (regsOfGprList rs))
              (F := ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
                ptsToU64 (ab 0 + 48#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
                ptsTo (ab 0 + 56#64) .full pad16 ∗
                ptsToUninit sr 8 ∗ ptsToUninit (sr + 8#64) 8 ∗ ptsToUninit (sr + 16#64) 8 ∗
                ptsToUninit (sr + 24#64) 8 ∗ ptsToUninit (sr + 32#64) 16 ∗
                ptsToU64 x0 .full selfPtr ∗ ptsToU32 (x0 + 8#64) .full id ∗ ptsToU8 (x0 + 12#64) .full 0#8 ∗
                ptsToUninit (x0 + 13#64) 3 ∗ m.Block x0 16 ∗
                ptsTo pathPtr dqPath dirBytes ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
              rfl (Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, selfPtr, pathPtr, ab 0 + 72#64, ab 0 + 24#64,
                dirBytes.length, changed, nm, [], p3, s3, rfl⟩)
              (by dsimp only [ProofLib.V4.envGetList, ProofLib.V4.envGet, List.map]; simp)
              rfl ?_ ?_
            · dsimp only [dirPutStringSpec, regsOfGprList]
              refine Entails.trans ?_ (AtomSep.bupd_intro _)
              refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hgrow, hp3, hs3⟩ Entails.rfl) Entails.rfl)
              sep_perm
            · dsimp only [dirPutStringSpec, regsOfGprList]
              prog_steps_block
              clear hp3 hs3
              prog_reclaim
              rename_i bs16 hbs16
              dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
              have hp_eq : p3 - putPhys = physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + putPhys) := by dsimp only [p3, p2, p1, putPhys]; omega
              have hs_eq : s3 - putSlots = slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + putSlots) := by dsimp only [s3, s2, s1, putSlots]; omega
              rw [show p3 - Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length)) =
                physAvail - (2 * DECIMAL_PHYS + DIR_GET_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap changed.length))) from hp_eq,
                show s3 - Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length)) =
                slotsAvail - (2 * DECIMAL_SLOTS + DIR_GET_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap changed.length))) from hs_eq]
              sep_rw [pack_unit_ok_40 m.Block sr hsret hbs16]
              refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
                (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
              sep_cancel

/-! ## 2. `SessionFiles::load_session::{closure#0}` -/

public section

@[expose] def loadSessionRes
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (entries : FsPath → Option FsEntry) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8)) (devId : BitVec 8) :
    Option (Option (List (List (BitVec 8)) × Option ProtoSessionData)) :=
  match dirGetOpt entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => none | some [] => some none | some (b :: bs) => (sessDec (b :: bs)).map some

@[expose] def loadSessionPollSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail sessCodecPhys sessCodecSlots : Nat) : AbiSpec where
  stackNeed := 33616 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  pre := fun rb =>
    let addrTxt := addressTextBytes nameBytes devId
    ⌜rb.x8 = sretPtr ∧ rb.x0 = pinBoxPtr ∧ sretPtr.toNat + 368 ≤ 2 ^ 64 ∧
      pathPtr.toNat + dirBytes.length ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧
      DirValidRead tree dirBytes changed addrTxt ∧
      (∀ bs, dirGetOpt tree.entries dirBytes changed addrTxt = some bs → bs ≠ [] → sessDeserBounded bs) ∧
      ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys ≤ physAvail ∧
      ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 368 ∗ BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 0#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
  post := fun _ _ =>
    LoadSessionPollResultOwn m.Block sretPtr
      (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId) ∗
    BoxedFuture24AddrOwn m.Block pinBoxPtr selfPtr addrPtr 1#8 ∗
    DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
    CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsTreeOwn dqFs tree ∗
    m.Heap (physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys))
      (slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots))

#derive_abi_frames loadSessionPollSpec

end

private abbrev loadSessPollSym : SymId := 7

private def loadSessPollProg : MidProg :=
  MidProg.empty.add loadSessPollSym
    { fn := cliStoresLoadSessPoll_l2, cc := 0
      abPred := FrameChunksAbLayout cliStoresLoadSessPoll_hints.frameSize cliStoresLoadSessPoll_hints.chunks }

private def loadSessPollMaxCalleeStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32768 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))

private def loadSessPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => loadSessPollMaxCalleeStack m
  | 1 => loadSessPollMaxCalleeStack m
  | 2 => loadSessPollMaxCalleeStack m
  | 3 => 0
  | 4 => m.freeStackNeed
  | 7 => 848 + loadSessPollMaxCalleeStack m
  | _ => 0

private def loadSessPollExt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData))
    (sessDeserBounded : List (BitVec 8) → Prop)
    (sessCodecPhys sessCodecSlots : Nat) : arm64V4Arch.EnvCtx where
  symAddr := symAddrOfHints cliStoresLoadSessPoll_hints pl (pl.atomAddr loadSessionPollAtom.id)
  callConvs := cliStoresLoadSessPoll_ccTable
  callsInd := fun _ _ _ => False
  calls s cId sp :=
    (s = 0 ∧ cId = 1 ∧ ∃ sretPtr addrPtr dqAddr nm dev pa sa,
      sp = abiToV4Gpr 1 2 0 (addressTextSpec m sretPtr addrPtr dqAddr nm dev pa sa)) ∨
    (s = 1 ∧ cId = 2 ∧ ∃ sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa,
      sp = abiToV4Gpr 2 4 0 (dirGetSpec m sretPtr dirPtr pathPtr namePtr dqD dqP dqN dqF tree db ch nm pa sa)) ∨
    (s = 2 ∧ cId = 3 ∧ ∃ sretPtr slicePtr dq bs pa sa,
      sp = abiToV4Sret 3 2 (sessionRecordDeserializeSpec m sessDec sessDeserBounded sretPtr slicePtr dq bs pa sa sessCodecPhys sessCodecSlots)) ∨
    (s = 3 ∧ cId = 4 ∧ ∃ dq srcBs,
      sp = abiToV4Gpr 4 3 1 (memcpyUninitSpec dq srcBs)) ∨
    (s = 4 ∧ cId = 5 ∧ ∃ ptr req pa sa,
      sp = abiToV4Gpr 5 3 0 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa m.freeStackNeed))

private theorem ptsToUninit_752_ls_split (p : BitVec 64) :
    ptsToUninit p 752 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 312 ∗ ptsToUninit (p + 320#64) 16 ∗
        ptsToUninit (p + 336#64) 8 ∗ ptsToUninit (p + 344#64) 24 ∗ ptsToUninit (p + 368#64) 48 ∗
        ptsToUninit (p + 416#64) 320 ∗ ptsToUninit (p + 736#64) 16) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 744) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 312) (n := 432) (by decide)
  have h3 := ptsToUninit_add (addr := p + 320#64) (m := 16) (n := 416) (by decide)
  have h4 := ptsToUninit_add (addr := p + 336#64) (m := 8) (n := 408) (by decide)
  have h5 := ptsToUninit_add (addr := p + 344#64) (m := 24) (n := 384) (by decide)
  have h6 := ptsToUninit_add (addr := p + 368#64) (m := 48) (n := 336) (by decide)
  have h7 := ptsToUninit_add (addr := p + 416#64) (m := 320) (n := 16) (by decide)
  change ptsToUninit p (8 + 744) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (744 : Nat) = 312 + 432 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 312 = p + 320#64 by rw [BitVec.add_assoc]; rfl,
    show (432 : Nat) = 16 + 416 from rfl, h3,
    show (p + 320#64) + BitVec.ofNat 64 16 = p + 336#64 by rw [BitVec.add_assoc]; rfl,
    show (416 : Nat) = 8 + 408 from rfl, h4,
    show (p + 336#64) + BitVec.ofNat 64 8 = p + 344#64 by rw [BitVec.add_assoc]; rfl,
    show (408 : Nat) = 24 + 384 from rfl, h5,
    show (p + 344#64) + BitVec.ofNat 64 24 = p + 368#64 by rw [BitVec.add_assoc]; rfl,
    show (384 : Nat) = 48 + 336 from rfl, h6,
    show (p + 368#64) + BitVec.ofNat 64 48 = p + 416#64 by rw [BitVec.add_assoc]; rfl,
    show (336 : Nat) = 320 + 16 from rfl, h7,
    show (p + 416#64) + BitVec.ofNat 64 320 = p + 736#64 by rw [BitVec.add_assoc]; rfl]

private theorem ptsToUninit_368_sret_split (p : BitVec 64) :
    ptsToUninit p 368 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 16 ∗
        ptsToUninit (p + 56#64) 312) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 360) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 352) (by decide)
  have h3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 344) (by decide)
  have h4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 336) (by decide)
  have h5 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 328) (by decide)
  have h6 := ptsToUninit_add (addr := p + 40#64) (m := 16) (n := 312) (by decide)
  change ptsToUninit p (8 + 360) = _
  rw [h1, show p + BitVec.ofNat 64 8 = p + 8#64 from rfl, show (360 : Nat) = 8 + 352 from rfl, h2,
    show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show (352 : Nat) = 8 + 344 from rfl, h3,
    show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show (344 : Nat) = 8 + 336 from rfl, h4,
    show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show (336 : Nat) = 8 + 328 from rfl, h5,
    show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    show (328 : Nat) = 16 + 312 from rfl, h6,
    show (p + 40#64) + BitVec.ofNat 64 16 = p + 56#64 by rw [BitVec.add_assoc]; rfl]

private theorem elim_uninit_call_frame {P R : SepProp} {prog : MidProg} {ext : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : ProofLib.V4.AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List Val} {k : List Val → SepProp} (addr : BitVec 64) (len : Nat)
    (hperm : P ⊢ ptsToUninit addr len ∗ R)
    (hk : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
          (.call sym cc argVars :: rest) env k) :
    P ⊢ ProofLib.V4.wpOps (ProofLib.Core.V5.progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext cfg ab onExit
          (.call sym cc argVars :: rest) env k :=
  Entails.trans hperm
    (@AtomSep.IPM.ElimUninit.elim_uninit _ _ _
      (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall prog ext cfg ab onExit sym cc argVars rest env k)
      addr len R hk)

private theorem loadSessPoll_hLinked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut) :
    Arm64ProgLinked onExit ctx loadSessPollProg
      (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots)
      (loadSessPollStackOf m) .sysv := by
  have hcode : ctx ⊢ CodeAtomLoaded loadSessionPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded loadSessionPollAtom pl :=
    Entails.trans (by sep_cancel) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers loadSessionPollAtom.id))
  have hmemcpy_ctx : ctx ⊢ CodeAtomLoaded memcpyAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart1; sep_cancel)
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  have hExt : Arm64ExtSound onExit ctx (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots)
      (loadSessPollStackOf m) .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, sr, ap, dqa, nm, dv, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, dp, pp, np, dqd, dqp, dqn, dqf, tr, db, ch, nm, pa, sa, rfl⟩ |
      ⟨rfl, rfl, sr, slp, dq, bs, pa, sa, rfl⟩ |
      ⟨rfl, rfl, dq, srcBs, rfl⟩ |
      ⟨rfl, rfl, ptr, req, pa, sa, rfl⟩
    · have hlu : cliStoresLoadSessPoll_ccTable.lookup 1 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 2 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 (loadSessPollStackOf m 0) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots).symAddr 0 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvNtCs1I412x8Eqqt_13libsignal_cli6stores12address_textAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [addressTextSpec, loadSessPollStackOf, loadSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.address_text_ok sr ap dqa nm dv pa sa)
    · have hlu : cliStoresLoadSessPoll_ccTable.lookup 2 = some (aapcs64CallConv 4 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 4 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 4 0 (loadSessPollStackOf m 1) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots).symAddr 1 =
          pl.atomAddr LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id := by
        change pl.resolveTarget (.atom LibsignalBinary.Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id 0) 0 = _
        simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [dirGetSpec, loadSessPollStackOf, loadSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hintra.dir_get_ok sr dp pp np dqd dqp dqn dqf tr db ch nm pa sa)
    · have hlu : cliStoresLoadSessPoll_ccTable.lookup 3 = some (aapcs64Sret 2) := by decide
      have hc : c = aapcs64Sret 2 := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = ProofLib.Arm64.V4.aapcs64SretCallSig 2 (loadSessPollStackOf m 2) .sysv :=
        Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots).symAddr 2 =
          pl.symAddr sessionRecordDeserializeSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_sret (by simp [sessionRecordDeserializeSpec, loadSessPollStackOf, loadSessPollMaxCalleeStack])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hext.session_record_deserialize_ok sr slp dq bs pa sa)
    · have hlu : cliStoresLoadSessPoll_ccTable.lookup 4 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 1 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 (loadSessPollStackOf m 3) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots).symAddr 3 = pl.symAddr "memcpy" := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [memcpyUninitSpec, loadSessPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (AbiCallOk.mono_ctx hmemcpy_ctx (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy))
    · have hlu : cliStoresLoadSessPoll_ccTable.lookup 5 = some (aapcs64CallConv 3 0 0 0 false) := by decide
      have hc : c = aapcs64CallConv 3 0 0 0 false := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 0 (loadSessPollStackOf m 4) .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      have haddr : (loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots).symAddr 4 =
          pl.symAddr VerifiedLibraries.RustStd.rustDeallocSym := by
        change pl.symAddr _ + 0#64 = _; exact BitVec.add_zero _
      rw [haddr]
      exact fnSpecAt_of_abiCallOk_gpr (by simp [freeBlockNoRefundSpec, loadSessPollStackOf])
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (dealloc_no_refund_in_runtime_ctx m ptr req pa sa hdropPl hext.runtimeCtx hext.mallocCtx)
  refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliStoresLoadSessPoll_cc)
    (show cliStoresLoadSessPoll_ccTable.lookup 0 = some cliStoresLoadSessPoll_cc by decide) ?_
  intro envCtx hSym _ _ hCalls
  refine cliStoresLoadSessPoll_lowerSoundWith onExit pl ctx envCtx (loadSessPollMaxCalleeStack m)
    (fun d => loadSessPollStackOf m d.sym) hcode hven ?_ ?_ ?_
  · intro d hd
    simp [cliStoresLoadSessPoll_hints] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.le_refl _
    · exact Nat.zero_le _
    · exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_left _ _)))
    · exact Nat.zero_le _
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp [cliStoresLoadSessPoll_hints] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, hCalls _ _ calleeCc sig spec hcc hsig hcall⟩
  · intro desc hmem
    simp [cliStoresLoadSessPoll_hints] at hmem
    rcases hmem with rfl; rw [hSym]; rfl

private def loadSessTail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (x0 selfPtr pathPtr addrPtr : BitVec 64)
    (dqDir dqPath dqAddr dqFs : Dfrac) (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (ctx : SepProp) : SepProp :=
  ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
  ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
  DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗
  ptsTo pathPtr dqPath dirBytes ∗
  CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
  openatCap ∗ fsTreeOwn dqFs tree ∗ ctx

set_option hygiene false in
local macro "load_sess_v5_prologue" : tactic => `(tactic| (
  let ext : arm64V4Arch.EnvCtx := loadSessPollExt m sessDec sessDeserBounded sessCodecPhys sessCodecSlots
  have hLinked := loadSessPoll_hLinked hpl hctx hext hintra
  let spec := loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
    dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots
  refine abiCallOk_of_wpProgCall_sret_first (P := loadSessPollProg) (ext := ext) (tp := 0#64)
    (stackOf := loadSessPollStackOf m) (flavor := .sysv) (sym := loadSessPollSym) (ccId := 0)
    (cc := cliStoresLoadSessPoll_cc) (nArgs := 1) hLinked
    (show cliStoresLoadSessPoll_ccTable.lookup 0 = some cliStoresLoadSessPoll_cc by decide)
    (by simp [loadSessionPollSpec, loadSessPollStackOf, loadSessPollMaxCalleeStack]; omega)
    (fun sr xs => spec.pre { regsOfGprList xs with x8 := sr })
    (fun sr xs => spec.post { regsOfGprList xs with x8 := sr } default)
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro sr xs hLen
  rcases xs with _ | ⟨x0, _ | _⟩ <;> simp at hLen
  dsimp only [spec, loadSessionPollSpec, regsOfGprList]
  rw [AtomSep.sepConj_comm ctx, sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨rfl, rfl, hsret, hpath, hnm, hvread, hsdb, hphys, hslots⟩
  unfold BoxedFuture24AddrOwn
  refine Entails.trans (by sep_perm : _ ⊢ ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 24 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; rintro ⟨hfut_ne, hfut_al, hfut_bnd⟩
  prog_inline
  intro ab _
  sep_rw [Entails.of_eq ((ProofLib.Arm64.V5.midAllocaRes_arm64_eq cliStoresLoadSessPoll_l2.allocas ab).trans
    (ProofLib.Arm64.V4.allocaRes_singleton _ ab))]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 752 ≤ 2 ^ 64⌝ ∗ _) ?_
  apply pure_sepConj_elim_left; intro hab_bnd
  have hab8 : (ab 0 + 8#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 8 < _; omega)]; change (ab 0).toNat + 8 + 312 ≤ _; omega
  have hab344 : (ab 0 + 344#64).toNat + 24 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 344 < _; omega)]; change (ab 0).toNat + 344 + 24 ≤ _; omega
  have hab368 : (ab 0 + 368#64).toNat + 368 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 368 < _; omega)]; change (ab 0).toNat + 368 + 368 ≤ _; omega
  have hab376 : (ab 0 + 376#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 376 < _; omega)]; change (ab 0).toNat + 376 + 48 ≤ _; omega
  have hab424 : (ab 0 + 424#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change (ab 0).toNat + 424 < _; omega)]; change (ab 0).toNat + 424 + 312 ≤ _; omega
  have hsret8 : (sr + 8#64).toNat + 48 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sr.toNat + 8 < _; omega)]; change sr.toNat + 8 + 48 ≤ _; omega
  have hsret56 : (sr + 56#64).toNat + 312 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change sr.toNat + 56 < _; omega)]; change sr.toNat + 56 + 312 ≤ _; omega
  sep_rw [Entails.of_eq (ptsToUninit_752_ls_split (ab 0))]
  prog_steps_block
  wp_erased_enter_l2; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 0) (cc := 1)
    (nArgs := 2) (xs := [ab 0 + 344#64, addrPtr])
    (preFn := fun xs => (addressTextSpec m (ab 0 + 344#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail).pre (regsOfGprList xs))
    (postFn := fun xs rs => (addressTextSpec m (ab 0 + 344#64) addrPtr dqAddr nameBytes devId physAvail slotsAvail).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
      ptsToUninit (ab 0 + 336#64) 8 ∗ ptsToUninit (ab 0 + 368#64) 48 ∗
      ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit sr 368 ∗
      ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU8 (x0 + 16#64) .full 0#8 ∗
      ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
      DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ ctx)
    rfl (Or.inl ⟨rfl, rfl, ab 0 + 344#64, addrPtr, dqAddr, nameBytes, devId, physAvail, slotsAvail, rfl⟩) rfl rfl
    (by dsimp only [addressTextSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, hab344, hnm, by omega, by omega⟩ Entails.rfl) Entails.rfl); sep_perm)
    ?_
  dsimp only [addressTextSpec, regsOfGprList]
  let addrTxt := addressTextBytes nameBytes devId
  let p1 := physAvail - ADDR_TEXT_PHYS; let s1 := slotsAvail - ADDR_TEXT_SLOTS
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capA bufA,
    ⌜(ab 0 + 344#64).toNat + 24 ≤ 2 ^ 64 ∧ addrTxt.length ≤ capA ∧ capA < 2 ^ 63 ∧ bufA ≠ 0#64 ∧ bufA.toNat + capA ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗ ptsToU64 ((ab 0 + 344#64) + 8#64) .full bufA ∗
    ptsToU64 ((ab 0 + 344#64) + 16#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
    (if capA = 0 then emp else ptsTo bufA .full addrTxt ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capA
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufA
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleA, h63A, hneA, hbufA⟩
  have hcapA_ne : capA ≠ 0 := by have := addressTextBytes_length_pos nameBytes devId; dsimp only [addrTxt] at hleA; omega
  have hcapA_eq0_false : (BitVec.ofNat 64 capA == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact hcapA_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
  have hcapA_ne0_true : (BitVec.ofNat 64 capA != 0#64) = true := by simp [bne, hcapA_eq0_false]
  conv_lhs => simp only [hcapA_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 344#64) + 8#64 = ab 0 + 352#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 344#64) + 16#64 = ab 0 + 360#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 1) (cc := 2)
    (nArgs := 4) (xs := [ab 0 + 368#64, selfPtr, bufA, BitVec.ofNat 64 addrTxt.length])
    (preFn := fun xs => (dirGetSpec m (ab 0 + 368#64) selfPtr pathPtr bufA dqDir dqPath .full dqFs tree dirBytes changed addrTxt p1 s1).pre (regsOfGprList xs))
    (postFn := fun xs rs => (dirGetSpec m (ab 0 + 368#64) selfPtr pathPtr bufA dqDir dqPath .full dqFs tree dirBytes changed addrTxt p1 s1).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
      ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
      ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
      ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit sr 368 ∗
      ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU8 (x0 + 16#64) .full 0#8 ∗
      ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ ctx)
    rfl (Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 368#64, selfPtr, pathPtr, bufA, dqDir, dqPath, .full, dqFs, tree, dirBytes, changed, addrTxt, p1, s1, rfl⟩) rfl rfl
    (by dsimp only [dirGetSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, by omega, hpath, by dsimp only [addrTxt] at hleA ⊢; omega, hvread, by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩ Entails.rfl) Entails.rfl); sep_perm)
    ?_
  dsimp only [dirGetSpec, regsOfGprList]
  have htail_fold : (ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
      ptsToUninit (x0 + 17#64) 7 ∗ m.Block x0 24 ∗
      DirOwn m.Block selfPtr pathPtr dirBytes.length dqDir changed ∗ ptsTo pathPtr dqPath dirBytes ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ ctx) ⊢
      loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx :=
    Entails.rfl
  sep_rw [htail_fold]
  have hok_cmn : (resultOkNeg2Word + 2#64 != 0#64) = false := by decide
  let p2 := p1 - DIR_GET_PHYS; let s2 := s1 - DIR_GET_SLOTS
  let pEnd := physAvail - (ADDR_TEXT_PHYS + DIR_GET_PHYS + sessCodecPhys)
  let sEnd := slotsAvail - (ADDR_TEXT_SLOTS + DIR_GET_SLOTS + sessCodecSlots)
  have hmono2 := m.Heap_mono (phys := p2) (slots := s2) (phys' := pEnd) (slots' := sEnd)
    (by dsimp only [p2, p1, pEnd]; omega) (by dsimp only [s2, s1, sEnd]; omega)))

set_option maxHeartbeats 600000 in
private theorem load_session_poll_none_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt tree.entries dirBytes changed (addressTextBytes nameBytes devId) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_sess_v5_prologue
  rw [show dirGetOpt tree.entries dirBytes changed addrTxt = none from hget]
  dsimp only [ResultNeg2AnyErrOwn]
  sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 368#64) (by omega)]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
    ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
      (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
    ptsToU64 (ab 0 + 368#64) .full w0 ∗ ptsTo ((ab 0 + 368#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro w0
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro Hspe
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_spe⟩
  have hsp40 := ptsTo_split40 ((ab 0 + 368#64) + 8#64) htail_len
  rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 376#64) + 16#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 376#64) + 24#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl] at hsp40
  conv_lhs => rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [Entails.of_eq hsp40]
  prog_steps_block
  have hcmn_true : (w0 + 2#64 != 0#64) = true := by simp [cmn_neg2_ne hw0_ne]
  conv_rhs => simp only [hcmn_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  conv_rhs => simp only [hcapA_eq0_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
    (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
    (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
    (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
      ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
      ptsToU64 (ab 0 + 368#64) .full w0 ∗
      ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (ab 0 + 400#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
      ptsToUninit sr 368 ∗ Hspe ∗
      ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
    rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, p2, s2, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length)) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA addrTxt hleA (by omega)) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
  · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
    sep_rw [Entails.of_eq (ptsToUninit_368_sret_split sr)]
    prog_steps_block
    refine elim_uninit_call_frame (ab 0 + 8#64) 312 (by sep_perm) fun u312 hu312 => ?_
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
      (nArgs := 3) (xs := [sr + 56#64, ab 0 + 8#64, 312#64])
      (preFn := fun xs => (memcpyUninitSpec .full u312).pre (regsOfGprList xs))
      (postFn := fun xs rs => (memcpyUninitSpec .full u312).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsTo sr .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
        ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
        ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
        ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
        ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
        ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
        m.Heap p2 s2 ∗
        ptsTo (ab 0 + 320#64) .full (leBytes128 (word128OfBytesLE (bsTail.drop 24) 0)) ∗
        ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
        ptsToU64 (ab 0 + 368#64) .full w0 ∗
        ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (ab 0 + 400#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
        ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
        Hspe ∗ ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, u312, rfl⟩) rfl rfl
      (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
          refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hu312, hsret56, hab8⟩ Entails.rfl) Entails.rfl); sep_perm)
      (fun r0 => by
        dsimp only [memcpyUninitSpec, regsOfGprList]
        prog_steps_block
        prog_reclaim
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
            ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
            ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
            ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
            ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
            ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
            ptsTo (sr + 56#64) .full u312 ∗ Hspe) ⊢
            LoadSessionPollResultOwn m.Block sr (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId) := by
          sep_rw [fuse_split40_sret16 sr htail_len]
          have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
              SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
            have h1 := hrec_spe (sr + 8#64) hsret8
            rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1
            exact h1
          sep_rw [hspe]
          unfold loadSessionRes; rw [hget]; unfold LoadSessionPollResultOwn ptsToU64
          apply Entails.trans _ (sepExists_intro _ u312)
          exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
        sep_rw [hres]; sep_rw [hmono2]
        unfold loadSessTail
        refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
          (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
        sep_cancel)

set_option maxHeartbeats 800000 in
private theorem load_session_poll_empty_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt tree.entries dirBytes changed (addressTextBytes nameBytes devId) = some []) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_sess_v5_prologue
  rw [show dirGetOpt tree.entries dirBytes changed addrTxt = some [] from hget]
  dsimp only [ResultNeg2AnyErrOwn]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
    ⌜(ab 0 + 368#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
    ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
    RustVecU8Own m.Block ((ab 0 + 368#64) + 8#64) .full [] ∗
    ptsTo ((ab 0 + 368#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro pad16
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
  conv_lhs => rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 368#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
    ⌜(ab 0 + 376#64).toNat + 24 ≤ 2 ^ 64 ∧ ([] : List (BitVec 8)).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 376#64) + 8#64) .full bufB ∗
    ptsToU64 ((ab 0 + 376#64) + 16#64) .full (BitVec.ofNat 64 ([] : List (BitVec 8)).length) ∗
    (if capB = 0 then emp else ptsTo bufB .full [] ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 ([] : List (BitVec 8)).length) (capB - ([] : List (BitVec 8)).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capB
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufB
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
  conv_lhs => rw [show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 376#64) + 16#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl]
  by_cases hcB : capB = 0
  · subst hcB; conv_lhs => simp only [List.length_nil, ↓reduceIte]
    prog_steps_block
    conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    wp_erased_enter_l2; prog_steps_block
    wp_erased_enter_l2; prog_steps_block
    conv_rhs => simp only [hcapA_ne0_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    rename_i bs8 hbs8
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
      (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsTo (ab 0) .full bs8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
        ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
        ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 376#64) .full 0#64 ∗ ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full 0#64 ∗
        ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
        ptsToUninit sr 368 ∗
        ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, p2, s2, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA addrTxt hleA (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      sep_rw [Entails.of_eq (ptsToUninit_368_sret_split sr)]
      prog_steps_block
      rename_i bs16 hbs16
      refine elim_uninit_call_frame (ab 0 + 8#64) 312 (by sep_perm) fun u312 hu312 => ?_
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
        (nArgs := 3) (xs := [sr + 56#64, ab 0 + 8#64, 312#64])
        (preFn := fun xs => (memcpyUninitSpec .full u312).pre (regsOfGprList xs))
        (postFn := fun xs rs => (memcpyUninitSpec .full u312).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
          ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
          ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 bs8)) ∗
          ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 320#64))) ∗
          ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
          ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16)) ∗
          m.Heap p2 s2 ∗ ptsTo (ab 0) .full bs8 ∗ ptsTo (ab 0 + 320#64) .full bs16 ∗
          ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
          ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 376#64) .full 0#64 ∗ ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full 0#64 ∗
          ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
          ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, u312, rfl⟩) rfl rfl
        (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
            refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hu312, hsret56, hab8⟩ Entails.rfl) Entails.rfl); sep_perm)
        (fun r0 => by
          dsimp only [memcpyUninitSpec, regsOfGprList]
          prog_steps_block
          prog_reclaim
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          sep_rw [pack_load_none_48 m.Block sr (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId)
            (by unfold loadSessionRes; rw [hget]) hsret hbs8 hbs16 hu312]
          sep_rw [hmono2]
          unfold loadSessTail
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel)
  · conv_lhs => simp only [List.length_nil, hcB, ↓reduceIte]
    have hcapB_eq0_false : (BitVec.ofNat 64 capB == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hcB ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
    prog_steps_block
    conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    wp_erased_enter_l2; prog_steps_block
    conv_rhs => simp only [hcapB_eq0_false, Bool.false_eq_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
      (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
        ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
        ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
        ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
        ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full 0#64 ∗
        ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
        ptsToUninit sr 368 ∗
        ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufB, capB, p2, s2, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB [] hleB (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      prog_steps_block
      conv_rhs => simp only [hcapA_ne0_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      rename_i bs8 hbs8
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
        (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
        (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).pre (regsOfGprList xs))
        (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA p2 s2 m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsTo (ab 0) .full bs8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
          ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
          ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
          ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full 0#64 ∗
          ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
          ptsToUninit sr 368 ∗
          ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, p2, s2, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length)) ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA addrTxt hleA (by omega)) Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        sep_rw [Entails.of_eq (ptsToUninit_368_sret_split sr)]
        prog_steps_block
        rename_i bs16 hbs16
        refine elim_uninit_call_frame (ab 0 + 8#64) 312 (by sep_perm) fun u312 hu312 => ?_
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
          (nArgs := 3) (xs := [sr + 56#64, ab 0 + 8#64, 312#64])
          (preFn := fun xs => (memcpyUninitSpec .full u312).pre (regsOfGprList xs))
          (postFn := fun xs rs => (memcpyUninitSpec .full u312).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsTo sr .full (Val.encodeLE .w64 (.int .w64 vecNoneNicheWord)) ∗
            ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
            ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 bs8)) ∗
            ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (ab 0 + 320#64))) ∗
            ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
            ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 bs16)) ∗
            m.Heap p2 s2 ∗ ptsTo (ab 0) .full bs8 ∗ ptsTo (ab 0 + 320#64) .full bs16 ∗
            ptsToUninit (ab 0 + 336#64) 8 ∗
            ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
            ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
            ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
            ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full 0#64 ∗
            ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
            ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, u312, rfl⟩) rfl rfl
          (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
              refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hu312, hsret56, hab8⟩ Entails.rfl) Entails.rfl); sep_perm)
          (fun r0 => by
            dsimp only [memcpyUninitSpec, regsOfGprList]
            prog_steps_block
            prog_reclaim
            dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
            sep_rw [pack_load_none_48 m.Block sr (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId)
              (by unfold loadSessionRes; rw [hget]) hsret hbs8 hbs16 hu312]
            sep_rw [hmono2]
            unfold loadSessTail
            refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
              (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
            sep_cancel)

set_option hygiene false in
local macro "load_sess_v5_deser_prologue" : tactic => `(tactic| (
  load_sess_v5_prologue
  rw [show dirGetOpt tree.entries dirBytes changed addrTxt = some (b0 :: bsRest) from hget]
  dsimp only [ResultNeg2AnyErrOwn]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ pad16,
    ⌜(ab 0 + 368#64).toNat + 48 ≤ 2 ^ 64 ∧ 24 ≤ 40 ∧ pad16.length = 40 - 24⌝ ∗
    ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗
    RustVecU8Own m.Block ((ab 0 + 368#64) + 8#64) .full (b0 :: bsRest) ∗
    ptsTo ((ab 0 + 368#64) + BitVec.ofNat 64 (8 + 24)) .full pad16) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro pad16
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, _, hpad16⟩
  conv_lhs => rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 368#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl]
  unfold RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ capB bufB,
    ⌜(ab 0 + 376#64).toNat + 24 ≤ 2 ^ 64 ∧ (b0 :: bsRest).length ≤ capB ∧ capB < 2 ^ 63 ∧ bufB ≠ 0#64 ∧ bufB.toNat + capB ≤ 2 ^ 64⌝ ∗
    ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 ((ab 0 + 376#64) + 8#64) .full bufB ∗
    ptsToU64 ((ab 0 + 376#64) + 16#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
    (if capB = 0 then emp else ptsTo bufB .full (b0 :: bsRest) ∗
      (if Dfrac.full = Dfrac.full then ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB else emp))) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro capB
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bufB
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, hleB, h63B, hneB, hbufB⟩
  have hcapB_ne : capB ≠ 0 := by simp at hleB; omega
  have hcapB_ne0_true : (BitVec.ofNat 64 capB != 0#64) = true := by
    have h0 : (BitVec.ofNat 64 capB == 0#64) = false := by
      rw [Bool.eq_false_iff]; intro h; exact hcapB_ne ((ofNat64_eq_zero_iff (by omega)).mp (by simpa using h))
    simp [bne, h0]
  have hlenB_eq0_false : (BitVec.ofNat 64 (b0 :: bsRest).length == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h
    have : (b0 :: bsRest).length = 0 := (ofNat64_eq_zero_iff (by simp at hleB ⊢; omega)).mp (by simpa using h)
    simp at this
  have hlen_fc : (b0 :: bsRest).length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
  have hsdb_cur : sessDeserBounded (b0 :: bsRest) := hsdb (b0 :: bsRest) hget (by simp)
  conv_lhs => simp only [hcapB_ne, ↓reduceIte]
  conv_lhs => rw [show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 376#64) + 16#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl]
  prog_steps_block
  conv_rhs => simp only [hok_cmn, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  conv_rhs => simp only [hlenB_eq0_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  let Fdes : SepProp :=
    ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 312 ∗ ptsToUninit (ab 0 + 320#64) 16 ∗
    ptsToUninit (ab 0 + 336#64) 8 ∗
    ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
    ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
    ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
    ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
    ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit sr 368 ∗
    ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx
  refine ProofLib.Arm64.V5.arm64WpProgOps_call_ext_bupd (P := loadSessPollProg) (ext := ext) (sym := 2) (cc := 3)
    (spec := abiToV4Sret 3 2 (sessionRecordDeserializeSpec m sessDec sessDeserBounded (ab 0 + 368#64) bufB .full (b0 :: bsRest) p2 s2 sessCodecPhys sessCodecSlots))
    (F := Fdes) rfl (Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, ab 0 + 368#64, bufB, .full, b0 :: bsRest, p2, s2, rfl⟩) ?_ ?_
  · change _ ⊢ |==> ((sessionRecordDeserializeSpec m sessDec sessDeserBounded (ab 0 + 368#64) bufB .full (b0 :: bsRest) p2 s2 sessCodecPhys sessCodecSlots).pre
      { (default : MachineRegs) with x0 := bufB, x1 := BitVec.ofNat 64 (b0 :: bsRest).length, x8 := ab 0 + 368#64 } ∗ Fdes)
    dsimp only [sessionRecordDeserializeSpec, Fdes]
    have hreset := bupd_reset_dir_get_slot (ab 0 + 368#64) resultOkNeg2Word (BitVec.ofNat 64 capB) bufB
      (BitVec.ofNat 64 (b0 :: bsRest).length) pad16 320 hpad16 (by decide)
    rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 368#64) + 16#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 368#64) + 24#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 368#64) + 32#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 368#64) + 48#64 = ab 0 + 416#64 by rw [BitVec.add_assoc]; rfl] at hreset
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 (ab 0 + 368#64) .full resultOkNeg2Word ∗ ptsToU64 (ab 0 + 376#64) .full (BitVec.ofNat 64 capB) ∗
        ptsToU64 (ab 0 + 384#64) .full bufB ∗ ptsToU64 (ab 0 + 392#64) .full (BitVec.ofNat 64 (b0 :: bsRest).length) ∗
        ptsTo (ab 0 + 400#64) .full pad16 ∗ ptsToUninit (ab 0 + 416#64) 320) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono hreset Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ?_ Entails.rfl) Entails.rfl)
    · sep_perm
    · exact ⟨rfl, rfl, rfl, hab368, by simp at hleB ⊢; omega, hlen_fc, hsdb_cur, by dsimp only [p2, p1]; omega, by dsimp only [s2, s1]; omega⟩
  intro rets
  rcases rets with _ | ⟨_, _⟩
  swap
  · change (⌜False⌝ ∗ Fdes) ⊢ _; exact pure_sepConj_elim_left False.elim
  change ((∃ₛ paD saD,
    ⌜p2 - sessCodecPhys ≤ paD ∧ s2 - sessCodecSlots ≤ saD⌝ ∗
    SessionRecordDeserResultOwn m.Block (ab 0 + 368#64) (sessDec (b0 :: bsRest)) ∗
    ptsTo bufB .full (b0 :: bsRest) ∗ m.Heap paD saD) ∗ Fdes) ⊢ _
  dsimp only [Fdes, List.reverse_nil, List.nil_append]
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro paD
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro saD
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hpaD, hsaD⟩
  sep_rw [m.Heap_mono (phys := paD) (slots := saD) (phys' := pEnd) (slots' := sEnd)
    (by dsimp only [p2, p1, pEnd]; omega) (by dsimp only [s2, s1, sEnd]; omega)]
  clear hpaD hsaD))

set_option maxHeartbeats 800000 in
private theorem load_session_poll_deser_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hget : dirGetOpt tree.entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = none) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_sess_v5_deser_prologue
  rw [hdec]; dsimp only [SessionRecordDeserResultOwn]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ tail312,
    ⌜(ab 0 + 368#64).toNat + 368 ≤ 2 ^ 64 ∧ tail312.length = 312⌝ ∗
    ptsToU64 (ab 0 + 368#64) .full vecNoneNicheWord ∗
    SignalProtocolErrorAnyOwn m.Block ((ab 0 + 368#64) + 8#64) .full ∗
    ptsTo ((ab 0 + 368#64) + 56#64) .full tail312) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro tail312
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, ht312⟩
  conv_lhs => rw [show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 368#64) + 56#64 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 376#64) hab376]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hspe,
    ⌜w0 ≠ resultOkNeg2Word ∧ bsTail.length = 40 ∧
      (∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe) ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)⌝ ∗
    ptsToU64 (ab 0 + 376#64) .full w0 ∗ ptsTo ((ab 0 + 376#64) + 8#64) .full bsTail ∗ Hspe) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro w0
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro Hspe
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨_, htail_len, hrec_spe⟩
  have hsp40 := ptsTo_split40 ((ab 0 + 376#64) + 8#64) htail_len
  rw [show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 384#64) + 8#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 384#64) + 16#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl,
    show (ab 0 + 384#64) + 24#64 = ab 0 + 408#64 by rw [BitVec.add_assoc]; rfl] at hsp40
  conv_lhs => rw [show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [Entails.of_eq hsp40]
  have hneg1 : (vecNoneNicheWord + 1#64 == 0#64) = true := by decide
  prog_steps_block
  conv_rhs => simp only [hneg1, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  conv_rhs => simp only [hcapB_ne0_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
    (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
    (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
    (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
      ptsToUninit (ab 0 + 8#64) 312 ∗
      ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
      ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
      ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
      ptsToU64 (ab 0 + 368#64) .full vecNoneNicheWord ∗
      ptsToU64 (ab 0 + 376#64) .full w0 ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
      ptsTo (ab 0 + 424#64) .full tail312 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
      ptsToUninit sr 368 ∗ Hspe ∗
      ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
    rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
  · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
    refine Entails.trans (by sep_perm : _ ⊢
      (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
    refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
    refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
    exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
  · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
    prog_steps_block
    conv_rhs => simp only [hcapA_ne0_true, ↓reduceIte]
    wp_erased_enter_l2; prog_steps_block
    refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
      (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
      (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
      (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
      (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
        ptsToUninit (ab 0 + 8#64) 312 ∗
        ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
        ptsToUninit (ab 0 + 336#64) 8 ∗
        ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
        ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
        ptsToU64 (ab 0 + 368#64) .full vecNoneNicheWord ∗
        ptsToU64 (ab 0 + 376#64) .full w0 ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE bsTail 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
        ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
        ptsTo (ab 0 + 424#64) .full tail312 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
        ptsToUninit sr 368 ∗ Hspe ∗
        ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
      rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length)) ∗ _) ?_
      refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA addrTxt hleA (by omega)) Entails.rfl) ?_
      refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
      exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
    · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
      sep_rw [Entails.of_eq (ptsToUninit_368_sret_split sr)]
      prog_steps_block
      refine elim_uninit_call_frame (ab 0 + 8#64) 312 (by sep_perm) fun u312 hu312 => ?_
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
        (nArgs := 3) (xs := [sr + 56#64, ab 0 + 8#64, 312#64])
        (preFn := fun xs => (memcpyUninitSpec .full u312).pre (regsOfGprList xs))
        (postFn := fun xs rs => (memcpyUninitSpec .full u312).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsTo sr .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
          ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
          ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
          ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
          ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
          ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          m.Heap pEnd sEnd ∗
          ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
          ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
          ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
          ptsToU64 (ab 0 + 368#64) .full vecNoneNicheWord ∗
          ptsToU64 (ab 0 + 376#64) .full w0 ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE bsTail 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
          ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗
          ptsTo (ab 0 + 424#64) .full tail312 ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
          Hspe ∗ ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, u312, rfl⟩) rfl rfl
        (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
            refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hu312, hsret56, hab8⟩ Entails.rfl) Entails.rfl); sep_perm)
        (fun r0 => by
          dsimp only [memcpyUninitSpec, regsOfGprList]
          prog_steps_block
          prog_reclaim
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 resultOkNeg2Word)) ∗
              ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
              ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE bsTail 0))) ∗
              ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 8) 0))) ∗
              ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.drop 16) 0))) ∗
              ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE (bsTail.drop 24) 0))) ∗
              ptsTo (sr + 56#64) .full u312 ∗ Hspe) ⊢
              LoadSessionPollResultOwn m.Block sr (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId) := by
            sep_rw [fuse_split40_sret16 sr htail_len]
            have hspe : (ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 w0)) ∗ ptsTo (sr + 16#64) .full bsTail ∗ Hspe) ⊢
                SignalProtocolErrorAnyOwn m.Block (sr + 8#64) .full := by
              have h1 := hrec_spe (sr + 8#64) hsret8
              rw [show (sr + 8#64) + 8#64 = sr + 16#64 by rw [BitVec.add_assoc]; rfl] at h1
              exact h1
            sep_rw [hspe]
            unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; unfold LoadSessionPollResultOwn ptsToU64
            apply Entails.trans _ (sepExists_intro _ u312)
            exact pure_sepConj_intro_left ⟨hsret, hu312⟩ (by sep_perm)
          sep_rw [hres]
          unfold loadSessTail
          refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
            (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
          sep_cancel)

set_option maxHeartbeats 800000 in
private theorem load_session_poll_deser_ok_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId b0 : BitVec 8) (bsRest : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hget : dirGetOpt tree.entries dirBytes changed (addressTextBytes nameBytes devId) = some (b0 :: bsRest))
    (hdec : sessDec (b0 :: bsRest) = some (prev, curr)) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  load_sess_v5_deser_prologue
  rw [hdec]; dsimp only [SessionRecordDeserResultOwn]
  sep_rw [headRelocatable_sessionRecordRawOwn m.Block prev curr (ab 0 + 368#64) hab368]
  refine Entails.trans (by sep_perm : _ ⊢ (∃ₛ w0 bsTail Hsess,
    ⌜w0 ≠ vecNoneNicheWord ∧ bsTail.length = 360 ∧
      (∀ dst : BitVec 64, dst.toNat + 368 ≤ 2 ^ 64 → (ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hsess) ⊢ LibsignalBinary.Proofs.Protocol.DefsLayout.SessionRecordRawOwn m.Block dst .full prev curr)⌝ ∗
    ptsToU64 (ab 0 + 368#64) .full w0 ∗ ptsTo ((ab 0 + 368#64) + 8#64) .full bsTail ∗ Hsess) ∗ _) ?_
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro w0
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro bsTail
  conv_lhs => rw [AtomSep.sepExists_sepConj_left]
  apply sepExists_elim; intro Hsess
  conv_lhs => rw [sepConj_assoc]
  apply pure_sepConj_elim_left; rintro ⟨hw0_ne, htail_len, hrec_sess⟩
  have ht48 : (bsTail.take 48).length = 48 := by simp [htail_len]
  have hd48 : (bsTail.drop 48).length = 312 := by simp [htail_len]
  have hsp360 : ptsTo ((ab 0 + 368#64) + 8#64) .full bsTail =
      (ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE (bsTail.take 48) 0) ∗
        ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ((bsTail.take 48).drop 8) 0) ∗
        ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE ((bsTail.take 48).drop 16) 0) ∗
        ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ((bsTail.take 48).drop 24) 0) ∗
        ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE ((bsTail.take 48).drop 32) 0) ∗
        ptsTo (ab 0 + 424#64) .full (bsTail.drop 48)) := by
    conv_lhs => rw [show bsTail = bsTail.take 48 ++ bsTail.drop 48 from (List.take_append_drop 48 bsTail).symm]
    rw [ptsTo_append_full ((ab 0 + 368#64) + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48]),
      ht48, show (ab 0 + 368#64) + 8#64 = ab 0 + 376#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 376#64) + BitVec.ofNat 64 48 = ab 0 + 424#64 by rw [BitVec.add_assoc]; rfl,
      ptsTo_split48 (ab 0 + 376#64) ht48,
      show (ab 0 + 376#64) + 8#64 = ab 0 + 384#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 376#64) + 16#64 = ab 0 + 392#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 376#64) + 24#64 = ab 0 + 400#64 by rw [BitVec.add_assoc]; rfl,
      show (ab 0 + 376#64) + 32#64 = ab 0 + 408#64 by rw [BitVec.add_assoc]; rfl]
    simp only [sepConj_assoc]
  sep_rw [Entails.of_eq hsp360]
  have hcmn1_false : (w0 + 1#64 == 0#64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact cmn_neg1_ne hw0_ne (by simpa using h)
  prog_steps_block
  conv_rhs => simp only [hcmn1_false, Bool.false_eq_true, ↓reduceIte]
  wp_erased_enter_l2; prog_steps_block
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
    (nArgs := 3) (xs := [ab 0 + 8#64, ab 0 + 424#64, 312#64])
    (preFn := fun xs => (memcpyUninitSpec .full (bsTail.drop 48)).pre (regsOfGprList xs))
    (postFn := fun xs rs => (memcpyUninitSpec .full (bsTail.drop 48)).post (regsOfGprList xs) (regsOfGprList rs))
    (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
      ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
      ptsToUninit (ab 0 + 336#64) 8 ∗
      ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
      ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
      ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
      ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length) ∗ m.Block bufB capB ∗
      ptsToU64 (ab 0 + 368#64) .full w0 ∗
      ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE (bsTail.take 48) 0) ∗
      ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ((bsTail.take 48).drop 8) 0) ∗
      ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE ((bsTail.take 48).drop 16) 0) ∗
      ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ((bsTail.take 48).drop 24) 0) ∗
      ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE ((bsTail.take 48).drop 32) 0) ∗
      ptsToUninit (ab 0 + 736#64) 16 ∗ ptsToUninit sr 368 ∗ Hsess ∗ m.Heap pEnd sEnd ∗
      ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
    rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, bsTail.drop 48, rfl⟩)
    rfl rfl
    (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
        refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hd48, hab8, hab424⟩ Entails.rfl) Entails.rfl); sep_perm)
    (fun r0 => by
      dsimp only [memcpyUninitSpec, regsOfGprList]
      prog_steps_block
      conv_rhs => simp only [hcapB_ne0_true, ↓reduceIte]
      wp_erased_enter_l2; prog_steps_block
      refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
        (nArgs := 3) (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
        (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
        (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufB capB pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
        (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
          ptsTo (ab 0 + 8#64) .full (bsTail.drop 48) ∗
          ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
          ptsToUninit (ab 0 + 336#64) 8 ∗
          ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
          ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
          ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length) ∗ m.Block bufA capA ∗
          ptsToU64 (ab 0 + 368#64) .full w0 ∗
          ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE (bsTail.take 48) 0) ∗
          ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ((bsTail.take 48).drop 8) 0) ∗
          ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE ((bsTail.take 48).drop 16) 0) ∗
          ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ((bsTail.take 48).drop 24) 0) ∗
          ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE ((bsTail.take 48).drop 32) 0) ∗
          ptsTo (ab 0 + 424#64) .full (bsTail.drop 48) ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
          ptsToUninit sr 368 ∗ Hsess ∗
          ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
        rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufB, capB, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufB .full (b0 :: bsRest) ∗ ptsToUninit (bufB + BitVec.ofNat 64 (b0 :: bsRest).length) (capB - (b0 :: bsRest).length)) ∗ _) ?_
        refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufB capB (b0 :: bsRest) hleB (by omega)) Entails.rfl) ?_
        refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
        exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl) Entails.rfl)
      · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
        prog_steps_block
        conv_rhs => simp only [hcapA_ne0_true, ↓reduceIte]
        wp_erased_enter_l2; prog_steps_block
        refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0_bupd (P := loadSessPollProg) (ext := ext) (sym := 4) (cc := 5)
          (nArgs := 3) (xs := [bufA, BitVec.ofNat 64 capA, 1#64])
          (preFn := fun xs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA pEnd sEnd m.freeStackNeed).pre (regsOfGprList xs))
          (postFn := fun xs rs => (freeBlockNoRefundSpec m.Heap m.Block bufA capA pEnd sEnd m.freeStackNeed).post (regsOfGprList xs) (regsOfGprList rs))
          (F := ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
            ptsTo (ab 0 + 8#64) .full (bsTail.drop 48) ∗
            ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
            ptsToUninit (ab 0 + 336#64) 8 ∗
            ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
            ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
            ptsToU64 (ab 0 + 368#64) .full w0 ∗
            ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE (bsTail.take 48) 0) ∗
            ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ((bsTail.take 48).drop 8) 0) ∗
            ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE ((bsTail.take 48).drop 16) 0) ∗
            ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ((bsTail.take 48).drop 24) 0) ∗
            ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE ((bsTail.take 48).drop 32) 0) ∗
            ptsTo (ab 0 + 424#64) .full (bsTail.drop 48) ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
            ptsToUninit sr 368 ∗ Hsess ∗
            ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
          rfl (Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, rfl, bufA, capA, pEnd, sEnd, rfl⟩) rfl rfl ?_ ?_
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo bufA .full addrTxt ∗ ptsToUninit (bufA + BitVec.ofNat 64 addrTxt.length) (capA - addrTxt.length)) ∗ _) ?_
          refine Entails.trans (AtomSep.sepConj_mono (bupd_forget_vec_data bufA capA addrTxt hleA (by omega)) Entails.rfl) ?_
          refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
          exact Entails.trans (by sep_perm) (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨rfl, hneA⟩ Entails.rfl) Entails.rfl)
        · dsimp only [freeBlockNoRefundSpec, regsOfGprList]
          sep_rw [Entails.of_eq (ptsToUninit_368_sret_split sr)]
          prog_steps_block
          refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr1_bupd (P := loadSessPollProg) (ext := ext) (sym := 3) (cc := 4)
            (nArgs := 3) (xs := [sr + 56#64, ab 0 + 8#64, 312#64])
            (preFn := fun xs => (memcpyUninitSpec .full (bsTail.drop 48)).pre (regsOfGprList xs))
            (postFn := fun xs rs => (memcpyUninitSpec .full (bsTail.drop 48)).post (regsOfGprList xs) (regsOfGprList rs))
            (F := ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
              ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.take 48) 0))) ∗
              ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
              ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 16) 0))) ∗
              ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 24) 0))) ∗
              ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
              m.Heap pEnd sEnd ∗
              ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
              ptsTo (ab 0 + 320#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
              ptsToUninit (ab 0 + 336#64) 8 ∗
              ptsToU64 (ab 0 + 344#64) .full (BitVec.ofNat 64 capA) ∗
              ptsToU64 (ab 0 + 352#64) .full bufA ∗ ptsToU64 (ab 0 + 360#64) .full (BitVec.ofNat 64 addrTxt.length) ∗
              ptsToU64 (ab 0 + 368#64) .full w0 ∗
              ptsToU64 (ab 0 + 376#64) .full (word64OfBytesLE (bsTail.take 48) 0) ∗
              ptsToU64 (ab 0 + 384#64) .full (word64OfBytesLE ((bsTail.take 48).drop 8) 0) ∗
              ptsToU64 (ab 0 + 392#64) .full (word64OfBytesLE ((bsTail.take 48).drop 16) 0) ∗
              ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE ((bsTail.take 48).drop 24) 0) ∗
              ptsToU128 (ab 0 + 408#64) .full (word128OfBytesLE ((bsTail.take 48).drop 32) 0) ∗
              ptsTo (ab 0 + 424#64) .full (bsTail.drop 48) ∗ ptsToUninit (ab 0 + 736#64) 16 ∗
              Hsess ∗ ptsToU8 (x0 + 16#64) .full 0#8 ∗ loadSessTail m x0 selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId ctx)
            rfl (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, rfl, .full, bsTail.drop 48, rfl⟩) rfl rfl
            (by dsimp only [memcpyUninitSpec, regsOfGprList]; refine Entails.trans ?_ (AtomSep.bupd_intro _)
                refine Entails.trans ?_ (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hd48, hsret56, hab8⟩ Entails.rfl) Entails.rfl); sep_perm)
            (fun r0 => by
              dsimp only [memcpyUninitSpec, regsOfGprList]
              prog_steps_block
              prog_reclaim
              dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
              have hres : (ptsTo sr .full (Val.encodeLE .w64 (.int .w64 w0)) ∗
                  ptsTo (sr + 8#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE (bsTail.take 48) 0))) ∗
                  ptsTo (sr + 16#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 8) 0))) ∗
                  ptsTo (sr + 24#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 16) 0))) ∗
                  ptsTo (sr + 32#64) .full (Val.encodeLE .w64 (.int .w64 (word64OfBytesLE ((bsTail.take 48).drop 24) 0))) ∗
                  ptsTo (sr + 40#64) .full (Val.encodeLE .w128 (.v128 (word128OfBytesLE ((bsTail.take 48).drop 32) 0))) ∗
                  ptsTo (sr + 56#64) .full (bsTail.drop 48) ∗ Hsess) ⊢
                  LoadSessionPollResultOwn m.Block sr (loadSessionRes sessDec tree.entries dirBytes changed nameBytes devId) := by
                sep_rw [fuse_split48_sret8 sr ht48]
                have ha := (ptsTo_append_full (sr + 8#64) (bsTail.take 48) (bsTail.drop 48) (by simp [ht48, hd48])).symm
                rw [ht48, show (sr + 8#64) + BitVec.ofNat 64 48 = sr + 56#64 by rw [BitVec.add_assoc]; rfl,
                  List.take_append_drop] at ha
                sep_rw [ha]
                unfold loadSessionRes; rw [hget]; dsimp only; rw [hdec]; dsimp only [Option.map, LoadSessionPollResultOwn]
                exact Entails.trans (by sep_perm) (hrec_sess sr hsret)
              sep_rw [hres]
              unfold loadSessTail
              refine Entails.trans ?_ (AtomSep.sepConj_mono Entails.rfl
                (AtomSep.sepConj_mono (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl) Entails.rfl))
              sep_cancel))

public theorem session_files_load_session_poll_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : List (List (BitVec 8)) → Option ProtoSessionData → Option (List (BitVec 8))}
    {sessDeserBounded : List (BitVec 8) → Prop} {sessSerBounded : List (List (BitVec 8)) → Option ProtoSessionData → Prop}
    {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat} {allowDirPut : Prop}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m allowDirPut)
    (sretPtr pinBoxPtr selfPtr pathPtr addrPtr : BitVec 64) (dqDir dqPath dqAddr dqFs : Dfrac)
    (tree : FsTree) (dirBytes : List (BitVec 8))
    (changed : List (List (BitVec 8) × List (BitVec 8))) (nameBytes : List (BitVec 8))
    (devId : BitVec 8) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.atomAddr loadSessionPollAtom.id) ctx
      (loadSessionPollSpec m sessDec sessDeserBounded sretPtr pinBoxPtr selfPtr pathPtr addrPtr
        dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail sessCodecPhys sessCodecSlots) := by
  cases hget : dirGetOpt tree.entries dirBytes changed (addressTextBytes nameBytes devId) with
  | none => exact load_session_poll_none_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail hget
  | some bytes =>
    cases bytes with
    | nil => exact load_session_poll_empty_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId physAvail slotsAvail hget
    | cons b0 bsRest =>
      cases hdec : sessDec (b0 :: bsRest) with
      | none => exact load_session_poll_deser_err_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail hget hdec
      | some sc => exact load_session_poll_deser_ok_ok hpl hctx hext hintra sretPtr pinBoxPtr selfPtr pathPtr addrPtr dqDir dqPath dqAddr dqFs tree dirBytes changed nameBytes devId b0 bsRest physAvail slotsAvail sc.1 sc.2 hget hdec

end LibsignalBinary.Proofs.Cli.StoresSessionPreKey3
