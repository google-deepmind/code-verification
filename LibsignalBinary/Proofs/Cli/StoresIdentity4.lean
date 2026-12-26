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
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
public import LibsignalBinary.Proofs.Cli.StoresDefs
import LibsignalBinary.Proofs.Cli.StoresSpecs
import LibsignalBinary.Proofs.Cli.IoDefs
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey1
import LibsignalBinary.Proofs.Cli.StoresSessionPreKey2
import LibsignalBinary.Proofs.Cli.StoresIdentity1
import LibsignalBinary.Proofs.Cli.StoresIdentity3
import GeneratedLean.CliAtoms
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5StoresSaveIdPollDecomp

/-!
# `IdentityFiles::save_identity::{closure#0}` (`Cli.StoresIdentity4`)

Proves the `0-sorry` `{closure#0}` poll contract `poll_save_identity_ok` (`135i`) in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.StoresIdentity4

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (AbiSpec AbiCallOk Dfrac SepProp SepPersistent Entails emp emp_sepConj fsTreeOwn
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit ptsTo_append ptsToUninit_add ptsToUninit_zero
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.Pure (readSlice readSlice_length)
open CryptoGames.LibsignalSession (IdentityKey)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost)
open LibsignalBinary.Proofs.Protocol.DefsLayout (resultOkNeg2Word SignalProtocolErrorAnyOwn ResultNeg2Own
  ResultNeg2AnyErrOwn RustVecU8Own PublicKeyAt IdentityKeyAt ProtoSessionData)
open LibsignalBinary.Proofs.Cli.IoDefs (FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS mallocPhysCost_le_io_step mallocSlotsCost_le_io_step)
open LibsignalBinary.Proofs.Cli.ParseAlloc (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliAddressRef)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (DirOwn CliStoresDropPlacement
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout (saveIdentityPollAtom evalPeerIdentity PollReadyBoolResultOwn BoxedFuture32Ptr3Own)
open LibsignalBinary.Proofs.Cli.StoresDefs (DIR_GET_PHYS DIR_GET_SLOTS identitiesDirBytes
  decodeIdentityKey DirValidRead dirGetOpt dirUpsert BoxSliceRegsOwn)
open LibsignalBinary.Proofs.Cli.StoresSpecs (CliStoresPlacement CliStoresCodeCtxPart3 CliStoresLoadedCtx
  CliStoresExtDeps CliStoresIntraDeps)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey1 (dirGetOpt_length_le_file_cap
  leBytes64_word64_exact leBytes128_word128_exact headRelocatable_speAnyOwn)
open LibsignalBinary.Proofs.Cli.StoresSessionPreKey2 (speOwn_to_any cmn_neg2_ne)
open LibsignalBinary.Proofs.Cli.StoresIdentity1 (identitiesDirAtom rodata_identities_dir_ptsTo dirGetOpt_eq dirUpsert_eq dirValidRead_iff)
open LibsignalBinary.Proofs.Cli.StoresIdentity3 (ptsToU64_pair_dq cliAddressRef_open dirOwn_eq
  evalPeerIdentity_eq identityKey_beq_eq take_drop_step unpack_x26_bits)
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.Core.V5 ProofLib.Arm64.V5
open GeneratedLean.VDec.CliV5StoresSaveIdPollDecomp (cliStoresSaveIdPoll_cc cliStoresSaveIdPoll_ccTable cliStoresSaveIdPoll_hints cliStoresSaveIdPoll_l2 cliStoresSaveIdPoll_lowerSoundWith)

/-! ## 1. Pure & Separation-Logic Helpers -/

private theorem entails_pure_2 {A B Q : SepProp} {φ : Prop} (h : φ → A ∗ B ⊢ Q) :
    A ∗ ⌜φ⌝ ∗ B ⊢ Q :=
  Entails.trans (by sep_perm : (A ∗ ⌜φ⌝ ∗ B) ⊢ ⌜φ⌝ ∗ (A ∗ B)) (pure_sepConj_elim_left h)

private theorem sepConj_bupd_pair {A B A' B' : SepProp}
    (ha : A ⊢ |==> A') (hb : B ⊢ |==> B') : (A ∗ B) ⊢ |==> (A' ∗ B') :=
  Entails.trans (sepConj_mono_left _ ha)
    (Entails.trans (sepConj_mono_right _ hb) (AtomSep.bupd_sepConj _ _))

private theorem identityKey_bne_eq (a b : IdentityKey) : (a != b) = !(a.publicKey == b.publicKey) := by
  simp [bne, identityKey_beq_eq]

private theorem leBytes32_word32_exact {bs : List (BitVec 8)} (h : bs.length = 4) :
    leBytes32 (word32OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]

private theorem leBytes64_insertBits32 (a b : BitVec 32) :
    leBytes64 (bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b)) =
    leBytes32 a ++ leBytes32 b := by
  have heq : bvInsertBits 32 32 (BitVec.zeroExtend 64 a) (BitVec.zeroExtend 64 b) = b ++ a := by
    dsimp only [bvInsertBits]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.zeroExtend_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · simp [h32, hi]
    · rw [BitVec.getLsbD_of_ge a _ (by omega)]
      have hmask : (BitVec.ofNat 64 (2 ^ 32 - 1)).getLsbD (i - 32) = true := by
        rw [show (BitVec.ofNat 64 (2 ^ 32 - 1)) = (BitVec.allOnes 32).setWidth 64 by decide,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp [show i - 32 < 32 by omega, show i - 32 < 64 by omega]
      rw [hmask]; simp [h32, hi, show i - 32 < 64 by omega]
  rw [heq]
  unfold leBytes64 leBytes32
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem bfi32_lsr24_reconstruct (dst w : BitVec 64) (h0 : BitVec.truncate 8 dst = BitVec.truncate 8 w) :
    leBytes32 (bvInsertBits 8 24 (BitVec.truncate 32 dst) (BitVec.truncate 32 (w >>> 8))) ++
      leBytes32 (BitVec.truncate 32 ((w >>> 8) >>> 24)) = leBytes64 w := by
  have hlow : bvInsertBits 8 24 (BitVec.truncate 32 dst) (BitVec.truncate 32 (w >>> 8)) =
      BitVec.truncate 32 w := by
    have hb0 : ∀ i, i < 8 → dst.getLsbD i = w.getLsbD i := fun i hi => by
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, hi] using congrArg (fun v => v.getLsbD i) h0
    dsimp only [bvInsertBits, BitVec.truncate]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · rw [hb0 i h8]; simp [h8]
    · have hmask : (BitVec.ofNat 32 (2 ^ 24 - 1)).getLsbD (i - 8) = true := by
        rw [show (BitVec.ofNat 32 (2 ^ 24 - 1)) = (BitVec.allOnes 24).setWidth 32 by decide,
            BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp [show i - 8 < 24 by omega, show i - 8 < 32 by omega]
      have h3 : 8 + (i - 8) = i := by omega
      rw [hmask, h3]; simp [h8, show i - 8 < 32 by omega]
  have hsh : (w >>> 8) >>> 24 = w >>> 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i _; simp only [BitVec.getLsbD_ushiftRight]; congr 1; omega
  rw [hlow, hsh]; unfold leBytes64 leBytes32; dsimp only [BitVec.truncate, List.cons_append, List.nil_append]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

private theorem leBytes32_head_byte (w : BitVec 32) :
    leBytes32 w = [BitVec.truncate 8 w] ++ (leBytes32 w).drop 1 := by
  unfold leBytes32 BitVec.truncate; rfl

private theorem pack_bool_ok (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) (b : Bool)
    {w8lo w8hi : BitVec 32} {w16 w24 w32 : BitVec 64} {b40 : BitVec 8}
    {bs41 bs44 : List (BitVec 8)}
    (hp : p.toNat + 48 ≤ 2 ^ 64)
    (hwlo : BitVec.truncate 8 w8lo = (if b then 1#8 else 0#8))
    (h41 : bs41.length = 3) (h44 : bs44.length = 4) :
    (ptsTo p .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (p + 8#64) .full (leBytes32 w8lo ++ leBytes32 w8hi) ∗
      ptsTo (p + 16#64) .full (leBytes64 w16) ∗ ptsTo (p + 24#64) .full (leBytes64 w24) ∗
      ptsTo (p + 32#64) .full (leBytes64 w32) ∗ ptsTo (p + 40#64) .full [b40] ∗
      ptsTo (p + 41#64) .full bs41 ∗ ptsTo (p + 44#64) .full bs44) ⊢
      PollReadyBoolResultOwn block p (some b) := by
  let t39 := (leBytes32 w8lo).drop 1 ++ leBytes32 w8hi ++ leBytes64 w16 ++ leBytes64 w24 ++
    leBytes64 w32 ++ [b40] ++ bs41 ++ bs44
  unfold PollReadyBoolResultOwn ptsToU64 ptsToU8
  refine Entails.trans ?_ (sepExists_intro _ t39)
  refine pure_sepConj_intro_left ⟨hp, by simp [t39, h41, h44, leBytes32]⟩ ?_
  rw [leBytes32_head_byte w8lo, hwlo]
  simp only [List.append_assoc]
  rw [ptsTo_append (addr := p + 8#64) (bs1 := [if b then 1#8 else 0#8]) (by simp [leBytes32]),
      List.length_singleton, show (p + 8#64) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64,
      ptsTo_append (addr := p + 9#64) (bs1 := (leBytes32 w8lo).drop 1) (by simp [leBytes32]),
      show ((leBytes32 w8lo).drop 1).length = 3 by simp [leBytes32],
      show (p + 9#64) + BitVec.ofNat 64 3 = p + 12#64 from BitVec.add_assoc p 9#64 3#64]
  dsimp only [t39]; simp only [List.append_assoc]
  rw [ptsTo_append (addr := p + 9#64) (bs1 := (leBytes32 w8lo).drop 1) (by simp [h41, h44, leBytes32]),
      show ((leBytes32 w8lo).drop 1).length = 3 by simp [leBytes32],
      show (p + 9#64) + BitVec.ofNat 64 3 = p + 12#64 from BitVec.add_assoc p 9#64 3#64,
      ptsTo_append (addr := p + 12#64) (bs1 := leBytes32 w8hi) (by simp [h41, h44]),
      show (leBytes32 w8hi).length = 4 from rfl,
      show (p + 12#64) + BitVec.ofNat 64 4 = p + 16#64 from BitVec.add_assoc p 12#64 4#64,
      ptsTo_append (addr := p + 16#64) (bs1 := leBytes64 w16) (by simp [h41, h44]),
      show (leBytes64 w16).length = 8 from rfl,
      show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64,
      ptsTo_append (addr := p + 24#64) (bs1 := leBytes64 w24) (by simp [h41, h44]),
      show (leBytes64 w24).length = 8 from rfl,
      show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64,
      ptsTo_append (addr := p + 32#64) (bs1 := leBytes64 w32) (by simp [h41, h44]),
      show (leBytes64 w32).length = 8 from rfl,
      show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64,
      ptsTo_append (addr := p + 40#64) (bs1 := [b40]) (by simp [h41, h44]),
      List.length_singleton,
      show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64,
      ptsTo_append (addr := p + 41#64) (bs1 := bs41) (by simp [h41, h44]), h41,
      show (p + 41#64) + BitVec.ofNat 64 3 = p + 44#64 from BitVec.add_assoc p 41#64 3#64]
  sep_perm

private theorem uninit_split48_save (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 8 ∗
       ptsToUninit (p + 40#64) 1 ∗ ptsToUninit (p + 41#64) 4 ∗ ptsToUninit (p + 45#64) 3) := by
  have e1 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  have e2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e4
  have e5 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide)
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at e5
  have e6 := ptsToUninit_add (addr := p + 40#64) (m := 1) (n := 7) (by decide)
  rw [show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64] at e6
  have e7 := ptsToUninit_add (addr := p + 41#64) (m := 4) (n := 3) (by decide)
  rw [show (p + 41#64) + BitVec.ofNat 64 4 = p + 45#64 from BitVec.add_assoc p 41#64 4#64] at e7
  rw [e1, e2, e3, e4, e5, e6, e7]

private theorem ptsTo_split8_7_1 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 8) :
    ptsTo p .full bs = (ptsTo p .full (bs.take 7) ∗ ptsToU8 (p + 7#64) .full (bs.getD 7 0#8)) := by
  have h1 : bs.drop 7 = [bs.getD 7 0#8] := by
    have hl : (bs.drop 7).length = 1 := by simp [h]
    rcases hd : bs.drop 7 with _ | ⟨a, rest⟩
    · simp [hd] at hl
    · cases rest with
      | nil =>
        have ha : bs.getD 7 0#8 = a := by
          have := congrArg (fun l => l.getD 0 0#8) hd
          simpa [List.getD, List.getElem?_drop] using this
        rw [ha]
      | cons _ _ => simp [hd] at hl
  conv_lhs => rw [← List.take_append_drop 7 bs]
  rw [ptsTo_append (by simp [h]), show (bs.take 7).length = 7 by simp [h], h1]; rfl

private theorem ptsTo_split4_3_1 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) =
      (ptsTo p .full ((leBytes32 w).take 3) ∗ ptsTo (p + 3#64) .full [(leBytes32 w).getD 3 0#8]) := by
  have hlen : (leBytes32 w).length = 4 := rfl
  have hdrop : (leBytes32 w).drop 3 = [(leBytes32 w).getD 3 0#8] := by
    unfold leBytes32; rfl
  conv_lhs => rw [← List.take_append_drop 3 (leBytes32 w)]
  rw [ptsTo_append (by simp [hlen]), show ((leBytes32 w).take 3).length = 3 by simp [hlen], hdrop]

private theorem ptsTo_merge_3_1 (p : BitVec 64) {a b : List (BitVec 8)} (ha : a.length = 3) (hb : b.length = 1) :
    ptsTo p .full (a ++ b) = (ptsTo p .full a ∗ ptsTo (p + 3#64) .full b) := by
  rw [ptsTo_append (by omega), ha]

private theorem ptsTo_merge_1_3 (p : BitVec 64) {a b : List (BitVec 8)} (ha : a.length = 1) (hb : b.length = 3) :
    ptsTo p .full (a ++ b) = (ptsTo p .full a ∗ ptsTo (p + 1#64) .full b) := by
  rw [ptsTo_append (by omega), ha]

private theorem ptsTo_split7_overlap_1 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 7) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (bs.take 3 ++ [bs.getD 3 0#8]) 0) ∗
       ptsTo (p + 4#64) .full (bs.drop 4)) := by
  have h3 : (bs.take 3).length = 3 := by simp [h]
  have h4 : bs.take 4 = bs.take 3 ++ [bs.getD 3 0#8] := by
    have hstep : (bs.drop 3).take 1 = [bs.getD 3 0#8] := by
      have hl : 0 < (bs.drop 3).length := by simp [h]
      rcases hd : bs.drop 3 with _ | ⟨a, _⟩
      · simp [hd] at hl
      · have ha : bs.getD 3 0#8 = a := by
          have := congrArg (fun l => l.getD 0 0#8) hd
          simpa [List.getD, List.getElem?_drop] using this
        rw [ha]; rfl
    have hsplit : bs.take 4 = bs.take 3 ++ (bs.drop 3).take 1 := by
      have h1 := (List.take_append_drop 3 (bs.take 4)).symm
      simpa [List.take_take, List.drop_take] using h1
    rw [hsplit, hstep]
  conv_lhs => rw [← List.take_append_drop 4 bs]
  rw [ptsTo_append (by simp [h]), show (bs.take 4).length = 4 by simp [h], h4]
  unfold ptsToU32; rw [leBytes32_word32_exact (by simp [h3])]

private theorem ptsTo_split7_overlap_2 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 7) :
    (ptsToU32 p .full (word32OfBytesLE (bs.take 3 ++ [bs.getD 3 0#8]) 0) ∗
     ptsTo (p + 4#64) .full (bs.drop 4)) =
    (ptsTo p .full (bs.take 3) ∗
     ptsToU32 (p + 3#64) .full (word32OfBytesLE (bs.getD 3 0#8 :: bs.drop 4) 0)) := by
  have h3 : (bs.take 3).length = 3 := by simp [h]
  have hd : (bs.drop 4).length = 3 := by simp [h]
  unfold ptsToU32
  rw [leBytes32_word32_exact (by simp [h3]), leBytes32_word32_exact (by simp [hd])]
  rw [ptsTo_merge_3_1 p h3 rfl, sepConj_assoc,
      show p + 4#64 = (p + 3#64) + 1#64 from (BitVec.add_assoc p 3#64 1#64).symm,
      ← ptsTo_merge_1_3 (p + 3#64) rfl hd]; rfl

private theorem leBytes32_3_4_join {bs : List (BitVec 8)} (h : bs.length = 7) :
    (leBytes32 (word32OfBytesLE (bs.take 3 ++ [bs.getD 3 0#8]) 0)).take 3 ++
      leBytes32 (word32OfBytesLE (bs.getD 3 0#8 :: bs.drop 4) 0) = bs := by
  have h3 : (bs.take 3).length = 3 := by simp [h]
  have hd : (bs.drop 4).length = 3 := by simp [h]
  rw [leBytes32_word32_exact (by simp [h3]), leBytes32_word32_exact (by simp [hd]),
      List.take_append_of_le_length (Nat.le_of_eq h3.symm), List.take_of_length_le (Nat.le_of_eq h3)]
  have hstep : bs.drop 3 = bs.getD 3 0#8 :: bs.drop 4 := by
    have hl : 0 < (bs.drop 3).length := by simp [h]
    rcases hr : bs.drop 3 with _ | ⟨a, rest⟩
    · simp [hr] at hl
    · have ha : bs.getD 3 0#8 = a := by
        have := congrArg (fun l => l.getD 0 0#8) hr
        simpa [List.getD, List.getElem?_drop] using this
      have hrest : bs.drop 4 = rest := by
        have := congrArg (List.drop 1) hr
        simpa [List.drop_drop] using this
      rw [ha, hrest]
  rw [← hstep, List.take_append_drop]

private theorem ptsTo_split16_8_1_7 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 16) :
    ptsTo p .full bs =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU8 (p + 8#64) .full (bs.getD 8 0#8) ∗
       ptsTo (p + 9#64) .full (bs.drop 9)) := by
  have l8 : (bs.take 8).length = 8 := by simp [h]
  have h1 : (bs.drop 8).take 1 = [bs.getD 8 0#8] := by
    have hl : 0 < (bs.drop 8).length := by simp [h]
    rcases hd : bs.drop 8 with _ | ⟨a, _⟩
    · simp [hd] at hl
    · have ha : bs.getD 8 0#8 = a := by
        have := congrArg (fun l => l.getD 0 0#8) hd
        simpa [List.getD, List.getElem?_drop] using this
      rw [ha]; rfl
  have hcat : bs = bs.take 8 ++ ([bs.getD 8 0#8] ++ bs.drop 9) := by
    change bs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 8, take_drop_step 8 1]
    unfold readSlice; rw [h1]; rfl
  have ew : word64OfBytesLE bs 0 = word64OfBytesLE (bs.take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  unfold ptsToU64 ptsToU8
  rw [ew, leBytes64_word64_exact l8]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (bs1 := bs.take 8) (by simp [h]), l8,
      ptsTo_append (bs1 := [bs.getD 8 0#8]) (by simp [h]), List.length_singleton,
      show (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 1 = p + 9#64 from BitVec.add_assoc p 8#64 1#64]

private theorem ptsTo_split32_pk (p : BitVec 64) {pkBs : List (BitVec 8)} (h : pkBs.length = 32) :
    ptsTo p .full pkBs =
      (ptsToU32 p .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
       ptsToU8 (p + 6#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
       ptsToU8 (p + 31#64) .full ((readSlice pkBs 31 1).getD 0 0#8)) := by
  have l04 : (readSlice pkBs 0 4).length = 4 := readSlice_length (by omega)
  have l42 : (readSlice pkBs 4 2).length = 2 := readSlice_length (by omega)
  have l61 : (readSlice pkBs 6 1).length = 1 := readSlice_length (by omega)
  have l78 : (readSlice pkBs 7 8).length = 8 := readSlice_length (by omega)
  have l15 : (readSlice pkBs 15 8).length = 8 := readSlice_length (by omega)
  have l23 : (readSlice pkBs 23 8).length = 8 := readSlice_length (by omega)
  have l31 : (readSlice pkBs 31 1).length = 1 := readSlice_length (by omega)
  have e04 : leBytes32 (word32OfBytesLE (readSlice pkBs 0 4) 0) = readSlice pkBs 0 4 := leBytes32_word32_exact l04
  have e42 : leBytes16 (word16OfBytesLE (readSlice pkBs 4 2) 0) = readSlice pkBs 4 2 := by
    rw [AtomSep.Pure.leBytes16_word16OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  have e61 : [(readSlice pkBs 6 1).getD 0 0#8] = readSlice pkBs 6 1 := by
    rcases hr : readSlice pkBs 6 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have e78 : leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0) = readSlice pkBs 7 8 := leBytes64_word64_exact l78
  have e15 : leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0) = readSlice pkBs 15 8 := leBytes64_word64_exact l15
  have e23 : leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0) = readSlice pkBs 23 8 := leBytes64_word64_exact l23
  have e31 : [(readSlice pkBs 31 1).getD 0 0#8] = readSlice pkBs 31 1 := by
    rcases hr : readSlice pkBs 31 1 with _ | ⟨_, _ | _⟩ <;> simp_all
  have hcat : pkBs = readSlice pkBs 0 4 ++ (readSlice pkBs 4 2 ++ (readSlice pkBs 6 1 ++
      (readSlice pkBs 7 8 ++ (readSlice pkBs 15 8 ++ (readSlice pkBs 23 8 ++ readSlice pkBs 31 1))))) := by
    change pkBs.drop 0 = _
    conv_lhs => rw [take_drop_step 0 4, take_drop_step 4 2, take_drop_step 6 1, take_drop_step 7 8,
      take_drop_step 15 8, take_drop_step 23 8, take_drop_step 31 1, List.drop_eq_nil_of_le (by omega : pkBs.length ≤ 32)]
    simp only [List.append_nil]
  unfold ptsToU32 ptsToU16 ptsToU8 ptsToU64
  rw [e04, e42, e61, e78, e15, e23, e31]
  conv_lhs => rw [hcat]
  rw [ptsTo_append (bs1 := readSlice pkBs 0 4) (by simp [l04, l42, l61, l78, l15, l23, l31]), l04,
      ptsTo_append (bs1 := readSlice pkBs 4 2) (by simp [l42, l61, l78, l15, l23, l31]), l42,
      show (p + BitVec.ofNat 64 4) + BitVec.ofNat 64 2 = p + 6#64 from BitVec.add_assoc p 4#64 2#64,
      ptsTo_append (bs1 := readSlice pkBs 6 1) (by simp [l61, l78, l15, l23, l31]), l61,
      show (p + 6#64) + BitVec.ofNat 64 1 = p + 7#64 from BitVec.add_assoc p 6#64 1#64,
      ptsTo_append (bs1 := readSlice pkBs 7 8) (by simp [l78, l15, l23, l31]), l78,
      show (p + 7#64) + BitVec.ofNat 64 8 = p + 15#64 from BitVec.add_assoc p 7#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 15 8) (by simp [l15, l23, l31]), l15,
      show (p + 15#64) + BitVec.ofNat 64 8 = p + 23#64 from BitVec.add_assoc p 15#64 8#64,
      ptsTo_append (bs1 := readSlice pkBs 23 8) (by simp [l23, l31]), l23,
      show (p + 23#64) + BitVec.ofNat 64 8 = p + 31#64 from BitVec.add_assoc p 23#64 8#64]

private theorem ptsTo_split48_b11 (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 48) :
    ptsTo p .full bs =
      (ptsToU32 p .full (word32OfBytesLE (readSlice (bs.take 32) 0 4) 0) ∗
       ptsToU16 (p + 4#64) .full (word16OfBytesLE (readSlice (bs.take 32) 4 2) 0) ∗
       ptsToU8 (p + 6#64) .full ((readSlice (bs.take 32) 6 1).getD 0 0#8) ∗
       ptsToU64 (p + 7#64) .full (word64OfBytesLE (readSlice (bs.take 32) 7 8) 0) ∗
       ptsToU64 (p + 15#64) .full (word64OfBytesLE (readSlice (bs.take 32) 15 8) 0) ∗
       ptsToU64 (p + 23#64) .full (word64OfBytesLE (readSlice (bs.take 32) 23 8) 0) ∗
       ptsToU8 (p + 31#64) .full ((readSlice (bs.take 32) 31 1).getD 0 0#8) ∗
       ptsTo (p + 32#64) .full (bs.drop 32)) := by
  have h32 : (bs.take 32).length = 32 := by simp [h]
  conv_lhs => rw [← List.take_append_drop 32 bs]
  rw [ptsTo_append (bs1 := bs.take 32) (bs2 := bs.drop 32) (by simp [h]), h32,
      ptsTo_split32_pk p h32]
  simp only [sepConj_assoc]

private theorem bsTail40_reassemble {bsTail : List (BitVec 8)} (ht : bsTail.length = 40) :
    leBytes64 (word64OfBytesLE bsTail 0) ++
    leBytes64 (word64OfBytesLE (bsTail.drop 8) 0) ++
    leBytes64 (word64OfBytesLE (bsTail.drop 16) 0) ++
    leBytes64 (word64OfBytesLE (bsTail.drop 24) 0) ++
    [(bsTail.drop 24).getD 8 0#8] ++ (bsTail.drop 24).drop 9 = bsTail := by
  have l0 : (bsTail.take 8).length = 8 := by simp [ht]
  have l8 : ((bsTail.drop 8).take 8).length = 8 := by simp [ht]
  have l16 : ((bsTail.drop 16).take 8).length = 8 := by simp [ht]
  have l24 : ((bsTail.drop 24).take 8).length = 8 := by simp [ht]
  have e0 : word64OfBytesLE bsTail 0 = word64OfBytesLE (bsTail.take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  have e8 : word64OfBytesLE (bsTail.drop 8) 0 = word64OfBytesLE ((bsTail.drop 8).take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  have e16 : word64OfBytesLE (bsTail.drop 16) 0 = word64OfBytesLE ((bsTail.drop 16).take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  have e24 : word64OfBytesLE (bsTail.drop 24) 0 = word64OfBytesLE ((bsTail.drop 24).take 8) 0 := by
    unfold word64OfBytesLE word32OfBytesLE; simp [List.getD]
  have h1 : ((bsTail.drop 24).drop 8).take 1 = [(bsTail.drop 24).getD 8 0#8] := by
    have hl : 0 < ((bsTail.drop 24).drop 8).length := by simp [ht]
    rcases hd : (bsTail.drop 24).drop 8 with _ | ⟨a, _⟩
    · simp [hd] at hl
    · have ha : (bsTail.drop 24).getD 8 0#8 = a := by
        have := congrArg (fun l => l.getD 0 0#8) hd
        simpa [List.getD, List.getElem?_drop] using this
      rw [ha]; rfl
  rw [e0, e8, e16, e24, leBytes64_word64_exact l0, leBytes64_word64_exact l8,
      leBytes64_word64_exact l16, leBytes64_word64_exact l24, ← h1]
  change _ = bsTail.drop 0
  conv_rhs => rw [take_drop_step 0 8, take_drop_step 8 8, take_drop_step 16 8, take_drop_step 24 8, take_drop_step 32 1]
  unfold readSlice; simp only [List.drop_drop, List.append_assoc]; rfl

private theorem boxSliceRegs_to_rustVec (block : BitVec 64 → Nat → SepProp) (hdrPtr ptr lenReg : BitVec 64)
    (bs : List (BitVec 8)) (hhdr : hdrPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hdrPtr .full (leBytes64 lenReg) ∗ ptsTo (hdrPtr + 8#64) .full (leBytes64 ptr) ∗
      ptsTo (hdrPtr + 16#64) .full (leBytes64 lenReg) ∗
      BoxSliceRegsOwn block ptr lenReg bs) ⊢ RustVecU8Own block hdrPtr .full bs := by
  unfold BoxSliceRegsOwn RustVecU8Own
  refine Entails.trans (by sep_perm : _ ⊢
    ⌜bs.length < 2 ^ 63 ∧ ptr ≠ 0#64 ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ lenReg = BitVec.ofNat 64 bs.length⌝ ∗
    ((if bs.length = 0 then emp else ptsTo ptr .full bs ∗ block ptr bs.length) ∗
     ptsTo hdrPtr .full (leBytes64 lenReg) ∗ ptsTo (hdrPtr + 8#64) .full (leBytes64 ptr) ∗
     ptsTo (hdrPtr + 16#64) .full (leBytes64 lenReg))) ?_
  refine pure_sepConj_elim_left fun ⟨hlt, hne, hbnd, hlen⟩ => ?_
  subst hlen
  refine Entails.trans ?_ (sepExists_intro _ bs.length)
  refine Entails.trans ?_ (sepExists_intro _ ptr)
  refine pure_sepConj_intro_left ⟨hhdr, Nat.le_refl _, hlt, hne, hbnd⟩ ?_
  unfold ptsToU64
  by_cases h0 : bs.length = 0
  · simp [h0]; sep_cancel
  · simp [h0, ptsToUninit_zero, emp_sepConj]; sep_cancel

private theorem bupd_reclaim_vec_buf (buf : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (hle : bs.length ≤ cap) (h63 : cap < 2 ^ 63) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
    |==> ptsToUninit buf cap := by
  have hbu : ptsTo buf .full bs ⊢ |==> ptsToUninit buf bs.length := @AtomSep.IPM.ptsTo_to_uninit SepProp _ buf bs
  refine Entails.trans (sepConj_mono_left _ hbu) ?_
  refine Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := buf) (m := bs.length) (n := cap - bs.length) (by omega),
      Nat.add_sub_of_le hle]
  exact Entails.rfl

private theorem bupd_reclaim_u64x4_pad16 (p : BitVec 64) (w0 w1 w2 w3 : BitVec 64)
    (pad16 : List (BitVec 8)) (hpad : pad16.length = 16) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsTo (p + 32#64) .full pad16) ⊢
    |==> ptsToUninit p 48 := by
  have h1 : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h2 : ptsToU64 (p + 8#64) .full w1 ⊢ |==> ptsToUninit (p + 8#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 8#64) w1
  have h3 : ptsToU64 (p + 16#64) .full w2 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) w2
  have h4 : ptsToU64 (p + 24#64) .full w3 ⊢ |==> ptsToUninit (p + 24#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 24#64) w3
  have h5 : ptsTo (p + 32#64) .full pad16 ⊢ |==> ptsToUninit (p + 32#64) 16 := by
    simpa [hpad] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 32#64) pad16)
  refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 (sepConj_bupd_pair h3 (sepConj_bupd_pair h4 h5)))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 16) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 8 = p + 32#64 from BitVec.add_assoc p 24#64 8#64] at e1
  have e2 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e2
  have e3 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)
  rw [← e1, ← e2, ← e3, ← e4]; exact Entails.rfl

private theorem bupd_reclaim_u64_tail40 (p : BitVec 64) (w0 : BitVec 64) (bsTail : List (BitVec 8))
    (ht : bsTail.length = 40) :
    (ptsToU64 p .full w0 ∗
      ptsToU64 (p + 8#64) .full (word64OfBytesLE bsTail 0) ∗
      ptsToU64 (p + 16#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
      ptsToU64 (p + 24#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
      ptsToU128 (p + 32#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
    |==> ptsToUninit p 48 := by
  have h40 := (StoresSessionPreKey2.ptsTo_split40 (p + 8#64) ht).symm
  rw [show (p + 8#64) + 8#64 = p + 16#64 from BitVec.add_assoc p 8#64 8#64,
      show (p + 8#64) + 16#64 = p + 24#64 from BitVec.add_assoc p 8#64 16#64,
      show (p + 8#64) + 24#64 = p + 32#64 from BitVec.add_assoc p 8#64 24#64] at h40
  rw [h40]
  have h8u : ptsToU64 p .full w0 ⊢ |==> ptsToUninit p 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ p w0
  have h40u : ptsTo (p + 8#64) .full bsTail ⊢ |==> ptsToUninit (p + 8#64) 40 := by
    simpa [ht] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 8#64) bsTail)
  refine Entails.trans (sepConj_bupd_pair h8u h40u) (AtomSep.bupd_mono ?_)
  rw [← ptsToUninit_add (addr := p) (m := 8) (n := 40) (by decide)]; exact Entails.rfl

private theorem bupd_reclaim_ab0_112_ok (p : BitVec 64)
    (uSpill7 : List (BitVec 8)) (huSp7 : uSpill7.length = 7) (uSpill_hi : BitVec 8)
    (u16 : BitVec 64) (u24 : BitVec 8) (u32 : BitVec 64) (u40 : BitVec 8)
    (u48 : BitVec 64) (u56 : BitVec 8) (u57 : List (BitVec 8)) (hu57 : u57.length = 7) :
    (ptsToUninit p 8 ∗
      ptsTo (p + 8#64) .full (uSpill7.take 3) ∗
      ptsToU32 (p + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
      ptsToU8 (p + 15#64) .full uSpill_hi ∗
      ptsToU64 (p + 16#64) .full u16 ∗ ptsToU8 (p + 24#64) .full u24 ∗ ptsToUninit (p + 25#64) 7 ∗
      ptsTo (p + 32#64) .full (leBytes64 u32) ∗ ptsTo (p + 40#64) .full [u40] ∗ ptsToUninit (p + 41#64) 7 ∗
      ptsToU64 (p + 48#64) .full u48 ∗ ptsToU8 (p + 56#64) .full u56 ∗ ptsTo (p + 57#64) .full u57 ∗
      ptsToUninit (p + 64#64) 48) ⊢ |==> ptsToUninit p 112 := by
  have hsp : (ptsTo (p + 8#64) .full (uSpill7.take 3) ∗
      ptsToU32 (p + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
      ptsToU8 (p + 15#64) .full uSpill_hi) ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    have h1 := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 8#64) (uSpill7.take 3)
    rw [show (uSpill7.take 3).length = 3 by simp [huSp7]] at h1
    have h2 : ptsToU32 (p + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ⊢ |==> ptsToUninit (p + 11#64) 4 :=
      @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (p + 11#64) _
    have h3 : ptsToU8 (p + 15#64) .full uSpill_hi ⊢ |==> ptsToUninit (p + 15#64) 1 :=
      @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 15#64) uSpill_hi
    refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
    change (ptsToUninit (p + 8#64) 3 ∗ ptsToUninit (p + 11#64) 4 ∗ ptsToUninit (p + 15#64) 1) ⊢ _
    have ea := ptsToUninit_add (addr := p + 11#64) (m := 4) (n := 1) (by decide)
    rw [show (p + 11#64) + BitVec.ofNat 64 4 = p + 15#64 from BitVec.add_assoc p 11#64 4#64] at ea
    have eb := ptsToUninit_add (addr := p + 8#64) (m := 3) (n := 5) (by decide)
    rw [show (p + 8#64) + BitVec.ofNat 64 3 = p + 11#64 from BitVec.add_assoc p 8#64 3#64] at eb
    rw [← ea, ← eb]; exact Entails.rfl
  have h16 : ptsToU64 (p + 16#64) .full u16 ⊢ |==> ptsToUninit (p + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 16#64) u16
  have h24 : ptsToU8 (p + 24#64) .full u24 ⊢ |==> ptsToUninit (p + 24#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 24#64) u24
  have h32 : ptsTo (p + 32#64) .full (leBytes64 u32) ⊢ |==> ptsToUninit (p + 32#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 32#64) u32
  have h40 : ptsTo (p + 40#64) .full [u40] ⊢ |==> ptsToUninit (p + 40#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 40#64) u40
  have h48 : ptsToU64 (p + 48#64) .full u48 ⊢ |==> ptsToUninit (p + 48#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (p + 48#64) u48
  have h56 : ptsToU8 (p + 56#64) .full u56 ⊢ |==> ptsToUninit (p + 56#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (p + 56#64) u56
  have h57 : ptsTo (p + 57#64) .full u57 ⊢ |==> ptsToUninit (p + 57#64) 7 := by
    simpa [hu57] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (p + 57#64) u57)
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToUninit p 8 ∗
    (ptsTo (p + 8#64) .full (uSpill7.take 3) ∗
      ptsToU32 (p + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
      ptsToU8 (p + 15#64) .full uSpill_hi) ∗
    ptsToU64 (p + 16#64) .full u16 ∗ ptsToU8 (p + 24#64) .full u24 ∗ ptsToUninit (p + 25#64) 7 ∗
    ptsTo (p + 32#64) .full (leBytes64 u32) ∗ ptsTo (p + 40#64) .full [u40] ∗ ptsToUninit (p + 41#64) 7 ∗
    ptsToU64 (p + 48#64) .full u48 ∗ ptsToU8 (p + 56#64) .full u56 ∗ ptsTo (p + 57#64) .full u57 ∗
    ptsToUninit (p + 64#64) 48) ?_
  refine Entails.trans (sepConj_bupd_pair (AtomSep.bupd_intro _) (sepConj_bupd_pair hsp
    (sepConj_bupd_pair h16 (sepConj_bupd_pair h24 (sepConj_bupd_pair (AtomSep.bupd_intro _)
    (sepConj_bupd_pair h32 (sepConj_bupd_pair h40 (sepConj_bupd_pair (AtomSep.bupd_intro _)
    (sepConj_bupd_pair h48 (sepConj_bupd_pair h56 (sepConj_bupd_pair h57 (AtomSep.bupd_intro _)))))))))))) (AtomSep.bupd_mono ?_)
  have e1 := ptsToUninit_add (addr := p + 57#64) (m := 7) (n := 48) (by decide)
  rw [show (p + 57#64) + BitVec.ofNat 64 7 = p + 64#64 from BitVec.add_assoc p 57#64 7#64] at e1
  have e2 := ptsToUninit_add (addr := p + 56#64) (m := 1) (n := 55) (by decide)
  rw [show (p + 56#64) + BitVec.ofNat 64 1 = p + 57#64 from BitVec.add_assoc p 56#64 1#64] at e2
  have e3 := ptsToUninit_add (addr := p + 48#64) (m := 8) (n := 56) (by decide)
  rw [show (p + 48#64) + BitVec.ofNat 64 8 = p + 56#64 from BitVec.add_assoc p 48#64 8#64] at e3
  have e4 := ptsToUninit_add (addr := p + 41#64) (m := 7) (n := 64) (by decide)
  rw [show (p + 41#64) + BitVec.ofNat 64 7 = p + 48#64 from BitVec.add_assoc p 41#64 7#64] at e4
  have e5 := ptsToUninit_add (addr := p + 40#64) (m := 1) (n := 71) (by decide)
  rw [show (p + 40#64) + BitVec.ofNat 64 1 = p + 41#64 from BitVec.add_assoc p 40#64 1#64] at e5
  have e6 := ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 72) (by decide)
  rw [show (p + 32#64) + BitVec.ofNat 64 8 = p + 40#64 from BitVec.add_assoc p 32#64 8#64] at e6
  have e7 := ptsToUninit_add (addr := p + 25#64) (m := 7) (n := 80) (by decide)
  rw [show (p + 25#64) + BitVec.ofNat 64 7 = p + 32#64 from BitVec.add_assoc p 25#64 7#64] at e7
  have e8 := ptsToUninit_add (addr := p + 24#64) (m := 1) (n := 87) (by decide)
  rw [show (p + 24#64) + BitVec.ofNat 64 1 = p + 25#64 from BitVec.add_assoc p 24#64 1#64] at e8
  have e9 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 88) (by decide)
  rw [show (p + 16#64) + BitVec.ofNat 64 8 = p + 24#64 from BitVec.add_assoc p 16#64 8#64] at e9
  have e10 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 96) (by decide)
  rw [show (p + 8#64) + BitVec.ofNat 64 8 = p + 16#64 from BitVec.add_assoc p 8#64 8#64] at e10
  have e11 := ptsToUninit_add (addr := p) (m := 8) (n := 104) (by decide)
  rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11]; exact Entails.rfl

/-! ## 2. V5 CFG Block Helpers (`B18`, `B13`, `B17`, `B9`) -/

private def saveIdPollSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr Generated.Cli.rNvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB4_3Dir3getAtom.id
  | 1 => pl.symAddr "_RNvMNtCsaH01afIOROt_18libsignal_protocol12identity_keyNtB2_11IdentityKey6decode"
  | 2 => pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
  | 3 => pl.symAddr "_RNvXs6_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKeyNtNtCs2kXltWtc1W_4core3cmp9PartialEq2eq"
  | 4 => pl.symAddr "_RNvMs3_NtCsam87zzszM7h_14libsignal_core5curveNtB5_9PublicKey9serialize"
  | 5 => pl.atomAddr { unit := "libsignal_cli", idx := 94 }
  | 6 => pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const28panic_const_async_fn_resumed"
  | 7 => pl.atomAddr Generated.Cli.rINvMs_NtCs1I412x8Eqqt_13libsignal_cli6storesNtB5_3Dir3putReEB7Atom.id
  | 10 => pl.atomAddr saveIdentityPollAtom.id
  | _ => 0#64

private def saveIdPollStackOf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SymId → Nat
  | 0 => 8608 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 1 => 96
  | 2 => m.freeStackNeed
  | 3 => 80
  | 4 => 32 + m.mallocStackNeed
  | 7 => 224 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | 10 => 8816 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  | _ => 0

private theorem saveId_b18_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 : BitVec 64) (b : Bool) (w8hi w16 w24 w8lo : BitVec 64)
    (u16 : BitVec 64) (u24 : BitVec 8) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (Fab0Rest Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hwlo : BitVec.truncate 8 (BitVec.truncate 32 w8lo) = (if b then 1#8 else 0#8))
    (hRecl : (ptsTo (ab 0 + 8#64) .full (uSpill7.take 3) ∗
        ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
        ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
        ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ Fab0Rest) ⊢
        |==> ptsToUninit (ab 0) 112)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some b) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ Fab0Rest ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 18
      [Val.int .w64 w8hi, Val.int .w64 x0, Val.int .w64 x8, Val.int .w64 w16,
       Val.int .w64 w24, Val.int .w64 resultOkNeg2Word, Val.int .w64 w8lo] := by
  have hsp1 := ptsTo_split7_overlap_1 (ab 0 + 8#64) huSp7
  rw [show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64] at hsp1
  have hsp2 := ptsTo_split7_overlap_2 (ab 0 + 8#64) huSp7
  rw [show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64,
      show (ab 0 + 8#64) + 3#64 = ab 0 + 11#64 from BitVec.add_assoc (ab 0) 8#64 3#64] at hsp2
  rw [hsp1]
  prog_steps_block
  sep_rw [Entails.of_eq hsp2]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hsret_merge : ∀ w : BitVec 32,
      (ptsTo (x8 + 41#64) .full (leBytes32 w) ∗ ptsTo (x8 + 45#64) .full uSret3) =
      (ptsTo (x8 + 41#64) .full ((leBytes32 w).take 3) ∗
       ptsToU32 (x8 + 44#64) .full (word32OfBytesLE ([(leBytes32 w).getD 3 0#8] ++ uSret3) 0)) := by
    intro w; unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSret3]), ptsTo_split4_3_1 (x8 + 41#64) w, sepConj_assoc,
        show (x8 + 41#64) + 3#64 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64,
        show x8 + 45#64 = (x8 + 44#64) + 1#64 from (BitVec.add_assoc x8 44#64 1#64).symm,
        ptsTo_merge_1_3 (x8 + 44#64) rfl huSret3]
  sep_rw [Entails.of_eq (hsret_merge (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0))]
  prog_steps_block
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
  simp only [↓reduceDIte]
  rw [leBytes64_insertBits32]
  have hpr := pack_bool_ok m.Block x8 b hsret hwlo (by simp [leBytes32]) rfl
    (w8hi := BitVec.truncate 32 w8hi) (w16 := w16) (w24 := w24) (w32 := u16) (b40 := u24)
    (bs41 := (leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3)
    (bs44 := leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))
  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_right _ hPost))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo (ab 0 + 8#64) .full (uSpill7.take 3) ∗
      ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0) ∗
      ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ Fab0Rest) ∗
    ((ptsTo x8 .full (leBytes64 resultOkNeg2Word) ∗
      ptsTo (x8 + 8#64) .full (leBytes32 (BitVec.truncate 32 w8lo) ++ leBytes32 (BitVec.truncate 32 w8hi)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 w16) ∗ ptsTo (x8 + 24#64) .full (leBytes64 w24) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 u16) ∗ ptsTo (x8 + 40#64) .full [u24] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (uSpill7.take 3 ++ [uSpill7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (uSpill7.getD 3 0#8 :: uSpill7.drop 4) 0))) ∗
      ptsTo (x0 + 24#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ hRecl) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpr)) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd
    (show ptsToUninit (ab 0) 112 ⊢ ptsToUninit (ab 0) 112 ∗ emp by sep_cancel)))
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem saveId_b13_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 w0 w_b : BitVec 64) (bsTail : List (BitVec 8)) (Hspe : SepProp)
    (u16 : BitVec 64) (u24 : BitVec 8) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (F64_48 Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (htail : bsTail.length = 40) (hwb : BitVec.truncate 8 w_b = BitVec.truncate 8 (word64OfBytesLE bsTail 0))
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)
    (hF64_48 : F64_48 ⊢ |==> ptsToUninit (ab 0 + 64#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsTo (ab 0 + 48#64) .full (bsTail.drop 24) ∗ F64_48 ∗
      Hspe ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 13
      [Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 (word64OfBytesLE (bsTail.drop 8) 0),
       Val.int .w64 (word64OfBytesLE (bsTail.drop 16) 0),
       Val.int .w64 w0, Val.int .w64 w_b,
       Val.int .w64 (word64OfBytesLE bsTail 0 >>> 8)] := by
  have h16_len : (bsTail.drop 24).length = 16 := by simp [htail]
  set bs7 := (bsTail.drop 24).drop 9 with hbs7_def
  have h7_len : bs7.length = 7 := by simp [bs7, htail]
  rw [ptsTo_split16_8_1_7 (ab 0 + 48#64) h16_len,
      show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
      show (ab 0 + 48#64) + 9#64 = ab 0 + 57#64 from BitVec.add_assoc (ab 0) 48#64 9#64,
      ptsTo_split7_overlap_1 (ab 0 + 57#64) h7_len,
      show (ab 0 + 57#64) + 4#64 = ab 0 + 61#64 from BitVec.add_assoc (ab 0) 57#64 4#64]
  have h57_2 := ptsTo_split7_overlap_2 (ab 0 + 57#64) h7_len
  rw [show (ab 0 + 57#64) + 4#64 = ab 0 + 61#64 from BitVec.add_assoc (ab 0) 57#64 4#64,
      show (ab 0 + 57#64) + 3#64 = ab 0 + 60#64 from BitVec.add_assoc (ab 0) 57#64 3#64] at h57_2
  have hsp_init := ptsTo_split7_overlap_1 (ab 0 + 8#64) huSp7
  rw [show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64] at hsp_init
  rw [hsp_init]
  prog_steps_block
  sep_rw [Entails.of_eq h57_2]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  have hsp_mid : (ptsTo (ab 0 + 8#64) .full (leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)) ∗
      ptsTo (ab 0 + 12#64) .full (uSpill7.drop 4)) =
      (ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
       ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE ([bs7.getD 3 0#8] ++ uSpill7.drop 4) 0)) := by
    unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [h7_len]), leBytes32_word32_exact (by simp [huSp7]),
        ptsTo_merge_3_1 (ab 0 + 8#64) (by simp [h7_len]) rfl, sepConj_assoc,
        show (ab 0 + 8#64) + 3#64 = ab 0 + 11#64 from BitVec.add_assoc (ab 0) 8#64 3#64,
        show ab 0 + 12#64 = (ab 0 + 11#64) + 1#64 from (BitVec.add_assoc (ab 0) 11#64 1#64).symm,
        ptsTo_merge_1_3 (ab 0 + 11#64) rfl (by simp [huSp7])]
  sep_rw [Entails.of_eq hsp_mid]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hsp_b18_1 : (ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
      ptsTo (ab 0 + 11#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) =
      (ptsToU32 (ab 0 + 8#64) .full (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0) ∗
       ptsTo (ab 0 + 12#64) .full (bs7.drop 4)) := by
    have h := (ptsTo_split7_overlap_2 (ab 0 + 8#64) h7_len).symm
    rw [show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64,
        show (ab 0 + 8#64) + 3#64 = ab 0 + 11#64 from BitVec.add_assoc (ab 0) 8#64 3#64] at h
    exact h
  have hsp_b18_2 := ptsTo_split7_overlap_2 (ab 0 + 8#64) h7_len
  rw [show (ab 0 + 8#64) + 4#64 = ab 0 + 12#64 from BitVec.add_assoc (ab 0) 8#64 4#64,
      show (ab 0 + 8#64) + 3#64 = ab 0 + 11#64 from BitVec.add_assoc (ab 0) 8#64 3#64] at hsp_b18_2
  sep_rw [Entails.of_eq hsp_b18_1]
  prog_steps_block
  sep_rw [Entails.of_eq hsp_b18_2]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt, Val.as64]
  simp only [↓reduceDIte]
  have hsret_merge : ∀ w : BitVec 32,
      (ptsTo (x8 + 41#64) .full (leBytes32 w) ∗ ptsTo (x8 + 45#64) .full uSret3) =
      (ptsTo (x8 + 41#64) .full ((leBytes32 w).take 3) ∗
       ptsToU32 (x8 + 44#64) .full (word32OfBytesLE ([(leBytes32 w).getD 3 0#8] ++ uSret3) 0)) := by
    intro w; unfold ptsToU32
    rw [leBytes32_word32_exact (by simp [huSret3]), ptsTo_split4_3_1 (x8 + 41#64) w, sepConj_assoc,
        show (x8 + 41#64) + 3#64 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64,
        show x8 + 45#64 = (x8 + 44#64) + 1#64 from (BitVec.add_assoc x8 44#64 1#64).symm,
        ptsTo_merge_1_3 (x8 + 44#64) rfl huSret3]
  sep_rw [Entails.of_eq (hsret_merge (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0))]
  prog_steps_block
  dsimp only [matchGprList, Val.encodeLE, Val.asInt, Val.as64, midAllocaRes]
  simp only [↓reduceDIte]
  rw [leBytes64_insertBits32, bfi32_lsr24_reconstruct w_b (word64OfBytesLE bsTail 0) hwb]
  have h7_bs7 : (ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) ⊢
      ptsTo (x8 + 41#64) .full bs7 := by
    conv_rhs => rw [← leBytes32_3_4_join h7_len]
    rw [ptsTo_append (by simp), show ((leBytes32 _).take 3).length = 3 by simp [leBytes32],
        show (x8 + 41#64) + BitVec.ofNat 64 3 = x8 + 44#64 from BitVec.add_assoc x8 41#64 3#64]
    exact Entails.rfl
  have h40_x8 : (ptsTo (x8 + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0))) ⊢
      ptsTo (x8 + 8#64) .full bsTail := by
    sep_rw [h7_bs7]
    conv_rhs => rw [← bsTail40_reassemble htail]
    simp only [List.append_assoc]
    rw [ptsTo_append (addr := x8 + 8#64) (bs1 := leBytes64 (word64OfBytesLE bsTail 0)) (by simp [htail]),
        show (leBytes64 _).length = 8 from rfl,
        show (x8 + 8#64) + BitVec.ofNat 64 8 = x8 + 16#64 from BitVec.add_assoc x8 8#64 8#64,
        ptsTo_append (addr := x8 + 16#64) (bs1 := leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) (by simp [htail]),
        show (leBytes64 _).length = 8 from rfl,
        show (x8 + 16#64) + BitVec.ofNat 64 8 = x8 + 24#64 from BitVec.add_assoc x8 16#64 8#64,
        ptsTo_append (addr := x8 + 24#64) (bs1 := leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) (by simp [htail]),
        show (leBytes64 _).length = 8 from rfl,
        show (x8 + 24#64) + BitVec.ofNat 64 8 = x8 + 32#64 from BitVec.add_assoc x8 24#64 8#64,
        ptsTo_append (addr := x8 + 32#64) (bs1 := leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) (by simp [htail]),
        show (leBytes64 _).length = 8 from rfl,
        show (x8 + 32#64) + BitVec.ofNat 64 8 = x8 + 40#64 from BitVec.add_assoc x8 32#64 8#64,
        ptsTo_append (addr := x8 + 40#64) (bs1 := [(bsTail.drop 24).getD 8 0#8]) (by simp [htail]),
        List.length_singleton,
        show (x8 + 40#64) + BitVec.ofNat 64 1 = x8 + 41#64 from BitVec.add_assoc x8 40#64 1#64]
    sep_cancel
  have hpr : (ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗ Hspe) ⊢
      PollReadyBoolResultOwn m.Block x8 none := by
    unfold PollReadyBoolResultOwn; dsimp only
    sep_rw [h40_x8]
    refine Entails.trans ?_ (hrec_spe x8 hsret)
    unfold ptsToU64; sep_cancel
  have hab0_rec : (ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU8 (ab 0 + 56#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
      ptsTo (ab 0 + 57#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 60#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      F64_48) ⊢ |==> ptsToUninit (ab 0) 112 := by
    have h57u : (ptsTo (ab 0 + 57#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 60#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ⊢
        |==> ptsToUninit (ab 0 + 57#64) 7 := by
      have ha := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 57#64) (bs7.take 3)
      rw [show (bs7.take 3).length = 3 by simp [h7_len]] at ha
      have hb : ptsToU32 (ab 0 + 60#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ⊢ |==> ptsToUninit (ab 0 + 60#64) 4 :=
        @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (ab 0 + 60#64) _
      refine Entails.trans (sepConj_bupd_pair ha hb) (AtomSep.bupd_mono ?_)
      change (ptsToUninit (ab 0 + 57#64) 3 ∗ ptsToUninit (ab 0 + 60#64) 4) ⊢ _
      have e := ptsToUninit_add (addr := ab 0 + 57#64) (m := 3) (n := 4) (by decide)
      rw [show (ab 0 + 57#64) + BitVec.ofNat 64 3 = ab 0 + 60#64 from BitVec.add_assoc (ab 0) 57#64 3#64] at e
      rw [← e]; exact Entails.rfl
    have hlow := bupd_reclaim_ab0_112_ok (ab 0) bs7 h7_len uSpill_hi
      (word64OfBytesLE (bsTail.drop 24) 0) ((bsTail.drop 24).getD 8 0#8)
      (word64OfBytesLE (bsTail.drop 24) 0) ((bsTail.drop 24).getD 8 0#8)
      (word64OfBytesLE (bsTail.drop 24) 0) ((bsTail.drop 24).getD 8 0#8)
      bs7 h7_len
    have hsp_rec : (ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
        ptsToU8 (ab 0 + 15#64) .full uSpill_hi) ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
      have h1 := @AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 8#64) (bs7.take 3)
      rw [show (bs7.take 3).length = 3 by simp [h7_len]] at h1
      have h2 : ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ⊢ |==> ptsToUninit (ab 0 + 11#64) 4 :=
        @AtomSep.IPM.ptsToU32_to_uninit SepProp _ (ab 0 + 11#64) _
      have h3 : ptsToU8 (ab 0 + 15#64) .full uSpill_hi ⊢ |==> ptsToUninit (ab 0 + 15#64) 1 :=
        @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 15#64) uSpill_hi
      refine Entails.trans (sepConj_bupd_pair h1 (sepConj_bupd_pair h2 h3)) (AtomSep.bupd_mono ?_)
      change (ptsToUninit (ab 0 + 8#64) 3 ∗ ptsToUninit (ab 0 + 11#64) 4 ∗ ptsToUninit (ab 0 + 15#64) 1) ⊢ _
      have ea := ptsToUninit_add (addr := ab 0 + 11#64) (m := 4) (n := 1) (by decide)
      rw [show (ab 0 + 11#64) + BitVec.ofNat 64 4 = ab 0 + 15#64 from BitVec.add_assoc (ab 0) 11#64 4#64] at ea
      have eb := ptsToUninit_add (addr := ab 0 + 8#64) (m := 3) (n := 5) (by decide)
      rw [show (ab 0 + 8#64) + BitVec.ofNat 64 3 = ab 0 + 11#64 from BitVec.add_assoc (ab 0) 8#64 3#64] at eb
      rw [← ea, ← eb]; exact Entails.rfl
    have _ := hlow
    have h16 : ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ⊢ |==> ptsToUninit (ab 0 + 16#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 16#64) _
    have h24 : ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ⊢ |==> ptsToUninit (ab 0 + 24#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 24#64) _
    have h32 : ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ⊢ |==> ptsToUninit (ab 0 + 32#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 32#64) _
    have h40 : ptsTo (ab 0 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ⊢ |==> ptsToUninit (ab 0 + 40#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 40#64) _
    have h48 : ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ⊢ |==> ptsToUninit (ab 0 + 48#64) 8 := @AtomSep.IPM.ptsToU64_to_uninit SepProp _ (ab 0 + 48#64) _
    have h56 : ptsToU8 (ab 0 + 56#64) .full ((bsTail.drop 24).getD 8 0#8) ⊢ |==> ptsToUninit (ab 0 + 56#64) 1 := @AtomSep.IPM.ptsToU8_to_uninit SepProp _ (ab 0 + 56#64) _
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit (ab 0) 8 ∗
      (ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
        ptsToU8 (ab 0 + 15#64) .full uSpill_hi) ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU8 (ab 0 + 56#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
      (ptsTo (ab 0 + 57#64) .full (bs7.take 3) ∗
        ptsToU32 (ab 0 + 60#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗
      F64_48) ?_
    refine Entails.trans (sepConj_bupd_pair (AtomSep.bupd_intro _) (sepConj_bupd_pair hsp_rec
      (sepConj_bupd_pair h16 (sepConj_bupd_pair h24 (sepConj_bupd_pair (AtomSep.bupd_intro _)
      (sepConj_bupd_pair h32 (sepConj_bupd_pair h40 (sepConj_bupd_pair (AtomSep.bupd_intro _)
      (sepConj_bupd_pair h48 (sepConj_bupd_pair h56 (sepConj_bupd_pair h57u hF64_48))))))))))) (AtomSep.bupd_mono ?_)
    have e1 := ptsToUninit_add (addr := ab 0 + 57#64) (m := 7) (n := 48) (by decide)
    rw [show (ab 0 + 57#64) + BitVec.ofNat 64 7 = ab 0 + 64#64 from BitVec.add_assoc (ab 0) 57#64 7#64] at e1
    have e2 := ptsToUninit_add (addr := ab 0 + 56#64) (m := 1) (n := 55) (by decide)
    rw [show (ab 0 + 56#64) + BitVec.ofNat 64 1 = ab 0 + 57#64 from BitVec.add_assoc (ab 0) 56#64 1#64] at e2
    have e3 := ptsToUninit_add (addr := ab 0 + 48#64) (m := 8) (n := 56) (by decide)
    rw [show (ab 0 + 48#64) + BitVec.ofNat 64 8 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64] at e3
    have e4 := ptsToUninit_add (addr := ab 0 + 41#64) (m := 7) (n := 64) (by decide)
    rw [show (ab 0 + 41#64) + BitVec.ofNat 64 7 = ab 0 + 48#64 from BitVec.add_assoc (ab 0) 41#64 7#64] at e4
    have e5 := ptsToUninit_add (addr := ab 0 + 40#64) (m := 1) (n := 71) (by decide)
    rw [show (ab 0 + 40#64) + BitVec.ofNat 64 1 = ab 0 + 41#64 from BitVec.add_assoc (ab 0) 40#64 1#64] at e5
    have e6 := ptsToUninit_add (addr := ab 0 + 32#64) (m := 8) (n := 72) (by decide)
    rw [show (ab 0 + 32#64) + BitVec.ofNat 64 8 = ab 0 + 40#64 from BitVec.add_assoc (ab 0) 32#64 8#64] at e6
    have e7 := ptsToUninit_add (addr := ab 0 + 25#64) (m := 7) (n := 80) (by decide)
    rw [show (ab 0 + 25#64) + BitVec.ofNat 64 7 = ab 0 + 32#64 from BitVec.add_assoc (ab 0) 25#64 7#64] at e7
    have e8 := ptsToUninit_add (addr := ab 0 + 24#64) (m := 1) (n := 87) (by decide)
    rw [show (ab 0 + 24#64) + BitVec.ofNat 64 1 = ab 0 + 25#64 from BitVec.add_assoc (ab 0) 24#64 1#64] at e8
    have e9 := ptsToUninit_add (addr := ab 0 + 16#64) (m := 8) (n := 88) (by decide)
    rw [show (ab 0 + 16#64) + BitVec.ofNat 64 8 = ab 0 + 24#64 from BitVec.add_assoc (ab 0) 16#64 8#64] at e9
    have e10 := ptsToUninit_add (addr := ab 0 + 8#64) (m := 8) (n := 96) (by decide)
    rw [show (ab 0 + 8#64) + BitVec.ofNat 64 8 = ab 0 + 16#64 from BitVec.add_assoc (ab 0) 8#64 8#64] at e10
    have e11 := ptsToUninit_add (addr := ab 0) (m := 8) (n := 104) (by decide)
    rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7, ← e8, ← e9, ← e10, ← e11]; exact Entails.rfl
  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_right _ hPost))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 11#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsTo (ab 0 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 24#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (ab 0 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (bsTail.drop 24) 0) ∗
      ptsToU8 (ab 0 + 56#64) .full ((bsTail.drop 24).getD 8 0#8) ∗
      ptsTo (ab 0 + 57#64) .full (bs7.take 3) ∗
      ptsToU32 (ab 0 + 60#64) .full (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0) ∗
      F64_48) ∗
    ((ptsTo x8 .full (leBytes64 w0) ∗
      ptsTo (x8 + 8#64) .full (leBytes64 (word64OfBytesLE bsTail 0)) ∗
      ptsTo (x8 + 16#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 8) 0)) ∗
      ptsTo (x8 + 24#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 16) 0)) ∗
      ptsTo (x8 + 32#64) .full (leBytes64 (word64OfBytesLE (bsTail.drop 24) 0)) ∗
      ptsTo (x8 + 40#64) .full [(bsTail.drop 24).getD 8 0#8] ∗
      ptsTo (x8 + 41#64) .full ((leBytes32 (word32OfBytesLE (bs7.take 3 ++ [bs7.getD 3 0#8]) 0)).take 3) ∗
      ptsTo (x8 + 44#64) .full (leBytes32 (word32OfBytesLE (bs7.getD 3 0#8 :: bs7.drop 4) 0)) ∗ Hspe) ∗
      ptsTo (x0 + 24#64) .full [1#8] ∗ Frest)) ?_
  refine Entails.trans (sepConj_mono_left _ hab0_rec) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hpr)) ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hab0_bnd
    (show ptsToUninit (ab 0) 112 ⊢ ptsToUninit (ab 0) 112 ∗ emp by sep_cancel)))
  sep_cancel

set_option maxHeartbeats 400000 in
private theorem saveId_b17_put {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 selfPtr addrPtr namePtr keyPtr : BitVec 64)
    (dqAddr dqKey : Dfrac) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (ik : IdentityKey) (b : Bool) (w8lo : BitVec 64)
    (p1 s1 : Nat)
    (serPre : Unit → List (BitVec 64) → SepProp)
    (serPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (putPre : Unit → List (BitVec 64) → SepProp)
    (putPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (hProg4 : prog.fns 4 = none) (hProg7 : prog.fns 7 = none)
    (hExtSer : ext.calls 4 5 (mkV4GprSpec 5 1 2 (serPre ()) (serPost ())))
    (hExtPut : ext.calls 7 1 (mkV4GprSpec 1 4 0 (putPre ()) (putPost ())))
    (hSerPre : serPre () [keyPtr] =
      (⌜keyPtr = keyPtr ∧ mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1⌝ ∗
        PublicKeyAt keyPtr dqKey ik.publicKey ∗ m.Heap p1 s1))
    (hSerPost : ∀ r0 r1, serPost () [keyPtr] [r0, r1] =
      (PublicKeyAt keyPtr dqKey ik.publicKey ∗
        BoxSliceRegsOwn m.Block r0 r1 ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPre : putPre () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] =
      (⌜selfPtr + 40#64 = selfPtr + 40#64 ∧ namePtr = namePtr ∧
          BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
          ab 0 + 64#64 = ab 0 + 64#64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          nameBytes.length ≤ MAX_MALLOC_REQ ∧ 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ ∧
          optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 ∧
          optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33⌝ ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo namePtr dqAddr nameBytes ∗
        RustVecU8Own m.Block (ab 0 + 64#64) .full ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPost : putPost () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] [] =
      (DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
          (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
        ptsTo namePtr dqAddr nameBytes ∗
        ptsToUninit (ab 0 + 64#64) 24 ∗
        m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
          (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))))
    (u16 : BitVec 64) (u24 : BitVec 8) (u32 : BitVec 64) (u40 : BitVec 8)
    (u48 : BitVec 64) (u56 : BitVec 8) (u57 : List (BitVec 8))
    (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8) (uSret3 : List (BitVec 8))
    (F64_48 Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hab64_24 : (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hnm_le : nameBytes.length ≤ MAX_MALLOC_REQ)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ)
    (hp_ser : mallocPhysCost 33 ≤ p1) (hs_ser : mallocSlotsCost 33 ≤ s1)
    (hp_put : optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33)
    (hs_put : optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33)
    (hu57 : u57.length = 7) (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hwlo : BitVec.truncate 8 (BitVec.truncate 32 w8lo) = (if b then 1#8 else 0#8))
    (hF64_48 : F64_48 ⊢ |==> ptsToUninit (ab 0 + 64#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some b) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
        (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
      m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
        (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
      Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 u32) ∗ ptsTo (ab 0 + 40#64) .full [u40] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full u48 ∗ ptsToU8 (ab 0 + 56#64) .full u56 ∗ ptsTo (ab 0 + 57#64) .full u57 ∗
      F64_48 ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 17
      [Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 selfPtr, Val.int .w64 w8lo] := by
  prog_steps_block
  let Fser : SepProp :=
    ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
    ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
    ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
    ptsToUninit (ab 0) 8 ∗
    ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
    ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
    ptsTo (ab 0 + 32#64) .full (leBytes64 u32) ∗ ptsTo (ab 0 + 40#64) .full [u40] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
    ptsToU64 (ab 0 + 48#64) .full u48 ∗ ptsToU8 (ab 0 + 56#64) .full u56 ∗ ptsTo (ab 0 + 57#64) .full u57 ∗
    ptsToUninit (ab 0 + 64#64) 48 ∗
    ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
    ptsToU8 (x0 + 24#64) .full 0#8 ∗
    ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
    ptsTo namePtr dqAddr nameBytes ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗ Frest
  refine wpProgOps_call_ext_gpr2_bupd (P := prog) (ext := ext) (nArgs := 1)
    (preFn := serPre ()) (postFn := serPost ()) (xs := [keyPtr]) (F := Fser)
    hProg4 hExtSer rfl rfl ?_ fun serPtr serLen => ?_
  · rw [hSerPre]; unfold IdentityKeyAt
    refine Entails.trans (by sep_perm : _ ⊢ F64_48 ∗ _) ?_
    refine Entails.trans (sepConj_mono_left _ hF64_48) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hp_ser, hs_ser⟩ Entails.rfl))
    dsimp only [Fser]; sep_cancel
  · rw [hSerPost]; dsimp only [Fser]
    have h48_sp : ptsToUninit (ab 0 + 64#64) 48 =
        (ptsToUninit (ab 0 + 64#64) 8 ∗ ptsToUninit (ab 0 + 72#64) 8 ∗
         ptsToUninit (ab 0 + 80#64) 8 ∗ ptsToUninit (ab 0 + 88#64) 24) := by
      have e1 := ptsToUninit_add (addr := ab 0 + 64#64) (m := 8) (n := 40) (by decide)
      rw [show (ab 0 + 64#64) + BitVec.ofNat 64 8 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64] at e1
      have e2 := ptsToUninit_add (addr := ab 0 + 72#64) (m := 8) (n := 32) (by decide)
      rw [show (ab 0 + 72#64) + BitVec.ofNat 64 8 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 72#64 8#64] at e2
      have e3 := ptsToUninit_add (addr := ab 0 + 80#64) (m := 8) (n := 24) (by decide)
      rw [show (ab 0 + 80#64) + BitVec.ofNat 64 8 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 80#64 8#64] at e3
      rw [e1, e2, e3]
    rw [h48_sp]
    prog_steps_block
    dsimp only [Val.encodeLE, Val.asInt]
    let Fput : SepProp :=
      ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsTo (ab 0 + 32#64) .full (leBytes64 u32) ∗ ptsTo (ab 0 + 40#64) .full [u40] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full u48 ∗ ptsToU8 (ab 0 + 56#64) .full u56 ∗ ptsTo (ab 0 + 57#64) .full u57 ∗
      ptsToUninit (ab 0 + 88#64) 24 ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      PublicKeyAt keyPtr dqKey ik.publicKey ∗ Frest
    refine wpProgOps_call_ext_gpr0 (P := prog) (ext := ext) (nArgs := 4)
      (preFn := putPre ()) (postFn := putPost ())
      (xs := [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64]) (F := Fput)
      hProg7 hExtPut rfl rfl ?_ ?_
    · rw [hPutPre]
      sep_rw [boxSliceRegs_to_rustVec m.Block (ab 0 + 64#64) serPtr serLen ik.publicKey.serialize hab64_24]
      refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
        ⟨rfl, rfl, rfl, rfl, hnm_bnd, hnm_le, hgrow, hp_put, hs_put⟩ Entails.rfl))
      dsimp only [Fput]; sep_cancel
    · rw [hPutPost]; dsimp only [Fput]
      have h48_re : (ptsToUninit (ab 0 + 64#64) 24 ∗ ptsToUninit (ab 0 + 88#64) 24) = ptsToUninit (ab 0 + 64#64) 48 := by
        have e := ptsToUninit_add (addr := ab 0 + 64#64) (m := 24) (n := 24) (by decide)
        rw [show (ab 0 + 64#64) + BitVec.ofNat 64 24 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 64#64 24#64] at e
        exact e.symm
      sep_rw [Entails.of_eq h48_re]
      prog_steps_block
      rename_i v1 hv1
      rcases v1 with ⟨_, g1⟩ | _ | _ <;> cases hv1
      have hrecl := bupd_reclaim_ab0_112_ok (ab 0) uSpill7 huSp7 uSpill_hi u16 u24 u32 u40 u48 u56 u57 hu57
      refine Entails.trans ?_ (saveId_b18_ok (m := m) prog ext ab x0 x8 b g1 namePtr (BitVec.ofNat 64 nameBytes.length) w8lo
        u16 u24 uSpill7 uSpill_hi uSret3
        (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
          ptsTo (ab 0 + 32#64) .full (leBytes64 u32) ∗ ptsTo (ab 0 + 40#64) .full [u40] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
          ptsToU64 (ab 0 + 48#64) .full u48 ∗ ptsToU8 (ab 0 + 56#64) .full u56 ∗ ptsTo (ab 0 + 57#64) .full u57 ∗
          ptsToUninit (ab 0 + 64#64) 48)
        (DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
            (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
          ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
          ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo namePtr dqAddr nameBytes ∗ PublicKeyAt keyPtr dqKey ik.publicKey ∗
          m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
            (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
          Frest)
        post hab0_bnd hsret huSp7 huSret3 hwlo (Entails.trans (by sep_perm) hrecl)
        (by unfold IdentityKeyAt at hPost; refine Entails.trans ?_ hPost; sep_cancel))
      sep_cancel

private theorem saveId_b9_none {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 selfPtr addrPtr namePtr keyPtr p3 p7 p8 : BitVec 64)
    (dqAddr dqKey : Dfrac) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (ik : IdentityKey) (p1 s1 : Nat)
    (serPre : Unit → List (BitVec 64) → SepProp)
    (serPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (putPre : Unit → List (BitVec 64) → SepProp)
    (putPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (hProg4 : prog.fns 4 = none) (hProg7 : prog.fns 7 = none)
    (hExtSer : ext.calls 4 5 (mkV4GprSpec 5 1 2 (serPre ()) (serPost ())))
    (hExtPut : ext.calls 7 1 (mkV4GprSpec 1 4 0 (putPre ()) (putPost ())))
    (hSerPre : serPre () [keyPtr] =
      (⌜keyPtr = keyPtr ∧ mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1⌝ ∗
        PublicKeyAt keyPtr dqKey ik.publicKey ∗ m.Heap p1 s1))
    (hSerPost : ∀ r0 r1, serPost () [keyPtr] [r0, r1] =
      (PublicKeyAt keyPtr dqKey ik.publicKey ∗
        BoxSliceRegsOwn m.Block r0 r1 ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPre : putPre () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] =
      (⌜selfPtr + 40#64 = selfPtr + 40#64 ∧ namePtr = namePtr ∧
          BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
          ab 0 + 64#64 = ab 0 + 64#64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          nameBytes.length ≤ MAX_MALLOC_REQ ∧ 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ ∧
          optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 ∧
          optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33⌝ ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo namePtr dqAddr nameBytes ∗
        RustVecU8Own m.Block (ab 0 + 64#64) .full ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPost : putPost () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] [] =
      (DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
          (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
        ptsTo namePtr dqAddr nameBytes ∗
        ptsToUninit (ab 0 + 64#64) 24 ∗
        m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
          (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))))
    (u16 : BitVec 64) (u24 : BitVec 8) (u48_16 : List (BitVec 8))
    (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8) (uSret3 : List (BitVec 8))
    (F64_48 Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hab64_24 : (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hnm_le : nameBytes.length ≤ MAX_MALLOC_REQ)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ)
    (hp_ser : mallocPhysCost 33 ≤ p1) (hs_ser : mallocSlotsCost 33 ≤ s1)
    (hp_put : optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33)
    (hs_put : optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33)
    (hu48_16 : u48_16.length = 16) (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hF64_48 : F64_48 ⊢ |==> ptsToUninit (ab 0 + 64#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some false) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
        (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
      m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
        (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
      Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsTo (ab 0 + 48#64) .full u48_16 ∗ F64_48 ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 p3, Val.int .w64 resultOkNeg2Word, Val.int .w64 selfPtr,
       Val.int .w64 0#64, Val.int .w64 p7, Val.int .w64 p8] := by
  rw [ptsTo_split16_8_1_7 (ab 0 + 48#64) hu48_16,
      show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
      show (ab 0 + 48#64) + 9#64 = ab 0 + 57#64 from BitVec.add_assoc (ab 0) 48#64 9#64]
  dsimp only [resultOkNeg2Word]
  prog_steps_block
  simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte]
  refine Entails.trans ?_ (saveId_b17_put (m := m) prog ext ab x0 x8 selfPtr addrPtr namePtr keyPtr
    dqAddr dqKey chPeers nameBytes ik false 0#64 p1 s1 serPre serPost putPre putPost
    hProg4 hProg7 hExtSer hExtPut hSerPre hSerPost hPutPre hPutPost
    u16 u24 (word64OfBytesLE u48_16 0) (u48_16.getD 8 0#8)
    (word64OfBytesLE u48_16 0) (u48_16.getD 8 0#8) (u48_16.drop 9)
    uSpill7 uSpill_hi uSret3 F64_48 Frest post
    hab0_bnd hab64_24 hsret hnm_bnd hnm_le hgrow hp_ser hs_ser hp_put hs_put
    (by simp [hu48_16]) huSp7 huSret3 rfl hF64_48 hPost)
  sep_cancel

private theorem saveId_b9_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 selfPtr w0 w_b : BitVec 64) (bsTail : List (BitVec 8)) (Hspe : SepProp)
    (u16 : BitVec 64) (u24 : BitVec 8) (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8)
    (uSret3 : List (BitVec 8)) (F64_48 Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hw0_ne : w0 ≠ resultOkNeg2Word)
    (htail : bsTail.length = 40) (hwb : BitVec.truncate 8 w_b = BitVec.truncate 8 (word64OfBytesLE bsTail 0))
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hrec_spe : ∀ dst : BitVec 64, dst.toNat + 48 ≤ 2 ^ 64 →
      ptsToU64 dst .full w0 ∗ ptsTo (dst + 8#64) .full bsTail ∗ Hspe ⊢ SignalProtocolErrorAnyOwn m.Block dst .full)
    (hF64_48 : F64_48 ⊢ |==> ptsToUninit (ab 0 + 64#64) 48)
    (hPost : (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗ Frest) ⊢ post) :
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsTo (ab 0 + 48#64) .full (bsTail.drop 24) ∗ F64_48 ∗
      Hspe ∗ ptsToU8 (x0 + 24#64) .full 0#8 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 (word64OfBytesLE (bsTail.drop 16) 0),
       Val.int .w64 w0, Val.int .w64 selfPtr, Val.int .w64 w_b,
       Val.int .w64 (word64OfBytesLE bsTail 0 >>> 8),
       Val.int .w64 (word64OfBytesLE (bsTail.drop 8) 0)] := by
  prog_steps_block
  have hw0_br : (w0 + 2#64 != 0#64) = true := by
    by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
  rw [hw0_br]; simp only [↓reduceIte]
  prog_steps_block
  exact Entails.trans (by sep_perm) (saveId_b13_err (m := m) prog ext ab x0 x8 w0 w_b bsTail Hspe
    u16 u24 uSpill7 uSpill_hi uSret3 F64_48 Frest post
    hab0_bnd hsret htail hwb huSp7 huSret3 hrec_spe hF64_48 hPost)

set_option maxHeartbeats 400000 in
private theorem saveId_b9_some {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl}
    (prog : MidProg) (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (x0 x8 selfPtr addrPtr namePtr keyPtr : BitVec 64)
    (dqAddr dqKey : Dfrac) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (known ik : IdentityKey) (p1 s1 : Nat)
    (eqPre : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → SepProp)
    (eqPost : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → List (BitVec 64) → SepProp)
    (serPre : Unit → List (BitVec 64) → SepProp)
    (serPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (putPre : Unit → List (BitVec 64) → SepProp)
    (putPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp)
    (hProg3 : prog.fns 3 = none) (hProg4 : prog.fns 4 = none) (hProg7 : prog.fns 7 = none)
    (hExtEq : ext.calls 3 4 (mkV4GprSpec 4 2 1 (eqPre (ab 0 + 64#64, known.publicKey)) (eqPost (ab 0 + 64#64, known.publicKey))))
    (hExtSer : ext.calls 4 5 (mkV4GprSpec 5 1 2 (serPre ()) (serPost ())))
    (hExtPut : ext.calls 7 1 (mkV4GprSpec 1 4 0 (putPre ()) (putPost ())))
    (hEqPre : eqPre (ab 0 + 64#64, known.publicKey) [ab 0 + 64#64, keyPtr] =
      (⌜ab 0 + 64#64 = ab 0 + 64#64 ∧ keyPtr = keyPtr⌝ ∗ PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey))
    (hEqPost : ∀ r0, eqPost (ab 0 + 64#64, known.publicKey) [ab 0 + 64#64, keyPtr] [r0] =
      (⌜r0 = if known.publicKey == ik.publicKey then 1#64 else 0#64⌝ ∗ PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey))
    (hSerPre : serPre () [keyPtr] =
      (⌜keyPtr = keyPtr ∧ mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1⌝ ∗
        PublicKeyAt keyPtr dqKey ik.publicKey ∗ m.Heap p1 s1))
    (hSerPost : ∀ r0 r1, serPost () [keyPtr] [r0, r1] =
      (PublicKeyAt keyPtr dqKey ik.publicKey ∗
        BoxSliceRegsOwn m.Block r0 r1 ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPre : putPre () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] =
      (⌜selfPtr + 40#64 = selfPtr + 40#64 ∧ namePtr = namePtr ∧
          BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
          ab 0 + 64#64 = ab 0 + 64#64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          nameBytes.length ≤ MAX_MALLOC_REQ ∧ 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ ∧
          optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 ∧
          optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33⌝ ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo namePtr dqAddr nameBytes ∗
        RustVecU8Own m.Block (ab 0 + 64#64) .full ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)))
    (hPutPost : putPost () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] [] =
      (DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
          (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
        ptsTo namePtr dqAddr nameBytes ∗
        ptsToUninit (ab 0 + 64#64) 24 ∗
        m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
          (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))))
    (u16 : BitVec 64) (u24 : BitVec 8) (u57 : List (BitVec 8)) (old48 : List (BitVec 8))
    (uSpill7 : List (BitVec 8)) (uSpill_hi : BitVec 8) (uSret3 : List (BitVec 8))
    (Frest post : SepProp)
    (hab0_bnd : (ab 0).toNat + 112 ≤ 2 ^ 64) (hab64_32 : (ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64)
    (hsret : x8.toNat + 48 ≤ 2 ^ 64)
    (hnm_bnd : namePtr.toNat + nameBytes.length ≤ 2 ^ 64)
    (hnm_le : nameBytes.length ≤ MAX_MALLOC_REQ)
    (hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ)
    (hp_ser : mallocPhysCost 33 ≤ p1) (hs_ser : mallocSlotsCost 33 ≤ s1)
    (hp_put : optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33)
    (hs_put : optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33)
    (hu57 : u57.length = 7) (hold48 : old48.length = 48)
    (huSp7 : uSpill7.length = 7) (huSret3 : uSret3.length = 3)
    (hPost : (PollReadyBoolResultOwn m.Block x8 (some (known != ik)) ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
        (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
      m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
        (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
      Frest) ⊢ post) :
    let pkBs := known.publicKey.bytes.toList
    let w10 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice pkBs 0 4) 0)
    let w9 := BitVec.zeroExtend 32 (word16OfBytesLE (readSlice pkBs 4 2) 0)
    let w8 := BitVec.zeroExtend 32 ((readSlice pkBs 6 1).getD 0 0#8)
    let x26 := w10 ||| (BitVec.zeroExtend 64 (w9 ||| (w8 <<< 16)) <<< 32)
    (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
      ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
      ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
      ptsToUninit (ab 0) 8 ∗
      ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
      ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
      ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
      ptsToU8 (ab 0 + 56#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
      ptsTo (ab 0 + 57#64) .full u57 ∗
      ptsTo (ab 0 + 64#64) .full old48 ∗
      ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
      ptsToU8 (x0 + 24#64) .full 0#8 ∗
      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
      ptsTo namePtr dqAddr nameBytes ∗
      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
      IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Frest) ⊢
    wpBlockTerm (progArch arm64V4Arch .erased prog ext {} (fun o _ => onExit o)) .erased ext {}
      cliStoresSaveIdPoll_l2 ab
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun rets => |==> (midAllocaRes AtomSep.IPM.instIpmLogicAtomSep cliStoresSaveIdPoll_l2.allocas ab ∗
        matchGprList 0 rets fun _ => post))
      (fun o _ => onExit o) 9
      [Val.int .w64 (ab 0 + 112#64), Val.int .w64 x0, Val.int .w64 x8,
       Val.int .w64 (word64OfBytesLE (readSlice pkBs 15 8) 0),
       Val.int .w64 resultOkNeg2Word, Val.int .w64 selfPtr,
       Val.int .w64 1#64, Val.int .w64 x26,
       Val.int .w64 (word64OfBytesLE (readSlice pkBs 7 8) 0)] := by
  intro pkBs w10 w9 w8 x26
  have hpk_len : pkBs.length = 32 := by simp [pkBs]
  rw [ptsTo_split48_b11 (ab 0 + 64#64) hold48,
      show (ab 0 + 64#64) + 4#64 = ab 0 + 68#64 from BitVec.add_assoc (ab 0) 64#64 4#64,
      show (ab 0 + 64#64) + 6#64 = ab 0 + 70#64 from BitVec.add_assoc (ab 0) 64#64 6#64,
      show (ab 0 + 64#64) + 7#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 64#64 7#64,
      show (ab 0 + 64#64) + 15#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 64#64 15#64,
      show (ab 0 + 64#64) + 23#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 64#64 23#64,
      show (ab 0 + 64#64) + 31#64 = ab 0 + 95#64 from BitVec.add_assoc (ab 0) 64#64 31#64,
      show (ab 0 + 64#64) + 32#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64]
  dsimp only [resultOkNeg2Word]
  prog_steps_block
  simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte]
  prog_steps_block
  dsimp only [Val.encodeLE, Val.asInt]
  simp only [↓reduceDIte]
  have hpk_re : (ptsTo (ab 0 + 64#64) .full (leBytes32 (BitVec.truncate 32 x26)) ∗
      ptsTo (ab 0 + 68#64) .full (leBytes16 (BitVec.truncate 16 (x26 >>> 32))) ∗
      ptsTo (ab 0 + 70#64) .full [BitVec.truncate 8 (x26 >>> 48)] ∗
      ptsTo (ab 0 + 71#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 7 8) 0)) ∗
      ptsTo (ab 0 + 79#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 15 8) 0)) ∗
      ptsTo (ab 0 + 87#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
      ptsTo (ab 0 + 95#64) .full [(readSlice pkBs 31 1).getD 0 0#8]) ⊢
      PublicKeyAt (ab 0 + 64#64) .full known.publicKey := by
    rcases unpack_x26_bits (word32OfBytesLE (readSlice pkBs 0 4) 0)
      (word16OfBytesLE (readSlice pkBs 4 2) 0) ((readSlice pkBs 6 1).getD 0 0#8) with ⟨e0, e4, e6⟩
    dsimp only [x26, w10, w9, w8]
    rw [e0, e4, e6]
    unfold PublicKeyAt
    refine pure_sepConj_intro_left hab64_32 ?_
    change _ ⊢ ptsTo (ab 0 + 64#64) .full pkBs
    rw [ptsTo_split32_pk (ab 0 + 64#64) hpk_len,
        show (ab 0 + 64#64) + 4#64 = ab 0 + 68#64 from BitVec.add_assoc (ab 0) 64#64 4#64,
        show (ab 0 + 64#64) + 6#64 = ab 0 + 70#64 from BitVec.add_assoc (ab 0) 64#64 6#64,
        show (ab 0 + 64#64) + 7#64 = ab 0 + 71#64 from BitVec.add_assoc (ab 0) 64#64 7#64,
        show (ab 0 + 64#64) + 15#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 64#64 15#64,
        show (ab 0 + 64#64) + 23#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 64#64 23#64,
        show (ab 0 + 64#64) + 31#64 = ab 0 + 95#64 from BitVec.add_assoc (ab 0) 64#64 31#64]
    unfold ptsToU32 ptsToU16 ptsToU8 ptsToU64; sep_cancel
  let Feq : SepProp :=
    ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
    ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
    ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
    ptsToUninit (ab 0) 8 ∗
    ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
    ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
    ptsTo (ab 0 + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice pkBs 23 8) 0)) ∗
    ptsTo (ab 0 + 40#64) .full [(readSlice pkBs 31 1).getD 0 0#8] ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
    ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
    ptsToU8 (ab 0 + 56#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
    ptsTo (ab 0 + 57#64) .full u57 ∗ ptsTo (ab 0 + 96#64) .full (old48.drop 32) ∗
    ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
    ptsToU8 (x0 + 24#64) .full 0#8 ∗
    ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
    ptsTo namePtr dqAddr nameBytes ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
    m.Heap p1 s1 ∗ Frest
  refine wpProgOps_call_ext_gpr1 (P := prog) (ext := ext) (nArgs := 2)
    (preFn := eqPre (ab 0 + 64#64, known.publicKey))
    (postFn := eqPost (ab 0 + 64#64, known.publicKey))
    (xs := [ab 0 + 64#64, keyPtr]) (F := Feq) hProg3 hExtEq rfl rfl ?_ fun r0 => ?_
  · rw [hEqPre]; unfold IdentityKeyAt
    sep_rw [hpk_re]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
    dsimp only [Feq]; sep_cancel
  · rw [hEqPost]; dsimp only [Feq]
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    prog_steps_block
    have h48_recl : (PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ ptsTo (ab 0 + 96#64) .full (old48.drop 32)) ⊢
        |==> ptsToUninit (ab 0 + 64#64) 48 := by
      unfold PublicKeyAt
      refine Entails.trans (sepConj_mono_left _ (pure_sepConj_elim_left fun _ => Entails.rfl)) ?_
      have h1 : ptsTo (ab 0 + 64#64) .full known.publicKey.bytes.toList ⊢ |==> ptsToUninit (ab 0 + 64#64) 32 := by
        simpa [known.publicKey.bytes.2] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 64#64) known.publicKey.bytes.toList)
      have h2 : ptsTo (ab 0 + 96#64) .full (old48.drop 32) ⊢ |==> ptsToUninit (ab 0 + 96#64) 16 := by
        simpa [hold48] using (@AtomSep.IPM.ptsTo_to_uninit SepProp _ (ab 0 + 96#64) (old48.drop 32))
      refine Entails.trans (sepConj_bupd_pair h1 h2) (AtomSep.bupd_mono ?_)
      have e := ptsToUninit_add (addr := ab 0 + 64#64) (m := 32) (n := 16) (by decide)
      rw [show (ab 0 + 64#64) + BitVec.ofNat 64 32 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64] at e
      rw [← e]; exact Entails.rfl
    have hwlo_eq : BitVec.truncate 8 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (if known.publicKey == ik.publicKey then 1#64 else 0#64) ^^^ 1#32))) =
        if (known != ik) then 1#8 else 0#8 := by
      rw [identityKey_bne_eq]
      cases known.publicKey == ik.publicKey <;> decide
    refine Entails.trans ?_ (saveId_b17_put (m := m) prog ext ab x0 x8 selfPtr addrPtr namePtr keyPtr
      dqAddr dqKey chPeers nameBytes ik (known != ik)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (if known.publicKey == ik.publicKey then 1#64 else 0#64) ^^^ 1#32))
      p1 s1 serPre serPost putPre putPost
      hProg4 hProg7 hExtSer hExtPut hSerPre hSerPost hPutPre hPutPost
      u16 u24 (word64OfBytesLE (readSlice pkBs 23 8) 0) ((readSlice pkBs 31 1).getD 0 0#8)
      (word64OfBytesLE (readSlice pkBs 23 8) 0) ((readSlice pkBs 31 1).getD 0 0#8) u57
      uSpill7 uSpill_hi uSret3
      (PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ ptsTo (ab 0 + 96#64) .full (old48.drop 32))
      Frest post hab0_bnd (by omega) hsret hnm_bnd hnm_le hgrow hp_ser hs_ser hp_put hs_put
      hu57 huSp7 huSret3 hwlo_eq h48_recl hPost)
    unfold IdentityKeyAt; sep_cancel

/-! ## 3. Main Theorem (`poll_save_identity_ok`) -/

set_option maxHeartbeats 400000 in
theorem poll_save_identity_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {sessDec : List (BitVec 8) → Option (List (List (BitVec 8)) × Option ProtoSessionData)}
    {sessEnc : _} {sessDeserBounded : _} {sessSerBounded : _} {sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots : Nat}
    (hpl : CliStoresPlacement pl) (hctx : ctx ⊢ CliStoresLoadedCtx pl)
    (hext : CliStoresExtDeps onExit pl ctx m sessDec sessEnc sessDeserBounded sessSerBounded sessCodecPhys sessCodecSlots keyCodecPhys keyCodecSlots)
    (hintra : CliStoresIntraDeps onExit pl ctx m)
    (sretPtr futPtr selfPtr addrPtr keyPtr : BitVec 64) (dqAddr dqKey dqFs : Dfrac)
    (tree : FsTree) (chPeers : List (List (BitVec 8) × List (BitVec 8)))
    (nameBytes : List (BitVec 8)) (devId : BitVec 8) (ik : IdentityKey) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hstack : 8816 + Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed)) ≤ stackNeed)
    (hphys : DIR_GET_PHYS + mallocPhysCost 33 + IO_STEP_PHYS + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ physNeed)
    (hslots : DIR_GET_SLOTS + mallocSlotsCost 33 + IO_STEP_SLOTS + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ slotsNeed) :
    AbiCallOk onExit (pl.atomAddr saveIdentityPollAtom.id) ctx
      (ExtDepsStoresSpecs.saveIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dqAddr dqKey dqFs tree chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded saveIdentityPollAtom pl :=
    hctx.trans (by unfold CliStoresLoadedCtx CliStoresCodeCtxPart3; sep_cancel)
  have hven : ctx ⊢ AtomSep.ABI.V2.AtomVeneersLoaded saveIdentityPollAtom pl :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers (hpl.no_veneers saveIdentityPollAtom.id))
  have hdropPl : CliStoresDropPlacement pl := { runtime := hpl.runtime, no_veneers := hpl.no_veneers }
  let maxSt := Nat.max 64 (Nat.max m.mallocStackNeed (Nat.max m.reallocStackNeed m.freeStackNeed))
  let p1 := physAvail - DIR_GET_PHYS
  let s1 := slotsAvail - DIR_GET_SLOTS
  let dirGetPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = dSret ∧ x1 = selfPtr + 40#64 ∧ x2 = namePtr ∧ x3 = BitVec.ofNat 64 nameBytes.length ∧
          dSret.toNat + 48 ≤ 2 ^ 64 ∧
          (pl.atomAddr identitiesDirAtom.id).toNat + identitiesDirBytes.length ≤ 2 ^ 64 ∧
          namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          DIR_GET_PHYS ≤ physAvail ∧ DIR_GET_SLOTS ≤ slotsAvail⌝ ∗
        ptsToUninit dSret 48 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
        ptsTo namePtr dqAddr nameBytes ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let dirGetPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨dSret, namePtr⟩ _ _ =>
    ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) dSret .full
      (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
    ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
    ptsTo namePtr dqAddr nameBytes ∗
    openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap p1 s1
  let decodePre : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp := fun ⟨dSret, bufB, bs1⟩ x8 xs =>
    match xs with
    | [x0, x1] =>
        ⌜x8 = dSret ∧ x0 = bufB ∧ x1 = BitVec.ofNat 64 bs1.length ∧
          bs1.length < 2 ^ 63 ∧ dSret.toNat + 48 ≤ 2 ^ 64 ∧ bufB.toNat + bs1.length ≤ 2 ^ 64⌝ ∗
        ptsToUninit dSret 48 ∗ ptsTo bufB .full bs1
    | _ => ⌜False⌝
  let decodePost : (BitVec 64 × BitVec 64 × List (BitVec 8)) → BitVec 64 → List (BitVec 64) → SepProp := fun ⟨dSret, bufB, bs1⟩ _ _ =>
    ptsTo bufB .full bs1 ∗ ResultNeg2Own m.Block 32 IdentityKeyAt dSret .full (decodeIdentityKey bs1)
  let deallocPre : (BitVec 64 × Nat) → List (BitVec 64) → SepProp := fun ⟨ptr, req⟩ xs =>
    match xs with
    | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap p1 s1
    | _ => ⌜False⌝
  let deallocPost : (BitVec 64 × Nat) → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ _ =>
    m.Heap p1 s1
  let eqPre : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → SepProp := fun ⟨ptrA, pkA⟩ xs =>
    match xs with
    | [x0, x1] => ⌜x0 = ptrA ∧ x1 = keyPtr⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt keyPtr dqKey ik.publicKey
    | _ => ⌜False⌝
  let eqPost : (BitVec 64 × CryptoGames.LibsignalSession.PublicKey) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨ptrA, pkA⟩ _ rs =>
    match rs with
    | [r0] => ⌜r0 = if pkA == ik.publicKey then 1#64 else 0#64⌝ ∗ PublicKeyAt ptrA .full pkA ∗ PublicKeyAt keyPtr dqKey ik.publicKey
    | _ => ⌜False⌝
  let serPre : Unit → List (BitVec 64) → SepProp := fun _ xs =>
    match xs with
    | [x0] => ⌜x0 = keyPtr ∧ mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1⌝ ∗
        PublicKeyAt keyPtr dqKey ik.publicKey ∗ m.Heap p1 s1
    | _ => ⌜False⌝
  let serPost : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ _ rs =>
    match rs with
    | [r0, r1] => PublicKeyAt keyPtr dqKey ik.publicKey ∗ BoxSliceRegsOwn m.Block r0 r1 ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)
    | _ => ⌜False⌝
  let putPre : (BitVec 64 × BitVec 64) → List (BitVec 64) → SepProp := fun ⟨namePtr, valVecPtr⟩ xs =>
    match xs with
    | [x0, x1, x2, x3] =>
        ⌜x0 = selfPtr + 40#64 ∧ x1 = namePtr ∧ x2 = BitVec.ofNat 64 nameBytes.length ∧ x3 = valVecPtr ∧
          namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧ nameBytes.length ≤ MAX_MALLOC_REQ ∧
          48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ ∧
          optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 ∧
          optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33⌝ ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        ptsTo namePtr dqAddr nameBytes ∗
        RustVecU8Own m.Block valVecPtr .full ik.publicKey.serialize ∗
        m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)
    | _ => ⌜False⌝
  let putPost : (BitVec 64 × BitVec 64) → List (BitVec 64) → List (BitVec 64) → SepProp := fun ⟨namePtr, valVecPtr⟩ _ _ =>
    DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
      (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
    ptsTo namePtr dqAddr nameBytes ∗
    ptsToUninit valVecPtr 24 ∗
    m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
      (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))
  let ext0 : Arm64EnvCtx := Arm64EnvCtx.empty (saveIdPollSymAddr pl) cliStoresSaveIdPoll_ccTable
  let ext1 : Arm64EnvCtx := ext0.withCallFam 0 1 (fun p => mkV4GprSpec 1 4 0 (dirGetPre p) (dirGetPost p))
  let ext2 : Arm64EnvCtx := ext1.withCallFam 1 2 (fun p => mkV4SretSpec 2 2 (decodePre p) (decodePost p))
  let ext3 : Arm64EnvCtx := ext2.withCallFam 2 3 (fun p => mkV4GprSpec 3 3 0 (deallocPre p) (deallocPost p))
  let ext4 : Arm64EnvCtx := ext3.withCallFam 3 4 (fun p => mkV4GprSpec 4 2 1 (eqPre p) (eqPost p))
  let ext5 : Arm64EnvCtx := ext4.withCallFam 4 5 (fun p => mkV4GprSpec 5 1 2 (serPre p) (serPost p))
  let ext : Arm64EnvCtx := ext5.withCallFam 7 1 (fun p => mkV4GprSpec 1 4 0 (putPre p) (putPost p))
  have hExt0 : Arm64ExtSound onExit ctx ext0 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_empty (saveIdPollSymAddr pl) cliStoresSaveIdPoll_ccTable (saveIdPollStackOf m)
  have hExt1 : Arm64ExtSound onExit ctx ext1 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨dSret, namePtr⟩ => StoresDefs.dirGetSpec m dSret (selfPtr + 40#64)
        (pl.atomAddr identitiesDirAtom.id) namePtr .full .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
      hExt0 (by dsimp [ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresDefs.dirGetSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, namePtr⟩ => by
        simpa [ext0, Arm64EnvCtx.empty, saveIdPollSymAddr] using
          hintra.dir_get_ok dSret (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr
            .full .discarded dqAddr dqFs tree identitiesDirBytes chPeers nameBytes physAvail slotsAvail)
  have hExt2 : Arm64ExtSound onExit ctx ext2 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_sret
      (abiSpec := fun ⟨dSret, bufB, bs1⟩ => StoresSpecs.identityKeyDecodeSpec m.Block dSret bufB .full bs1)
      hExt1 (by dsimp [ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresSpecs.identityKeyDecodeSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨dSret, bufB, bs1⟩ => by
        simpa [ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
          StoresSpecs.identityKeyDecodeSym] using
          hext.identity_key_decode_ok dSret bufB .full bs1)
  have hExt3 : Arm64ExtSound onExit ctx ext3 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptr, req⟩ => StoresDrop1.freeBlockNoRefundSpec m.Heap m.Block ptr req p1 s1 m.freeStackNeed)
      hExt2 (by dsimp [ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresDrop1.freeBlockNoRefundSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptr, req⟩ => by
        simpa [ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr] using
          dealloc_no_refund_in_runtime_ctx m ptr req p1 s1 hdropPl hext.runtimeCtx hext.mallocCtx)
  have hExt4 : Arm64ExtSound onExit ctx ext4 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨ptrA, pkA⟩ => StoresSpecs.publicKeyEqSpec ptrA keyPtr .full dqKey pkA ik.publicKey)
      hExt3 (by dsimp [ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresSpecs.publicKeyEqSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨ptrA, pkA⟩ => by
        simpa [ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
          StoresSpecs.publicKeyEqSym] using
          hext.public_key_eq_ok ptrA keyPtr .full dqKey pkA ik.publicKey)
  have hExt5 : Arm64ExtSound onExit ctx ext5 (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun _ => StoresSpecs.publicKeySerializeSpec m keyPtr dqKey ik.publicKey p1 s1)
      hExt4 (by dsimp [ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresSpecs.publicKeySerializeSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun _ => by
        simpa [ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
          StoresSpecs.publicKeySerializeSym] using
          hext.public_key_serialize_ok keyPtr dqKey ik.publicKey p1 s1)
  have hExt : Arm64ExtSound onExit ctx ext (saveIdPollStackOf m) .sysv :=
    arm64ExtSound_withCallFam_abiCallOk_gpr
      (abiSpec := fun ⟨namePtr, valVecPtr⟩ => StoresDefs.dirPutStrSpec m (selfPtr + 40#64)
        (pl.atomAddr identitiesDirAtom.id) namePtr valVecPtr 10 dqAddr chPeers nameBytes ik.publicKey.serialize
        (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33))
      hExt5 (by dsimp [ext5, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      (fun _ => by simp [saveIdPollStackOf, StoresDefs.dirPutStrSpec])
      (fun _ _ => Entails.rfl) (fun _ _ _ => Entails.rfl)
      (fun ⟨namePtr, valVecPtr⟩ => by
        simpa [ext5, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr] using
          hintra.dir_put_str_ok trivial (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) namePtr valVecPtr 10 dqAddr
            chPeers nameBytes ik.publicKey.serialize (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33))
  let abPred := FrameChunksAbLayout cliStoresSaveIdPoll_hints.frameSize cliStoresSaveIdPoll_hints.chunks
  let prog : MidProg := MidProg.empty.add 10 { fn := cliStoresSaveIdPoll_l2, cc := 0, abPred := abPred }
  have hLinked : Arm64ProgLinked onExit ctx prog ext (saveIdPollStackOf m) .sysv := by
    refine (arm64ProgLinked_empty hExt).add (cc := cliStoresSaveIdPoll_cc)
      (by dsimp [ext, ext5, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
      fun envCtx hSa _ _ hEnvCalls => ?_
    have hStackEq : cliStoresSaveIdPoll_hints.frameSize + (8608 + maxSt) = saveIdPollStackOf m 10 := by
      change 208 + (8608 + maxSt) = 8816 + maxSt; omega
    rw [← hStackEq]
    exact cliStoresSaveIdPoll_lowerSoundWith onExit pl ctx envCtx (8608 + maxSt)
      (fun d => saveIdPollStackOf m d.sym) hcode hven
      (by intro d hd; simp [cliStoresSaveIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · change 8608 + maxSt ≤ 8608 + maxSt; omega
          · change 96 ≤ 8608 + maxSt; omega
          · change m.freeStackNeed ≤ 8608 + maxSt
            exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right 64 _) (Nat.le_add_left _ 8608)))
          · change 80 ≤ 8608 + maxSt; omega
          · change 32 + m.mallocStackNeed ≤ 8608 + maxSt
            have hm : m.mallocStackNeed ≤ maxSt := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)
            omega
          · change 0 ≤ 8608 + maxSt; omega
          · change 224 + maxSt ≤ 8608 + maxSt; omega)
      (Arm64ExtCallee.lowerCallsBridge hEnvCalls fun d hd => by
        simp [cliStoresSaveIdPoll_hints] at hd; rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_sym_zero]⟩
        · exact ⟨rfl, rfl, by
            dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
            simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
              LinkPlacement.resolveTarget_atom_zero]; rfl⟩)
      (by intro sd hsd; simp [cliStoresSaveIdPoll_hints] at hsd; rcases hsd with rfl
          rw [hSa]; dsimp only [ext, ext5, ext4, ext3, ext2, ext1, ext0]
          simp only [Arm64EnvCtx.withCallFam_symAddr, Arm64EnvCtx.empty, saveIdPollSymAddr,
            LinkPlacement.resolveTarget_atom_zero]; rfl)
  let preFn : BitVec 64 → List (BitVec 64) → SepProp := fun x8 xs =>
    match xs with
    | [x0] =>
        ⌜x8 = sretPtr ∧ x0 = futPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 48 ≤ 2 ^ 64 ∧
          selfPtr.toNat + 80 ≤ 2 ^ 64 ∧ nameBytes.length ≤ 8180 ∧ chPeers.length ≤ 64 ∧
          DirValidRead tree identitiesDirBytes chPeers nameBytes ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 48 ∗
        BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 0#8 ∗
        DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
        CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
        IdentityKeyAt keyPtr dqKey ik ∗
        openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail
    | _ => ⌜False⌝
  let postFn : BitVec 64 → List (BitVec 64) → SepProp := fun _ _ =>
    ∃ₛ pa sa : Nat,
      ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
      (match evalPeerIdentity tree.entries chPeers nameBytes with
       | some peerOpt =>
         let replaced := match peerOpt with | some known => known != ik | none => false
         PollReadyBoolResultOwn m.Block sretPtr (some replaced) ∗
         DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
           (dirUpsert chPeers nameBytes ik.publicKey.serialize)
       | none =>
         PollReadyBoolResultOwn m.Block sretPtr none ∗
         DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers) ∗
      BoxedFuture32Ptr3Own m.Block futPtr selfPtr addrPtr keyPtr 1#8 ∗
      CliAddressRef m.Block addrPtr dqAddr nameBytes devId ∗
      IdentityKeyAt keyPtr dqKey ik ∗
      openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap pa sa
  have hRes := abiCallOk_of_wpProgCall_sret_first (tp := 0#64) (sym := 10) (ccId := 0) (cc := cliStoresSaveIdPoll_cc)
    (nArgs := 1)
    (abiSpec := ExtDepsStoresSpecs.saveIdentityPollSpec m sretPtr futPtr selfPtr addrPtr keyPtr dqAddr dqKey dqFs
      tree chPeers nameBytes devId ik physAvail slotsAvail physNeed slotsNeed stackNeed)
    hLinked (by dsimp [ext, ext5, ext4, ext3, ext2, ext1, ext0, Arm64EnvCtx.empty]; decide)
    (by simp [saveIdPollStackOf, ExtDepsStoresSpecs.saveIdentityPollSpec]; exact hstack)
    preFn postFn
    (fun rb => by dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec, preFn, identitiesDirAtom]; rw [dirOwn_eq, dirValidRead_iff]; exact Entails.rfl)
    (fun _ _ => by
      dsimp only [ExtDepsStoresSpecs.saveIdentityPollSpec, postFn, identitiesDirAtom]
      cases evalPeerIdentity tree.entries chPeers nameBytes
      · dsimp only; rw [dirOwn_eq]; exact Entails.rfl
      · dsimp only; rw [dirOwn_eq, dirUpsert_eq]; exact Entails.rfl)
    fun x8 xs hLen => by
      match xs, hLen with
      | [x0], _ =>
      dsimp only [preFn]
      refine entails_pure_2 fun ⟨h8, h0, _, hsret, hself, hnm_le8, hch64, hvread, hp_av, hs_av⟩ => ?_
      subst h8 h0
      have hnm_le : nameBytes.length ≤ MAX_MALLOC_REQ := by unfold MAX_MALLOC_REQ; omega
      have hgrow : 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ := by
        unfold rawVecGrowOneCap MAX_MALLOC_REQ; simp only [Nat.max_def]; split_ifs <;> omega
      have hkey_phys : optAllocPhysCost nameBytes.length ≤ IO_STEP_PHYS := by
        unfold optAllocPhysCost; split <;> [omega; exact mallocPhysCost_le_io_step (by unfold FILE_CAP; omega)]
      have hkey_slots : optAllocSlotsCost nameBytes.length ≤ IO_STEP_SLOTS := by
        unfold optAllocSlotsCost; split <;> [omega; exact mallocSlotsCost_le_io_step _]
      have hp_ser : mallocPhysCost 33 ≤ p1 := by dsimp only [p1]; omega
      have hs_ser : mallocSlotsCost 33 ≤ s1 := by dsimp only [s1]; omega
      have hp_put : optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 := by
        dsimp only [p1]; omega
      have hs_put : optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33 := by
        dsimp only [s1]; omega
      sep_rw [cliAddressRef_open m.Block addrPtr dqAddr nameBytes devId]
      simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun namePtr => sepExists_elim fun Hrest => ?_
      refine pure_sepConj_elim_left fun ⟨haddr, hnm_bnd, hclose⟩ => ?_
      have hro := hctx.trans (rodata_identities_dir_ptsTo pl)
      sep_rw [StoresSessionPreKey1.pers_pair Entails.rfl hro]
      refine entails_pure_2 fun hiddir_bnd => ?_
      unfold BoxedFuture32Ptr3Own
      refine Entails.trans (by sep_cancel : _ ⊢
        ⌜x0 ≠ 0#64 ∧ x0.toNat % 8 = 0 ∧ x0.toNat + 32 ≤ 2 ^ 64⌝ ∗
        (ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
         ptsTo (addrPtr + 8#64) dqAddr (leBytes64 namePtr ++ leBytes64 (BitVec.ofNat 64 nameBytes.length)) ∗
         ptsTo namePtr dqAddr nameBytes ∗ Hrest ∗ ptsToUninit x8 48 ∗
         ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
         ptsToU64 (x0 + 16#64) .full keyPtr ∗
         ptsToU8 (x0 + 24#64) .full 0#8 ∗ ptsToUninit (x0 + 25#64) 7 ∗ m.Block x0 32 ∗
         DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
         IdentityKeyAt keyPtr dqKey ik ∗ openatCap ∗ fsTreeOwn dqFs tree ∗ m.Heap physAvail slotsAvail))
        (pure_sepConj_elim_left fun ⟨hfut_ne, hfut_al, hfut_bnd⟩ => ?_)
      rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
          show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
      prog_inline; intro ab _
      have hProg0 : prog.fns 0 = none := rfl
      have hProg1 : prog.fns 1 = none := rfl
      have hProg2 : prog.fns 2 = none := rfl
      have hProg3 : prog.fns 3 = none := rfl
      have hProg4 : prog.fns 4 = none := rfl
      have hProg7 : prog.fns 7 = none := rfl
      have hExtDir : ext.calls 0 1 (mkV4GprSpec 1 4 0 (dirGetPre (ab 0 + 64#64, namePtr)) (dirGetPost (ab 0 + 64#64, namePtr))) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
          (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self ext0 0 1 _ (ab 0 + 64#64, namePtr))))))
      have hExtDec : ∀ bufB bs1, ext.calls 1 2 (mkV4SretSpec 2 2 (decodePre (ab 0 + 64#64, bufB, bs1)) (decodePost (ab 0 + 64#64, bufB, bs1))) :=
        fun bufB bs1 => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
          (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
            (Arm64EnvCtx.withCallFam_self ext1 1 2 _ (ab 0 + 64#64, bufB, bs1)))))
      have hExtFree : ∀ bufB capB, ext.calls 2 3 (mkV4GprSpec 3 3 0 (deallocPre (bufB, capB)) (deallocPost (bufB, capB))) :=
        fun bufB capB => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
          (Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext2 2 3 _ (bufB, capB))))
      have hExtEq : ∀ pkA, ext.calls 3 4 (mkV4GprSpec 4 2 1 (eqPre (ab 0 + 64#64, pkA)) (eqPost (ab 0 + 64#64, pkA))) :=
        fun pkA => Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_prev
          (Arm64EnvCtx.withCallFam_self ext3 3 4 _ (ab 0 + 64#64, pkA)))
      have hExtSer : ext.calls 4 5 (mkV4GprSpec 5 1 2 (serPre ()) (serPost ())) :=
        Arm64EnvCtx.withCallFam_prev (Arm64EnvCtx.withCallFam_self ext4 4 5 _ ())
      have hExtPut : ext.calls 7 1 (mkV4GprSpec 1 4 0 (putPre (namePtr, ab 0 + 64#64)) (putPost (namePtr, ab 0 + 64#64))) :=
        Arm64EnvCtx.withCallFam_self ext5 7 1 _ (namePtr, ab 0 + 64#64)
      revert hProg0 hProg1 hProg2 hProg3 hProg4 hProg7 hExtDir hExtDec hExtFree hExtEq hExtSer hExtPut
      generalize prog = progOp
      generalize ext = extOp
      intro hProg0 hProg1 hProg2 hProg3 hProg4 hProg7 hExtDir hExtDec hExtFree hExtEq hExtSer hExtPut
      clear hLinked prog ext hExt hExt5 hExt4 hExt3 hExt2 hExt1 hExt0 ext5 ext4 ext3 ext2 ext1 ext0 hcode hven hdropPl hro hctx hpl hext hintra
      prog_alloca_split (ab 0) into [8, 8, 8, 1, 7, 8, 1, 7, 16, 48]
      refine entails_pure_2 fun hab0_bnd => ?_
      change (ab 0).toNat + 112 ≤ 2 ^ 64 at hab0_bnd
      have hab64_48 : (ab 0 + 64#64).toNat + 48 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
      have hab64_32 : (ab 0 + 64#64).toNat + 32 ≤ 2 ^ 64 := by omega
      have hab64_24 : (ab 0 + 64#64).toNat + 24 ≤ 2 ^ 64 := by omega
      rw [uninit_split48_save x8]
      prog_steps_block
      prog_steps_block
      prog_materialize (x8 + 45#64); intro uSret3 huSret3
      prog_materialize (ab 0 + 8#64); intro uSpill8 huSpill8
      rw [ptsTo_split8_7_1 (ab 0 + 8#64) huSpill8,
          show (ab 0 + 8#64) + 7#64 = ab 0 + 15#64 from BitVec.add_assoc (ab 0) 8#64 7#64]
      set uSpill7 := uSpill8.take 7
      set uSpill_hi := uSpill8.getD 7 0#8
      have huSp7 : uSpill7.length = 7 := by simp [uSpill7, huSpill8]
      prog_materialize (ab 0 + 16#64); intro u16_bs hu16_bs
      have hu16_u64 : ptsTo (ab 0 + 16#64) .full u16_bs = ptsToU64 (ab 0 + 16#64) .full (word64OfBytesLE u16_bs 0) := by
        unfold ptsToU64; rw [leBytes64_word64_exact hu16_bs]
      rw [hu16_u64]; set u16 := word64OfBytesLE u16_bs 0
      prog_materialize (ab 0 + 24#64); intro u24_bs hu24_bs
      have hu24_u8 : ptsTo (ab 0 + 24#64) .full u24_bs = ptsToU8 (ab 0 + 24#64) .full (u24_bs.getD 0 0#8) := by
        unfold ptsToU8; rcases u24_bs with _ | ⟨a, _ | _⟩ <;> simp at hu24_bs ⊢
      rw [hu24_u8]; set u24 := u24_bs.getD 0 0#8
      prog_materialize (ab 0 + 48#64); intro u48_16 hu48_16
      let Fdir : SepProp :=
        Hrest ∗ ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗
        ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
        ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
        ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
        ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
        ptsToUninit (ab 0) 8 ∗
        ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
        ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
        ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
        ptsTo (ab 0 + 48#64) .full u48_16 ∗
        ptsToU64 x0 .full selfPtr ∗ ptsToU64 (x0 + 8#64) .full addrPtr ∗
        ptsToU64 (x0 + 16#64) .full keyPtr ∗
        ptsToU8 (x0 + 24#64) .full 0#8 ∗ ptsToUninit (x0 + 25#64) 7 ∗ m.Block x0 32 ∗
        IdentityKeyAt keyPtr dqKey ik
      refine wpProgOps_call_ext_gpr0 (P := progOp) (ext := extOp) (nArgs := 4)
        (preFn := dirGetPre (ab 0 + 64#64, namePtr)) (postFn := dirGetPost (ab 0 + 64#64, namePtr))
        (xs := [ab 0 + 64#64, selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length]) (F := Fdir)
        hProg0 hExtDir rfl rfl ?_ ?_
      · dsimp only [dirGetPre, Fdir]
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨rfl, rfl, rfl, rfl, hab64_48, hiddir_bnd, hnm_bnd, hvread, by omega, by omega⟩ Entails.rfl))
        sep_cancel
      · dsimp only [dirGetPost, Fdir]
        let Fbase_def : SepProp :=
          Hrest ∗ ptsToU64 x0 .full selfPtr ∗ ptsToUninit (x0 + 25#64) 7 ∗ m.Block x0 32 ∗
          ptsTo (pl.atomAddr identitiesDirAtom.id) .discarded identitiesDirBytes ∗
          openatCap ∗ fsTreeOwn dqFs tree
        let Ftail_def : SepProp :=
          ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
          ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
          ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
          ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
          ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
          ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
          ptsToU8 (x0 + 24#64) .full 0#8 ∗
          ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo namePtr dqAddr nameBytes ∗
          DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
          IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase_def
        have hAddrClose : (ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗
            ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
            ptsTo namePtr dqAddr nameBytes ∗ Hrest) ⊢ CliAddressRef m.Block addrPtr dqAddr nameBytes devId := by
          refine Entails.trans ?_ hclose
          rw [ptsToU64_pair_dq (addrPtr + 8#64) dqAddr namePtr (BitVec.ofNat 64 nameBytes.length),
              show (addrPtr + 8#64) + 8#64 = addrPtr + 16#64 from BitVec.add_assoc addrPtr 8#64 8#64]
          sep_cancel
        have hPostErr : evalPeerIdentity tree.entries chPeers nameBytes = none →
            (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
              ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
              ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo namePtr dqAddr nameBytes ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
              IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase_def) ⊢ postFn x8 [x0] := by
          intro heval
          dsimp only [postFn, BoxedFuture32Ptr3Own, Fbase_def, ptsToU8]
          rw [heval]; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ p1)
          refine Entails.trans ?_ (sepExists_intro _ s1)
          refine pure_sepConj_intro_left ⟨by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩ ?_
          sep_rw [hAddrClose]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))
          sep_cancel
        have hPostOk : ∀ (peerOpt : Option IdentityKey),
            evalPeerIdentity tree.entries chPeers nameBytes = some peerOpt →
            (PollReadyBoolResultOwn m.Block x8 (some (match peerOpt with | some known => known != ik | none => false)) ∗
              ptsTo (x0 + 24#64) .full [1#8] ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
                (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
              ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
              ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
              m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
                (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
              Fbase_def) ⊢ postFn x8 [x0] := by
          intro peerOpt heval
          dsimp only [postFn, BoxedFuture32Ptr3Own, Fbase_def, ptsToU8]
          rw [heval]; dsimp only
          refine Entails.trans ?_ (sepExists_intro _ (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)))))
          refine Entails.trans ?_ (sepExists_intro _ (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))))
          refine pure_sepConj_intro_left ⟨by dsimp only [p1]; omega, by dsimp only [s1]; omega⟩ ?_
          sep_rw [hAddrClose]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hfut_ne, hfut_al, hfut_bnd⟩ Entails.rfl)))
          sep_cancel
        have hFtail_split : Ftail_def =
            (ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
             ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
             ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
             ptsToUninit (ab 0) 8 ∗
             ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
             ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
             ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
             ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
             ptsToU8 (x0 + 24#64) .full 0#8 ∗
             ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
             ptsTo namePtr dqAddr nameBytes ∗
             DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
             IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase_def) := rfl
        let Ftail_noHeap_def : SepProp :=
          ptsToUninit x8 8 ∗ ptsToUninit (x8 + 8#64) 8 ∗ ptsToUninit (x8 + 16#64) 8 ∗
          ptsToUninit (x8 + 24#64) 8 ∗ ptsToUninit (x8 + 32#64) 8 ∗ ptsToUninit (x8 + 40#64) 1 ∗
          ptsToUninit (x8 + 41#64) 4 ∗ ptsTo (x8 + 45#64) .full uSret3 ∗
          ptsToUninit (ab 0) 8 ∗
          ptsTo (ab 0 + 8#64) .full uSpill7 ∗ ptsToU8 (ab 0 + 15#64) .full uSpill_hi ∗
          ptsToU64 (ab 0 + 16#64) .full u16 ∗ ptsToU8 (ab 0 + 24#64) .full u24 ∗ ptsToUninit (ab 0 + 25#64) 7 ∗
          ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 1 ∗ ptsToUninit (ab 0 + 41#64) 7 ∗
          ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
          ptsToU8 (x0 + 24#64) .full 0#8 ∗
          ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
          ptsTo namePtr dqAddr nameBytes ∗
          DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
          IdentityKeyAt keyPtr dqKey ik ∗ Fbase_def
        have _ := hFtail_split
        refine Entails.trans (by dsimp only [Ftail_noHeap_def, Fbase_def]; sep_perm :
          _ ⊢ ResultNeg2AnyErrOwn m.Block 24 (RustVecU8Own m.Block) (ab 0 + 64#64) .full
                (dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes) ∗
              ptsTo (ab 0 + 48#64) .full u48_16 ∗ m.Heap p1 s1 ∗ Ftail_noHeap_def) ?_
        generalize hFtail_eq : Ftail_noHeap_def = Ftail
        generalize hFbase_eq : Fbase_def = Fbase
        have hPostErr' : evalPeerIdentity tree.entries chPeers nameBytes = none →
            (PollReadyBoolResultOwn m.Block x8 none ∗ ptsTo (x0 + 24#64) .full [1#8] ∗
              ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
              ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo namePtr dqAddr nameBytes ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
              IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase) ⊢ postFn x8 [x0] := hFbase_eq ▸ hPostErr
        have hPostOk' : ∀ (peerOpt : Option IdentityKey),
            evalPeerIdentity tree.entries chPeers nameBytes = some peerOpt →
            (PollReadyBoolResultOwn m.Block x8 (some (match peerOpt with | some known => known != ik | none => false)) ∗
              ptsTo (x0 + 24#64) .full [1#8] ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
                (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
              ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
              ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo namePtr dqAddr nameBytes ∗ IdentityKeyAt keyPtr dqKey ik ∗
              m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
                (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)))) ∗
              Fbase) ⊢ postFn x8 [x0] := hFbase_eq ▸ hPostOk
        let putPre0 : Unit → List (BitVec 64) → SepProp := fun _ => putPre (namePtr, ab 0 + 64#64)
        let putPost0 : Unit → List (BitVec 64) → List (BitVec 64) → SepProp := fun _ => putPost (namePtr, ab 0 + 64#64)
        have hExtPut0 : extOp.calls 7 1 (mkV4GprSpec 1 4 0 (putPre0 ()) (putPost0 ())) := hExtPut
        have hSerPre0 : serPre () [keyPtr] =
            (⌜keyPtr = keyPtr ∧ mallocPhysCost 33 ≤ p1 ∧ mallocSlotsCost 33 ≤ s1⌝ ∗
              PublicKeyAt keyPtr dqKey ik.publicKey ∗ m.Heap p1 s1) := rfl
        have hSerPost0 : ∀ r0 r1, serPost () [keyPtr] [r0, r1] =
            (PublicKeyAt keyPtr dqKey ik.publicKey ∗
              BoxSliceRegsOwn m.Block r0 r1 ik.publicKey.serialize ∗
              m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)) := fun _ _ => rfl
        have hPutPre0 : putPre0 () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] =
            (⌜selfPtr + 40#64 = selfPtr + 40#64 ∧ namePtr = namePtr ∧
                BitVec.ofNat 64 nameBytes.length = BitVec.ofNat 64 nameBytes.length ∧
                ab 0 + 64#64 = ab 0 + 64#64 ∧ namePtr.toNat + nameBytes.length ≤ 2 ^ 64 ∧
                nameBytes.length ≤ MAX_MALLOC_REQ ∧ 48 * rawVecGrowOneCap chPeers.length ≤ MAX_MALLOC_REQ ∧
                optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length)) ≤ p1 - mallocPhysCost 33 ∧
                optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length)) ≤ s1 - mallocSlotsCost 33⌝ ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
              ptsTo namePtr dqAddr nameBytes ∗
              RustVecU8Own m.Block (ab 0 + 64#64) .full ik.publicKey.serialize ∗
              m.Heap (p1 - mallocPhysCost 33) (s1 - mallocSlotsCost 33)) := rfl
        have hPutPost0 : putPost0 () [selfPtr + 40#64, namePtr, BitVec.ofNat 64 nameBytes.length, ab 0 + 64#64] [] =
            (DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full
                (dirUpsert chPeers nameBytes ik.publicKey.serialize) ∗
              ptsTo namePtr dqAddr nameBytes ∗
              ptsToUninit (ab 0 + 64#64) 24 ∗
              m.Heap (p1 - mallocPhysCost 33 - (optAllocPhysCost nameBytes.length + Nat.max (mallocPhysCost 192) (reallocPhysCost (48 * rawVecGrowOneCap chPeers.length))))
                (s1 - mallocSlotsCost 33 - (optAllocSlotsCost nameBytes.length + Nat.max (mallocSlotsCost 192) (reallocSlotsCost (48 * rawVecGrowOneCap chPeers.length))))) := rfl
        cases hget : dirGetOpt tree.entries identitiesDirBytes chPeers nameBytes with
        | none =>
          have heval : evalPeerIdentity tree.entries chPeers nameBytes = none := by rw [evalPeerIdentity_eq, hget]
          dsimp only [ResultNeg2AnyErrOwn]
          sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 64#64) hab64_48]
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
          refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
          rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
              StoresSessionPreKey2.ptsTo_split40 (ab 0 + 72#64) htail_len,
              show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 72#64 8#64,
              show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 72#64 16#64,
              show (ab 0 + 72#64) + 24#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 72#64 24#64]
          prog_steps_block
          have hw0_br : (w0 + 2#64 != 0#64) = true := by
            by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
          rw [hw0_br]; simp only [↓reduceIte]
          prog_steps_block
          dsimp only [Val.encodeLE, Val.asInt]
          rw [leBytes128_word128_exact (by simp [htail_len] : (bsTail.drop 24).length = 16)]
          have hhi_err : (ptsToU64 (ab 0 + 64#64) .full w0 ∗
              ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE bsTail 0) ∗
              ptsToU64 (ab 0 + 80#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
              ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
              ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
              |==> ptsToUninit (ab 0 + 64#64) 48 := by
            have h := bupd_reclaim_u64_tail40 (ab 0 + 64#64) w0 bsTail htail_len
            rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
                show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 64#64 16#64,
                show (ab 0 + 64#64) + 24#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 64#64 24#64,
                show (ab 0 + 64#64) + 32#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64] at h
            exact h
          rw [← hFtail_eq]; dsimp only [Ftail_noHeap_def]; rw [hFbase_eq]
          refine Entails.trans ?_ (saveId_b13_err (m := m) progOp extOp ab x0 x8 w0
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (word64OfBytesLE bsTail 0))) bsTail Hspe
            u16 u24 uSpill7 uSpill_hi uSret3 _
            (ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
              ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
              ptsTo namePtr dqAddr nameBytes ∗
              DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
              IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase)
            (postFn x8 [x0]) hab0_bnd hsret htail_len
            (by dsimp only [BitVec.truncate, BitVec.zeroExtend]; ext i hi; simp)
            huSp7 huSret3 hrec_spe hhi_err (hPostErr' heval))
          sep_cancel
        | some bs =>
          dsimp only [ResultNeg2AnyErrOwn]
          have hlen_fc : bs.length ≤ FILE_CAP := dirGetOpt_length_le_file_cap hvread hget
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun pad16 => pure_sepConj_elim_left fun ⟨_, _, hpad16⟩ => ?_
          rw [show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 24) = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64,
              show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64]
          unfold RustVecU8Own
          simp only [sepConj_assoc, AtomSep.sepExists_sepConj_right, AtomSep.sepExists_sepConj_left]
          refine sepExists_elim fun capB => sepExists_elim fun bufB => ?_
          refine entails_pure_2 fun ⟨_, hleB, h63B, hneB, hbufB⟩ => ?_
          rw [show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 72#64 8#64,
              show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 72#64 16#64]
          have hhi_vec : (ptsToU64 (ab 0 + 64#64) .full resultOkNeg2Word ∗
              ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capB) ∗
              ptsToU64 (ab 0 + 80#64) .full bufB ∗
              ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo (ab 0 + 96#64) .full pad16) ⊢ |==> ptsToUninit (ab 0 + 64#64) 48 := by
            have h := bupd_reclaim_u64x4_pad16 (ab 0 + 64#64) resultOkNeg2Word (BitVec.ofNat 64 capB)
              bufB (BitVec.ofNat 64 bs.length) pad16 hpad16
            rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
                show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 64#64 16#64,
                show (ab 0 + 64#64) + 24#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 64#64 24#64,
                show (ab 0 + 64#64) + 32#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64] at h
            exact h
          dsimp only [resultOkNeg2Word] at hhi_vec ⊢
          prog_steps_block
          simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
          prog_steps_block
          cases bs with
          | nil =>
            have heval : evalPeerIdentity tree.entries chPeers nameBytes = some none := by rw [evalPeerIdentity_eq, hget]
            simp only [List.length_nil] at hleB hlen_fc hbufB hhi_vec ⊢
            simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
            prog_steps_block
            rename_i v1 hv1 v2 hv2
            rcases v1 with ⟨_, g1⟩ | _ | _ <;> cases hv1
            rcases v2 with ⟨_, g2⟩ | _ | _ <;> cases hv2
            by_cases hc0 : capB = 0
            · subst hc0
              simp only [show (BitVec.ofNat 64 0 == 0#64) = true by decide, ↓reduceIte]
              rw [← hFtail_eq]; dsimp only [Ftail_noHeap_def]; rw [hFbase_eq]
              refine Entails.trans ?_ (saveId_b9_none (m := m) progOp extOp ab x0 x8 selfPtr addrPtr namePtr keyPtr
                0#64 g1 g2 dqAddr dqKey chPeers nameBytes ik p1 s1 serPre serPost putPre0 putPost0
                hProg4 hProg7 hExtSer hExtPut0 hSerPre0 hSerPost0 hPutPre0 hPutPost0
                u16 u24 u48_16 uSpill7 uSpill_hi uSret3 _ Fbase (postFn x8 [x0])
                hab0_bnd hab64_24 hsret hnm_bnd hnm_le hgrow hp_ser hs_ser hp_put hs_put
                hu48_16 huSp7 huSret3 hhi_vec (hPostOk' none heval))
              sep_cancel
            · simp only [hc0, ↓reduceIte]
              have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                Bool.eq_false_iff.mpr fun h => hc0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
              rw [hcap_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
              prog_steps_block
              have hbuf_uninit := bupd_reclaim_vec_buf bufB [] capB hleB h63B
              refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                (preFn := deallocPre (bufB, capB)) (postFn := deallocPost (bufB, capB))
                (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                (F := ptsToU64 (ab 0 + 64#64) .full 18446744073709551614#64 ∗
                  ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capB) ∗
                  ptsToU64 (ab 0 + 80#64) .full bufB ∗ ptsToU64 (ab 0 + 88#64) .full 0#64 ∗
                  ptsTo (ab 0 + 96#64) .full pad16 ∗ ptsTo (ab 0 + 48#64) .full u48_16 ∗ Ftail)
                hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
              · dsimp only [deallocPre]
                refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full [] ∗ ptsToUninit (bufB + BitVec.ofNat 64 0) (capB - 0)) ∗ _) ?_
                refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
              · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                rw [← hFtail_eq]; dsimp only [Ftail_noHeap_def]; rw [hFbase_eq]
                refine Entails.trans ?_ (saveId_b9_none (m := m) progOp extOp ab x0 x8 selfPtr addrPtr namePtr keyPtr
                  0#64 g1 g2 dqAddr dqKey chPeers nameBytes ik p1 s1 serPre serPost putPre0 putPost0
                  hProg4 hProg7 hExtSer hExtPut0 hSerPre0 hSerPost0 hPutPre0 hPutPost0
                  u16 u24 u48_16 uSpill7 uSpill_hi uSret3 _ Fbase (postFn x8 [x0])
                  hab0_bnd hab64_24 hsret hnm_bnd hnm_le hgrow hp_ser hs_ser hp_put hs_put
                  hu48_16 huSp7 huSret3 hhi_vec (hPostOk' none heval))
                sep_cancel
          | cons b0 bs' =>
            set bs1 := b0 :: bs' with hbs1_def
            have hbs1_ne : bs1.length ≠ 0 := by simp [bs1]
            have hcap_ne0 : capB ≠ 0 := by omega
            simp only [hcap_ne0, ↓reduceIte]
            have hlen_ne : (BitVec.ofNat 64 bs1.length == 0#64) = false :=
              Bool.eq_false_iff.mpr fun h => hbs1_ne ((ofNat64_eq_zero_iff (n := bs1.length) (by omega)).mp h)
            rw [hlen_ne]; simp only [Bool.false_eq_true, ↓reduceIte]
            prog_steps_block
            let Fdec : SepProp :=
              ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length) ∗ m.Block bufB capB ∗
              ptsTo (ab 0 + 48#64) .full u48_16 ∗ m.Heap p1 s1 ∗ Ftail
            refine wpProgOps_call_ext_sret_bupd (P := progOp) (ext := extOp) (nArgs := 2)
              (preFn := decodePre (ab 0 + 64#64, bufB, bs1))
              (postFn := decodePost (ab 0 + 64#64, bufB, bs1))
              (sretPtr := ab 0 + 64#64) (xs := [bufB, BitVec.ofNat 64 bs1.length]) (F := Fdec)
              hProg1 (hExtDec bufB bs1) rfl rfl ?_ ?_
            · dsimp only [decodePre, Fdec]
              refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, by omega, hab64_48, by omega⟩ Entails.rfl)))
              refine Entails.trans (by dsimp only [Fdec]; sep_perm : _ ⊢ (ptsToU64 (ab 0 + 64#64) .full 18446744073709551614#64 ∗
                ptsToU64 (ab 0 + 72#64) .full (BitVec.ofNat 64 capB) ∗ ptsToU64 (ab 0 + 80#64) .full bufB ∗
                ptsToU64 (ab 0 + 88#64) .full (BitVec.ofNat 64 bs1.length) ∗ ptsTo (ab 0 + 96#64) .full pad16) ∗
                (ptsTo bufB .full bs1 ∗ Fdec)) ?_
              refine Entails.trans (sepConj_mono_left _ hhi_vec) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by dsimp only [Fdec]; sep_cancel)))
            · dsimp only [decodePost, Fdec]
              have hcap_ne : (BitVec.ofNat 64 capB == 0#64) = false :=
                Bool.eq_false_iff.mpr fun h => hcap_ne0 ((ofNat64_eq_zero_iff (n := capB) (by omega)).mp h)
              have hcap_ne' : (BitVec.ofNat 64 capB != 0#64) = true := by simp [bne, hcap_ne]
              have hbuf_uninit := bupd_reclaim_vec_buf bufB bs1 capB hleB h63B
              cases hdec : decodeIdentityKey bs1 with
              | error e =>
                have heval : evalPeerIdentity tree.entries chPeers nameBytes = none := by
                  rw [evalPeerIdentity_eq, hget]
                  change (decodeIdentityKey (b0 :: bs')).toOption.map some = none
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                sep_rw [speOwn_to_any (block := m.Block) (err := e)]
                sep_rw [headRelocatable_speAnyOwn m.Block (ab 0 + 64#64) hab64_48]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun w0 => sepExists_elim fun bsTail => sepExists_elim fun Hspe => ?_
                refine pure_sepConj_elim_left fun ⟨hw0_ne, htail_len, hrec_spe⟩ => ?_
                rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
                    StoresSessionPreKey2.ptsTo_split40 (ab 0 + 72#64) htail_len,
                    show (ab 0 + 72#64) + 8#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 72#64 8#64,
                    show (ab 0 + 72#64) + 16#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 72#64 16#64,
                    show (ab 0 + 72#64) + 24#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 72#64 24#64]
                prog_steps_block
                have hw0_br : (w0 + 2#64 != 0#64) = true := by
                  by_contra h; exact cmn_neg2_ne hw0_ne (by simpa [bne] using h)
                rw [hw0_br]; simp only [↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                rw [leBytes128_word128_exact (by simp [htail_len] : (bsTail.drop 24).length = 16), hcap_ne']
                simp only [↓reduceIte]
                prog_steps_block
                have hhi_err : (ptsToU64 (ab 0 + 64#64) .full w0 ∗
                    ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 80#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0)) ⊢
                    |==> ptsToUninit (ab 0 + 64#64) 48 := by
                  have h := bupd_reclaim_u64_tail40 (ab 0 + 64#64) w0 bsTail htail_len
                  rw [show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
                      show (ab 0 + 64#64) + 16#64 = ab 0 + 80#64 from BitVec.add_assoc (ab 0) 64#64 16#64,
                      show (ab 0 + 64#64) + 24#64 = ab 0 + 88#64 from BitVec.add_assoc (ab 0) 64#64 24#64,
                      show (ab 0 + 64#64) + 32#64 = ab 0 + 96#64 from BitVec.add_assoc (ab 0) 64#64 32#64] at h
                  exact h
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB)) (postFn := deallocPost (bufB, capB))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := Hspe ∗ ptsTo (ab 0 + 48#64) .full (bsTail.drop 24) ∗
                    ptsToU64 (ab 0 + 64#64) .full w0 ∗
                    ptsToU64 (ab 0 + 72#64) .full (word64OfBytesLE bsTail 0) ∗
                    ptsToU64 (ab 0 + 80#64) .full (word64OfBytesLE (bsTail.drop 8) 0) ∗
                    ptsToU64 (ab 0 + 88#64) .full (word64OfBytesLE (bsTail.drop 16) 0) ∗
                    ptsToU128 (ab 0 + 96#64) .full (word128OfBytesLE (bsTail.drop 24) 0) ∗ Ftail)
                  hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                  rw [← hFtail_eq]; dsimp only [Ftail_noHeap_def]; rw [hFbase_eq]
                  refine Entails.trans ?_ (saveId_b9_err (m := m) progOp extOp ab x0 x8 selfPtr w0
                    (word64OfBytesLE bsTail 0) bsTail Hspe u16 u24 uSpill7 uSpill_hi uSret3 _
                    (ptsToU64 (x0 + 8#64) .full addrPtr ∗ ptsToU64 (x0 + 16#64) .full keyPtr ∗
                      ptsToU64 (addrPtr + 8#64) dqAddr namePtr ∗ ptsToU64 (addrPtr + 16#64) dqAddr (BitVec.ofNat 64 nameBytes.length) ∗
                      ptsTo namePtr dqAddr nameBytes ∗
                      DirOwn m.Block (selfPtr + 40#64) (pl.atomAddr identitiesDirAtom.id) 10 .full chPeers ∗
                      IdentityKeyAt keyPtr dqKey ik ∗ m.Heap p1 s1 ∗ Fbase)
                    (postFn x8 [x0]) hab0_bnd hsret hw0_ne htail_len rfl huSp7 huSret3 hrec_spe hhi_err (hPostErr' heval))
                  sep_cancel
              | ok known =>
                have heval : evalPeerIdentity tree.entries chPeers nameBytes = some (some known) := by
                  rw [evalPeerIdentity_eq, hget]
                  change (decodeIdentityKey (b0 :: bs')).toOption.map some = some (some known)
                  rw [hbs1_def] at hdec; rw [hdec]; rfl
                dsimp only [ResultNeg2Own]
                rw [AtomSep.sepConj_comm (ptsTo bufB .full bs1)]
                simp only [sepConj_assoc, AtomSep.sepExists_sepConj_left]
                refine sepExists_elim fun pad8 => pure_sepConj_elim_left fun ⟨_, _, hpad8⟩ => ?_
                rw [show (ab 0 + 64#64) + BitVec.ofNat 64 (8 + 32) = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 64#64 40#64,
                    show (ab 0 + 64#64) + 8#64 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64]
                unfold IdentityKeyAt PublicKeyAt
                simp only [sepConj_assoc]
                refine entails_pure_2 fun _ => ?_
                set pkBs := known.publicKey.bytes.toList with hpk_def
                have hpk_len : pkBs.length = 32 := by simp [pkBs]
                rw [ptsTo_split32_pk (ab 0 + 72#64) hpk_len,
                    show (ab 0 + 72#64) + 4#64 = ab 0 + 76#64 from BitVec.add_assoc (ab 0) 72#64 4#64,
                    show (ab 0 + 72#64) + 6#64 = ab 0 + 78#64 from BitVec.add_assoc (ab 0) 72#64 6#64,
                    show (ab 0 + 72#64) + 7#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 72#64 7#64,
                    show (ab 0 + 72#64) + 15#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 72#64 15#64,
                    show (ab 0 + 72#64) + 23#64 = ab 0 + 95#64 from BitVec.add_assoc (ab 0) 72#64 23#64,
                    show (ab 0 + 72#64) + 31#64 = ab 0 + 103#64 from BitVec.add_assoc (ab 0) 72#64 31#64,
                    ptsTo_split16_8_1_7 (ab 0 + 48#64) hu48_16,
                    show (ab 0 + 48#64) + 8#64 = ab 0 + 56#64 from BitVec.add_assoc (ab 0) 48#64 8#64,
                    show (ab 0 + 48#64) + 9#64 = ab 0 + 57#64 from BitVec.add_assoc (ab 0) 48#64 9#64]
                dsimp only [resultOkNeg2Word]
                prog_steps_block
                simp only [show (18446744073709551614#64 + 2#64 != 0#64) = false by decide, Bool.false_eq_true, ↓reduceIte]
                prog_steps_block
                dsimp only [Val.encodeLE, Val.asInt]
                simp only [↓reduceDIte]
                rw [hcap_ne']; simp only [↓reduceIte]
                prog_steps_block
                have hold48_eq : (ptsToU64 (ab 0 + 64#64) .full 18446744073709551614#64 ∗
                    ptsToU32 (ab 0 + 72#64) .full (word32OfBytesLE (readSlice pkBs 0 4) 0) ∗
                    ptsToU16 (ab 0 + 76#64) .full (word16OfBytesLE (readSlice pkBs 4 2) 0) ∗
                    ptsToU8 (ab 0 + 78#64) .full ((readSlice pkBs 6 1).getD 0 0#8) ∗
                    ptsToU64 (ab 0 + 79#64) .full (word64OfBytesLE (readSlice pkBs 7 8) 0) ∗
                    ptsToU64 (ab 0 + 87#64) .full (word64OfBytesLE (readSlice pkBs 15 8) 0) ∗
                    ptsToU64 (ab 0 + 95#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
                    ptsToU8 (ab 0 + 103#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
                    ptsTo (ab 0 + 104#64) .full pad8) =
                    ptsTo (ab 0 + 64#64) .full (leBytes64 18446744073709551614#64 ++ pkBs ++ pad8) := by
                  have hpk_re := (ptsTo_split32_pk (ab 0 + 72#64) hpk_len).symm
                  rw [show (ab 0 + 72#64) + 4#64 = ab 0 + 76#64 from BitVec.add_assoc (ab 0) 72#64 4#64,
                      show (ab 0 + 72#64) + 6#64 = ab 0 + 78#64 from BitVec.add_assoc (ab 0) 72#64 6#64,
                      show (ab 0 + 72#64) + 7#64 = ab 0 + 79#64 from BitVec.add_assoc (ab 0) 72#64 7#64,
                      show (ab 0 + 72#64) + 15#64 = ab 0 + 87#64 from BitVec.add_assoc (ab 0) 72#64 15#64,
                      show (ab 0 + 72#64) + 23#64 = ab 0 + 95#64 from BitVec.add_assoc (ab 0) 72#64 23#64,
                      show (ab 0 + 72#64) + 31#64 = ab 0 + 103#64 from BitVec.add_assoc (ab 0) 72#64 31#64] at hpk_re
                  rw [List.append_assoc,
                      ptsTo_append (addr := ab 0 + 64#64) (bs1 := leBytes64 18446744073709551614#64) (by simp [hpk_len, hpad8]),
                      show (leBytes64 18446744073709551614#64).length = 8 from rfl,
                      show (ab 0 + 64#64) + BitVec.ofNat 64 8 = ab 0 + 72#64 from BitVec.add_assoc (ab 0) 64#64 8#64,
                      ptsTo_append (addr := ab 0 + 72#64) (bs1 := pkBs) (by simp [hpk_len, hpad8]), hpk_len,
                      show (ab 0 + 72#64) + BitVec.ofNat 64 32 = ab 0 + 104#64 from BitVec.add_assoc (ab 0) 72#64 32#64,
                      ← hpk_re]
                  unfold ptsToU64; simp only [sepConj_assoc]
                let old48 := leBytes64 18446744073709551614#64 ++ pkBs ++ pad8
                have hold48_len : old48.length = 48 := by simp [old48, hpk_len, hpad8]
                refine wpProgOps_call_ext_gpr0_bupd (P := progOp) (ext := extOp) (nArgs := 3)
                  (preFn := deallocPre (bufB, capB)) (postFn := deallocPost (bufB, capB))
                  (xs := [bufB, BitVec.ofNat 64 capB, 1#64])
                  (F := ptsToU64 (ab 0 + 48#64) .full (word64OfBytesLE (readSlice pkBs 23 8) 0) ∗
                    ptsToU8 (ab 0 + 56#64) .full ((readSlice pkBs 31 1).getD 0 0#8) ∗
                    ptsTo (ab 0 + 57#64) .full (u48_16.drop 9) ∗
                    ptsTo (ab 0 + 64#64) .full old48 ∗ Ftail)
                  hProg2 (hExtFree bufB capB) rfl rfl ?_ ?_
                · dsimp only [deallocPre]
                  refine Entails.trans ?_ (AtomSep.bupd_mono (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hneB⟩ Entails.rfl)))
                  sep_rw [Entails.of_eq hold48_eq]
                  refine Entails.trans (by sep_perm : _ ⊢ (ptsTo bufB .full bs1 ∗ ptsToUninit (bufB + BitVec.ofNat 64 bs1.length) (capB - bs1.length)) ∗ _) ?_
                  refine Entails.trans (sepConj_mono_left _ hbuf_uninit) (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono (by sep_cancel)))
                · dsimp only [deallocPost, wpOps, wpTerm, envGetList, envGet]
                  rw [← hFtail_eq]; dsimp only [Ftail_noHeap_def]; rw [hFbase_eq]
                  have hEqPre0 : eqPre (ab 0 + 64#64, known.publicKey) [ab 0 + 64#64, keyPtr] =
                      (⌜ab 0 + 64#64 = ab 0 + 64#64 ∧ keyPtr = keyPtr⌝ ∗ PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey) := rfl
                  have hEqPost0 : ∀ r0, eqPost (ab 0 + 64#64, known.publicKey) [ab 0 + 64#64, keyPtr] [r0] =
                      (⌜r0 = if known.publicKey == ik.publicKey then 1#64 else 0#64⌝ ∗ PublicKeyAt (ab 0 + 64#64) .full known.publicKey ∗ PublicKeyAt keyPtr dqKey ik.publicKey) := fun _ => rfl
                  refine Entails.trans ?_ (saveId_b9_some (m := m) progOp extOp ab x0 x8 selfPtr addrPtr namePtr keyPtr
                    dqAddr dqKey chPeers nameBytes known ik p1 s1 eqPre eqPost serPre serPost putPre0 putPost0
                    hProg3 hProg4 hProg7 (hExtEq known.publicKey) hExtSer hExtPut0
                    hEqPre0 hEqPost0 hSerPre0 hSerPost0 hPutPre0 hPutPost0
                    u16 u24 (u48_16.drop 9) old48 uSpill7 uSpill_hi uSret3 Fbase (postFn x8 [x0])
                    hab0_bnd hab64_32 hsret hnm_bnd hnm_le hgrow hp_ser hs_ser hp_put hs_put
                    (by simp [hu48_16]) hold48_len huSp7 huSret3 (hPostOk' (some known) heval))
                  sep_cancel
  exact hRes

end LibsignalBinary.Proofs.Cli.StoresIdentity4
