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
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord5a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import GeneratedLean.VDec.SessionRecordPromoteDecomp
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord3
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.SessionRecord4
import LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a

/-!
# `SessionRecord::promote_matching_session` VDec V2 Contract (`P062`, `Protocol.SessionRecord5`)

Proves the `0-sorry` top-level contracts `session_record_promote_matching_atom_ok` and
`session_record_promote_matching_sym_ok` (`201` insns, `AbiSpec` `100%` `rfl`-identical to
`Cli.ExtDepsProtocol2.sessionRecordPromoteMatchingSpec`) via `ProofLib.VDec.V2`
(`GeneratedLean.VDec.SessionRecordPromoteDecomp`) for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add sepConj_assoc
  conditionHolds_EQ_subPState conditionHolds_NE_subPState
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers fnSpecAt_of_abiCallOk_ofAbiSpec abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memmoveInBufSpec)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
  subtleBlackBoxHpkeSym
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own VecProtoChainOwn
  OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsHkdf (subtleBlackBoxU8Spec)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec drop_glue_session_structure_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt
  ofNat64_add_one_ne_zero reloc_ptsTo reloc_pair
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (
  dealloc_no_refund_in_runtime_ctx ofNat64_sub_one
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (decodeSessionStructureAt)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Protocol.CodecsWireMsg4a (list_beq_symm)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  sessionRecordPromoteMatchingSym promoteMatchingSessionAtom PromoteMatchingResultOwn
  effectiveSessionVersion sessionMatches promotePrev promoteOldPrev promoteMatchingLoop promoteMatch
  prevSessionDecodePhys prevSessionDecodeSlots
  ProtocolSessionRecordCodecs rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (
  ArchiveCurrBounded archiveCurrPhys archiveCurrSlots archiveStackNeed
  archiveCurrentStateInnerSpec mul24_madd_eq mul24_shl_eq
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
  archive_current_state_inner_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionRecord3 (
  add_mvn_eq_sub slice_open_for_erase hdr24_join_tail slice_close_after_erase
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextStackNeed prevNextSubStack_bounds
  PrevNextBounded prevNextPhys prevNextSlots previousSessionStatesNextSpec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4 (previous_session_states_next_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionRecord5a (
  PromoteMatchingBounded promoteMatchLoopPhys promoteMatchLoopSlots
  promoteMatchSubStack promoteMatchStackNeed sessionRecordPromoteMatchingSpec
)
open LibsignalBinary.Generated.Protocol (lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.SessionRecordPromoteDecomp (
  sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
  sessionRecordPromote_decompiled
)

/-! ## 1. ProofLib V2 Infrastructure, Pure Helpers, & Factored Context -/

private abbrev g0 : List RegLoc := []
private abbrev g1 : List RegLoc := [.x 0]
private abbrev g2 : List RegLoc := [.x 0, .x 1]
private abbrev g3 : List RegLoc := [.x 0, .x 1, .x 2]
private abbrev gs4 : List RegLoc := [.sret, .x 0, .x 1, .x 2, .x 3]

private abbrev p062Cfg (pl : LinkPlacement) (mcs : Nat) : CallCfg :=
  CallCfg.ofFn pl sessionRecordPromoteMachCFG sessionRecordPromoteHints mcs .sysv

private abbrev p062StaticCfg : CallCfg :=
  { symAddr := fun _ => 0#64
    symSig? := VDec.V2.symSigOfSigs sessionRecordPromoteMachCFG.symSigs
    maxCalleeStack := 0, maxTailStack := 0
    sretSyms := sessionRecordPromoteMachCFG.sretSyms
    retCount := sessionRecordPromoteHints.retRegs.length
    symSimdSig := VDec.Lift.symSimdSigOf sessionRecordPromoteMachCFG.symSimdSigs
    vretCount := sessionRecordPromoteHints.retVRegs.length }

private abbrev p062Target (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  match sessionRecordPromoteMachCFG.symSigs[sym]? with
  | some (.sym s _, _, _) => pl.symAddr s
  | some (.atom id _, _, _) => pl.atomAddr id
  | none => 0#64

private theorem checkCall_p062 (pl : LinkPlacement) (mcs : Nat) {sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : p062StaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (p062Cfg pl mcs) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true := by
  dsimp only [VDec.V2.arm64V2Arch, p062Cfg, p062StaticCfg, CallCfg.ofFn, CallCfg.checkCall, CallSig.fitsCall] at h0 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h0 ⊢
  exact ⟨h0.1, ⟨⟨h0.2.1.1, hle⟩, h0.2.2⟩⟩

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ $mcs := ?_
  swap
  $hst
  have hchk_tmp := checkCall_p062 pl $mcs (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ AtomSep.ABI.V2.FnSpecAt onExit (p062Target pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit) { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [p062Target, sessionRecordPromoteMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))


set_option hygiene false in
local macro "p062_memcpy" bs:ident hlen:term:max dst:term:max src:term:max hdst:tactic hsrc:tactic hd:ident hs:ident hdo:ident : tactic => `(tactic| (
  v2_call_c c.mcs 2 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs c.hpl c.hrt) stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit; · exact ⟨by change ($bs).length = _; exact $hlen, by $hdst:tactic, by $hsrc:tactic⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %_mc [$hdo:ident [$hs:ident %_hmc]]))

private theorem forget_ptsTo {p : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hl : bs.length = n) : ptsTo p .full bs ⊢ |==> ptsToUninit p n := by
  subst hl; exact ptsTo_uninit_of_full p bs

private theorem forget_vec_data (buf : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hbnd : buf.toNat + cap ≤ 2 ^ 64) :
    (ptsTo buf .full bs ∗ ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢ |==> ptsToUninit buf cap := by
  iStart as [hbs hu]; iMod (ptsTo_uninit_of_full buf bs) with [hbs] as hbsU; iModIntro
  rw [show cap = bs.length + (cap - bs.length) by omega, ptsToUninit_add (addr := buf) (by omega)]; iFrame

private theorem ipm_grab {P Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q :=
  AtomSep.sepImp_mp_symm P Q

private def P062SessionTailRest (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block q dq sd.remoteIdentityPublic ∗
  RustVecU8Own block (q + 0x18#64) dq sd.rootKey ∗
  VecProtoChainOwn block (q + 0x30#64) dq sd.receiverChains ∗
  RustVecU8Own block (q + 0x60#64) dq sd.pqRatchetState ∗
  OptProtoChainOwn block (q + 0x78#64) dq sd.senderChain ∗
  OptPendingPreKeyOwn block (q + 0xe0#64) dq sd.pendingPreKey ∗
  OptPendingKyberOwn block (q + 0x110#64) dq sd.pendingKyberPreKey ∗
  ptsToU32 (q + 0x134#64) dq sd.previousCounter ∗
  ptsToU32 (q + 0x138#64) dq sd.remoteRegistrationId ∗
  ptsToU32 (q + 0x13c#64) dq sd.localRegistrationId

private theorem sessionTail320_focus_abk_ver (block : BitVec 64 → Nat → SepProp)
    (q : BitVec 64) (dq : Dfrac) (sd : ProtoSessionData) :
    SessionTail320Own block q dq sd =
      (RustVecU8Own block (q + 0x48#64) dq sd.aliceBaseKey ∗
        ptsToU32 (q + 0x130#64) dq sd.sessionVersion ∗
        P062SessionTailRest block q dq sd) := by
  dsimp only [SessionTail320Own, P062SessionTailRest]; sep_perm

private theorem ofNat64_add_two_ne_zero {n : Nat} (hn : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 2#64 == 0#64) = false := by
  apply beq_false_of_ne; intro heq
  have hto := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
  simp at hto

private theorem effVer_ne_of_bv {sd : ProtoSessionData} {ver : Nat}
    (h : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) ≠ BitVec.ofNat 32 ver) :
    (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = false := by
  unfold effectiveSessionVersion
  by_cases hsv : sd.sessionVersion = 0#32 <;> simp [hsv] at h ⊢ <;> exact h

private theorem effVer_eq_of_bv {sd : ProtoSessionData} {ver : Nat}
    (h : (if (sd.sessionVersion == 0#32) = true then 2#32 else sd.sessionVersion) = BitVec.ofNat 32 ver) :
    (effectiveSessionVersion sd == BitVec.ofNat 32 ver) = true := by
  unfold effectiveSessionVersion
  by_cases hsv : sd.sessionVersion = 0#32 <;> simp [hsv] at h ⊢ <;> exact h

private theorem ct_step_acc_bv (acc : Bool) (a b : BitVec 8) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          (BitVec.truncate 8
            (BitVec.zeroExtend 64
              (if ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) = true
               then 0#32 else 0#32 + 1#32)))) &&&
        BitVec.truncate 32 (if acc then 1#64 else 0#64))) =
      (if (acc && (a == b)) then 1#64 else 0#64) := by
  have hcond : ConditionHolds .NE (AtomSep.subPState (BitVec.zeroExtend 32 a) (BitVec.zeroExtend 32 b)) = (a != b) := by
    rw [conditionHolds_NE_subPState]
    by_cases h : a = b
    · subst h; simp
    · have hne : BitVec.zeroExtend 32 a ≠ BitVec.zeroExtend 32 b := fun heq =>
        h (by simpa using congrArg (BitVec.truncate 8) heq)
      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
  rw [hcond]
  by_cases h : a = b
  · subst h; cases acc <;> simp
  · have hbf : (a == b) = false := beq_false_of_ne h
    have hbt : (a != b) = true := bne_iff_ne.mpr h
    simp only [hbt, hbf, ↓reduceIte, Bool.and_false]
    cases acc <;> decide

private theorem split_sret16 (sretPtr : BitVec 64) :
    ptsToUninit sretPtr 16 ⊢ ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7 := by
  have h : ptsToUninit sretPtr 16 = (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗ ptsToUninit (sretPtr + 9#64) 7) := by
    conv_lhs => rw [show (16 : Nat) = 8 + (1 + 7) from rfl, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq h

private theorem ab0_rejoin_1032 (a : BitVec 64) :
    (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗
      ptsToUninit (a + 24#64) 320 ∗ ptsToUninit (a + 344#64) 336 ∗
      ptsToUninit (a + 680#64) 8 ∗ ptsToUninit (a + 688#64) 336 ∗ ptsToUninit (a + 1024#64) 8) ⊢
      ptsToUninit a 1032 := by
  have sp := fun (q : BitVec 64) (m n : Nat) (h : m + n ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := m) (n := n) h
  have h : ptsToUninit a 1032 =
      (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 8 ∗ ptsToUninit (a + 16#64) 8 ∗
        ptsToUninit (a + 24#64) 320 ∗ ptsToUninit (a + 344#64) 336 ∗
        ptsToUninit (a + 680#64) 8 ∗ ptsToUninit (a + 688#64) 336 ∗ ptsToUninit (a + 1024#64) 8) := by
    conv_lhs =>
      rw [show (1032 : Nat) = 8 + (8 + (8 + (320 + (336 + (8 + (336 + 8)))))) from rfl,
        sp a 8 _ (by decide), sp _ 8 _ (by decide), sp _ 8 _ (by decide), sp _ 320 _ (by decide),
        sp _ 336 _ (by decide), sp _ 8 _ (by decide), sp _ 336 _ (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  exact Entails.of_eq h.symm

private theorem p062_split_ab344 (a : BitVec 64) :
    ptsToUninit (a + 344#64) 336 ⊢
      ptsToUninit (a + 344#64) 320 ∗ ptsToUninit (a + 664#64) 16 := by
  have h := ptsToUninit_add (addr := a + 344#64) (m := 320) (n := 16) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h

private theorem p062_join_ab344 (a : BitVec 64) :
    (ptsToUninit (a + 344#64) 320 ∗ ptsToUninit (a + 664#64) 16) ⊢
      ptsToUninit (a + 344#64) 336 := by
  have h := ptsToUninit_add (addr := a + 344#64) (m := 320) (n := 16) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h.symm

private theorem p062_unpack_vec_u8 (blk : BitVec 64 → Nat → SepProp) (p p8 p16 : BitVec 64)
    (bs : List (BitVec 8)) (h8 : p + 8#64 = p8) (h16 : p + 16#64 = p16) :
    RustVecU8Own blk p .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ buf : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧ buf ≠ 0#64 ∧ buf.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsTo p .full (leBytes64 (BitVec.ofNat 64 cap)) ∗
        ptsTo p8 .full (leBytes64 buf) ∗
        ptsTo p16 .full (leBytes64 (BitVec.ofNat 64 bs.length)) ∗
        if cap = 0 then emp
        else ptsTo buf .full bs ∗
          ptsToUninit (buf + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ blk buf cap := by
  subst h8; subst h16; dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl

private theorem p062_pack_ss680 (blk : BitVec 64 → Nat → SepProp) (a sBuf : BitVec 64)
    (sCap : Nat) (sd : ProtoSessionData)
    (hs344 : (a + 680#64).toNat + 344 ≤ 2 ^ 64) (hs24 : (a + 680#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64) :
    (ptsTo (a + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (a + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (a + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         blk sBuf sCap) ∗
      RustVecU8Own blk ((a + 704#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (a + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest blk (a + 704#64) .full sd) ⊢
    SessionStructureOwn blk (a + 680#64) .full sd := by
  have htail_focus := sessionTail320_focus_abk_ver blk (a + 704#64) .full sd
  iStart as [x0 [x1 [x2 [x3 [x4 [x5 x6]]]]]]
  rw [sessionStructure_eq_head_tail320, show (a + 680#64) + 0x18#64 = a + 704#64 by bv_omega,
      htail_focus, show (a + 704#64) + 0x130#64 = a + 1008#64 by bv_omega]
  iSplit; · exact hs344
  iSplitR [x4 x5 x6]; swap; · dsimp only [ptsToU32]; iFrame
  have hli := pack_rustVecU8Src (block := blk) (ptr := a + 680#64)
    (bufPtr := sBuf) (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic) ⟨hs24, hsLe, hs63, hsNe, hsBnd⟩
  simp only [↓reduceIte, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hli
  iApply (hli); iFrame

private def P062StepOut (block : BitVec 64 → Nat → SepProp) (ab0 headWord : BitVec 64) :
    Option ProtoSessionData → SepProp
  | none =>
    ⌜headWord = vecNoneNicheWord⌝ ∗ PrevIterNextOutOwn block (ab0 + 680#64) (some none)
  | some sd =>
    ∃ₛ sCap : Nat, ∃ₛ sBuf : BitVec 64,
      ⌜headWord = BitVec.ofNat 64 sCap ∧
        (ab0 + 680#64).toNat + 344 ≤ 2 ^ 64 ∧ (ab0 + 680#64).toNat + 24 ≤ 2 ^ 64 ∧
        sd.localIdentityPublic.length ≤ sCap ∧ sCap < 2 ^ 63 ∧
        sBuf ≠ 0#64 ∧ sBuf.toNat + sCap ≤ 2 ^ 64⌝ ∗
      ptsTo (ab0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (ab0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (ab0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length)
           (sCap - sd.localIdentityPublic.length) ∗ block sBuf sCap) ∗
      SessionTail320Own block (ab0 + 704#64) .full sd

private theorem p062_pack_step_none (block : BitVec 64 → Nat → SepProp) (ab0 sPtr : BitVec 64)
    (sBs tail320 : List (BitVec 8)) (raw : List (BitVec 8))
    (hdec : decodeSessionStructureAt 100 raw = none)
    (hsPure : sPtr ≠ 0#64 ∧ sBs.length < 2 ^ 63 ∧ sPtr.toNat + sBs.length ≤ 2 ^ 64 ∧ tail320.length = 320) :
    (ptsTo (ab0 + 680#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsTo (ab0 + BitVec.ofNat 64 (680 + 8)) .full (leBytes64 sPtr) ∗
      ptsTo (ab0 + BitVec.ofNat 64 (680 + 16)) .full (leBytes64 (BitVec.ofNat 64 sBs.length)) ∗
      ptsTo (ab0 + BitVec.ofNat 64 (680 + 24)) .full tail320 ∗
      ptsTo sPtr .discarded sBs) ⊢
    P062StepOut block ab0 vecNoneNicheWord (decodeSessionStructureAt 100 raw) := by
  rw [hdec]; dsimp only [P062StepOut, PrevIterNextOutOwn, ptsToU64]
  iStart as [x0 [x1 [x2 [x3 x4]]]]; iSplit; · rfl
  iExists sPtr, sBs, tail320; iSplit; · exact hsPure
  rw [show (ab0 + 680#64) + 8#64 = ab0 + BitVec.ofNat 64 (680 + 8) by bv_omega,
      show (ab0 + 680#64) + 16#64 = ab0 + BitVec.ofNat 64 (680 + 16) by bv_omega,
      show (ab0 + 680#64) + 24#64 = ab0 + BitVec.ofNat 64 (680 + 24) by bv_omega]
  iFrame

private theorem p062_pack_step_some (block : BitVec 64 → Nat → SepProp) (ab0 sBuf : BitVec 64)
    (sCap : Nat) (sd : ProtoSessionData) (raw : List (BitVec 8))
    (hdec : decodeSessionStructureAt 100 raw = some sd)
    (hs344 : (ab0 + 680#64).toNat + 344 ≤ 2 ^ 64) (hs24 : (ab0 + 680#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64) :
    (ptsTo (ab0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (ab0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (ab0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         block sBuf sCap) ∗
      SessionTail320Own block (ab0 + BitVec.ofNat 64 (680 + 24)) .full sd) ⊢
    P062StepOut block ab0 (BitVec.ofNat 64 sCap) (decodeSessionStructureAt 100 raw) := by
  rw [hdec]; dsimp only [P062StepOut]
  iStart as [x0 [x1 [x2 [x3 x4]]]]
  iExists sCap, sBuf; iSplit; · exact ⟨rfl, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩
  rw [show BitVec.ofNat 64 (680 + 24) = 704#64 from rfl]; iFrame

private structure P062Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
    AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff)
  hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hsess : ctx ⊢ ProtocolSessionCoreCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  allocaBase : AllocaId → BitVec 64
  sretPtr : BitVec 64
  recPtr : BitVec 64
  bkPtr : BitVec 64
  dqBk : Dfrac
  prev : List (List (BitVec 8))
  curr : Option ProtoSessionData
  ver : Nat
  bkBs : List (BitVec 8)
  pa : Nat
  sa : Nat
  pn : Nat
  sln : Nat
  sn : Nat
  hrec_nz : recPtr ≠ 0#64
  hrec_al : recPtr.toNat % 8 = 0
  hrec368 : recPtr.toNat + 368 ≤ 2 ^ 64
  hsret16 : sretPtr.toNat + 16 ≤ 2 ^ 64
  hbk63 : bkBs.length < 2 ^ 63
  hbk_bnd : bkPtr.toNat + bkBs.length ≤ 2 ^ 64
  hab0 : (allocaBase 0).toNat + 1032 ≤ 2 ^ 64
  hbnd_all : PromoteMatchingBounded prev curr
  hpn : promoteMatchLoopPhys curr prev ≤ pn
  hsln : promoteMatchLoopSlots curr prev ≤ sln
  hsn : promoteMatchStackNeed m ≤ sn
  h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64

section P062Proofs1
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P062Ctx (ctx := ctx) m)

private abbrev P062Ctx.mcs : Nat := c.sn - 1184

private def P062Ctx.tailPost : List Val → SepProp := fun _ =>
  ∃ₛ pa' sa' : Nat,
    ⌜c.pa - c.pn ≤ pa' ∧ c.sa - c.sln ≤ sa'⌝ ∗
    (match promoteMatch c.prev c.curr c.ver c.bkBs with
     | some (matched, prev', curr') =>
       PromoteMatchingResultOwn c.sretPtr (some matched) ∗
       SessionRecordRawOwn m.Block c.recPtr .full prev' curr'
     | none =>
       ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
         PromoteMatchingResultOwn c.sretPtr none ∗
         SessionRecordRawOwn m.Block c.recPtr .full prev' curr') ∗
    ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap pa' sa'

private def P062Ctx.retPost : List Val → SepProp := fun rv =>
  c.tailPost rv ∗ (ptsToUninit (c.allocaBase 0) 1032 ∗ emp)

private abbrev P062Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p062Cfg pl c.mcs) sessionRecordPromoteIR c.allocaBase c.retPost blk args c.tailPost

private abbrev P062Ctx.recTail (bufPtr : BitVec 64) (pCap idx : Nat)
    (rem : List (List (BitVec 8))) (pa sa : Nat) : SepProp :=
  ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
  ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
  ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
  (if pCap = 0 then emp
   else RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
     RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem ∗
     ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
     m.Block bufPtr (24 * pCap)) ∗
  OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
  ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap pa sa

private theorem P062Ctx.prev_le : prevNextStackNeed m ≤ c.mcs := by
  have := c.hsn; unfold promoteMatchStackNeed promoteMatchSubStack at this; dsimp only [P062Ctx.mcs]
  simp only [Nat.max_def] at this; split at this <;> omega

private theorem P062Ctx.arch_le : archiveStackNeed m ≤ c.mcs := by
  have := c.hsn; unfold promoteMatchStackNeed promoteMatchSubStack at this; dsimp only [P062Ctx.mcs]
  simp only [Nat.max_def] at this; split at this <;> omega

private theorem P062Ctx.drop_ss_le : 128 + m.freeStackNeed ≤ c.mcs := by
  have h1 := c.prev_le; have h2 := (prevNextSubStack_bounds m).2.2.2.1; unfold prevNextStackNeed at h1; omega

private theorem P062Ctx.free_le : m.freeStackNeed ≤ c.mcs := by
  have := c.drop_ss_le; omega

private theorem P062Ctx.bb_le : 16 ≤ c.mcs := by
  have h1 := c.prev_le; unfold prevNextStackNeed at h1; omega

/-! ## 2. Constant-Time Byte-Slice Loops (`B5` and `B22`) -/

private theorem p062_curr_ct_loop (a4 a5 a6 a7 a8 a9 : BitVec 64) (R : SepProp) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 → pAbk.toNat + ys.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
        c.wp 6 [.i64 (if (acc && (xs == ys)) then 1#64 else 0#64),
            .i64 a4, .i64 a5, .i64 a6, .i64 a7, .i64 a8, .i64 a9]) →
      (□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
      c.wp 5 [.i64 pBk, .i64 pAbk, .i64 (BitVec.ofNat 64 xs.length), .i64 (if acc then 1#64 else 0#64),
          .i64 a4, .i64 a5, .i64 a6, .i64 a7, .i64 a8, .i64 a9]
  | [], _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, _ => by
    intro hlen hlt64 hbndA hbndB hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hspA : ptsTo pBk c.dqBk (a :: xs') = (ptsTo pBk c.dqBk [a] ∗ ptsTo (pBk + 1#64) c.dqBk xs') := by
      change ptsTo pBk c.dqBk ([a] ++ xs') = _; rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hspB : ptsTo pAbk .full (b :: ys') = (ptsTo pAbk .full [b] ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _; rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    dsimp only [P062Ctx.wp]
    iStart as [#hctx [hA [hB hR]]]
    iDestruct (Entails.of_eq hspA) with [hA] as [ha hA']
    iDestruct (Entails.of_eq hspB) with [hB] as [hb hB']
    wp_steps
    v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
    dsimp only [subtleBlackBoxU8Spec]
    iSplitL []; · iPureIntro
    iIntros %r0 %hr0
    wp_steps
    have hr0' : (BitVec.zeroExtend 64
        (BitVec.truncate 32 r0 &&& BitVec.truncate 32 (if acc then 1#64 else 0#64))) =
        (if (acc && (a == b)) then 1#64 else 0#64) := by rw [hr0]; exact ct_step_acc_bv acc a b
    wp_branch hnz
    · rcases xs' with _ | ⟨a2, xs''⟩
      · exfalso; simp at hnz
      · have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 = BitVec.ofNat 64 (a2 :: xs'').length := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hsub, hr0']
        iApply (p062_curr_ct_loop a4 a5 a6 a7 a8 a9 (ptsTo pBk c.dqBk [a] ∗ ptsTo pAbk .full [b] ∗ R)
          (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b))
          (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega) (by simp at hbndA ⊢; bv_omega) (by simp at hbndB hlen ⊢; bv_omega) ?_)
        · iFrame
        · have hbeq : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
          rw [Bool.and_assoc, ← hbeq]
          dsimp only [P062Ctx.wp]
          iStart as [#hctx [hA' [hB' [ha [hb hR]]]]]
          iApply (hk); rw [hspA, hspB]; iFrame
    · rcases xs' with _ | ⟨a2, xs''⟩
      · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'
        subst hysNil
        have hbeq : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
          change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
        rw [hr0', ← hbeq]
        iApply (hk); rw [hspA, hspB]; iFrame
      · exfalso
        simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hnz
        have hto := congrArg BitVec.toNat hnz
        simp [BitVec.toNat_ofNat] at hto; rw [Nat.mod_eq_of_lt (by simp at hlt64; omega)] at hto; omega

private theorem p062_prev_ct_loop (a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : BitVec 64) (R : SepProp) :
    ∀ (xs ys : List (BitVec 8)) (pBk pAbk : BitVec 64) (acc : Bool),
      xs ≠ [] → ys.length = xs.length → xs.length < 2 ^ 64 →
      pBk.toNat + xs.length ≤ 2 ^ 64 → pAbk.toNat + ys.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
        c.wp 23 [.i64 (if (acc && (xs == ys)) then 1#64 else 0#64),
            .i64 a4, .i64 a5, .i64 a6, .i64 a7, .i64 a8, .i64 a9,
            .i64 a10, .i64 a11, .i64 a12, .i64 a13, .i64 a14]) →
      (□ ctx ∗ (ptsTo pBk c.dqBk xs ∗ ptsTo pAbk .full ys ∗ R)) ⊢
      c.wp 22 [.i64 pBk, .i64 pAbk, .i64 (BitVec.ofNat 64 xs.length), .i64 (if acc then 1#64 else 0#64),
          .i64 a4, .i64 a5, .i64 a6, .i64 a7, .i64 a8, .i64 a9,
          .i64 a10, .i64 a11, .i64 a12, .i64 a13, .i64 a14]
  | [], _, _, _, _, hne => absurd rfl hne
  | a :: xs', ys, pBk, pAbk, acc, _ => by
    intro hlen hlt64 hbndA hbndB hk
    rcases ys with _ | ⟨b, ys'⟩; · simp at hlen
    have hlen' : ys'.length = xs'.length := by simp at hlen; omega
    have hspA : ptsTo pBk c.dqBk (a :: xs') = (ptsTo pBk c.dqBk [a] ∗ ptsTo (pBk + 1#64) c.dqBk xs') := by
      change ptsTo pBk c.dqBk ([a] ++ xs') = _; rw [ptsTo_append (by simp at hlt64 ⊢; omega), List.length_singleton]
    have hspB : ptsTo pAbk .full (b :: ys') = (ptsTo pAbk .full [b] ∗ ptsTo (pAbk + 1#64) .full ys') := by
      change ptsTo pAbk .full ([b] ++ ys') = _; rw [ptsTo_append (by simp at hlt64 hlen ⊢; omega), List.length_singleton]
    dsimp only [P062Ctx.wp]
    iStart as [#hctx [hA [hB hR]]]
    iDestruct (Entails.of_eq hspA) with [hA] as [ha hA']
    iDestruct (Entails.of_eq hspB) with [hB] as [hb hB']
    wp_steps
    v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
    dsimp only [subtleBlackBoxU8Spec]
    iSplitL []; · iPureIntro
    iIntros %r0 %hr0
    wp_steps
    have hr0' : (BitVec.zeroExtend 64
        (BitVec.truncate 32 r0 &&& BitVec.truncate 32 (if acc then 1#64 else 0#64))) =
        (if (acc && (a == b)) then 1#64 else 0#64) := by rw [hr0]; exact ct_step_acc_bv acc a b
    wp_branch hnz
    · rcases xs' with _ | ⟨a2, xs''⟩
      · exfalso; simp at hnz
      · have hsub : BitVec.ofNat 64 (a :: a2 :: xs'').length - 1#64 = BitVec.ofNat 64 (a2 :: xs'').length := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hsub, hr0']
        iApply (p062_prev_ct_loop a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
          (ptsTo pBk c.dqBk [a] ∗ ptsTo pAbk .full [b] ∗ R)
          (a2 :: xs'') ys' (pBk + 1#64) (pAbk + 1#64) (acc && (a == b))
          (List.cons_ne_nil _ _) hlen' (by simp at hlt64 ⊢; omega) (by simp at hbndA ⊢; bv_omega) (by simp at hbndB hlen ⊢; bv_omega) ?_)
        · iFrame
        · have hbeq : ((a :: a2 :: xs'') == (b :: ys')) = ((a == b) && ((a2 :: xs'') == ys')) := rfl
          rw [Bool.and_assoc, ← hbeq]
          dsimp only [P062Ctx.wp]
          iStart as [#hctx [hA' [hB' [ha [hb hR]]]]]
          iApply (hk); rw [hspA, hspB]; iFrame
    · rcases xs' with _ | ⟨a2, xs''⟩
      · have hysNil : ys' = [] := List.eq_nil_of_length_eq_zero hlen'
        subst hysNil
        have hbeq : (([a] : List (BitVec 8)) == [b]) = (a == b) := by
          change ((a == b) && (([] : List (BitVec 8)) == [])) = (a == b); simp
        rw [hr0', ← hbeq]
        iApply (hk); rw [hspA, hspB]; iFrame
      · exfalso
        simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hnz
        have hto := congrArg BitVec.toNat hnz
        simp [BitVec.toNat_ofNat] at hto; rw [Nat.mod_eq_of_lt (by simp at hlt64; omega)] at hto; omega

/-! ## 3. Shared Return (`B32`), Exhausted (`B12`), Match-Promotion (`B25..B31`), & Loop (`B15..B24`) -/

private theorem p062_return_32 (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur) :
    (□ ctx ∗ ((match promoteMatch c.prev c.curr c.ver c.bkBs with
       | some (matched, prev', curr') =>
         PromoteMatchingResultOwn c.sretPtr (some matched) ∗
         SessionRecordRawOwn m.Block c.recPtr .full prev' curr'
       | none =>
         ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
           PromoteMatchingResultOwn c.sretPtr none ∗
           SessionRecordRawOwn m.Block c.recPtr .full prev' curr') ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 32 [] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hres [hbk [hheap hab0]]]]
  wp_ret
  dsimp only [P062Ctx.retPost, P062Ctx.tailPost]
  iSplitR [hab0]
  · iExists paCur, saCur; iSplit; · exact ⟨hpa, hsa⟩
    iFrame
  · iSplitR []; swap; · iPureIntro
    iExact hab0

private theorem p062_exhausted_12 (paCur saCur : Nat)
    (hpa : c.pa - c.pn ≤ paCur) (hsa : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (false, c.prev, c.curr)) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ SessionRecordRawOwn m.Block c.recPtr .full c.prev c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 12 [.i64 c.sretPtr] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hsret [hrec [hbk [hheap hab0]]]]]
  iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
  iMaterialize hs9 as ⟨%pad7, %hpad7, hs9Mem⟩
  wp_steps; wp_jump
  iApply (p062_return_32 c paCur saCur hpa hsa)
  rw [hpm]; dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
  iSplitL []; · iExact #hctx
  iSplitR [hbk hheap hab0]; swap; · iFrame
  iSplitR [hrec]; swap; · iExact hrec
  iExists pad7; iSplit; · exact ⟨c.hsret16, hpad7⟩
  iFrame

private theorem p062_promote_b29 (sBuf curIt endIt : BitVec 64)
    (paCur saCur idx sCap : Nat) (sd : ProtoSessionData) (raw336 : List (BitVec 8))
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hraw336 : raw336.length = 8 + 8 + 320)
    (hab344_bnd : (c.allocaBase 0 + 344#64).toNat + 336 ≤ 2 ^ 64)
    (hrec32_bnd : (c.recPtr + 32#64).toNat + 336 ≤ 2 ^ 64)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, promoteOldPrev c.prev c.curr idx, some sd)) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 curIt) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 endIt) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsTo (c.allocaBase 0 + 344#64) .full raw336 ∗
      ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsToUninit (c.allocaBase 0 + 688#64) 336 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         m.Block sBuf sCap) ∗
      (ptsTo (c.recPtr + 32#64) .full raw336 -∗
        (ptsTo (c.recPtr + 32#64) .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
          SessionTail320Own m.Block (c.recPtr + 48#64) .full sd)) ∗
      SessionRecordRawOwn m.Block c.recPtr .full (c.prev.eraseIdx idx) c.curr ∗
      ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur)) ⊢
    c.wp 29 [.i64 c.recPtr, .i64 (BitVec.ofNat 64 sCap), .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64)] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344Mem [ha680 [ha688U [ha1024 [hsRest [hrelBack [hrecEr [hsret [hbk hheap]]]]]]]]]]]]]]
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hsret hbk] as hfr3
  wp_steps
  v2_call_c c.mcs 5 g1 g1 (archiveCurrentStateInnerSpec m c.recPtr (c.prev.eraseIdx idx) c.curr paCur saCur)
    (archive_current_state_inner_atom_ok m c.codecs c.hmemmove c.recPtr (c.prev.eraseIdx idx) c.curr paCur saCur
      c.hrec_nz c.hrec_al c.hpl c.halloc c.hsess c.hrt c.hm)
    stack (dsimp only [archiveCurrentStateInnerSpec]; exact c.arch_le)
  dsimp only [archiveCurrentStateInnerSpec]
  iSplitL [hrecEr hheap]
  · iSplit; · exact ⟨rfl, c.hbnd_all.1, hpa_arch, hsa_arch⟩
    iFrame
  iIntros %_rarch ⟨%pa1, %sa1, %haPure, hrecArch, hheap⟩
  obtain ⟨_, hpa1, hsa1⟩ := haPure
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn, ptsToU64]
  iDestruct hrecArch as [%_h368 [hprevVec ⟨%tail336, %htPure, hrecTag, hrecTail⟩]]
  wp_steps
  wp_branch hnone; swap; · exfalso; simp [vecNoneNicheWord] at hnone
  iDestruct hfr3 as [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hsret hbk]
  iMod (forget_ptsTo htPure.2) with [hrecTail] as hrecTailU
  rw [show c.recPtr + BitVec.ofNat 64 (24 + 8) = c.recPtr + 32#64 by bv_omega]
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha680 ha688U ha1024 hsRest hrelBack hprevVec hrecTag hsret hbk hheap] as hfr4
  p062_memcpy raw336 hraw336 (c.recPtr + 32#64) (c.allocaBase 0 + 344#64) (bv_omega) (bv_omega) hrecTailU ha344Mem hrecTailMem
  iDestruct hfr4 as [ha0 ha8 ha16 ha24 ha680 ha688U ha1024 hsRest hrelBack hprevVec hrecTag hsret hbk hheap]
  iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
  iMaterialize hs9 as ⟨%pad7, %hpad7, hs9Mem⟩
  wp_steps; wp_jump
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length curIt)) with [ha0] as u0
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length endIt)) with [ha8] as u8
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 (idx + 1)))) with [ha16] as u16
  iMod (forget_ptsTo hraw336) with [ha344Mem] as u344
  iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length (BitVec.ofNat 64 sCap))) with [ha680] as u680
  iDestruct (ab0_rejoin_1032 (c.allocaBase 0)) with [u0 u8 u16 ha24 u344 u680 ha688U ha1024] as hab0
  iApplyWand hrelBack hrecTailMem as hrelOut
  iDestruct hrelOut as [hrecPair hrecTail320]
  iDestruct (show ptsTo (c.recPtr + 32#64) .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ⊢
      ptsToU64 ((c.recPtr + 0x18#64) + 8#64) .full sBuf ∗
      ptsToU64 ((c.recPtr + 0x18#64) + 16#64) .full (BitVec.ofNat 64 sd.localIdentityPublic.length) by
    rw [show (c.recPtr + 0x18#64) + 8#64 = c.recPtr + 32#64 by bv_omega,
        show (c.recPtr + 0x18#64) + 16#64 = c.recPtr + 40#64 by bv_omega]
    have h := (ptsToU64_pair_eq (c.recPtr + 32#64) sBuf (BitVec.ofNat 64 sd.localIdentityPublic.length)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h)
    with [hrecPair] as [hliBuf hliLen]
  have hpack_li := pack_rustVecU8Src (block := m.Block) (ptr := c.recPtr + 0x18#64) (bufPtr := sBuf)
    (dq := .full) (cap := sCap) (bs := sd.localIdentityPublic)
    ⟨by have := c.hrec368; bv_omega, hsLe, hs63, hsNe, hsBnd⟩
  simp only [↓reduceIte] at hpack_li
  iDestruct (hpack_li) with [hrecTag hliBuf hliLen hsRest] as hliOwn
  iApply (p062_return_32 c pa1 sa1 (by omega) (by omega))
  rw [hpm]; dsimp only
  iSplitL []; · iExact #hctx
  iSplitR [hbk hheap hab0]; swap; · iFrame
  iSplitR [hprevVec hliOwn hrecTail320]
  · dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
    iExists pad7; iSplit; · exact ⟨c.hsret16, hpad7⟩
    iFrame
  · dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320, show (c.recPtr + 0x18#64) + 0x18#64 = c.recPtr + 48#64 by bv_omega]
    iSplit; · exact c.hrec368
    iSplitL [hprevVec]; · unfold promoteOldPrev; iExact hprevVec
    iSplit; · have := c.hrec368; bv_omega
    iFrame

private theorem p062_promote_match_25 (bufPtr sBuf curIt endIt : BitVec 64)
    (pCap paCur saCur idx sCap : Nat) (sd : ProtoSessionData)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hidx : idx < c.prev.length)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, promoteOldPrev c.prev c.curr idx, some sd)) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 curIt) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 endIt) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         m.Block sBuf sCap) ∗
      SessionTail320Own m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
      (if pCap = 0 then emp
       else RustVecU8SliceOwn m.Block bufPtr .full c.prev ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
         m.Block bufPtr (24 * pCap)) ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paCur saCur)) ⊢
    c.wp 25 [.i64 (BitVec.ofNat 64 c.prev.length), .i64 (BitVec.ofNat 64 idx),
        .i64 bufPtr, .i64 c.recPtr, .i64 (BitVec.ofNat 64 sCap), .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64)] := by
  have hp_cap_ne0 : pCap ≠ 0 := by omega
  simp only [hp_cap_ne0, ↓reduceIte]
  have hab688_bnd : (c.allocaBase 0 + 688#64).toNat + 336 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hab344_bnd : (c.allocaBase 0 + 344#64).toNat + 336 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hrec32_bnd : (c.recPtr + 32#64).toNat + 336 ≤ 2 ^ 64 := by have := c.hrec368; bv_omega
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [ha680 [ha688 [ha696 [hsRest [hsTail [ha1024 [hpCap [hpBuf [hpLen [[hslice [hpU hpBlk]] [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]]]]]
  have hrel336 := reloc_pair
    (reloc_ptsTo .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)))
    (reloc_sessionTail320 m.Block .full sd) (c.allocaBase 0 + 688#64) (c.recPtr + 32#64)
    (by have := c.hrec368; simp only [List.length_append, AtomSep.Pure.leBytes64_length]; bv_omega)
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, BitVec.add_assoc] at hrel336
  iDestruct (show (ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length))) ⊢
      ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) by
    have h := ptsToU64_pair_eq (c.allocaBase 0 + 688#64) sBuf (BitVec.ofNat 64 sd.localIdentityPublic.length)
    simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h)
    with [ha688 ha696] as hpair688
  iDestruct (hrel336) with [hpair688 hsTail] as ⟨%raw336, %hraw336, hsrc336, hrelBack⟩
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha680 hsRest ha1024 hpCap hpBuf hpLen hslice hpU hpBlk hcurr hsret hbk hheap hrelBack] as hfr1
  wp_steps
  p062_memcpy raw336 hraw336 (c.allocaBase 0 + 344#64) (c.allocaBase 0 + 688#64) (bv_omega) (bv_omega) ha344 hsrc336 ha344Mem
  wp_steps
  wp_branch hcs
  · exfalso; simp only [AtomSep.conditionHolds_CS_subPState, decide_eq_true_eq] at hcs
    have hle_bv := BitVec.le_def.mp hcs
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hle_bv; omega
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha680 hsRest ha1024 hpCap hpBuf hpLen hslice hpU hpBlk hcurr hsret hbk hheap hrelBack]
  have hmadd : bufPtr + BitVec.ofNat 64 idx * BitVec.zeroExtend 64 24#32 = bufPtr + BitVec.ofNat 64 (24 * idx) :=
    mul24_madd_eq bufPtr (n := idx) (by omega)
  have hshl := mul24_shl_eq (n := c.prev.length - 1 - idx) (by omega)
  have hsub_len : BitVec.ofNat 64 c.prev.length + ~~~BitVec.ofNat 64 idx = BitVec.ofNat 64 (c.prev.length - 1 - idx) :=
    add_mvn_eq_sub (by omega) hidx
  have hshl_bv : ((BitVec.ofNat 64 (c.prev.length - 1 - idx) +
      BitVec.ofNat 64 (c.prev.length - 1 - idx) <<< 1) <<< 3) = BitVec.ofNat 64 (24 * (c.prev.length - 1 - idx)) :=
    BitVec.eq_of_toNat_eq (by rw [hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have hopen := slice_open_for_erase m.Block c.prev hidx bufPtr (by omega) (by omega)
  dsimp only at hopen
  iDestruct (hopen) with [hslice] as ⟨%eCap, %eBuf, %tailRaw, %hePure, heCap, heBuf, heLen, htailRaw, heRest, heraseBack⟩
  obtain ⟨_, heLe, he63, heNe, heBnd, htailLen⟩ := hePure
  dsimp only [ptsToU64]
  generalize helemEq : bufPtr + BitVec.ofNat 64 (24 * idx) = elemPtr
  wp_steps
  rw [hmadd, helemEq, hsub_len, hshl_bv]
  wp_steps
  iDestruct (show (ptsTo elemPtr .full (leBytes64 (BitVec.ofNat 64 eCap)) ∗
      ptsTo (elemPtr + 8#64) .full (leBytes64 eBuf) ∗
      ptsTo (elemPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev[idx].length)) ∗
      ptsTo (elemPtr + 24#64) .full tailRaw) ⊢
      ptsTo elemPtr .full ((leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
        leBytes64 (BitVec.ofNat 64 c.prev[idx].length)) ++ tailRaw) from
    Entails.of_eq (hdr24_join_tail elemPtr (BitVec.ofNat 64 eCap) eBuf
      (BitVec.ofNat 64 c.prev[idx].length) tailRaw (by rw [htailLen]; omega)))
    with [heCap heBuf heLen htailRaw] as hbufMove
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 hsrc336 hsRest ha1024 hpCap hpBuf hpLen heRest heraseBack hpU hpBlk hcurr hsret hbk hheap hrelBack] as hfr2
  v2_call_c c.mcs 3 g3 g1 (memmoveInBufSpec elemPtr ((leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++
      leBytes64 (BitVec.ofNat 64 c.prev[idx].length)) ++ tailRaw) 0 24)
    (c.hmemmove elemPtr _ 0 24) stack (exact Nat.zero_le _)
  dsimp only [memmoveInBufSpec]
  iSplitL [hbufMove]
  · iSplit
    · exact ⟨by simp, rfl,
        by simp [htailLen, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by simp [htailLen, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by simp [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by simp [htailLen]; rw [← helemEq]; bv_omega⟩
    iExact hbufMove
  iIntros %_mm [hbufMoved %_hmm]
  iDestruct hfr2 as [ha0 ha8 ha16 ha24 ha344Mem ha680 hsrc336 hsRest ha1024 hpCap hpBuf hpLen heRest heraseBack hpU hpBlk hcurr hsret hbk hheap hrelBack]
  have hlen_mm : (BitVec.ofNat 64 (24 * (c.prev.length - 1 - idx))).toNat = 24 * (c.prev.length - 1 - idx) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [hlen_mm, ← htailLen]
  have hclose := slice_close_after_erase m.Block c.prev hidx hpLe bufPtr hp24c hpBnd
    (leBytes64 (BitVec.ofNat 64 eCap) ++ leBytes64 eBuf ++ leBytes64 (BitVec.ofNat 64 c.prev[idx].length))
    tailRaw (by simp) htailLen
  dsimp only at hclose; rw [helemEq] at hclose
  iMod (hclose) with [hbufMoved heraseBack hpU] as [hsliceEr hpUEr]
  wp_steps
  rw [ofNat64_sub_one (by omega) (by omega), ← List.length_eraseIdx_of_lt hidx]
  iMod (forget_ptsTo hraw336) with [hsrc336] as ha688U
  iDestruct (show (ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 (c.prev.eraseIdx idx).length)) ∗
      RustVecU8SliceOwn m.Block bufPtr .full (c.prev.eraseIdx idx) ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (c.prev.eraseIdx idx).length)) (24 * (pCap - (c.prev.eraseIdx idx).length)) ∗
      m.Block bufPtr (24 * pCap) ∗ OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr) ⊢
      SessionRecordRawOwn m.Block c.recPtr .full (c.prev.eraseIdx idx) c.curr by
    iStart as [r0 [r1 [r2 [r3 [r4 [r5 r6]]]]]]
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
    iSplit; · exact c.hrec368
    iSplitR [r6]; swap; · iExact r6
    iExists pCap, bufPtr; simp only [hp_cap_ne0, ↓reduceIte]
    iSplit; · exact ⟨hhdr24, by rw [List.length_eraseIdx_of_lt hidx]; omega, hp63, hp24c, hpNe, hpAl, hpBnd⟩
    iFrame) with [hpCap hpBuf hpLen hsliceEr hpUEr hpBlk hcurr] as hrecEr
  -- Shared block B29..B31 after optional free of evicted element
  wp_branch he0
  · have hcap0 : eCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp he0
    subst hcap0; simp only [↓reduceIte]
    iApply (p062_promote_b29 c sBuf curIt endIt paCur saCur idx sCap sd raw336
      hsLe hs63 hsNe hsBnd hraw336 hab344_bnd hrec32_bnd hpa_arch hsa_arch hpa_out hsa_out hpm); iFrame
  · have hcap_ne0 : eCap ≠ 0 := fun h0 => by subst h0; simp at he0
    simp only [hcap_ne0, ↓reduceIte]
    iDestruct heRest as [heBs [heU heBlk]]
    wp_steps
    wp_branch hcmn; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero he63] at hcmn; cases hcmn
    iMod (forget_vec_data eBuf eCap c.prev[idx] heLe heBnd) with [heBs heU] as heBufU
    iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hrecEr hsret hbk] as hfr5
    wp_steps
    v2_call_c c.mcs 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block eBuf eCap paCur saCur m.freeStackNeed)
      (dealloc_no_refund_in_runtime_ctx m eBuf eCap paCur saCur c.hpl c.hrt c.hm)
      stack (dsimp only [freeBlockNoRefundSpec]; exact c.free_le)
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [heBufU heBlk hheap]
    · iSplit; · exact ⟨rfl, heNe⟩
      iFrame
    iIntros hheap
    wp_jump
    iDestruct hfr5 as [ha0 ha8 ha16 ha24 ha344Mem ha680 ha688U ha1024 hsRest hrelBack hrecEr hsret hbk]
    iApply (p062_promote_b29 c sBuf curIt endIt paCur saCur idx sCap sd raw336
      hsLe hs63 hsNe hsBnd hraw336 hab344_bnd hrec32_bnd hpa_arch hsa_arch hpa_out hsa_out hpm); iFrame

private theorem p062_iter_step_14 (bufPtr sBuf : BitVec 64) (pCap paCur saCur idx sCap : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8))) (sd : ProtoSessionData) (matched : Bool)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length)
    (hs344 : (c.allocaBase 0 + 680#64).toNat + 344 ≤ 2 ^ 64)
    (hs24 : (c.allocaBase 0 + 680#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem))
    (hdec : decodeSessionStructureAt 100 raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (hmatch : (sd.aliceBaseKey == c.bkBs) = matched)
    (h15 : ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd →
      sessionMatches c.ver c.bkBs sd = false →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 680#64) .full sd ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
      c.wp 15 [.i64 c.sretPtr, .i64 2#64, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
          .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)]) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         m.Block sBuf sCap) ∗
      RustVecU8Own m.Block ((c.allocaBase 0 + 704#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
    c.wp 14 [.i64 (if matched then 1#64 else 0#64), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 (BitVec.ofNat 64 idx), .i64 bufPtr, .i64 c.recPtr, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 sCap), .i64 (c.recPtr + 0x18#64), .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := by
  have hp_cap_ne0 : pCap ≠ 0 := by omega
  have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have hjoin_prev : (RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
      RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem) ⊢
      RustVecU8SliceOwn m.Block bufPtr .full c.prev := by
    have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) rem bufPtr (by rw [htake_len]; omega)
    rw [htake_len, ← hprev_eq] at ha; exact Entails.of_eq ha.symm
  have htail_focus := sessionTail320_focus_abk_ver m.Block (c.allocaBase 0 + 704#64) .full sd
  dsimp only [P062Ctx.wp, P062Ctx.recTail]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [h680 [h688 [h696 [hsRest [habk [hver [htailRest [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]]]]]]]
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344 h680 h688 h696 hsRest habk hver htailRest ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfr
  wp_steps
  v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
  dsimp only [subtleBlackBoxU8Spec]
  iSplitL []; · iPureIntro
  iIntros %rbb %hrbb
  wp_steps
  iDestruct hfr as [ha0 ha8 ha16 ha24 ha344 h680 h688 h696 hsRest habk hver htailRest ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
  wp_branch hnz
  · have hm_t : matched = true := by
      cases matched with | true => rfl | false => exfalso; rw [hrbb] at hnz; revert hnz; decide
    subst hm_t
    have hsm_t : sessionMatches c.ver c.bkBs sd = true := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, promoteOldPrev c.prev c.curr idx, some sd) := by
      rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_t]; rfl
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
    iDestruct (show (RustVecU8Own m.Block ((c.allocaBase 0 + 704#64) + 0x48#64) .full sd.aliceBaseKey ∗
        ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd) ⊢
        SessionTail320Own m.Block (c.allocaBase 0 + 704#64) .full sd by
      rw [htail_focus, show (c.allocaBase 0 + 704#64) + 0x130#64 = c.allocaBase 0 + 1008#64 by bv_omega]
      dsimp only [ptsToU32]; exact Entails.rfl) with [habk hver htailRest] as hsTail
    simp only [hp_cap_ne0, ↓reduceIte]
    iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
    iDestruct (hjoin_prev) with [hsl1 hsl2] as hsliceAll
    iApply (p062_promote_match_25 c bufPtr sBuf
      (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))
      pCap paCur saCur idx sCap sd hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hidx hsLe hs63 hsNe hsBnd
      hpa_arch hsa_arch hpa_out hsa_out hpm_t)
    simp only [hp_cap_ne0, ↓reduceIte]; iFrame
  · have hm_f : matched = false := by
      cases matched with | false => rfl | true => exfalso; rw [hrbb] at hnz; revert hnz; decide
    subst hm_f
    have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
    iDestruct (p062_pack_ss680 m.Block (c.allocaBase 0) sBuf sCap sd hs344 hs24 hsLe hs63 hsNe hsBnd)
      with [h680 h688 h696 hsRest habk hver htailRest] as hsd
    iApply (h15 sd hdec hsm_f); dsimp only [P062Ctx.recTail]; iFrame

private theorem p062_iter_step_19 (bufPtr sBuf : BitVec 64) (pCap paCur saCur idx sCap : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8))) (sd : ProtoSessionData)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length)
    (hs344 : (c.allocaBase 0 + 680#64).toNat + 344 ≤ 2 ^ 64)
    (hs24 : (c.allocaBase 0 + 680#64).toNat + 24 ≤ 2 ^ 64)
    (hsLe : sd.localIdentityPublic.length ≤ sCap) (hs63 : sCap < 2 ^ 63)
    (hsNe : sBuf ≠ 0#64) (hsBnd : sBuf.toNat + sCap ≤ 2 ^ 64)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem))
    (hdec : decodeSessionStructureAt 100 raw = some sd)
    (hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true)
    (h15 : ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd → sessionMatches c.ver c.bkBs sd = false →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 680#64) .full sd ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
      c.wp 15 [.i64 c.sretPtr, .i64 2#64, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
          .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)]) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
      ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf) ∗
      ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
      (if sCap = 0 then emp
       else ptsTo sBuf .full sd.localIdentityPublic ∗
         ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
         m.Block sBuf sCap) ∗
      RustVecU8Own m.Block (c.allocaBase 0 + 776#64) .full sd.aliceBaseKey ∗
      ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
    c.wp 19 [.i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 (BitVec.ofNat 64 idx), .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 sCap), .i64 (c.recPtr + 0x18#64), .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver)))] := by
  dsimp only [P062Ctx.wp, P062Ctx.recTail]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24U [ha344U [h680 [h688 [h696 [hsRest [habk [hver [htailRest [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]]]]]]]
  iDestruct (p062_unpack_vec_u8 m.Block (c.allocaBase 0 + 776#64) (c.allocaBase 0 + 784#64) (c.allocaBase 0 + 792#64)
      sd.aliceBaseKey (by bv_omega) (by bv_omega))
    with [habk] as ⟨%aCap, %aBuf, %haPure, haCap, haBuf, haLen, haRest⟩
  obtain ⟨ha24_b, haLe, ha63, haNe, haBnd⟩ := haPure
  have hpack_abk : (ptsTo (c.allocaBase 0 + 776#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
      ptsTo (c.allocaBase 0 + 784#64) .full (leBytes64 aBuf) ∗
      ptsTo (c.allocaBase 0 + 792#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
      (if aCap = 0 then emp
       else ptsTo aBuf .full sd.aliceBaseKey ∗
         ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
         m.Block aBuf aCap)) ⊢
      RustVecU8Own m.Block ((c.allocaBase 0 + 704#64) + 0x48#64) .full sd.aliceBaseKey := by
    rw [show (c.allocaBase 0 + 704#64) + 0x48#64 = c.allocaBase 0 + 776#64 by bv_omega]
    have h := pack_rustVecU8Src (block := m.Block) (ptr := c.allocaBase 0 + 776#64)
      (bufPtr := aBuf) (dq := .full) (cap := aCap) (bs := sd.aliceBaseKey) ⟨ha24_b, haLe, ha63, haNe, haBnd⟩
    simp only [↓reduceIte, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
  wp_steps
  wp_branch hlen_ne
  · have hneq : sd.aliceBaseKey.length ≠ c.bkBs.length := by intro heq; simp [heq] at hlen_ne
    have hbf : (sd.aliceBaseKey == c.bkBs) = false :=
      beq_false_of_ne fun h => hneq (congrArg List.length h)
    have hcs0 : BitVec.zeroExtend 64
        (if ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 c.bkBs.length) (BitVec.ofNat 64 sd.aliceBaseKey.length)) = true
         then 0#32 else 0#32 + 1#32) = 0#64 := by rw [hlen_ne]; rfl
    rw [hcs0]
    iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
    iApply (p062_iter_step_14 c bufPtr sBuf pCap paCur saCur idx sCap raw rem sd false
      hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hprev_eq hidx hs344 hs24 hsLe hs63 hsNe hsBnd
      hpa_arch hsa_arch hpa_out hsa_out hpm hdec hv_t hbf h15); dsimp only [P062Ctx.recTail]; iFrame
  · have hlen_eq : sd.aliceBaseKey.length = c.bkBs.length := by
      have := c.hbk63
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hlen_ne
      have hto := congrArg BitVec.toNat hlen_ne
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
      exact hto.symm
    wp_branch hlen0
    · have hb0 : c.bkBs.length = 0 := (ofNat64_eq_zero_iff (by have := c.hbk63; omega)).mp hlen0
      have habk0 : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hbk0 : c.bkBs = [] := List.eq_nil_of_length_eq_zero hb0
      have hbt : (sd.aliceBaseKey == c.bkBs) = true := by rw [habk0, hbk0]; rfl
      have hcs1 : BitVec.zeroExtend 64
          (if ConditionHolds .NE (AtomSep.subPState (BitVec.ofNat 64 c.bkBs.length) (BitVec.ofNat 64 sd.aliceBaseKey.length)) = true
           then 0#32 else 0#32 + 1#32) = 1#64 := by rw [hlen_ne]; rfl
      rw [hcs1]
      iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
      iApply (p062_iter_step_14 c bufPtr sBuf pCap paCur saCur idx sCap raw rem sd true
        hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hprev_eq hidx hs344 hs24 hsLe hs63 hsNe hsBnd
        hpa_arch hsa_arch hpa_out hsa_out hpm hdec hv_t hbt h15); dsimp only [P062Ctx.recTail]; iFrame
    · have hpos : 0 < c.bkBs.length := by by_contra h0; simp [show c.bkBs.length = 0 by omega] at hlen0
      have haCap_ne0 : aCap ≠ 0 := by omega
      simp only [haCap_ne0, ↓reduceIte]
      iDestruct haRest as [haBs [haU haBlk]]
      wp_steps; wp_jump
      let frP : SepProp :=
        ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (BitVec.ofNat 64 sCap)) ∗
        ptsTo (c.allocaBase 0 + 688#64) .full (leBytes64 sBuf) ∗
        ptsTo (c.allocaBase 0 + 696#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
        (if sCap = 0 then emp
         else ptsTo sBuf .full sd.localIdentityPublic ∗
           ptsToUninit (sBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (sCap - sd.localIdentityPublic.length) ∗
           m.Block sBuf sCap) ∗
        ptsTo (c.allocaBase 0 + 1008#64) .full (leBytes32 sd.sessionVersion) ∗
        P062SessionTailRest m.Block (c.allocaBase 0 + 704#64) .full sd ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
        (if pCap = 0 then emp
         else RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
           RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem ∗
           ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
           m.Block bufPtr (24 * pCap)) ∗
        OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
        ptsToUninit c.sretPtr 16 ∗ m.Heap paCur saCur ∗
        ptsTo (c.allocaBase 0 + 776#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
        ptsTo (c.allocaBase 0 + 784#64) .full (leBytes64 aBuf) ∗
        ptsTo (c.allocaBase 0 + 792#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
        ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
        m.Block aBuf aCap
      iApply (p062_prev_ct_loop c (BitVec.ofNat 64 c.prev.length) (BitVec.ofNat 64 idx) bufPtr c.recPtr c.sretPtr
        (BitVec.ofNat 64 sCap) (c.recPtr + 0x18#64) 2#64
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver)))
        (BitVec.ofNat 64 c.bkBs.length) c.bkPtr frP
        c.bkBs sd.aliceBaseKey c.bkPtr aBuf true (List.ne_nil_of_length_pos hpos) hlen_eq (by have := c.hbk63; omega) c.hbk_bnd (by omega) ?_)
      · dsimp only [frP]; iFrame
      · dsimp only [frP]
        dsimp only [P062Ctx.wp]
        iStart as [#hctx [hbk [haBs [ha0 [ha8 [ha16 [ha24U [ha344U [h680 [h688 [h696 [hsRest [hver [htailRest [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hheap [haCap [haBuf [haLen [haU haBlk]]]]]]]]]]]]]]]]]]]]]]]]]]
        wp_jump
        rw [Bool.true_and, list_beq_symm]
        iDestruct (show (ptsTo (c.allocaBase 0 + 776#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
            ptsTo (c.allocaBase 0 + 784#64) .full (leBytes64 aBuf) ∗
            ptsTo (c.allocaBase 0 + 792#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
            ptsTo aBuf .full sd.aliceBaseKey ∗
            ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
            m.Block aBuf aCap) ⊢
            RustVecU8Own m.Block ((c.allocaBase 0 + 704#64) + 0x48#64) .full sd.aliceBaseKey by
          iStart as [x0 [x1 [x2 [x3 [x4 x5]]]]]; iApply (hpack_abk); simp only [haCap_ne0, ↓reduceIte]; iFrame)
          with [haCap haBuf haLen haBs haU haBlk] as habk
        iApply (p062_iter_step_14 c bufPtr sBuf pCap paCur saCur idx sCap raw rem sd (sd.aliceBaseKey == c.bkBs)
          hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hprev_eq hidx hs344 hs24 hsLe hs63 hsNe hsBnd
          hpa_arch hsa_arch hpa_out hsa_out hpm hdec hv_t rfl h15); dsimp only [P062Ctx.recTail]; iFrame

private theorem p062_iter_step_16_some (bufPtr headWord : BitVec 64) (pCap paCur saCur idx : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8))) (sd : ProtoSessionData)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem))
    (hdec : decodeSessionStructureAt 100 raw = some sd)
    (h15 : ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd →
      sessionMatches c.ver c.bkBs sd = false →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 680#64) .full sd ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
      c.wp 15 [.i64 c.sretPtr, .i64 2#64, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
          .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)]) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      P062StepOut m.Block (c.allocaBase 0) headWord (some sd) ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
    c.wp 16 [.i64 headWord, .i64 c.sretPtr, .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)] := by
  have hidx_add1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  dsimp only [P062Ctx.wp, P062Ctx.recTail]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [hstep [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]
  iDestruct (p062_split_ab344 (c.allocaBase 0)) with [ha344] as [ha344_320 ha664_16]
  dsimp only [P062StepOut]
  iDestruct hstep as ⟨%sCap, %sBuf, %hsPure, h680, h688, h696, hsRest, hsTail⟩
  obtain ⟨hhead, hs344, hs24, hsLe, hs63, hsNe, hsBnd⟩ := hsPure; subst hhead
  iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0 + 704#64) (c.allocaBase 0 + 704#64) (by have := c.hab0; bv_omega))
    with [hsTail] as ⟨%tail320, %htail320, h704, htailBack⟩
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 hsRest htailBack ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfr1
  p062_memcpy tail320 htail320 (c.allocaBase 0 + 344#64) (c.allocaBase 0 + 704#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha344_320 h704 ha344Mem
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 hsRest htailBack ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
  wp_steps
  wp_branch hidx_ovf; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero (by omega)] at hidx_ovf; cases hidx_ovf
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 hsRest htailBack ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfr2
  p062_memcpy tail320 htail320 (c.allocaBase 0 + 24#64) (c.allocaBase 0 + 344#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha24 ha344Mem ha24Mem
  iDestruct hfr2 as [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 hsRest htailBack ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
  wp_steps
  wp_branch hnone; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hs63] at hnone; cases hnone
  iMod (forget_ptsTo htail320) with [h704] as h704U
  wp_steps
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfrOuter
  iDestruct (Entails.rfl) with [ha344Mem ha664_16 h680 h688 h696 hsRest htailBack] as hfr3
  p062_memcpy tail320 htail320 (c.allocaBase 0 + 704#64) (c.allocaBase 0 + 24#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) h704U ha24Mem h704Mem
  iDestruct hfr3 as [ha344Mem ha664_16 h680 h688 h696 hsRest htailBack]
  iMod (forget_ptsTo htail320) with [ha24Mem] as ha24U
  iMod (forget_ptsTo htail320) with [ha344Mem] as ha344_320
  iDestruct (p062_join_ab344 (c.allocaBase 0)) with [ha344_320 ha664_16] as ha344U
  iApplyWand htailBack h704Mem as hsTail
  have htail_focus := sessionTail320_focus_abk_ver m.Block (c.allocaBase 0 + 704#64) .full sd
  iDestruct (Entails.of_eq htail_focus) with [hsTail] as [habk [hver htailRest]]
  dsimp only [ptsToU32]
  rw [show (c.allocaBase 0 + 704#64) + 0x130#64 = c.allocaBase 0 + 1008#64 by bv_omega, hidx_add1]
  wp_steps
  iDestruct hfrOuter as [ha0 ha8 ha16 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
  have htr_ver : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))) =
      BitVec.ofNat 32 c.ver := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  rw [htr_ver]
  wp_branch hver_ne
  · have hv_f : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = false := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne] at hver_ne
      exact effVer_ne_of_bv (by simpa [AtomSep.conditionHolds_EQ_subPState] using hver_ne)
    have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_f]; rfl
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = (c.allocaBase 0 + 704#64) + 0x48#64 by bv_omega]
    iDestruct (p062_pack_ss680 m.Block (c.allocaBase 0) sBuf sCap sd hs344 hs24 hsLe hs63 hsNe hsBnd)
      with [h680 h688 h696 hsRest habk hver htailRest] as hsd
    iApply (h15 sd hdec hsm_f); dsimp only [P062Ctx.recTail]; iFrame
  · have hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hver_ne
      exact effVer_eq_of_bv (by simpa [AtomSep.conditionHolds_EQ_subPState] using hver_ne)
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (704 + 72) = c.allocaBase 0 + 776#64 by bv_omega]
    iApply (p062_iter_step_19 c bufPtr sBuf pCap paCur saCur idx sCap raw rem sd
      hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hprev_eq hidx hs344 hs24 hsLe hs63 hsNe hsBnd
      hpa_arch hsa_arch hpa_out hsa_out hpm hdec hv_t h15); dsimp only [P062Ctx.recTail]; iFrame

private theorem p062_iter_step_16 (bufPtr headWord : BitVec 64) (pCap paCur saCur idx : Nat)
    (raw : List (BitVec 8)) (rem : List (List (BitVec 8)))
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length)
    (hpa_arch : archiveCurrPhys c.curr ≤ paCur) (hsa_arch : archiveCurrSlots c.curr ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - archiveCurrPhys c.curr)
    (hsa_out : c.sa - c.sln ≤ saCur - archiveCurrSlots c.curr)
    (hpa_base : c.pa - c.pn ≤ paCur) (hsa_base : c.sa - c.sln ≤ saCur)
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem))
    (h15 : ∀ sd : ProtoSessionData, decodeSessionStructureAt 100 raw = some sd →
      sessionMatches c.ver c.bkBs sd = false →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 680#64) .full sd ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
      c.wp 15 [.i64 c.sretPtr, .i64 2#64, .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
          .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)]) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      P062StepOut m.Block (c.allocaBase 0) headWord (decodeSessionStructureAt 100 raw) ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
    c.wp 16 [.i64 headWord, .i64 c.sretPtr, .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)] := by
  cases hdec : decodeSessionStructureAt 100 raw with
  | some sd =>
    exact p062_iter_step_16_some c bufPtr headWord pCap paCur saCur idx raw rem sd
      hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd hprev_eq hidx hpa_arch hsa_arch hpa_out hsa_out hpm hdec h15
  | none =>
    have hp_cap_ne0 : pCap ≠ 0 := by omega
    have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
    have hjoin_prev : (RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
        RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem) ⊢
        RustVecU8SliceOwn m.Block bufPtr .full c.prev := by
      have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) rem bufPtr (by rw [htake_len]; omega)
      rw [htake_len, ← hprev_eq] at ha; exact Entails.of_eq ha.symm
    dsimp only [P062Ctx.wp, P062Ctx.recTail]
    iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [hstep [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]
    iDestruct (p062_split_ab344 (c.allocaBase 0)) with [ha344] as [ha344_320 ha664_16]
    dsimp only [P062StepOut, PrevIterNextOutOwn, ptsToU64]
    iDestruct hstep as [%hhead ⟨%sPtr, %sBs, %tail320, %hsPure, h680, h688, h696, h704, hstr⟩]
    subst hhead
    obtain ⟨hsnz, hslt63, hsbnd, htail320⟩ := hsPure
    rw [show (c.allocaBase 0 + 680#64) + 8#64 = c.allocaBase 0 + 688#64 by bv_omega,
        show (c.allocaBase 0 + 680#64) + 16#64 = c.allocaBase 0 + 696#64 by bv_omega,
        show (c.allocaBase 0 + 680#64) + 24#64 = c.allocaBase 0 + 704#64 by bv_omega]
    wp_steps
    iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 hstr ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfr1
    p062_memcpy tail320 htail320 (c.allocaBase 0 + 344#64) (c.allocaBase 0 + 704#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha344_320 h704 ha344Mem
    iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha664_16 h680 h688 h696 hstr ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
    wp_steps
    wp_branch hidx_ovf; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero (by omega)] at hidx_ovf; cases hidx_ovf
    wp_steps
    iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 hstr ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap] as hfr2
    p062_memcpy tail320 htail320 (c.allocaBase 0 + 24#64) (c.allocaBase 0 + 344#64) (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) ha24 ha344Mem ha24Mem
    iDestruct hfr2 as [ha0 ha8 ha16 ha664_16 h680 h688 h696 h704 hstr ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk hheap]
    wp_steps
    wp_branch hnone; swap; · exfalso; simp [vecNoneNicheWord] at hnone
    wp_steps; wp_jump
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha0] as u0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha8] as u8
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha16] as u16
    iMod (forget_ptsTo htail320) with [ha24Mem] as u24
    iMod (forget_ptsTo htail320) with [ha344Mem] as u344
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h680] as u680
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h688] as u688
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h696] as u696
    iMod (forget_ptsTo htail320) with [h704] as u704
    have hu336a : (ptsToUninit (c.allocaBase 0 + 344#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 664#64) 16) ⊢
        ptsToUninit (c.allocaBase 0 + 344#64) 336 := by
      have h := ptsToUninit_add (addr := c.allocaBase 0 + 344#64) (m := 320) (n := 16) (by decide)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact Entails.of_eq h.symm
    have hu336b : (ptsToUninit (c.allocaBase 0 + 688#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 696#64) 8 ∗
        ptsToUninit (c.allocaBase 0 + 704#64) 320) ⊢ ptsToUninit (c.allocaBase 0 + 688#64) 336 := by
      have sp := fun (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := a) (n := b) h
      have h : ptsToUninit (c.allocaBase 0 + 688#64) 336 =
          (ptsToUninit (c.allocaBase 0 + 688#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 696#64) 8 ∗
            ptsToUninit (c.allocaBase 0 + 704#64) 320) := by
        conv_lhs => rw [show (336 : Nat) = 8 + (8 + 320) from rfl, sp _ 8 _ (by decide), sp _ 8 _ (by decide)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact Entails.of_eq h.symm
    iDestruct (hu336a) with [u344 ha664_16] as u344_336
    iDestruct (hu336b) with [u688 u696 u704] as u688_336
    iDestruct (ab0_rejoin_1032 (c.allocaBase 0)) with [u0 u8 u16 u24 u344_336 u680 u688_336 ha1024] as hab0
    simp only [hp_cap_ne0, ↓reduceIte]
    iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
    iDestruct (hjoin_prev) with [hsl1 hsl2] as hsliceAll
    iApply (p062_return_32 c paCur saCur hpa_base hsa_base)
    have hpm_none : promoteMatch c.prev c.curr c.ver c.bkBs = none := by rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]
    rw [hpm_none]; dsimp only
    iSplitL []; · iExact #hctx
    iSplitR [hbk hheap hab0]; swap; · iFrame
    iExists c.prev, c.curr
    iSplitR [hpCap hpBuf hpLen hsliceAll hpU hpBlk hcurr]
    · dsimp only [PromoteMatchingResultOwn, ptsToU64]
      iExists sPtr, sBs; iSplit; · exact ⟨c.hsret16, hsnz, hslt63, hsbnd⟩
      iFrame
    · dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
      iSplit; · exact c.hrec368
      iSplitR [hcurr]; swap; · iExact hcurr
      iExists pCap, bufPtr; simp only [hp_cap_ne0, ↓reduceIte]
      iSplit; · exact ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
      iFrame

private theorem p062_iter_step_next (bufPtr : BitVec 64) (pCap : Nat)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (rem : List (List (BitVec 8))) (raw : List (BitVec 8)) (idx paCur saCur : Nat) (headWord : BitVec 64)
    (hprev_eq : c.prev = c.prev.take (idx + 1) ++ rem) (hidx : idx < c.prev.length)
    (hpa_in : Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) ≤ paCur)
    (hsa_in : Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) ≤ saCur)
    (hpa_out : c.pa - c.pn ≤ paCur - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem))
    (hsa_out : c.sa - c.sln ≤ saCur - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem))
    (hpm : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem))
    (hnext : ∀ (paN saN : Nat) (_rnext : BitVec 64),
      promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs (idx + 1) rem →
      paCur - prevNextPhys rem ≤ paN → saCur - prevNextSlots rem ≤ saN →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)) +
          (match rem with | [] => 0#64 | _ :: _ => 24#64))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 (idx + 1))) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        PrevIterNextOutOwn m.Block (c.allocaBase 0 + 680#64)
          (match rem with | [] => none | r :: _ => some (decodeSessionStructureAt 100 r)) ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
        RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
        RustVecU8SliceOwn m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
        m.Block bufPtr (24 * pCap) ∗
        OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
        ptsToUninit c.sretPtr 16 ∗ ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap paN saN)) ⊢
      VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (p062Cfg pl c.mcs) c.allocaBase
        [VDec.IR.Op.pure (VDec.IR.PureOp.allocaAddr 0 680) [],
          VDec.IR.Op.load MemWidth.X64 false true 0,
          VDec.IR.Op.pure (VDec.IR.PureOp.const64 2#64) [],
          VDec.IR.Op.pure VDec.IR.PureOp.add64 [1, 0],
          VDec.IR.Op.pure VDec.IR.PureOp.addFlags64 [2, 1]]
        [.i64 _rnext, .i64 (c.allocaBase 0), .i64 (c.allocaBase 0 + 680#64), .i64 (c.allocaBase 0 + 680#64),
          .i64 (c.recPtr + 0x18#64), .i64 c.recPtr, .i64 bufPtr, .i64 c.bkPtr,
          .i64 (BitVec.ofNat 64 c.prev.length), .i64 (BitVec.ofNat 64 c.bkBs.length),
          .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 2#64, .i64 c.sretPtr]
        (fun env' => VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (p062Cfg pl c.mcs)
          (fun nextBid nextArgs => wpBlock onExit (p062Cfg pl c.mcs) sessionRecordPromoteIR c.allocaBase c.retPost nextBid nextArgs c.tailPost)
          c.retPost GeneratedLean.VDec.SessionRecordPromoteDecomp.sessionRecordPromote_ir_15.term env'
          sessionRecordPromoteIR.allocas c.allocaBase c.tailPost)) :
    (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
      ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      P062StepOut m.Block (c.allocaBase 0) headWord (decodeSessionStructureAt 100 raw) ∗
      ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
      c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
    c.wp 16 [.i64 headWord, .i64 c.sretPtr, .i64 2#64,
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
        .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)] := by
  have hp_cap_ne0 : pCap ≠ 0 := by omega
  have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
  have hlen_rem : c.prev.length = (idx + 1) + rem.length := by
    have := congrArg List.length hprev_eq; rw [List.length_append, htake_len] at this; exact this
  have hmax_pL := Nat.le_max_left (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem)
  have hmax_pR := Nat.le_max_right (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem)
  have hmax_sL := Nat.le_max_left (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem)
  have hmax_sR := Nat.le_max_right (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem)
  refine p062_iter_step_16 c bufPtr headWord pCap paCur saCur idx raw rem hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
    hprev_eq hidx (Nat.le_trans hmax_pL hpa_in) (Nat.le_trans hmax_sL hsa_in)
    (Nat.le_trans hpa_out (Nat.sub_le_sub_left hmax_pL paCur))
    (Nat.le_trans hsa_out (Nat.sub_le_sub_left hmax_sL saCur))
    (by omega) (by omega) hpm fun sd hdec hsm_f => ?_
  have hpm_rem : promoteMatch c.prev c.curr c.ver c.bkBs =
      promoteMatchingLoop c.prev c.curr c.ver c.bkBs (idx + 1) rem := by
    rw [hpm]; dsimp only [promoteMatchingLoop]; rw [hdec]; dsimp only; rw [hsm_f]; rfl
  dsimp only [P062Ctx.wp, P062Ctx.recTail]
  iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [hsd [ha1024 [hpCap [hpBuf [hpLen [hpRest [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]
  simp only [hp_cap_ne0, ↓reduceIte]
  iDestruct hpRest as [hsl1 [hsl2 [hpU hpBlk]]]
  iDestruct (Entails.rfl) with [ha0 ha8 ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hsl2 hpU hpBlk hcurr hsret hbk] as hfr1
  wp_steps
  v2_call_c c.mcs 4 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.allocaBase 0 + 680#64) sd paCur saCur m.freeStackNeed)
    (drop_glue_session_structure_atom_ok m (c.allocaBase 0 + 680#64) sd paCur saCur c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueSessionStructureSpec]; exact c.drop_ss_le)
  dsimp only [dropGlueSessionStructureSpec]
  iSplitL [hsd hheap]
  · iSplit; · rfl
    iFrame
  iIntros [ha680U hheap]
  iDestruct hfr1 as [ha0 ha8 ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hsl2 hpU hpBlk hcurr hsret hbk]
  have hend_eq : (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + BitVec.ofNat 64 (24 * rem.length) =
      bufPtr + BitVec.ofNat 64 (24 * c.prev.length) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * (idx + 1) + 24 * rem.length = 24 * c.prev.length by omega]
  have hcur_bnd : (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))).toNat + 24 * rem.length ≤ 2 ^ 64 := by
    by_cases hrem0 : rem.length = 0
    · rw [hrem0]; simp only [Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
    · have hle_cap : 24 * (idx + 1) + 24 * rem.length ≤ 24 * pCap := by omega
      bv_omega
  have hpnb : PrevNextBounded rem := by
    cases rem with | nil => trivial | cons r' rs' => exact c.hbnd_all.2 r' (by rw [hprev_eq]; simp)
  have hpa_rem : promoteMatchLoopPhys c.curr rem ≤ paCur := Nat.le_trans hmax_pR hpa_in
  have hsa_rem : promoteMatchLoopSlots c.curr rem ≤ saCur := Nat.le_trans hmax_sR hsa_in
  have hpn_rem : prevNextPhys rem ≤ paCur := by
    cases rem with | nil => exact Nat.zero_le _ | cons r' rs' => dsimp only [prevNextPhys, promoteMatchLoopPhys] at hpa_rem ⊢; omega
  have hsn_rem : prevNextSlots rem ≤ saCur := by
    cases rem with | nil => exact Nat.zero_le _ | cons r' rs' => dsimp only [prevNextSlots, promoteMatchLoopSlots] at hsa_rem ⊢; omega
  iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hpU hpBlk hcurr hsret hbk] as hfr2
  wp_steps
  v2_call_c c.mcs 6 g2 g1 (previousSessionStatesNextSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0)
      (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem paCur saCur)
    (previous_session_states_next_atom_ok m c.codecs (c.allocaBase 0 + 680#64) (c.allocaBase 0)
      (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rem paCur saCur
      c.h169_nz c.hpl c.halloc c.hsess c.hro c.hfmt c.hrt c.hm)
    stack (dsimp only [previousSessionStatesNextSpec]; exact c.prev_le)
  dsimp only [previousSessionStatesNextSpec]
  iSplitL [ha680U ha0 ha8 hsl2 hheap]
  · iSplit; · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega, by omega, hcur_bnd, hpnb, hpn_rem, hsn_rem⟩
    dsimp only [ptsToU64]; rw [hend_eq]; iFrame
  iIntros %_rnext ⟨%paN, %saN, %hnextPure, h680Out, ha0, ha8, hslOut, hheap⟩
  obtain ⟨hpaN, hsaN⟩ := hnextPure
  iDestruct hfr2 as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hsl1 hpU hpBlk hcurr hsret hbk]
  iApply (hnext paN saN _rnext hpm_rem hpaN hsaN)
  dsimp only [ptsToU64]; rw [hend_eq]
  cases rem with
  | nil => rw [BitVec.add_zero]; iFrame
  | cons _ _ => iFrame

private theorem p062_iter_loop (bufPtr : BitVec 64) (pCap : Nat)
    (hhdr24 : c.recPtr.toNat + 24 ≤ 2 ^ 64)
    (hpLe : c.prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63) (hp24c : 24 * pCap < 2 ^ 63)
    (hpNe : bufPtr ≠ 0#64) (hpAl : bufPtr.toNat % 8 = 0) (hpBnd : bufPtr.toNat + 24 * pCap ≤ 2 ^ 64)
    (rem : List (List (BitVec 8))) :
    ∀ (raw : List (BitVec 8)) (idx paCur saCur : Nat) (headWord : BitVec 64),
      c.prev = c.prev.take (idx + 1) ++ rem → idx < c.prev.length →
      Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) ≤ paCur →
      Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) ≤ saCur →
      c.pa - c.pn ≤ paCur - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem) →
      c.sa - c.sln ≤ saCur - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem) →
      promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs idx (raw :: rem) →
      (□ ctx ∗ (ptsTo (c.allocaBase 0) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * (idx + 1)))) ∗
        ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length))) ∗
        ptsTo (c.allocaBase 0 + 16#64) .full (leBytes64 (BitVec.ofNat 64 idx)) ∗
        ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
        P062StepOut m.Block (c.allocaBase 0) headWord (decodeSessionStructureAt 100 raw) ∗
        ptsToUninit (c.allocaBase 0 + 1024#64) 8 ∗
        c.recTail bufPtr pCap idx rem paCur saCur)) ⊢
      c.wp 16 [.i64 headWord, .i64 c.sretPtr, .i64 2#64,
          .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
          .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 (BitVec.ofNat 64 c.prev.length),
          .i64 c.bkPtr, .i64 bufPtr, .i64 c.recPtr, .i64 (c.recPtr + 0x18#64)] := by
  induction rem with
  | nil =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    have hp_cap_ne0 : pCap ≠ 0 := by omega
    refine p062_iter_step_next c bufPtr pCap hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
      [] raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm fun paN saN _rnext hpm_rem hpaN hsaN => ?_
    dsimp only [P062Ctx.wp]
    iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [h680Out [ha1024 [hpCap [hpBuf [hpLen [hsl1 [hslOut [hpU [hpBlk [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]]]]
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]
    iDestruct h680Out as [h680 h688U]
    iClear hslOut
    wp_steps
    wp_branch heq2; swap; · exfalso; simp [prevIterNoneWord] at heq2
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha0] as u0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha8] as u8
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha16] as u16
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h680] as u680
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (680 + 8) = c.allocaBase 0 + 688#64 by bv_omega]
    iDestruct (ab0_rejoin_1032 (c.allocaBase 0)) with [u0 u8 u16 ha24 ha344 u680 h688U ha1024] as hab0
    have htake_all : c.prev.take (idx + 1) = c.prev := by conv_rhs => rw [hprev_eq]; simp
    rw [htake_all]
    iApply (p062_exhausted_12 c paN saN (by dsimp only [prevNextPhys] at hpaN; omega)
      (by dsimp only [prevNextSlots] at hsaN; omega) hpm_rem)
    iSplitL []; · iExact #hctx
    iSplitL [hsret]; · iExact hsret
    iSplitR [hbk hheap hab0]; swap; · iFrame
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
    iSplit; · exact c.hrec368
    iSplitR [hcurr]; swap; · iExact hcurr
    iExists pCap, bufPtr; simp only [hp_cap_ne0, ↓reduceIte]
    iSplit; · exact ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
    iFrame
  | cons rawNext remNext ih =>
    intro raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm
    have hp_cap_ne0 : pCap ≠ 0 := by omega
    have htake_len : (c.prev.take (idx + 1)).length = idx + 1 := List.length_take_of_le (by omega)
    have hpa_rem : promoteMatchLoopPhys c.curr (rawNext :: remNext) ≤ paCur :=
      Nat.le_trans (Nat.le_max_right _ _) hpa_in
    have hsa_rem : promoteMatchLoopSlots c.curr (rawNext :: remNext) ≤ saCur :=
      Nat.le_trans (Nat.le_max_right _ _) hsa_in
    refine p062_iter_step_next c bufPtr pCap hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
      (rawNext :: remNext) raw idx paCur saCur headWord hprev_eq hidx hpa_in hsa_in hpa_out hsa_out hpm fun paN saN _rnext hpm_rem hpaN hsaN => ?_
    dsimp only [P062Ctx.wp]
    iStart as [#hctx [ha0 [ha8 [ha16 [ha24 [ha344 [h680Out [ha1024 [hpCap [hpBuf [hpLen [hsl1 [hslOut [hpU [hpBlk [hcurr [hsret [hbk hheap]]]]]]]]]]]]]]]]]]
    dsimp only [ptsToU64, RustVecU8SliceOwn]
    iDestruct hslOut as [hrawVec hslRem]
    have hprev_len : c.prev.length = idx + 1 + (rawNext :: remNext).length := by
      have h := congrArg List.length hprev_eq; simp [htake_len] at h; omega
    have hnext_ptr : (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) + 24#64 = bufPtr + BitVec.ofNat 64 (24 * (idx + 2)) := by
      rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl,
          ← BitVec.ofNat_add, show 24 * (idx + 1) + 24 = 24 * (idx + 2) by omega]
    have htake_next : c.prev.take (idx + 2) = c.prev.take (idx + 1) ++ [rawNext] := by
      have hlt : idx + 1 < c.prev.length := by simp at hprev_len; omega
      rw [List.take_succ_eq_append_getElem hlt]
      have hget : c.prev[idx + 1] =
          (c.prev.take (idx + 1) ++ rawNext :: remNext)[idx + 1]'(by rw [← hprev_eq]; exact hlt) := by congr 1
      rw [hget, List.getElem_append_right (by rw [htake_len])]; simp [htake_len]
    have hprev_next : c.prev = c.prev.take (idx + 2) ++ remNext := by rw [htake_next, List.append_assoc]; exact hprev_eq
    rw [hnext_ptr]
    iDestruct (show (RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 1)) ∗
        RustVecU8Own m.Block (bufPtr + BitVec.ofNat 64 (24 * (idx + 1))) .full rawNext) ⊢
        RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take (idx + 2)) by
      have ha := rustVecU8SliceOwn_append m.Block .full (c.prev.take (idx + 1)) [rawNext] bufPtr (by rw [htake_len]; omega)
      rw [htake_len, ← htake_next] at ha; dsimp only [RustVecU8SliceOwn] at ha
      rw [AtomSep.sepConj_emp] at ha; exact Entails.of_eq ha.symm) with [hsl1 hrawVec] as hslNext
    have hpa_next_in : Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr remNext) ≤ paN := by
      dsimp only [promoteMatchLoopPhys, prevNextPhys] at hpa_rem hpaN ⊢; omega
    have hsa_next_in : Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr remNext) ≤ saN := by
      dsimp only [promoteMatchLoopSlots, prevNextSlots] at hsa_rem hsaN ⊢; omega
    have hpa_next_out : c.pa - c.pn ≤ paN - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr remNext) := by
      dsimp only [promoteMatchLoopPhys, prevNextPhys] at hpa_out hpaN ⊢
      simp only [Nat.max_def] at hpa_out ⊢
      split at hpa_out <;> split at hpa_out <;> split <;> omega
    have hsa_next_out : c.sa - c.sln ≤ saN - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr remNext) := by
      dsimp only [promoteMatchLoopSlots, prevNextSlots] at hsa_out hsaN ⊢
      simp only [Nat.max_def] at hsa_out ⊢
      split at hsa_out <;> split at hsa_out <;> split <;> omega
    cases hdecN : decodeSessionStructureAt 100 rawNext with
    | none =>
      dsimp only [PrevIterNextOutOwn, ptsToU64]
      iDestruct h680Out as ⟨%sPtrN, %sBsN, %tail320N, %hsPureN, h680, h688, h696, h704, hstrN⟩
      wp_steps
      wp_branch heq2; · exfalso; simp [vecNoneNicheWord] at heq2
      iDestruct (p062_pack_step_none m.Block (c.allocaBase 0) sPtrN sBsN tail320N rawNext hdecN hsPureN)
        with [h680 h688 h696 h704 hstrN] as hstepN
      iApply (ih rawNext (idx + 1) paN saN vecNoneNicheWord hprev_next (by simp at hprev_len; omega)
        hpa_next_in hsa_next_in hpa_next_out hsa_next_out hpm_rem)
      dsimp only [P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame
    | some sdN =>
      dsimp only [PrevIterNextOutOwn]
      iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.allocaBase 0 + 680#64) .full sdN))
        with [h680Out] as [%hs344N [hliN htailN]]
      iDestruct (p062_unpack_vec_u8 m.Block (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 688#64) (c.allocaBase 0 + 696#64)
          sdN.localIdentityPublic (by bv_omega) (by bv_omega))
        with [hliN] as ⟨%sCapN, %sBufN, %hsPureN, h680, h688, h696, hsRestN⟩
      obtain ⟨hs24N, hsLeN, hs63N, hsNeN, hsBndN⟩ := hsPureN
      wp_steps
      wp_branch heq2; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_two_ne_zero hs63N] at heq2; cases heq2
      iDestruct (p062_pack_step_some m.Block (c.allocaBase 0) sBufN sCapN sdN rawNext hdecN hs344N hs24N hsLeN hs63N hsNeN hsBndN)
        with [h680 h688 h696 hsRestN htailN] as hstepN
      iApply (ih rawNext (idx + 1) paN saN (BitVec.ofNat 64 sCapN) hprev_next (by simp at hprev_len; omega)
        hpa_next_in hsa_next_in hpa_next_out hsa_next_out hpm_rem)
      dsimp only [P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame

/-! ## 4. Top-Level Atom & Symbol Contracts (`P062`) -/

end P062Proofs1

private theorem p062_noGot : sessionRecordPromoteMachCFG.gotTargets = [] := by decide +kernel
private theorem p062_entry0 : sessionRecordPromoteMachCFG.entryOff = 0 := by decide +kernel
private theorem p062_allocas : sessionRecordPromoteIR.allocas = [1032] := rfl
private theorem p062_entry : sessionRecordPromoteIR.entry = 0 := rfl
private theorem p062_chkShape :
    VDec.V2.checkFnCallSpecShape sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
      gs4 g0 = true := by decide +kernel

section P062Proofs2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P062Ctx (ctx := ctx) m)

private theorem p062_start_iter_11 (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa)
    (hpm_loop : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 c.prev) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 11 [.i64 c.recPtr, .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64),
        .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
        .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
  iDestruct (show RustVecVecU8Own m.Block c.recPtr .full c.prev ⊢
      ∃ₛ pCap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜c.recPtr.toNat + 24 ≤ 2 ^ 64 ∧ c.prev.length ≤ pCap ∧ pCap < 2 ^ 63 ∧ 24 * pCap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 8 = 0 ∧ bufPtr.toNat + 24 * pCap ≤ 2 ^ 64⌝ ∗
        ptsTo c.recPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.recPtr + 8#64) .full (leBytes64 bufPtr) ∗
        ptsTo (c.recPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 c.prev.length)) ∗
        if pCap = 0 then emp
        else RustVecU8SliceOwn m.Block bufPtr .full c.prev ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)) (24 * (pCap - c.prev.length)) ∗
          m.Block bufPtr (24 * pCap) by
    dsimp only [RustVecVecU8Own, ptsToU64]; simp only [↓reduceIte]; exact Entails.rfl)
    with [hprevVec] as ⟨%pCap, %bufPtr, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩
  obtain ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  iDestruct (show ptsToUninit (c.allocaBase 0) 1032 ⊢
      ptsToUninit (c.allocaBase 0) 16 ∗ ptsToUninit (c.allocaBase 0 + 16#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 344 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8 by
    have sp := fun (q : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) => ptsToUninit_add (addr := q) (m := a) (n := b) h
    have h : ptsToUninit (c.allocaBase 0) 1032 =
        (ptsToUninit (c.allocaBase 0) 16 ∗ ptsToUninit (c.allocaBase 0 + 16#64) 8 ∗
          ptsToUninit (c.allocaBase 0 + 24#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 344#64) 336 ∗
          ptsToUninit (c.allocaBase 0 + 680#64) 344 ∗ ptsToUninit (c.allocaBase 0 + 1024#64) 8) := by
      conv_lhs => rw [show (1032 : Nat) = 16 + (8 + (320 + (336 + (344 + 8)))) from rfl,
        sp _ 16 _ (by decide), sp _ 8 _ (by decide), sp _ 320 _ (by decide), sp _ 336 _ (by decide), sp _ 344 _ (by decide)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact Entails.of_eq h) with [hab0Mem] as [ha0_16 [ha16 [ha24 [ha344 [ha680 ha1024]]]]]
  wp_steps
  have hrec16_eq : c.recPtr + 16#64 = (c.recPtr + 8#64) + 8#64 := by bv_omega
  rw [hrec16_eq]; generalize hrec8Eq : c.recPtr + 8#64 = rec8
  wp_steps; subst hrec8Eq
  rw [show (c.recPtr + 8#64) + 8#64 = c.recPtr + 16#64 by bv_omega]
  have hmadd : bufPtr + BitVec.ofNat 64 c.prev.length * BitVec.zeroExtend 64 24#32 = bufPtr + BitVec.ofNat 64 (24 * c.prev.length) :=
    mul24_madd_eq bufPtr (n := c.prev.length) (by omega)
  rw [hmadd]
  iApply (ipm_grab (P := ptsTo (c.allocaBase 0) .full (leBytes64 bufPtr) ∗
      ptsTo (c.allocaBase 0 + 8#64) .full (leBytes64 (bufPtr + BitVec.ofNat 64 (24 * c.prev.length)))))
  iFrame; iIntros [ha0 ha8]
  cases hprev : c.prev with
  | nil =>
    have hpn_prev : prevNextPhys [] ≤ c.pa := Nat.zero_le _
    have hsn_prev : prevNextSlots [] ≤ c.sa := Nat.zero_le _
    have hpnb : PrevNextBounded [] := trivial
    have hbuf0 : bufPtr.toNat + 24 * ([] : List (List (BitVec 8))).length ≤ 2 ^ 64 := by simp; exact Nat.le_of_lt bufPtr.isLt
    iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk] as hfr
    v2_call_c c.mcs 6 g2 g1 (previousSessionStatesNextSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0) bufPtr .full [] c.pa c.sa)
      (previous_session_states_next_atom_ok m c.codecs (c.allocaBase 0 + 680#64) (c.allocaBase 0) bufPtr .full [] c.pa c.sa
        c.h169_nz c.hpl c.halloc c.hsess c.hro c.hfmt c.hrt c.hm)
      stack (dsimp only [previousSessionStatesNextSpec]; exact c.prev_le)
    dsimp only [previousSessionStatesNextSpec]
    iSplitL [ha680 ha0 ha8 hheap]
    · iSplit; · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega, by decide, hbuf0, hpnb, hpn_prev, hsn_prev⟩
      dsimp only [ptsToU64, RustVecU8SliceOwn]; simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero]
      iSplitL [ha680]; · iExact ha680
      iSplitL [ha0]; · iExact ha0
      iSplitL [ha8]; · iExact ha8
      iSplitL []; · iPureIntro
      iExact hheap
    iIntros %_rn ⟨%paN, %saN, %hnp, h680Out, ha0, ha8, hslOut, hheap⟩
    iDestruct hfr as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpRest hcurr hsret hbk]
    dsimp only [PrevIterNextOutOwn, ptsToU64, RustVecU8SliceOwn]
    iDestruct h680Out as [h680 h688U]
    iClear hslOut
    wp_steps
    wp_branch hne2; · exfalso; simp [prevIterNoneWord] at hne2
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha0] as u0
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha8] as u8
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [ha16] as u16
    iMod (forget_ptsTo (AtomSep.Pure.leBytes64_length _)) with [h680] as u680
    rw [show c.allocaBase 0 + BitVec.ofNat 64 (680 + 8) = c.allocaBase 0 + 688#64 by bv_omega]
    iDestruct (ab0_rejoin_1032 (c.allocaBase 0)) with [u0 u8 u16 ha24 ha344 u680 h688U ha1024] as hab0
    iApply (p062_exhausted_12 c paN saN (by dsimp only [prevNextPhys] at hnp; omega)
      (by dsimp only [prevNextSlots] at hnp; omega) (by rw [hpm_loop, hprev]; rfl))
    iSplitL []; · iExact #hctx
    iSplitL [hsret]; · iExact hsret
    iSplitR [hbk hheap hab0]; swap; · iFrame
    dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
    iSplit; · exact c.hrec368
    iSplitR [hcurr]; swap; · iExact hcurr
    iExists pCap, bufPtr; iSplit; · exact ⟨hhdr24, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
    rw [hprev]; dsimp only [RustVecU8SliceOwn]; simp only [↓reduceIte]
    iFrame
  | cons raw0 rem0 =>
    have hpn_prev : prevNextPhys (raw0 :: rem0) ≤ c.pa := by
      have h1 := c.hpn; rw [hprev] at h1; dsimp only [prevNextPhys, promoteMatchLoopPhys] at h1 ⊢; omega
    have hsn_prev : prevNextSlots (raw0 :: rem0) ≤ c.sa := by
      have h1 := c.hsln; rw [hprev] at h1; dsimp only [prevNextSlots, promoteMatchLoopSlots] at h1 ⊢; omega
    have hpnb : PrevNextBounded (raw0 :: rem0) := by
      have h1 := c.hbnd_all.2; rw [hprev] at h1; exact h1 raw0 (by simp)
    have hp_cap_ne0 : pCap ≠ 0 := by rw [hprev] at hpLe; simp at hpLe; omega
    simp only [hp_cap_ne0, ↓reduceIte]
    iDestruct hpRest as [hslice [hpU hpBlk]]
    iDestruct (Entails.rfl) with [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpU hpBlk hcurr hsret hbk] as hfr
    v2_call_c c.mcs 6 g2 g1 (previousSessionStatesNextSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0) bufPtr .full (raw0 :: rem0) c.pa c.sa)
      (previous_session_states_next_atom_ok m c.codecs (c.allocaBase 0 + 680#64) (c.allocaBase 0) bufPtr .full (raw0 :: rem0) c.pa c.sa
        c.h169_nz c.hpl c.halloc c.hsess c.hro c.hfmt c.hrt c.hm)
      stack (dsimp only [previousSessionStatesNextSpec]; exact c.prev_le)
    dsimp only [previousSessionStatesNextSpec]
    iSplitL [ha680 ha0 ha8 hslice hheap]
    · iSplit; · exact ⟨rfl, rfl, by have := c.hab0; bv_omega, by have := c.hab0; omega, by rw [hprev] at hpLe; omega, by rw [hprev] at hpLe; omega, hpnb, hpn_prev, hsn_prev⟩
      dsimp only [ptsToU64]; iFrame
    iIntros %_rn ⟨%paN, %saN, %hnp, h680Out, ha0, ha8, hslOut, hheap⟩
    obtain ⟨hpaN, hsaN⟩ := hnp
    iDestruct hfr as [ha16 ha24 ha344 ha1024 hpCap hpBuf hpLen hpU hpBlk hcurr hsret hbk]
    dsimp only [ptsToU64, RustVecU8SliceOwn]
    iDestruct hslOut as [hraw0Vec hslRem0]
    iDestruct (show RustVecU8Own m.Block bufPtr .full raw0 ⊢ RustVecU8SliceOwn m.Block bufPtr .full (c.prev.take 1) by
      rw [hprev]; dsimp only [List.take, RustVecU8SliceOwn]; rw [AtomSep.sepConj_emp]; exact Entails.rfl) with [hraw0Vec] as hsl1
    have hprev_eq0 : c.prev = c.prev.take 1 ++ rem0 := by rw [hprev]; rfl
    have hidx0 : 0 < c.prev.length := by rw [hprev]; simp
    have hpm0 : promoteMatch c.prev c.curr c.ver c.bkBs = promoteMatchingLoop c.prev c.curr c.ver c.bkBs 0 (raw0 :: rem0) := by
      rw [← hprev]; exact hpm_loop
    have hpa0_in : Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem0) ≤ paN := by
      have h1 := c.hpn; rw [hprev] at h1; dsimp only [promoteMatchLoopPhys, prevNextPhys] at h1 hpaN ⊢; omega
    have hsa0_in : Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem0) ≤ saN := by
      have h1 := c.hsln; rw [hprev] at h1; dsimp only [promoteMatchLoopSlots, prevNextSlots] at h1 hsaN ⊢; omega
    have hpa0_out : c.pa - c.pn ≤ paN - Nat.max (archiveCurrPhys c.curr) (promoteMatchLoopPhys c.curr rem0) := by
      have h1 := c.hpn; rw [hprev] at h1; dsimp only [promoteMatchLoopPhys, prevNextPhys] at h1 hpaN ⊢; omega
    have hsa0_out : c.sa - c.sln ≤ saN - Nat.max (archiveCurrSlots c.curr) (promoteMatchLoopSlots c.curr rem0) := by
      have h1 := c.hsln; rw [hprev] at h1; dsimp only [promoteMatchLoopSlots, prevNextSlots] at h1 hsaN ⊢; omega
    rw [show (raw0 :: rem0).length = c.prev.length by rw [hprev]]
    cases hdec0 : decodeSessionStructureAt 100 raw0 with
    | none =>
      dsimp only [PrevIterNextOutOwn, ptsToU64]
      iDestruct h680Out as ⟨%sPtr0, %sBs0, %tail3200, %hsPure0, h680, h688, h696, h704, hstr0⟩
      wp_steps
      wp_branch hne2; swap; · exfalso; simp [vecNoneNicheWord] at hne2
      wp_steps; wp_jump
      iDestruct (p062_pack_step_none m.Block (c.allocaBase 0) sPtr0 sBs0 tail3200 raw0 hdec0 hsPure0)
        with [h680 h688 h696 h704 hstr0] as hstep0
      iApply (p062_iter_loop c bufPtr pCap hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
        rem0 raw0 0 paN saN vecNoneNicheWord hprev_eq0 hidx0 hpa0_in hsa0_in hpa0_out hsa0_out hpm0)
      dsimp only [P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame
    | some sd0 =>
      dsimp only [PrevIterNextOutOwn]
      iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.allocaBase 0 + 680#64) .full sd0))
        with [h680Out] as [%hs3440 [hli0 htail0]]
      iDestruct (p062_unpack_vec_u8 m.Block (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 688#64) (c.allocaBase 0 + 696#64)
          sd0.localIdentityPublic (by bv_omega) (by bv_omega))
        with [hli0] as ⟨%sCap0, %sBuf0, %hsPure0, h680, h688, h696, hsRest0⟩
      obtain ⟨hs240, hsLe0, hs630, hsNe0, hsBnd0⟩ := hsPure0
      wp_steps
      wp_branch hne2
      · wp_steps; wp_jump
        iDestruct (p062_pack_step_some m.Block (c.allocaBase 0) sBuf0 sCap0 sd0 raw0 hdec0 hs3440 hs240 hsLe0 hs630 hsNe0 hsBnd0)
          with [h680 h688 h696 hsRest0 htail0] as hstep0
        iApply (p062_iter_loop c bufPtr pCap hhdr24 hpLe hp63 hp24c hpNe hpAl hpBnd
          rem0 raw0 0 paN saN (BitVec.ofNat 64 sCap0) hprev_eq0 hidx0 hpa0_in hsa0_in hpa0_out hsa0_out hpm0)
        dsimp only [P062Ctx.recTail]; simp only [hp_cap_ne0, ↓reduceIte]; iFrame
      · exfalso; simp only [AtomSep.conditionHolds_NE_addPState, bne_eq_false_iff_eq] at hne2
        have h := ofNat64_add_two_ne_zero hs630; rw [hne2] at h; cases h

private theorem p062_curr_some_b0 (sd : ProtoSessionData)
    (hcurr_eq : c.curr = some sd)
    (hpa_in : c.pn ≤ c.pa) (hsa_in : c.sln ≤ c.sa) :
    (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗
      RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full (some sd) ∗
      ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
    c.wp 0 [.i64 c.sretPtr, .i64 c.recPtr, .i64 (BitVec.ofNat 64 c.ver), .i64 c.bkPtr,
         .i64 (BitVec.ofNat 64 c.bkBs.length)] := by
  dsimp only [P062Ctx.wp]
  iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
  dsimp only [OptSessionStructureOwn]
  iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.recPtr + 0x18#64) .full sd))
    with [hcurr] as [%hc344 [hcli hctail]]
  iDestruct (p062_unpack_vec_u8 m.Block (c.recPtr + 0x18#64) ((c.recPtr + 0x18#64) + 8#64) ((c.recPtr + 0x18#64) + 16#64)
      sd.localIdentityPublic rfl rfl)
    with [hcli] as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
  obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
  wp_steps
  wp_branch heq1; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at heq1; cases heq1
  have hpack_cli := pack_rustVecU8Src (block := m.Block) (ptr := c.recPtr + 0x18#64) (bufPtr := cBuf)
    (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic) ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩
  simp only [↓reduceIte, ptsToU64] at hpack_cli
  rw [show c.recPtr + BitVec.ofNat 64 (24 + 8) = (c.recPtr + 0x18#64) + 8#64 by bv_omega,
      show c.recPtr + BitVec.ofNat 64 (24 + 16) = (c.recPtr + 0x18#64) + 16#64 by bv_omega,
      show c.recPtr + BitVec.ofNat 64 (24 + 24) = (c.recPtr + 0x18#64) + 0x18#64 by bv_omega]
  iDestruct (hpack_cli) with [hcCap hcBuf hcLen hcRest] as hcli
  have htail_focus := sessionTail320_focus_abk_ver m.Block ((c.recPtr + 0x18#64) + 0x18#64) .full sd
  iDestruct (Entails.of_eq htail_focus) with [hctail] as [habk [hver htailRest]]
  dsimp only [ptsToU32]
  rw [show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 0x160#64 by bv_omega]
  have hpack_curr : (RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
      RustVecU8Own m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full sd.aliceBaseKey ∗
      ptsTo (c.recPtr + 0x160#64) .full (leBytes32 sd.sessionVersion) ∗
      P062SessionTailRest m.Block (c.recPtr + BitVec.ofNat 64 (24 + 24)) .full sd) ⊢
      OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr := by
    rw [show c.recPtr + BitVec.ofNat 64 (24 + 24) = (c.recPtr + 0x18#64) + 0x18#64 by bv_omega, hcurr_eq]
    iStart as [x0 [x1 [x2 x3]]]
    dsimp only [OptSessionStructureOwn]
    rw [sessionStructure_eq_head_tail320, htail_focus, show ((c.recPtr + 0x18#64) + 0x18#64) + 0x130#64 = c.recPtr + 0x160#64 by bv_omega]
    iSplit; · exact hc344
    dsimp only [ptsToU32]; iFrame
  have htr_ver : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))) =
      BitVec.ofNat 32 c.ver := by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  wp_steps; rw [htr_ver]
  wp_branch hver_ne
  · have hv_f : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = false := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_iff_ne] at hver_ne
      exact effVer_ne_of_bv (by simpa [AtomSep.conditionHolds_EQ_subPState] using hver_ne)
    have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_f]; rfl
    rw [show c.recPtr + BitVec.ofNat 64 (24 + 24 + 72) = ((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64 by bv_omega]
    iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
    iApply (p062_start_iter_11 c hpa_in hsa_in (by rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_f]; rfl)); iFrame
  · have hv_t : (effectiveSessionVersion sd == BitVec.ofNat 32 c.ver) = true := by
      simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hver_ne
      exact effVer_eq_of_bv (by simpa [AtomSep.conditionHolds_EQ_subPState] using hver_ne)
    have h9 : sessionMatches c.ver c.bkBs sd = true →
        (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
          OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
          ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
        c.wp 9 [.i64 c.sretPtr] := by
      intro hsm_t
      dsimp only [P062Ctx.wp]
      iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
      iDestruct (split_sret16 c.sretPtr) with [hsret] as [hs0 [hs8 hs9]]
      iMaterialize hs9 as ⟨%pad7, %hpad7, hs9Mem⟩
      wp_steps; wp_jump
      iApply (p062_return_32 c c.pa c.sa (Nat.sub_le _ _) (Nat.sub_le _ _))
      have hpm_t : promoteMatch c.prev c.curr c.ver c.bkBs = some (true, c.prev, c.curr) := by
        rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_t]; rfl
      rw [hpm_t]; dsimp only
      iSplitL []; · iExact #hctx
      iSplitR [hbk hheap hab0Mem]; swap; · iFrame
      iSplitR [hprevVec hcurr]
      · dsimp only [PromoteMatchingResultOwn, ptsToU64, ptsToU8]
        iExists pad7; iSplit; · exact ⟨c.hsret16, hpad7⟩
        iFrame
      · dsimp only [SessionRecordRawOwn]; iSplit; · exact c.hrec368
        iFrame
    have h8 : ∀ (matched : Bool), (sd.aliceBaseKey == c.bkBs) = matched →
        (□ ctx ∗ (ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
          OptSessionStructureOwn m.Block (c.recPtr + 0x18#64) .full c.curr ∗
          ptsTo c.bkPtr c.dqBk c.bkBs ∗ m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032)) ⊢
        c.wp 8 [.i64 (if matched then 1#64 else 0#64), .i64 c.recPtr, .i64 c.sretPtr, .i64 (c.recPtr + 0x18#64),
            .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver))),
            .i64 (BitVec.ofNat 64 c.bkBs.length), .i64 c.bkPtr] := by
      intro matched hmatch
      dsimp only [P062Ctx.wp]
      iStart as [#hctx [hsret [hprevVec [hcurr [hbk [hheap hab0Mem]]]]]]
      wp_steps
      v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
      dsimp only [subtleBlackBoxU8Spec]
      iSplitL []; · iPureIntro
      iIntros %rbb %hrbb
      wp_steps
      wp_branch hz
      · have hm_f : matched = false := by cases matched with | false => rfl | true => exfalso; rw [hrbb] at hz; simp at hz
        subst hm_f
        have hsm_f : sessionMatches c.ver c.bkBs sd = false := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
        iApply (p062_start_iter_11 c hpa_in hsa_in (by rw [hcurr_eq]; dsimp only [promoteMatch]; rw [hsm_f]; rfl)); iFrame
      · have hm_t : matched = true := by cases matched with | true => rfl | false => exfalso; rw [hrbb] at hz; simp at hz
        subst hm_t
        have hsm_t : sessionMatches c.ver c.bkBs sd = true := by dsimp only [sessionMatches]; rw [hv_t, hmatch]; rfl
        iApply (h9 hsm_t); iFrame
    rw [show c.recPtr + BitVec.ofNat 64 (24 + 24 + 72) = c.recPtr + 0x78#64 by bv_omega]
    iDestruct (p062_unpack_vec_u8 m.Block (c.recPtr + 0x78#64) (c.recPtr + 0x80#64) (c.recPtr + 0x88#64)
        sd.aliceBaseKey (by bv_omega) (by bv_omega))
      with [habk] as ⟨%aCap, %aBuf, %haPure, haCap, haBuf, haLen, haRest⟩
    obtain ⟨ha24, haLe, ha63, haNe, haBnd⟩ := haPure
    have hpack_abk : (ptsTo (c.recPtr + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
        ptsTo (c.recPtr + 0x80#64) .full (leBytes64 aBuf) ∗
        ptsTo (c.recPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
        (if aCap = 0 then emp
         else ptsTo aBuf .full sd.aliceBaseKey ∗
           ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
           m.Block aBuf aCap)) ⊢
        RustVecU8Own m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full sd.aliceBaseKey := by
      rw [show ((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64 = c.recPtr + 0x78#64 by bv_omega]
      have h := pack_rustVecU8Src (block := m.Block) (ptr := c.recPtr + 0x78#64)
        (bufPtr := aBuf) (dq := .full) (cap := aCap) (bs := sd.aliceBaseKey) ⟨ha24, haLe, ha63, haNe, haBnd⟩
      simp only [↓reduceIte, ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at h; exact h
    wp_steps
    wp_branch hlen_ne
    · have hneq : sd.aliceBaseKey.length ≠ c.bkBs.length := by intro heq; simp [heq] at hlen_ne
      have hbf : (sd.aliceBaseKey == c.bkBs) = false := beq_false_of_ne fun h => hneq (congrArg List.length h)
      iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
      iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
      wp_steps; wp_jump
      iApply (h8 false hbf); iFrame
    · have hlen_eq : sd.aliceBaseKey.length = c.bkBs.length := by
        simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at hlen_ne
        have hto := congrArg BitVec.toNat hlen_ne
        have hbk63 := c.hbk63
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hto
        exact hto.symm
      wp_branch hlen0
      · have hb0 : c.bkBs.length = 0 := (ofNat64_eq_zero_iff (by have := c.hbk63; omega)).mp hlen0
        have habk0 : sd.aliceBaseKey = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hbk0 : c.bkBs = [] := List.eq_nil_of_length_eq_zero hb0
        have hsm_t : sessionMatches c.ver c.bkBs sd = true := by dsimp only [sessionMatches]; rw [hv_t, habk0, hbk0]; rfl
        iDestruct (hpack_abk) with [haCap haBuf haLen haRest] as habk
        iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
        wp_steps
        v2_call_c c.mcs 0 g1 g1 subtleBlackBoxU8Spec c.hbb stack (dsimp only [subtleBlackBoxU8Spec]; exact c.bb_le)
        dsimp only [subtleBlackBoxU8Spec]
        iSplitL []; · iPureIntro
        iIntros %rbb %hrbb
        wp_steps
        wp_branch hnz; · iApply (h9 hsm_t); iFrame
        · exfalso; rw [hrbb] at hnz; simp at hnz
      · have hpos : 0 < c.bkBs.length := by by_contra h0; simp [show c.bkBs.length = 0 by omega] at hlen0
        have haCap_ne0 : aCap ≠ 0 := by omega
        simp only [haCap_ne0, ↓reduceIte]
        iDestruct haRest as [haBs [haU haBlk]]
        wp_steps; wp_jump
        let frC : SepProp :=
          ptsToUninit c.sretPtr 16 ∗ RustVecVecU8Own m.Block c.recPtr .full c.prev ∗
          m.Heap c.pa c.sa ∗ ptsToUninit (c.allocaBase 0) 1032 ∗
          RustVecU8Own m.Block (c.recPtr + 0x18#64) .full sd.localIdentityPublic ∗
          ptsTo (c.recPtr + 0x160#64) .full (leBytes32 sd.sessionVersion) ∗
          P062SessionTailRest m.Block (c.recPtr + BitVec.ofNat 64 (24 + 24)) .full sd ∗
          ptsTo (c.recPtr + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
          ptsTo (c.recPtr + 0x80#64) .full (leBytes64 aBuf) ∗
          ptsTo (c.recPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
          ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
          m.Block aBuf aCap
        iApply (p062_curr_ct_loop c c.recPtr c.sretPtr (c.recPtr + 0x18#64)
          (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.ver)))
          (BitVec.ofNat 64 c.bkBs.length) c.bkPtr frC
          c.bkBs sd.aliceBaseKey c.bkPtr aBuf true (List.ne_nil_of_length_pos hpos) hlen_eq
          (by have := c.hbk63; omega) c.hbk_bnd (by omega) ?_)
        · dsimp only [frC]; iFrame
        · dsimp only [frC]
          dsimp only [P062Ctx.wp]
          iStart as [#hctx [hbk [haBs [hsret [hprevVec [hheap [hab0Mem [hcli [hver [htailRest [haCap [haBuf [haLen [haU haBlk]]]]]]]]]]]]]]
          wp_jump
          rw [Bool.true_and, list_beq_symm]
          iDestruct (show (ptsTo (c.recPtr + 0x78#64) .full (leBytes64 (BitVec.ofNat 64 aCap)) ∗
              ptsTo (c.recPtr + 0x80#64) .full (leBytes64 aBuf) ∗
              ptsTo (c.recPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 sd.aliceBaseKey.length)) ∗
              ptsTo aBuf .full sd.aliceBaseKey ∗
              ptsToUninit (aBuf + BitVec.ofNat 64 sd.aliceBaseKey.length) (aCap - sd.aliceBaseKey.length) ∗
              m.Block aBuf aCap) ⊢
              RustVecU8Own m.Block (((c.recPtr + 0x18#64) + 0x18#64) + 0x48#64) .full sd.aliceBaseKey by
            iStart as [x0 [x1 [x2 [x3 [x4 x5]]]]]; iApply (hpack_abk); simp only [haCap_ne0, ↓reduceIte]; iFrame)
            with [haCap haBuf haLen haBs haU haBlk] as habk
          iDestruct (hpack_curr) with [hcli habk hver htailRest] as hcurr
          iApply (h8 (sd.aliceBaseKey == c.bkBs) rfl); iFrame

end P062Proofs2

public section

theorem session_record_promote_matching_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
    (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
    (hsn : promoteMatchStackNeed m ≤ stackNeed)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr promoteMatchingSessionAtom.id) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded promoteMatchingSessionAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded promoteMatchingSessionAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers promoteMatchingSessionAtom.id off))
  have hmcs_ge : promoteMatchSubStack m ≤ stackNeed - 1184 := by unfold promoteMatchStackNeed at hsn; omega
  have hprev_le : prevNextStackNeed m ≤ stackNeed - 1184 := Nat.le_trans (Nat.le_max_left _ _) hmcs_ge
  have hmcs_pos : 0 < stackNeed - 1184 := by unfold prevNextStackNeed at hprev_le; omega
  let callSpec : CallSpec :=
    { sig := { argLocs := gs4, retLocs := g0, stackNeed := stackNeed }
      pre := fun args =>
        ⌜CallSpec.a64 args 0 = sretPtr ∧ CallSpec.a64 args 1 = recPtr ∧
          CallSpec.a64 args 2 = BitVec.ofNat 64 ver ∧ CallSpec.a64 args 3 = bkPtr ∧
          CallSpec.a64 args 4 = BitVec.ofNat 64 bkBs.length ∧
          ver < 2 ^ 63 ∧ bkBs.length < 2 ^ 63 ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64 ∧
          bkPtr.toNat + bkBs.length ≤ 2 ^ 64 ∧
          physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 16 ∗
        SessionRecordRawOwn m.Block recPtr .full prev curr ∗
        ptsTo bkPtr dqBk bkBs ∗ m.Heap physAvail slotsAvail
      post := fun _ _ =>
        ∃ₛ pa sa : Nat,
          ⌜physAvail - physNeed ≤ pa ∧ slotsAvail - slotsNeed ≤ sa⌝ ∗
          (match promoteMatch prev curr ver bkBs with
           | some (matched, prev', curr') =>
             PromoteMatchingResultOwn sretPtr (some matched) ∗
             SessionRecordRawOwn m.Block recPtr .full prev' curr'
           | none =>
             ∃ₛ prev' : List (List (BitVec 8)), ∃ₛ curr' : Option ProtoSessionData,
               PromoteMatchingResultOwn sretPtr none ∗
               SessionRecordRawOwn m.Block recPtr .full prev' curr') ∗
          ptsTo bkPtr dqBk bkBs ∗ m.Heap pa sa }
  have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr promoteMatchingSessionAtom.id) callSpec := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      promoteMatchingSessionAtom sessionRecordPromoteMachCFG sessionRecordPromoteHints sessionRecordPromoteIR
      callSpec (stackNeed - 1184) hcode hven sessionRecordPromote_decompiled ?_
      (hstack := by dsimp only [callSpec, sessionRecordPromoteHints]; unfold promoteMatchStackNeed at hsn; omega)
      (hnoGot := p062_noGot) (hentry0 := p062_entry0)
      (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ hmcs_pos)
      (hchkShape := p062_chkShape)
      (hstrong := by decide +kernel)
    intro allocaBase args hab hmatch
    dsimp only [VDec.V2.ArgsMatchSig, VDec.V2.ArgsMatchLocs, callSpec, gs4] at hmatch
    rcases args with _ | ⟨v0, args1⟩; · exact False.elim hmatch
    cases v0 with | i64 a0 => _ | _ => exact False.elim hmatch.1
    rcases args1 with _ | ⟨v1, args2⟩; · exact False.elim hmatch.2
    cases v1 with | i64 a1 => _ | _ => exact False.elim hmatch.2.1
    rcases args2 with _ | ⟨v2, args3⟩; · exact False.elim hmatch.2.2
    cases v2 with | i64 a2 => _ | _ => exact False.elim hmatch.2.2.1
    rcases args3 with _ | ⟨v3, args4⟩; · exact False.elim hmatch.2.2.2
    cases v3 with | i64 a3 => _ | _ => exact False.elim hmatch.2.2.2.1
    rcases args4 with _ | ⟨v4, args5⟩; · exact False.elim hmatch.2.2.2.2
    cases v4 with | i64 a4 => _ | _ => exact False.elim hmatch.2.2.2.2.1
    rcases args5 with _ | ⟨_, _⟩; swap; · exact False.elim hmatch.2.2.2.2.2
    clear hmatch
    rw [p062_allocas] at hab
    rw [p062_allocas, p062_entry]
    dsimp only [VDec.IR.allocasUninit, callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
    iStart as [#hctx [[%hpre [hsret [hrec [hbk hheap]]]] [hab0Mem hemp]]]
    iClear hemp
    have hab0 : (allocaBase 0).toNat + 1032 ≤ 2 ^ 64 := by
      have h := (hab 0 1032 rfl).2; have : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := (by decide); omega
    obtain ⟨hx8, hx0, hx1, hx2, hx3, _hver63, hbk63, _hsret_al, hsret16, hbk_bnd, hpa_in, hsa_in⟩ := hpre
    subst a0 a1 a2 a3 a4
    dsimp only [SessionRecordRawOwn]
    iDestruct hrec as [%hrec368 [hprevVec hcurr]]
    let c : P062Ctx (ctx := ctx) m :=
      { codecs, hmemmove, hbb, hpl, halloc, hsess, hro, hfmt, hrt, hm, allocaBase,
        sretPtr, recPtr, bkPtr, dqBk, prev, curr, ver, bkBs,
        pa := physAvail, sa := slotsAvail, pn := physNeed, sln := slotsNeed, sn := stackNeed,
        hrec_nz, hrec_al, hrec368, hsret16, hbk63, hbk_bnd, hab0, hbnd_all, hpn, hsln, hsn, h169_nz }
    -- Entry B0: inspect `curr`
    cases curr with
    | none =>
      dsimp only [OptSessionStructureOwn, ptsToU64]
      iDestruct hcurr as ⟨%tail336, %htPure, htag, htail⟩
      wp_steps
      wp_branch heq1; swap; · exfalso; simp [vecNoneNicheWord] at heq1
      rw [show recPtr + BitVec.ofNat 64 (24 + 8) = (recPtr + 0x18#64) + 8#64 by bv_omega]
      iDestruct (show (ptsTo (recPtr + 0x18#64) .full (leBytes64 vecNoneNicheWord) ∗
          ptsTo ((recPtr + 0x18#64) + 8#64) .full tail336) ⊢
          OptSessionStructureOwn m.Block (recPtr + 0x18#64) .full none by
        dsimp only [OptSessionStructureOwn, ptsToU64]
        iStart as [x0 x1]; iExists tail336; iSplit; · exact htPure
        iFrame) with [htag htail] as hcurr
      iApply (p062_start_iter_11 c hpa_in hsa_in rfl); iFrame
    | some sd =>
      iApply (p062_curr_some_b0 c sd rfl hpa_in hsa_in); iFrame
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) ?_ ?_ hfn
  · intro rb; dsimp only [callSpec, sessionRecordPromoteMatchingSpec, CallSig.readArgs, gs4, RegLoc.read,
      CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; exact Entails.rfl
  · intro rb rb' _hcs; dsimp only [callSpec, sessionRecordPromoteMatchingSpec]; exact Entails.rfl

theorem session_record_promote_matching_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (hmemmove : ∀ (base : BitVec 64) (bufBs : List (BitVec 8)) (dstOff srcOff : Nat),
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveInBufSpec base bufBs dstOff srcOff))
    (hbb : AbiCallOk onExit (pl.symAddr subtleBlackBoxHpkeSym) ctx subtleBlackBoxU8Spec)
    (sretPtr recPtr bkPtr : BitVec 64) (dqBk : Dfrac)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (ver : Nat) (bkBs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hrec_nz : recPtr ≠ 0#64) (hrec_al : recPtr.toNat % 8 = 0)
    (hbnd_all : PromoteMatchingBounded prev curr)
    (hpn : promoteMatchLoopPhys curr prev ≤ physNeed)
    (hsln : promoteMatchLoopSlots curr prev ≤ slotsNeed)
    (hsn : promoteMatchStackNeed m ≤ stackNeed)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.symAddr sessionRecordPromoteMatchingSym) ctx
      (sessionRecordPromoteMatchingSpec m.Heap m.Block promoteMatch sretPtr recPtr bkPtr dqBk
        prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  unfold sessionRecordPromoteMatchingSym; rw [hpl.sym_33]
  exact session_record_promote_matching_atom_ok m codecs hmemmove hbb sretPtr recPtr bkPtr dqBk
    prev curr ver bkBs physAvail slotsAvail physNeed slotsNeed stackNeed
    hrec_nz hrec_al hbnd_all hpn hsln hsn h169_nz hpl halloc hsess hro hfmt hrt hm

end

end LibsignalBinary.Proofs.Protocol.SessionRecord5
