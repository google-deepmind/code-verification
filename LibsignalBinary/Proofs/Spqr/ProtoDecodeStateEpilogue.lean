/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Wire.Prost -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoPBDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrV5DecodeStateDecomp -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import LibsignalBinary.Proofs.Spqr.ProtoMergeStep
import LibsignalBinary.Proofs.Spqr.ProtoMergeReloc
import LibsignalBinary.Proofs.Spqr.RawVec
import GeneratedLean.SpqrAtoms

/-!
# SPQR v1.6.0 `spqr::decode_state` V5 Environment, Callee Bridges, & Epilogue Blocks (`ProtoDecodeStateEpilogue`)

ProofLib V5 (`ProofLib.Arm64.V5` + `MidProg` + `wpBlockTerm`) shared environment (`dsSymAddr`,
`dsExt`, `dsProg`, `DsWp`, `dsPost`, `DsAllocaOk`), callee call-spec bridges (`ds_call_*`), and
return / empty-slice / ok-copy / error-funnel block proofs (`B122..B124`, `B129..B136`, `B146`,
`B167..B168`, `B177..B184`) for `spqr::decode_state` (`spqrDecodeState_l2`).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor MachineRegs SepProp SepPersistent Dfrac Entails emp
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_assoc sepConj_emp emp_sepConj
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add length_leBytes64 length_leBytes128
  bupd_mono bupd_intro bupd_trans bupd_frame_r
)
open AtomSep.Pure (leBytes64_word64OfBytesLE)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (CallSig FnSpecAt)
open ProofLib.V4 (
  AllocaId BlockId CallConv CallConvId SymId Val V4CallSpec V4Fn
  wpBlockTerm wpBlockTerm_eq_step wpBlockStep wpOps wpTerm uninitBupd_bupd
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx arm64V4Arch FrameChunksAbLayout allocaRes callConvToCallSig?
  frameChunksAb
)
open ProofLib.Arm64.V4.Bridges (matchGprList mkV4GprSpec)
open ProofLib.Core.V5 (MidProg progArch)
open ProofLib.Arm64.V5 (aapcs64GprVals)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalSpqrV1 (PqRatchetState ChainEpochPB)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr RECURSION_LIMIT spqrDecodeState
  decodeVarint skipField mergeBytes mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (mergeLoopBin)
open LibsignalBinary.Proofs.Wire.Prost (
  ProstStackEntry ProstDecodeErrorInnerOwn ProstStackBufOwn prostStackBytes_length
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn OptVersionNegotiationPBOwn VersionNegotiationPBOwn
  OptChainPBOwn OptChainParamsPBOwn ChainEpochPBSliceOwn
  extRustDeallocSym extProstDecodeErrorFromSym extProstDecodeErrorPushSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochSym)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word nicheMinus3Word PqRatchetStatePBOwn PqRatchetStateResultOwn
  OptPqRatchetInnerPBOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  ProstBufCursorOwn ProstDecodeErrOwn prostMessageMergeSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  spqrDecodeStateAtom
  decodeVarintAtom skipFieldAtom bytesMergeAtom mergeChainParamsAtom mergeV1StateAtom
  mergeEpochDirectionAtom dropOptInnerStateAtom dropPqRatchetStateAtom
  ProstSubCursorOwn prostErrStepPhys prostErrStepSlots
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  freeBlockNoRefundSpec prostErrFromUninitSpec prostErrPushWrapSpec
  subDecodeVarintSpec subSkipFieldSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeReloc (
  relocatable_optChainParamsPBOwn relocatable_optChainPBOwn relocatable_optPqRatchetInner
  relocatable_pqRatchetStatePBOwn
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode MaybeZeroCapByteVecOwn
  subBytesMergeUnifiedSpec subMessageMergeUnifiedSpec
  err_from_uninit_u_ok err_push_wrap_u_ok
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU TopLoopBudgetU topLoopBudgetU_exit_ok chainEpochGrowOneSpecU
  pqMaxVecLen pqChainLinksLen spqrDecodeState_ok_of_loopBin
  nonOwningKind_word_checks
  pqRatchetStatePBOwn_default_of_niche_pts pqRatchetStateResultOwn_err_stateDecode_of_pts
)
open LibsignalBinary.Generated.Spqr (cst8_off0AtomId)
open GeneratedLean.VDec.SpqrV5DecodeStateDecomp (
  spqrDecodeState_ccTable spqrDecodeState_hints spqrDecodeState_l2
)

public section

/-! ## 1. Small Pure & SL Utilities -/

theorem add_bnd_v5 {p : BitVec 64} {off sz : Nat}
    (h : p.toNat + (off + sz) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  by_cases hsz : sz = 0
  · subst hsz; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have h1 : (p + BitVec.ofNat 64 off).toNat = (p.toNat + off % 2 ^ 64) % 2 ^ 64 := by
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem ptsToUninit_split_len (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit p (a + b) = (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
  ptsToUninit_add (addr := p) (m := a) (n := b) h

theorem ptsTo_u64_to_uninit (p v : BitVec 64) :
    ptsTo p .full (leBytes64 v) ⊢ |==> ptsToUninit p 8 := by
  have h := ptsTo_uninit_of_full p (leBytes64 v)
  rwa [length_leBytes64] at h

theorem ptsTo_u128_to_uninit (p : BitVec 64) (v : BitVec 128) :
    ptsTo p .full (leBytes128 v) ⊢ |==> ptsToUninit p 16 := by
  have h := ptsTo_uninit_of_full p (leBytes128 v)
  rwa [length_leBytes128] at h

/-! ## 2. V5 `MidProg`, `Arm64EnvCtx`, `DsAllocaOk`, `dsPost`, & `DsWp` -/

/-- Self symbol ID for `spqr::decode_state` in `dsProg` (disjoint from all callee/data sym IDs). -/
@[expose] def dsSelfSym : SymId := 99

/-- Symbol-address map for `spqrDecodeState_l2`: O(1) direct match on the 13 callees, `.rodata`
constant `cst8_off0AtomId` (`sym 0`), and self (`sym 99`), with `hints.syms` fallback for the
18 `DecodeError::push` string-literal symbols. -/
@[expose] def dsSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0  => pl.atomAddr cst8_off0AtomId
  | 1  => pl.atomAddr decodeVarintAtom.id
  | 2  => pl.atomAddr mergeV1StateAtom.id
  | 3  => pl.atomAddr dropOptInnerStateAtom.id
  | 4  => pl.atomAddr skipFieldAtom.id
  | 5  => pl.atomAddr mergeChainParamsAtom.id
  | 6  => pl.atomAddr bytesMergeAtom.id
  | 7  => pl.atomAddr mergeEpochDirectionAtom.id
  | 8  => pl.symAddr growOneChainEpochSym
  | 9  => pl.symAddr extProstDecodeErrorFromSym
  | 10 => pl.symAddr "memcpy"
  | 13 => pl.symAddr extRustDeallocSym
  | 16 => pl.symAddr extProstDecodeErrorPushSym
  | 24 => pl.atomAddr dropPqRatchetStateAtom.id
  | 99 => pl.atomAddr spqrDecodeStateAtom.id
  | s  =>
      match spqrDecodeState_hints.syms.find? (fun d => d.sym == s) with
      | some d => pl.resolveTarget d.target d.addend
      | none => 0#64

/-- External call environment for `spqr::decode_state`: accepts any `V4CallSpec` justified by
`ctx ⊢ FnSpecAt` at `dsSymAddr pl sym` under `spqrDecodeState_ccTable` and callee stack cap `mcs`. -/
@[expose] def dsExt (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (mcs : Nat) : Arm64EnvCtx where
  symAddr := dsSymAddr pl
  callConvs := spqrDecodeState_ccTable
  calls sym ccId spec :=
    ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      spqrDecodeState_ccTable.lookup ccId = some cc →
      callConvToCallSig? cc mcs .sysv = some sig →
      ctx ⊢ FnSpecAt onExit (dsSymAddr pl sym) (ProofLib.Arm64.V4.V4CallSpec.toCallSpec sig spec)
  callsInd _ _ _ := False

/-- Single-function `MidProg` containing `spqrDecodeState_l2` at `dsSelfSym`. -/
@[expose] def dsProg : MidProg :=
  MidProg.empty.add dsSelfSym
    { cc := 0, fn := spqrDecodeState_l2,
      abPred := FrameChunksAbLayout spqrDecodeState_hints.frameSize spqrDecodeState_hints.chunks }

/-- Pure stack-alloca bounds and inter-alloca relation for `spqrDecodeState_l2`. -/
@[expose] def DsAllocaOk (ab : AllocaId → BitVec 64) : Prop :=
  (ab 0).toNat + 1296 ≤ 2 ^ 64 ∧ (ab 1).toNat + 8 ≤ 2 ^ 64 ∧ ab 0 + 1304#64 = ab 1

theorem dsAllocaOk_1312 {ab : AllocaId → BitVec 64} (hab : DsAllocaOk ab) :
    ab 0 + 1312#64 = ab 1 + 8#64 := by
  rw [← hab.2.2, BitVec.add_assoc]; rfl

theorem dsAllocaOk_of_frameChunks {ab : AllocaId → BitVec 64}
    (hLayout : FrameChunksAbLayout spqrDecodeState_hints.frameSize spqrDecodeState_hints.chunks ab)
    (hab0 : (ab 0).toNat + 1296 ≤ 2 ^ 64) (hab1 : (ab 1).toNat + 8 ≤ 2 ^ 64) :
    DsAllocaOk ab := by
  refine ⟨hab0, hab1, ?_⟩
  rcases hLayout with ⟨sp0, _, rfl⟩
  dsimp only [frameChunksAb]
  change (sp0 + BitVec.ofInt 64 (-1408)) + 1304#64 = sp0 + BitVec.ofInt 64 (-104)
  rw [BitVec.add_assoc]
  rfl

/-- Return postcondition for `spqrDecodeState_l2`, wrapping `allocaRes` and the ABI result under
`|==>` to match `wpProgCall_enter` and `abiCallOk_of_wpProgCall_sret_first`. -/
@[expose] def dsPost (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail physNeed slotsNeed : Nat)
    (ab : AllocaId → BitVec 64) : List Val → SepProp :=
  fun rets =>
    |==> (allocaRes spqrDecodeState_l2.allocas ab ∗
      matchGprList 0 rets fun _ =>
        ∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
          PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
          SpqrByteVecOwn block vecHdrPtr dq bs ∗
          heap physAfter slotsAfter)

/-- Block-level weakest precondition abbreviation shared across all `ProtoDecodeState*` modules. -/
abbrev DsWp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {mode : BudgetMode}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)
    (bid : BlockId) (args : List Val) : SepProp :=
  wpBlockTerm
    (progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o))
    .erased (dsExt onExit pl ctx deps.calleeStackU) {} spqrDecodeState_l2 ab
    (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
      (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
    (dsPost heap block vecHdrPtr sretPtr dq bs physAvail slotsAvail
      (deps.physNeedU bs) (deps.slotsNeedU bs) ab)
    (fun o _ => onExit o) bid args

/-! ## 3. Callee `dsExt.calls` Bridges (Zero `ProtoMergeV2Defs`) -/

private theorem ds_cc_sig_1 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 1 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 1 2 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_2 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 2 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 3 1 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_3 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 3 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 1 0 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_4 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 4 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 4 1 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_5 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 5 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 1 1 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_6 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 6 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 3 0 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem ds_cc_sig_7 (mcs : Nat) :
    ∀ cc, spqrDecodeState_ccTable.lookup 7 = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c 5 0 mcs .sysv) := by
  intro cc h; cases h; rfl

private theorem dsExt_calls_of_abiCallOk
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mcs : Nat} {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    {abiSpec : AbiSpec}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hSig : ∀ cc, spqrDecodeState_ccTable.lookup ccId = some cc →
      callConvToCallSig? cc mcs .sysv = some (CallSig.c nArgs nRets mcs .sysv))
    (hStack : abiSpec.stackNeed ≤ mcs)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (dsSymAddr pl sym) ctx abiSpec .sysv)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    (dsExt onExit pl ctx mcs).calls sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn) := by
  intro cc sig hLk hSig'
  rw [hSig cc hLk] at hSig'; cases hSig'
  exact FnSpecAt.ofAbiCallOk hStack hPre hPost hOk hA hR

theorem ds_call_memcpy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    (dq : Dfrac) (srcBs : List (BitVec 8)) (len : Nat)
    (hok : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs)) :
    (dsExt onExit pl ctx mcs).calls 10 2
      (mkV4GprSpec 2 3 1
        (fun xs => match xs with
          | [dst, src, n] =>
              ⌜len = n.toNat ∧ srcBs.length = len ∧ dst.toNat + len ≤ 2 ^ 64 ∧ src.toNat + len ≤ 2 ^ 64⌝ ∗
              ptsToUninit dst len ∗ ptsTo src dq srcBs
          | _ => ⌜False⌝)
        (fun xs rs => match xs, rs with
          | [dst, src, _], [r0] =>
              ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜r0 = dst⌝
          | _, _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_2 mcs) (Nat.zero_le _)
    (fun rb => by
      dsimp only [aapcs64GprVals, memcpyUninitSpec]
      refine pure_sepConj_elim_left fun ⟨hn, hl, hd, hs⟩ => ?_
      rw [← hn]
      ipm enter as [h1, h2]
      ipm goal split
      · exact ⟨hl, hd, hs⟩
      · ipm frame!)
    (fun _ _ => Entails.rfl) hok

theorem ds_call_dealloc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (ptr : BitVec 64) (req pa sa freeStack : Nat) (hstk : freeStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr extRustDeallocSym) ctx
      (freeBlockNoRefundSpec heap block ptr req pa sa freeStack)) :
    (dsExt onExit pl ctx mcs).calls 13 6
      (mkV4GprSpec 6 3 0
        (fun xs => match xs with
          | [x0, _, _] => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ block ptr req ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => heap pa sa)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_6 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_dropPq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp}
    (ptr : BitVec 64) (sz : Nat) (ownPred : SepProp) (pa sa stk : Nat) (hstk : stk ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr dropPqRatchetStateAtom.id) ctx
      (dropGlueSpec heap ptr sz ownPred pa sa stk)) :
    (dsExt onExit pl ctx mcs).calls 24 3
      (mkV4GprSpec 3 1 0
        (fun xs => match xs with
          | [x0] => ⌜x0 = ptr ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ ownPred ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr sz ∗ heap pa' sa)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_3 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_dropInner {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp}
    (ptr : BitVec 64) (sz : Nat) (ownPred : SepProp) (pa sa stk : Nat) (hstk : stk ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr dropOptInnerStateAtom.id) ctx
      (dropGlueSpec heap ptr sz ownPred pa sa stk)) :
    (dsExt onExit pl ctx mcs).calls 3 3
      (mkV4GprSpec 3 1 0
        (fun xs => match xs with
          | [x0] => ⌜x0 = ptr ∧ ptr.toNat + sz ≤ 2 ^ 64⌝ ∗ ownPred ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ => ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr sz ∗ heap pa' sa)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_3 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_errFrom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (kindPtr : BitVec 64) (initBytes : List (BitVec 8)) (maxStack pa sa allocStack : Nat)
    (hstk : 32 + allocStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr extProstDecodeErrorFromSym) ctx
      (prostErrFromUninitSpec heap block kindPtr initBytes maxStack pa sa allocStack)) :
    (dsExt onExit pl ctx mcs).calls 9 5
      (mkV4GprSpec 5 1 1
        (fun xs => match xs with
          | [x0] =>
              ⌜x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ initBytes.length ≤ 48 ∧ 8 ≤ initBytes.length ∧
                (∃ k < 11, List.take 8 initBytes = leBytes64 (0x8000000000000000#64 + BitVec.ofNat 64 k)) ∧
                prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
              ptsTo kindPtr .full initBytes ∗
              ptsToUninit (kindPtr + BitVec.ofNat 64 initBytes.length) (48 - initBytes.length) ∗
              heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
              ptsToUninit kindPtr 48 ∗
              ProstDecodeErrOwn block r0 maxStack ∗
              heap (pa - prostErrStepPhys) (sa - prostErrStepSlots)
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_5 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_errPush {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (selfPtr boxPtr : BitVec 64) (entry : ProstStackEntry) (k pa sa allocStack reallocStack : Nat)
    (hstk : 176 + allocStack.max reallocStack ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr extProstDecodeErrorPushSym) ctx
      (prostErrPushWrapSpec heap block selfPtr boxPtr entry k pa sa allocStack reallocStack)) :
    (dsExt onExit pl ctx mcs).calls 16 7
      (mkV4GprSpec 7 5 0
        (fun xs => match xs with
          | [x0, x1, x2, x3, x4] =>
              ⌜x0 = selfPtr ∧ x1 = entry.msgPtr ∧ x2 = entry.msgLen ∧ x3 = entry.fieldPtr ∧
                x4 = entry.fieldLen ∧ k ≤ 5 ∧ prostErrStepPhys ≤ pa ∧ prostErrStepSlots ≤ sa⌝ ∗
              ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr k ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ =>
          ∃ₛ pa' sa' : Nat,
            ⌜pa - prostErrStepPhys ≤ pa' ∧ sa - prostErrStepSlots ≤ sa'⌝ ∗
            ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrOwn block boxPtr (k + 1) ∗ heap pa' sa')) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_7 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_decodeVarint {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (subDecodeVarintSpec heap block bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    (dsExt onExit pl ctx mcs).calls 1 1
      (mkV4GprSpec 1 1 2
        (fun xs => match xs with
          | [x0] =>
              ⌜x0 = bufPtrPtr ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
              ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0, r1] =>
              match decodeVarint cur with
              | .ok (val, cur') =>
                  ⌜r0 = 0#64 ∧ r1 = val⌝ ∗
                  ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
                  ptsTo basePtr dq baseBs ∗ heap pa sa
              | .error _ =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜r0 = 1#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r1 0 ∗ heap pa' sa'
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_1 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_skipField {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (wt : WireType) (tag : BitVec 32) (depth : Nat)
    (bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr skipFieldAtom.id) ctx
      (subSkipFieldSpec heap block wt tag depth bufPtrPtr slicePtr basePtr dq baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    (dsExt onExit pl ctx mcs).calls 4 4
      (mkV4GprSpec 4 4 1
        (fun xs => match xs with
          | [x0, x1, x2, x3] =>
              ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1.truncate 32 = tag ∧
                x2 = bufPtrPtr ∧ x3.truncate 32 = BitVec.ofNat 32 depth ∧
                depth < 2 ^ 32 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
              ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
              match skipField wt tag cur depth with
              | .ok cur' =>
                  ⌜r0 = 0#64⌝ ∗
                  ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
                  ptsTo basePtr dq baseBs ∗ heap pa sa
              | .error _ =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_4 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_bytesMerge {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (fresh : Bool) (wt : WireType) (vecPtr bufPtrPtr slicePtr basePtr : BitVec 64)
    (dq : Dfrac) (oldBs baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (subBytesMergeUnifiedSpec fresh heap block wt vecPtr bufPtrPtr slicePtr basePtr dq oldBs baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    (dsExt onExit pl ctx mcs).calls 6 2
      (mkV4GprSpec 2 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
              ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = vecPtr ∧ x2 = bufPtrPtr ∧
                cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              MaybeZeroCapByteVecOwn fresh block vecPtr oldBs ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
              ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
              match mergeBytes wt cur with
              | .ok (newBs, cur') =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    SpqrByteVecOwn block vecPtr .full newBs ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
                    ptsTo basePtr dq baseBs ∗ heap pa' sa'
              | .error _ =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    SpqrByteVecOwn block vecPtr .full oldBs ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r0 0 ∗ heap pa' sa'
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_2 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_subMessageMerge {M : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {sym : SymId}
    {msgOwnIn msgOwnOut : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (wt : WireType) (depth maxStack : Nat)
    (msgPtr bufPtrPtr slicePtr basePtr : BitVec 64) (dq : Dfrac) (msg : M) (baseBs cur : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (dsSymAddr pl sym) ctx
      (subMessageMergeUnifiedSpec msgOwnIn msgOwnOut mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr basePtr dq msg baseBs cur pa sa physNeed slotsNeed stackNeed)) :
    (dsExt onExit pl ctx mcs).calls sym 2
      (mkV4GprSpec 2 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
              ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
                depth ≤ RECURSION_LIMIT ∧ cur.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              msgOwnIn block msgPtr .full msg ∗
              ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur ∗
              ptsTo basePtr dq baseBs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
              match mergeMessage mergeField wt msg cur depth with
              | .ok (msg', cur') =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    msgOwnOut block msgPtr .full msg' ∗
                    ProstSubCursorOwn bufPtrPtr slicePtr basePtr baseBs cur' ∗
                    ptsTo basePtr dq baseBs ∗ heap pa' sa'
              | .error _ =>
                  ∃ₛ mErr pa' sa',
                    ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    msgOwnOut block msgPtr .full mErr ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo basePtr dq baseBs ∗ ProstDecodeErrOwn block r0 maxStack ∗ heap pa' sa'
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_2 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_prostMessageMerge {M : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {sym : SymId}
    {msgOwn : (BitVec 64 → Nat → SepProp) → BitVec 64 → Dfrac → M → SepProp}
    {mergeField : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (wt : WireType) (depth maxStack : Nat)
    (msgPtr bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (m : M) (bs : List (BitVec 8))
    (pa sa physNeed slotsNeed stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (dsSymAddr pl sym) ctx
      (prostMessageMergeSpec msgOwn mergeField heap block wt depth maxStack msgPtr bufPtrPtr slicePtr dataPtr dq m bs pa sa physNeed slotsNeed stackNeed)) :
    (dsExt onExit pl ctx mcs).calls sym 2
      (mkV4GprSpec 2 3 1
        (fun xs => match xs with
          | [x0, x1, x2] =>
              ⌜x0.truncate 8 = wt.toU32.truncate 8 ∧ x1 = msgPtr ∧ x2 = bufPtrPtr ∧
                depth ≤ RECURSION_LIMIT ∧ bs.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗
              msgOwn block msgPtr .full m ∗
              ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
              ptsTo dataPtr dq bs ∗ heap pa sa
          | _ => ⌜False⌝)
        (fun _ rs => match rs with
          | [r0] =>
              match mergeMessage mergeField wt m bs depth with
              | .ok (m', bs') =>
                  ∃ₛ pa' sa' : Nat,
                    ⌜r0 = 0#64 ∧ pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    msgOwn block msgPtr .full m' ∗
                    ProstBufCursorOwn bufPtrPtr slicePtr (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
                    ptsTo dataPtr dq bs ∗ heap pa' sa'
              | .error _ =>
                  ∃ₛ mErr pa' sa',
                    ⌜pa - physNeed ≤ pa' ∧ sa - slotsNeed ≤ sa'⌝ ∗
                    msgOwn block msgPtr .full mErr ∗
                    ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗
                    ptsTo dataPtr dq bs ∗ ProstDecodeErrOwn block r0 maxStack ∗ heap pa' sa'
          | _ => ⌜False⌝)) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_2 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

theorem ds_call_growEpoch {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB)
    (pa sa growPhys growSlots stackNeed : Nat) (hstk : stackNeed ≤ mcs)
    (hok : AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpecU heap block hdrPtr bufPtr links pa sa growPhys growSlots stackNeed)) :
    (dsExt onExit pl ctx mcs).calls 8 3
      (mkV4GprSpec 3 1 0
        (fun xs => match xs with
          | [x0] =>
              ⌜x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
                bufPtr ≠ 0#64 ∧ bufPtr.toNat + links.length * 112 ≤ 2 ^ 64 ∧
                growPhys ≤ pa ∧ growSlots ≤ sa⌝ ∗
              ptsToU64 hdrPtr .full (BitVec.ofNat 64 links.length) ∗
              ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
              (if links.length = 0 then emp
               else ChainEpochPBSliceOwn block bufPtr .full links ∗ block bufPtr (links.length * 112)) ∗
              heap pa sa
          | _ => ⌜False⌝)
        (fun _ _ =>
          ∃ₛ newCap : Nat, ∃ₛ newPtr : BitVec 64, ∃ₛ pa' sa' : Nat,
            ⌜links.length < newCap ∧ (links.length = 0 → newCap = 4) ∧
              newCap * 112 < 2 ^ 63 ∧ newPtr ≠ 0#64 ∧ newPtr.toNat % 8 = 0 ∧
              newPtr.toNat + newCap * 112 ≤ 2 ^ 64 ∧ pa - growPhys ≤ pa' ∧ sa - growSlots ≤ sa'⌝ ∗
            ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (hdrPtr + 8#64) .full newPtr ∗
            ChainEpochPBSliceOwn block newPtr .full links ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 (links.length * 112)) ((newCap - links.length) * 112) ∗
            block newPtr (newCap * 112) ∗ heap pa' sa')) :=
  dsExt_calls_of_abiCallOk (ds_cc_sig_3 mcs) hstk
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hok

/-! ## 4. `spqrDecodeState_lowerSoundWith` Discharge Helpers -/

theorem ds_callee_target (pl : LinkPlacement) :
    ∀ d ∈ spqrDecodeState_hints.callees,
      dsSymAddr pl d.sym = pl.resolveTarget d.target d.addend ∧
      pl.isUndefWeakTarget d.target = false := by
  intro d hd
  simp only [spqrDecodeState_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by first
      | (simp [dsSymAddr, LinkPlacement.resolveTarget, decodeVarintAtom, skipFieldAtom,
          bytesMergeAtom, mergeChainParamsAtom, mergeV1StateAtom, mergeEpochDirectionAtom,
          dropOptInnerStateAtom, dropPqRatchetStateAtom, growOneChainEpochSym,
          extProstDecodeErrorFromSym, extRustDeallocSym, extProstDecodeErrorPushSym]; rfl)
      | simp [dsSymAddr, LinkPlacement.resolveTarget, growOneChainEpochSym,
          extProstDecodeErrorFromSym, extRustDeallocSym, extProstDecodeErrorPushSym], rfl⟩

theorem ds_syms_ok (pl : LinkPlacement) :
    ∀ d ∈ spqrDecodeState_hints.syms,
      dsSymAddr pl d.sym = pl.resolveTarget d.target d.addend := by
  intro d hd
  simp only [spqrDecodeState_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

theorem ds_dataRefs_ok (pl : LinkPlacement) :
    ∀ d ∈ spqrDecodeState_hints.dataRefs,
      dsSymAddr pl d.sym + BitVec.ofInt 64 d.symAddend = pl.resolveTarget d.target d.addend := by
  intro d hd
  simp only [spqrDecodeState_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  simp [dsSymAddr, LinkPlacement.resolveTarget, cst8_off0AtomId]

/-! ## 5. Pure `PqRatchetStatePBOwn` Head16/Tail336 Unpack Helper -/

private theorem pts_join_off (p : BitVec 64) (o1 o2 : Nat) (b1 b2 : List (BitVec 8))
    (ho : o1 + b1.length = o2) (h64 : b1.length + b2.length ≤ 2 ^ 64) :
    (ptsTo (p + BitVec.ofNat 64 o1) .full b1 ∗ ptsTo (p + BitVec.ofNat 64 o2) .full b2) =
      ptsTo (p + BitVec.ofNat 64 o1) .full (b1 ++ b2) := by
  have h := (ptsTo_append (addr := p + BitVec.ofNat 64 o1) (dq := .full) (bs1 := b1) (bs2 := b2) h64).symm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ho] at h; exact h

theorem pqRatchetStatePBOwn_unpack_head16_tail336 (block : BitVec 64 → Nat → SepProp)
    (pqPtr : BitVec 64) (st : PqRatchetState) :
    PqRatchetStatePBOwn block pqPtr .full st ⊢
      ∃ₛ w0 w1 : BitVec 64, ∃ₛ tail336 : List (BitVec 8), ∃ₛ H : SepProp,
        ⌜w0 + 2#64 ≠ 0#64 ∧ tail336.length = 0x150 ∧
          (∀ dst : BitVec 64, dst.toNat + 0x160 ≤ 2 ^ 64 →
            (ptsTo dst .full (leBytes64 w0) ∗ ptsTo (dst + 8#64) .full (leBytes64 w1) ∗
             ptsTo (dst + 0x10#64) .full tail336 ∗ H) ⊢
              PqRatchetStatePBOwn block dst .full st)⌝ ∗
        ptsTo pqPtr .full (leBytes64 w0) ∗ ptsTo (pqPtr + 8#64) .full (leBytes64 w1) ∗
        ptsTo (pqPtr + 0x10#64) .full tail336 ∗ H := by
  unfold PqRatchetStatePBOwn; apply pure_sepConj_elim_left; intro hb_pq
  have hch_rel := relocatable_optChainPBOwn block st.chain (pqPtr + 0x30#64) (add_bnd_v5 (by omega))
  have hin_rel := relocatable_optPqRatchetInner block st.inner (pqPtr + 0x80#64) (add_bnd_v5 (by omega))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono hch_rel hin_rel)) ?_
  have htail_any (p : BitVec 64) (b32 bsCh bsIn : List (BitVec 8))
      (h32 : b32.length = 32) (hCh : bsCh.length = 0x50) (hIn : bsIn.length = 0xe0) :
      (ptsTo (p + 0x10#64) .full b32 ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
      ptsTo (p + 0x10#64) .full (b32 ++ bsCh ++ bsIn) := by
    rw [← sepConj_assoc, pts_join_off p 0x10 0x30 b32 bsCh (by omega) (by omega),
        pts_join_off p 0x10 0x80 (b32 ++ bsCh) bsIn (by simp [h32, hCh]) (by simp [h32, hCh, hIn])]
  rcases hvn_eq : st.versionNegotiation with _ | vn
  · dsimp only [OptVersionNegotiationPBOwn]
    ipm enter as [exists t1, [pure ht1p, hvn0, hvn1], [exists bsCh, exists Hch, [pure hchp, hch_p, hch_h], exists bsIn, exists Hin, [pure hinp, hin_p, hin_h]]]
    rcases ht1p with ⟨_, ht1⟩
    rcases hchp with ⟨hbsCh, hCh_rb⟩
    rcases hinp with ⟨hbsIn, hIn_rb⟩
    let w1 := word64OfBytesLE t1 0
    have hsplit_any (p : BitVec 64) : ptsTo (p + 8#64) .full t1 =
        (ptsTo (p + 8#64) .full (leBytes64 w1) ∗ ptsTo (p + 0x10#64) .full (t1.drop 8)) := by
      have hw1 := leBytes64_word64OfBytesLE (xs := t1) (off := 0) (by omega)
      simp only [List.drop_zero] at hw1
      rw [pts_join_off p 8 0x10 (leBytes64 w1) (t1.drop 8) (by simp) (by simp; omega), hw1, List.take_append_drop]
    ipm goal exists vecNoneNicheWord, w1, (t1.drop 8 ++ bsCh ++ bsIn), (Hch ∗ Hin)
    ipm goal split
    · refine ⟨by unfold vecNoneNicheWord; decide, by simp [ht1, hbsCh, hbsIn], fun dst hdst => ?_⟩
      rw [← htail_any dst (t1.drop 8) bsCh bsIn (by simp [ht1]) hbsCh hbsIn]
      ipm enter as [hd0, hd1, [hd10, hd30, hd80], [hhch, hhin]]
      have hvn_none : (ptsTo dst .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (dst + 8#64) .full t1) ⊢
          OptVersionNegotiationPBOwn block dst .full none := by
        dsimp only [OptVersionNegotiationPBOwn]
        ipm enter as [ha, hb]; ipm goal exists t1; ipm goal split
        · exact ⟨by omega, ht1⟩
        · ipm frame!
      ipm goal split
      · exact hdst
      · ipm goal split left [hd0, hd1, hd10]
        · ipm goal apply by hvn_none; rw [hsplit_any dst]; ipm frame!
        · ipm goal split left [hd30, hhch]
          · ipm goal apply by hCh_rb (dst + 0x30#64) (add_bnd_v5 (by omega)); ipm frame!
          · ipm goal apply by hIn_rb (dst + 0x80#64) (add_bnd_v5 (by omega)); ipm frame!
    · ipm have [hw1, hdrop] consuming hvn1 by Entails.of_eq (hsplit_any pqPtr)
      rw [← htail_any pqPtr (t1.drop 8) bsCh bsIn (by simp [ht1]) hbsCh hbsIn]
      ipm frame!
  · dsimp only [OptVersionNegotiationPBOwn, VersionNegotiationPBOwn]
    ipm enter as [exists pad, [pure hpadp, hvec, hcp, hdir, hmin, hpadpt],
      [exists bsCh, exists Hch, [pure hchp, hch_p, hch_h], exists bsIn, exists Hin, [pure hinp, hin_p, hin_h]]]
    rcases hpadp with ⟨_, hpad⟩
    rcases hchp with ⟨hbsCh, hCh_rb⟩
    rcases hinp with ⟨hbsIn, hIn_rb⟩
    ipm have exists bsCp, exists Hcp, [pure hcpp, hcp_p, hcp_h] consuming hcp by
      relocatable_optChainParamsPBOwn vn.chainParams (pqPtr + 0x18#64) (add_bnd_v5 (by omega))
    rcases hcpp with ⟨hbsCp, hCp_rb⟩
    dsimp only [SpqrByteVecOwn]
    ipm have exists cap, exists bufPtr, [pure hvecp, hv0, hv1, hv2, hbuf] from hyp hvec
    rcases hvecp with ⟨_, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
    let wLen := leBytes64 (BitVec.ofNat 64 vn.authKey.length)
    let tail32 := wLen ++ bsCp ++ leBytes32 vn.direction ++ leBytes32 vn.minVersion ++ pad
    have htail32_len : tail32.length = 32 := by simp [tail32, wLen, hbsCp, hpad]
    have hcap_ne : BitVec.ofNat 64 cap + 2#64 ≠ 0#64 := fun heq => by
      have h := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (2#64 : BitVec 64).toNat = 2 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
    have hjoin_any (p : BitVec 64) :
        (ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 vn.authKey.length) ∗ ptsTo (p + 0x18#64) .full bsCp ∗
         ptsToU32 (p + 0x24#64) .full vn.direction ∗ ptsToU32 (p + 0x28#64) .full vn.minVersion ∗
         ptsTo (p + 0x2c#64) .full pad ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) =
        ptsTo (p + 0x10#64) .full (tail32 ++ bsCh ++ bsIn) := by
      change (ptsTo (p + 0x10#64) .full wLen ∗ ptsTo (p + 0x18#64) .full bsCp ∗
        ptsTo (p + 0x24#64) .full (leBytes32 vn.direction) ∗ ptsTo (p + 0x28#64) .full (leBytes32 vn.minVersion) ∗
        ptsTo (p + 0x2c#64) .full pad ∗ ptsTo (p + 0x30#64) .full bsCh ∗ ptsTo (p + 0x80#64) .full bsIn) = _
      rw [← htail_any p tail32 bsCh bsIn htail32_len hbsCh hbsIn]
      simp only [← sepConj_assoc]
      rw [pts_join_off p 0x10 0x18 wLen bsCp (by simp [wLen]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x24 (wLen ++ bsCp) _ (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x28 _ _ (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp]),
          pts_join_off p 0x10 0x2c _ pad (by simp [wLen, hbsCp]) (by simp [wLen, hbsCp, hpad])]
    let Hbuf : SepProp :=
      if cap = 0 then emp else ptsTo bufPtr .full vn.authKey ∗
        (if (.full : Dfrac) = .full then
          ptsToUninit (bufPtr + BitVec.ofNat 64 vn.authKey.length) (cap - vn.authKey.length) ∗ block bufPtr cap
         else emp)
    ipm goal exists (BitVec.ofNat 64 cap), bufPtr, (tail32 ++ bsCh ++ bsIn), (Hbuf ∗ Hcp ∗ Hch ∗ Hin)
    ipm goal split
    · refine ⟨hcap_ne, by simp [htail32_len, hbsCh, hbsIn], fun dst hdst => ?_⟩
      rw [← hjoin_any dst]
      ipm enter as [hd0, hd1, [hd10, hd18, hd24, hd28, hd2c, hd30, hd80], [hhbuf, hhcp, hhch, hhin]]
      ipm goal split
      · exact hdst
      · ipm goal split left [hd0, hd1, hd10, hd18, hd24, hd28, hd2c, hhbuf, hhcp]
        · ipm goal exists pad; ipm goal split
          · exact ⟨by omega, hpad⟩
          · ipm goal split left [hd0, hd1, hd10, hhbuf]
            · ipm goal exists cap, bufPtr
              ipm goal split
              · exact ⟨by omega, hlen_cap, hcap_lt, hbuf_ne, hbuf_b⟩
              · ipm frame!
            · ipm goal split left [hd18, hhcp]
              · ipm goal apply by hCp_rb (dst + 0x18#64) (add_bnd_v5 (by omega)); ipm frame!
              · ipm frame!
        · ipm goal split left [hd30, hhch]
          · ipm goal apply by hCh_rb (dst + 0x30#64) (add_bnd_v5 (by omega)); ipm frame!
          · ipm goal apply by hIn_rb (dst + 0x80#64) (add_bnd_v5 (by omega)); ipm frame!
    · rw [← hjoin_any pqPtr]
      ipm frame!

/-! ## 6. V5 Epilogue & Error-Funnel Block Lemmas (`B184`, `B129`, `B135..B136`, `B179..B183`, `B130..B134`, `B146`, `B167..B168`, `B177..B178`) -/

private theorem ep_uninit_split8 (p : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 = (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 0x248) := by
  have h := ptsToUninit_split_len (p + 0x2c0#64) 8 0x248 (by decide)
  rwa [show (p + 0x2c0#64) + BitVec.ofNat 64 8 = p + 0x2c8#64 by bv_omega] at h

private theorem ep_uninit_split16 (p w : BitVec 64) :
    ptsToUninit (p + 0x2c0#64) 0x250 =
      (ptsToUninit (p + 0x2c0#64) 8 ∗ ptsToUninit (p + 0x2c8#64) 8 ∗
       ptsToUninit (p + BitVec.ofNat 64 (0x2c8 + (leBytes64 w).length)) (40 - (leBytes64 w).length) ∗
       ptsToUninit (p + 0x2f0#64) 0x220) := by
  rw [length_leBytes64, show (40 - 8 : Nat) = 32 from rfl, show (0x250 : Nat) = 8 + (8 + (32 + 0x220)) from rfl]
  repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  simp only [BitVec.add_assoc]; rfl

section EpilogueBlocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {mode : BudgetMode}
  {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
  (deps : SpqrDecodeStateDepsU onExit pl ctx mode heap block)
  (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail : Nat) (ab : AllocaId → BitVec 64)

omit [SepPersistent ctx] in
/-- `B184`: function return (`ret []`). -/
theorem wp_ds_184 (pa' sa' : Nat)
    (hab : DsAllocaOk ab)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (PqRatchetStateResultOwn block sretPtr .full (spqrDecodeState bs) ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa' ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 184 [] := by
  prog_steps_block
  dsimp only [dsPost, allocaRes, matchGprList, spqrDecodeState_l2]
  rw [(ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]
  dsimp only [GeneratedLean.VDec.SpqrV5DecodeStateDecomp.spqrDecodeState_l1,
    ProofLib.Arm64.V4.allocaResAux]
  simp only [sepConj_emp]
  ipm enter as [hres, hvec, hh, ha0, ha1]
  ipm update intro
  ipm goal split left [ha0, ha1]
  · ipm goal split
    · exact hab.1
    · ipm goal split left [ha0]
      · ipm frame!
      · ipm goal split
        · exact hab.2.1
        · ipm frame!
  · ipm goal exists pa', sa'; ipm goal split
    · exact ⟨hpa', hsa'⟩
    · ipm frame!

omit [SepPersistent ctx] in
/-- `B184` absorbs `|==>` because it returns directly into `dsPost` (which starts with `|==>`). -/
theorem dsWp_184_bupd (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 184 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 184 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  rw [show spqrDecodeState_l2.blocks[184]? = some { params := [], ops := [], term := .ret [] } from rfl]
  dsimp only [A, progArch, ProofLib.Core.V5.midArch]
  rw [arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ wpOps _ _ _ _ _ _ [] _ _)) ⊢ (emp ∗ wpOps _ _ _ _ _ _ [] _ _)
  rw [emp_sepConj]
  dsimp only [wpOps, wpTerm, dsPost]
  exact Entails.of_eq (AtomSep.bupd_trans _)

omit [SepPersistent ctx] in
/-- Direct `|==>` elimination at a `progArch` `.call` op. -/
theorem wpOps_progCall_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.call sym cc argVars :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k :=
  (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_bupd

omit [SepPersistent ctx] in
/-- Direct `|==>` elimination at a `progArch` `.store` op. -/
theorem wpOps_progStore_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar valVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.store w addrVar valVar :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.store w addrVar valVar :: rest) env k :=
  (ProofLib.Core.V5.instElimBupdWpOpsStore
    (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar valVar rest env k).elim_bupd

omit [SepPersistent ctx] in
/-- Direct `|==>` elimination at a `progArch` `.load` op. -/
theorem wpOps_progLoad_bupd {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp} :
    (|==> wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
      (.load w addrVar :: rest) env k) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k := by
  dsimp only [wpOps, ProofLib.V4.wpOp, progArch, ProofLib.Core.V5.midArch]
  rw [arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
  rw [emp_sepConj]
  exact uninitBupd_bupd arm64V4Arch.logic _

omit [SepPersistent ctx] in
/-- Direct `ptsToUninit` materialization lemma at a `progArch` `.call` op. -/
theorem wpOps_progCall_materialize_uninit {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.call sym cc argVars :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k :=
  (ProofLib.Core.V5.instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k).elim_uninit addr len R h

omit [SepPersistent ctx] in
/-- Direct `ptsToUninit` materialization lemma at a `progArch` `.load` op. -/
theorem wpOps_progLoad_materialize_uninit {P : MidProg} {ext : Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}
    {w : ProofLib.V4.MemW} {addrVar : ProofLib.V4.VarId}
    {rest : List ProofLib.V4.Op} {env : List Val} {k : List Val → SepProp}
    (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ R) ⊢
        wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
          (.load w addrVar :: rest) env k) :
    (ptsToUninit addr len ∗ R) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.load w addrVar :: rest) env k :=
  (ProofLib.Core.V5.instElimUninitWpOpsLoad
    (progArch arm64V4Arch .erased P ext cfg onExit) ext cfg ab onExit w addrVar rest env k).elim_uninit addr len R h

omit [SepPersistent ctx] in
/-- `B129`: empty-slice fast path (`bs = []`) writing default `PqRatchetState` directly to `sretPtr`.
Takes pre-materialized padding slices `(t1, t2, t3)` (materialized in `B0` before branching to `B129`). -/
theorem wp_ds_129 (t1 t2 t3 : List (BitVec 8))
    (hbs_nil : bs = []) (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (ht1 : t1.length = 40) (ht2 : t2.length = 72) (ht3 : t3.length = 216) :
    (ptsToUninit sretPtr 8 ∗ ptsTo (sretPtr + 8#64) .full t1 ∗
     ptsToUninit (sretPtr + 0x30#64) 8 ∗ ptsTo (sretPtr + 0x38#64) .full t2 ∗
     ptsToUninit (sretPtr + 0x80#64) 8 ∗ ptsTo (sretPtr + 0x88#64) .full t3 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap physAvail slotsAvail ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 129 [.int .w64 sretPtr] := by
  prog_steps_block
  have hdec : spqrDecodeState bs = .ok { versionNegotiation := none, chain := none, inner := none } := by
    subst hbs_nil; rfl
  ipm enter as [h80, h30, h0, hp1, hp2, hp3, hvec, hh, ha0, ha1]
  ipm goal apply by wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab physAvail slotsAvail
    hab (Nat.sub_le _ _) (Nat.sub_le _ _)
  rw [hdec]
  ipm frame!
  dsimp only [PqRatchetStateResultOwn, Val.encodeLE]
  ipm goal apply by pqRatchetStatePBOwn_default_of_niche_pts block sretPtr hsret_b ht1 ht2 ht3
  dsimp only [ptsToU64, vecNoneNicheWord, nicheMinus3Word]
  ipm frame!

/-- `B135..B136`: `.ok st` return epilogue (`memcpy` 336B to `ab 0`, niche check, `memcpy` to `sretPtr + 0x10`, `storePair64`). -/
theorem wp_ds_135 (st : PqRatchetState) (pa' sa' : Nat)
    (hdec : spqrDecodeState bs = .ok st)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full st ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      135 [.int .w64 sretPtr, .int .w64 (ab 0 + 0x160#64)] := by
  have hab0 := hab.1
  ipm enter as [hpq, hu0, hu2c0, ha1, hsret, hvec, hh]
  ipm have exists w0, exists w1, exists tail336, exists H, [pure hpqp, hp0, hp1, hptail, hH] consuming hpq by
    pqRatchetStatePBOwn_unpack_head16_tail336 block (ab 0 + 0x160#64) st
  rcases hpqp with ⟨hw0_ne, htail_len, hrebuild⟩
  have hu0_split : ptsToUninit (ab 0) 0x160 =
      (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 0x10) := by
    rw [show (0x160 : Nat) = 0x150 + 0x10 from rfl]
    exact ptsToUninit_split_len (ab 0) 0x150 0x10 (by decide)
  ipm have [hu0_150, hu150] consuming hu0 by Entails.of_eq hu0_split
  have hp1_addr : (ab 0 + 0x160#64) + 8#64 = ab 0 + 0x168#64 := by bv_omega
  have hpt_addr : (ab 0 + 0x160#64) + 0x10#64 = ab 0 + 0x170#64 := by bv_omega
  ipm have hp1 consuming hp1 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 w1)) hp1_addr)
  ipm have hptail consuming hptail by Entails.of_eq (congrArg (fun a => ptsTo a .full tail336) hpt_addr)
  have hmc := ds_call_memcpy (mcs := deps.calleeStackU) .full tail336 0x150 (deps.memcpy_ok .full tail336)
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! hmc => r0)
  · exact ⟨rfl, htail_len, by omega, add_bnd_v5 (p := ab 0) (off := 0x170) (sz := 0x150) (by omega)⟩
  · v5_ipm_do prog_steps_block
    v5_ipm_do (split_ifs with hCond)
    · exfalso; exact hw0_ne (by simpa using hCond)
    · have hsret_split : ptsToUninit sretPtr 0x160 =
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 0x10#64) 0x150) := by
        rw [show (0x160 : Nat) = 8 + (8 + 0x150) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      ipm have [hs_0, hs_8, hs_10] consuming hsret by Entails.of_eq hsret_split
      v5_ipm_do prog_steps_block
      v5_ipm_do (prog_ext_call! hmc => r1)
      · exact ⟨rfl, htail_len, add_bnd_v5 (p := sretPtr) (off := 0x10) (sz := 0x150) (by omega), by omega⟩
      · v5_ipm_do prog_steps_block
        ipm exit
        ipm enter as [_, [[[[[[[[[[[hs8, hs0], hmc_dst2], hp1], hu150], hH], hp0], hh], hvec], hu2c0], ha1], hmc_src], hs10]
        ipm goal apply by dsWp_184_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab []
        ipm update hu_0 consuming hmc_dst2 by ptsTo_uninit_of_full (ab 0) tail336
        ipm update hu_160 consuming hp0 by ptsTo_u64_to_uninit (ab 0 + 0x160#64) w0
        ipm update hu_168 consuming hp1 by ptsTo_u64_to_uninit (ab 0 + 0x168#64) w1
        ipm update hu_170 consuming hmc_src by ptsTo_uninit_of_full (ab 0 + 0x170#64) tail336
        ipm update intro
        rw [htail_len]
        have ha0_merge :
            (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 0x10 ∗
             ptsToUninit (ab 0 + 0x160#64) 8 ∗ ptsToUninit (ab 0 + 0x168#64) 8 ∗
             ptsToUninit (ab 0 + 0x170#64) 0x150 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250) =
            ptsToUninit (ab 0) 1296 := by
          rw [show (1296 : Nat) = 0x150 + (0x10 + (8 + (8 + (0x150 + 0x250)))) from rfl]
          repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
          simp only [BitVec.add_assoc]; rfl
        ipm goal apply by wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab pa' sa' hab hpa' hsa'
        rw [hdec, ← ha0_merge]
        ipm frame!
        dsimp only [PqRatchetStateResultOwn, Val.encodeLE]
        ipm goal apply by hrebuild sretPtr hsret_b
        ipm frame!

/-- `B180..B184`: free `ProstDecodeErrOwn` (non-owning kind), write `Err(.stateDecode)` to `sretPtr`, return. -/
theorem wp_ds_180 (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      180 [.int .w64 sretPtr, .int .w64 boxPtr] := by
  have hfree_stk : deps.codec.freeStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.1
    omega
  ipm enter as [herr, ha0, ha1, hsret, hvec, hh]
  dsimp only [ProstDecodeErrOwn]
  ipm have exists kindBytes, exists stackCap, exists es, [pure herrp, hinner] from hyp herr
  rcases herrp with ⟨hbox_ne, ⟨k, hk11, hkind_t8⟩, hes_le, hcap_le⟩
  dsimp only [ProstDecodeErrorInnerOwn]
  ipm have exists stackPtr, [pure hinnerp, hcap_p, hstk_p, hlen_p, hkind_p, hbox_blk, hstk_buf] from hyp hinner
  rcases hinnerp with ⟨_, hbox_al, _, hbox_b, hkind_len⟩
  let w0 : BitVec 64 := 0x8000000000000000#64 + BitVec.ofNat 64 k
  have hkind_split : ptsTo (boxPtr + 24#64) .full kindBytes =
      (ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗ ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8)) := by
    have h1 := ptsTo_append (addr := boxPtr + 24#64) (dq := .full) (bs1 := leBytes64 w0)
      (bs2 := kindBytes.drop 8) (by simp [hkind_len])
    rw [length_leBytes64, show (boxPtr + 24#64) + BitVec.ofNat 64 8 = boxPtr + 32#64 by bv_omega] at h1
    have h2 : leBytes64 w0 ++ kindBytes.drop 8 = kindBytes := by
      rw [← hkind_t8, List.take_append_drop]
    rw [h2] at h1; exact h1
  ipm have [hkind0, hkind_rest] consuming hkind_p by Entails.of_eq hkind_split
  dsimp only [ptsToU64]
  v5_ipm_do prog_steps_block
  have ⟨hslt, hxor, hult⟩ := nonOwningKind_word_checks hk11
  have hw0_slt : w0.slt 0#64 = true := hslt
  have hw0_xor : w0 ^^^ 0x8000000000000000#64 = BitVec.ofNat 64 k := hxor
  have hk_ule : (11#64 : BitVec 64).ule (BitVec.ofNat 64 k) = false := by
    have hk_lt : (BitVec.ofNat 64 k).toNat < (11#64 : BitVec 64).toNat := by simpa [BitVec.ult] using hult
    simp only [BitVec.ule, decide_eq_false_iff_not]; omega
  v5_ipm_do (simp only [hw0_slt, ↓reduceIte, hw0_xor, hk_ule, Bool.false_eq_true])
  -- B181: check stackCap == 0
  have hfinish_183 :
        (ptsTo boxPtr .full (leBytes64 (BitVec.ofNat 64 stackCap)) ∗
         ptsTo (boxPtr + 8#64) .full (leBytes64 stackPtr) ∗
         ptsTo (boxPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 es.length)) ∗
         ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗
         ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8) ∗
         block boxPtr 72 ∗
         ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
         ptsToUninit sretPtr 0x160 ∗
         SpqrByteVecOwn block vecHdrPtr dq bs ∗
         heap pa' sa') ⊢
        DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
          183 [.int .w64 sretPtr, .int .w64 boxPtr] := by
      have hdb := ds_call_dealloc (mcs := deps.calleeStackU) boxPtr 72 pa' sa' deps.codec.freeStack hfree_stk
        (deps.codec.dealloc_ok hlin boxPtr 72 pa' sa')
      have hbox_uninit :
          (ptsToUninit boxPtr 8 ∗ ptsToUninit (boxPtr + 8#64) 8 ∗ ptsToUninit (boxPtr + 16#64) 8 ∗
           ptsToUninit (boxPtr + 24#64) 8 ∗ ptsToUninit (boxPtr + 32#64) 40) = ptsToUninit boxPtr 72 := by
        rw [show (72 : Nat) = 8 + (8 + (8 + (8 + 40))) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      have hsret_split : ptsToUninit sretPtr 0x160 =
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
           ptsToUninit (sretPtr + 9#64) 23 ∗ ptsToUninit (sretPtr + 0x20#64) 320) := by
        rw [show (0x160 : Nat) = 8 + (1 + (23 + 320)) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      rw [hsret_split]
      prog_steps_block
      refine Entails.trans ?_ (wpOps_progCall_materialize_uninit (sretPtr + 9#64) 23
        (ptsToUninit (sretPtr + 0x20#64) 320 ∗
         ptsTo boxPtr .full (leBytes64 (BitVec.ofNat 64 stackCap)) ∗
         ptsTo (boxPtr + 8#64) .full (leBytes64 stackPtr) ∗
         ptsTo (boxPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 es.length)) ∗
         ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗
         ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8) ∗
         block boxPtr 72 ∗ ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
         ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
         SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa' sa')
        fun errPad herrPad =>
        Entails.trans ?_ (wpOps_progCall_materialize_uninit (sretPtr + 0x20#64) 320
          (ptsTo (sretPtr + 9#64) .full errPad ∗
           ptsTo boxPtr .full (leBytes64 (BitVec.ofNat 64 stackCap)) ∗
           ptsTo (boxPtr + 8#64) .full (leBytes64 stackPtr) ∗
           ptsTo (boxPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 es.length)) ∗
           ptsTo (boxPtr + 24#64) .full (leBytes64 w0) ∗
           ptsTo (boxPtr + 32#64) .full (kindBytes.drop 8) ∗
           block boxPtr 72 ∗ ptsToUninit (ab 0) 1296 ∗ ptsToUninit (ab 1) 8 ∗
           ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 1 ∗
           SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa' sa')
          fun tail320 htail320 => ?_))
      · sep_perm
      · sep_perm
      · ipm enter as [hp20, hp9, hcp, hsp, hlp, hk0, hkr, hbb, ha0', ha1', hs0, hs8, hv, hh']
        ipm goal apply by (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch dsProg
          (dsExt onExit pl ctx deps.calleeStackU) {} ab (fun o _ => onExit o) ..).elim_bupd
        ipm update hub0 consuming hcp by ptsTo_u64_to_uninit boxPtr (BitVec.ofNat 64 stackCap)
        ipm update hub8 consuming hsp by ptsTo_u64_to_uninit (boxPtr + 8#64) stackPtr
        ipm update hub16 consuming hlp by ptsTo_u64_to_uninit (boxPtr + 16#64) (BitVec.ofNat 64 es.length)
        ipm update hub24 consuming hk0 by ptsTo_u64_to_uninit (boxPtr + 24#64) w0
        ipm update hub32 consuming hkr by ptsTo_uninit_of_full (boxPtr + 32#64) (kindBytes.drop 8)
        ipm update intro
        rw [show (kindBytes.drop 8).length = 40 by simp [hkind_len]]
        ipm have hub72 consuming [hub0, hub8, hub16, hub24, hub32] by Entails.of_eq hbox_uninit
        v5_ipm_do (prog_ext_call! hdb => _)
        v5_ipm_do prog_steps_block
        ipm goal apply by wp_ds_184 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab pa' sa' hab hpa' hsa'
        rw [hdec]
        ipm frame!
        ipm goal apply by pqRatchetStateResultOwn_err_stateDecode_of_pts block sretPtr hsret_b herrPad htail320
        dsimp only [ptsToU64, ptsToU8, nicheMinus2Word, Val.encodeLE]
        ipm frame!
  v5_ipm_do prog_steps_block
  v5_ipm_do (split_ifs with hCond)
  · -- stackCap == 0
    ipm goal apply by hfinish_183; ipm frame!
  · -- stackCap != 0 -> B182 frees stack buffer
      have hcap_pos : 0 < stackCap := by
        by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; simp at hCond
      dsimp only [ProstStackBufOwn]
      simp only [hcap_pos, ↓reduceIte]
      ipm have [pure hstkp, hsp_es, hsp_un, hsp_blk] from hyp hstk_buf
      rcases hstkp with ⟨hes_le_cap, _, hsp_ne, _, _⟩
      have hds := ds_call_dealloc (mcs := deps.calleeStackU) stackPtr (32 * stackCap) pa' sa' deps.codec.freeStack hfree_stk
        (deps.codec.dealloc_ok hlin stackPtr (32 * stackCap) pa' sa')
      v5_ipm_do prog_steps_block
      ipm goal apply by (ProofLib.Core.V5.instElimBupdWpOpsProgCall arm64V4Arch dsProg
        (dsExt onExit pl ctx deps.calleeStackU) {} ab (fun o _ => onExit o) ..).elim_bupd
      ipm update husp1 consuming hsp_es by ptsTo_uninit_of_full stackPtr _
      ipm update intro
      rw [prostStackBytes_length]
      have hsp_merge :
          (ptsToUninit stackPtr (32 * es.length) ∗
           ptsToUninit (stackPtr + BitVec.ofNat 64 (32 * es.length)) (32 * stackCap - 32 * es.length)) =
          ptsToUninit stackPtr (32 * stackCap) := by
        have h := (ptsToUninit_split_len stackPtr (32 * es.length) (32 * stackCap - 32 * es.length)
          (by have := Nat.mul_le_mul_left 32 hes_le_cap; omega)).symm
        rwa [Nat.add_sub_of_le (Nat.mul_le_mul_left 32 hes_le_cap)] at h
      ipm have husp consuming [husp1, hsp_un] by Entails.of_eq hsp_merge
      v5_ipm_do (prog_ext_call! hds => _)
      v5_ipm_do (dsimp only [wpOps, wpTerm])
      ipm goal apply by hfinish_183; ipm frame!

/-- `B179`: `memcpy` 352B `PqRatchetState` to `ab 0 + 0x2c0`, `drop_pq`, jump to `B180`. -/
theorem wp_ds_179 (stErr : PqRatchetState) (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      179 [.int .w64 sretPtr, .int .w64 boxPtr] := by
  have hab0 := hab.1
  have hdp_stk : deps.dropPqStack ≤ deps.calleeStackU := deps.calleeStackU_bounds.2.2.2.2.2.2.2.1 hlin
  ipm enter as [hpq, herr, hu0, hu2c0, ha1, hsret, hvec, hh]
  ipm have exists pqBs, exists Hpq, [pure hpqp, hpq_p, hpq_h] consuming hpq by
    relocatable_pqRatchetStatePBOwn block stErr (ab 0 + 0x160#64)
      (add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega))
  rcases hpqp with ⟨hpqLen, hpqRb⟩
  have hmc := ds_call_memcpy (mcs := deps.calleeStackU) .full pqBs 0x160 (deps.memcpy_ok .full pqBs)
  have hdp := ds_call_dropPq (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) 0x160
    (PqRatchetStatePBOwn block (ab 0 + 0x2c0#64) .full stErr) pa' sa' deps.dropPqStack hdp_stk
    (deps.drop_pq_ok hlin (ab 0 + 0x2c0#64) stErr pa' sa')
  have hu2c0_split : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 0x160 ∗ ptsToUninit (ab 0 + 0x420#64) 0xf0) := by
    rw [show (0x250 : Nat) = 0x160 + 0xf0 from rfl]
    have h := ptsToUninit_split_len (ab 0 + 0x2c0#64) 0x160 0xf0 (by decide)
    rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 0x160 = ab 0 + 0x420#64 by bv_omega] at h
  ipm have [hu_2c0, hu_420] consuming hu2c0 by Entails.of_eq hu2c0_split
  v5_ipm_do prog_steps_block
  v5_ipm_do (prog_ext_call! hmc => r0)
  · exact ⟨rfl, hpqLen,
      add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega),
      add_bnd_v5 (p := ab 0) (off := 0x160) (sz := 0x160) (by omega)⟩
  · ipm exit
    ipm enter as [_, [[[[[[[[hpq_dst, hpq_src], hu0], herr], ha1], hsret], hvec], hh], hu_420], hpq_h]
    ipm have hpq2 consuming [hpq_dst, hpq_h] by
      hpqRb (ab 0 + 0x2c0#64) (add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega))
    v5_ipm_do prog_steps_block
    ipm update hu_160 consuming hpq_src by ptsTo_uninit_of_full (ab 0 + 0x160#64) pqBs
    rw [hpqLen]
    v5_ipm_do (prog_ext_call! hdp => _)
    · exact ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 0x160) (by omega)⟩
    · v5_ipm_do (dsimp only [wpOps, wpTerm])
      ipm exit
      ipm enter as [_, [[[[[[[[exists pa2, [pure hpa2, hu_2c0', hh2]], hvec], hu_420], hsret], ha1], herr], hu0], hu_160]]
      have ha0_merge :
          (ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x160#64) 0x160 ∗
           ptsToUninit (ab 0 + 0x2c0#64) 0x160 ∗ ptsToUninit (ab 0 + 0x420#64) 0xf0) =
          ptsToUninit (ab 0) 1296 := by
        rw [show (1296 : Nat) = 0x160 + (0x160 + (0x160 + 0xf0)) from rfl]
        repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
        simp only [BitVec.add_assoc]; rfl
      ipm goal apply by wp_ds_180 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab boxPtr maxStack pa2 sa'
        hlin hdec hab hsret_b (by omega) hsa'
      rw [← ha0_merge]
      ipm frame!

/-- `B178`: `DecodeError::push(ab 0 + 0x2c0, msgPtr, msgLen, fieldPtr, fieldLen)` then `B179`. -/
theorem wp_ds_178 (stErr : PqRatchetState) (boxPtr msgPtr msgLen fieldPtr fieldLen : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗
     ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      178 [.int .w64 (ab 0 + 0x2c0#64), .int .w64 sretPtr,
           .int .w64 msgPtr, .int .w64 fieldPtr, .int .w64 msgLen, .int .w64 fieldLen] := by
  have hpush_stk : 176 + Nat.max deps.codec.allocStack deps.codec.reallocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.2.2.2
    omega
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fieldPtr, fieldLen⟩
  have hep := ds_call_errPush (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) boxPtr entry k pa sa
    deps.codec.allocStack deps.codec.reallocStack hpush_stk
    (err_push_wrap_u_ok deps.codec hlin (ab 0 + 0x2c0#64) boxPtr entry k pa sa)
  prog_enter
  prog_ext_call hep with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
      ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs)
  · ipm enter as [hpq, h2c0, herr, hu0, hu2c8, ha1, hsret, hvec, hh]
    ipm goal split left [h2c0, herr, hh]
    · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, ptsToU64]
      ipm goal split
      · exact ⟨rfl, rfl, rfl, rfl, rfl, hk, hp_step, hs_step⟩
      · ipm frame!
    · ipm frame!
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.nil_append]
      ipm enter as [[exists pa', exists sa', [pure hbud, h2c0', herr', hh']], [hpq, hu0, hu2c8, ha1, hsret, hvec]]
      ipm have h2c0' consuming h2c0' by Entails.of_eq (rfl : ptsToU64 (ab 0 + 0x2c0#64) .full boxPtr = ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr))
      v5_ipm_do prog_steps_block
      ipm update hu_2c0 consuming h2c0' by ptsTo_u64_to_uninit (ab 0 + 0x2c0#64) boxPtr
      have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248) =
          ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
        have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 8 0x248 (by decide)).symm
        rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
      ipm goal apply by wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr (k + 1)
        pa' sa' hlin hdec hab hsret_b (by omega) (by omega)
      rw [← hmerge]
      ipm frame!
    · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

/-- `B168`: push `("PqRatchetState", 14, fieldPtr, 5)` -> `B178`. -/
theorem wp_ds_168 (stErr : PqRatchetState) (boxPtr msgPtr fieldPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 boxPtr) ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c8#64) 0x248 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      168 [.int .w64 sretPtr, .int .w64 msgPtr, .int .w64 fieldPtr] := by
  prog_steps_block
  exact wp_ds_178 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
    k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem

theorem wp_ds_177 (stErr : PqRatchetState) (boxPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      177 [.int .w64 sretPtr, .int .w64 boxPtr] := by
  rw [ep_uninit_split8 (ab 0)]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_178 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _ _ _
    k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem)
  dsimp only [Val.encodeLE]; sep_perm

theorem wp_ds_167 (stErr : PqRatchetState) (boxPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      167 [.int .w64 sretPtr, .int .w64 boxPtr] := by
  rw [ep_uninit_split8 (ab 0)]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_168 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
    k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem)
  dsimp only [Val.encodeLE]; sep_perm

theorem wp_ds_146 (stErr : PqRatchetState) (boxPtr : BitVec 64)
    (k pa sa : Nat) (hlin : mode = .linear) (hk : k ≤ 5)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗ ProstDecodeErrOwn block boxPtr k ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      146 [.int .w64 boxPtr, .int .w64 sretPtr] := by
  rw [ep_uninit_split8 (ab 0)]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_168 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr _ _
    k pa sa hlin hk hdec hab hsret_b hp_step hs_step hpa_rem hsa_rem)
  dsimp only [Val.encodeLE]; sep_perm

/-- `B134`: forward `boxPtr` -> `B179`. -/
theorem wp_ds_134 (stErr : PqRatchetState) (boxPtr : BitVec 64) (maxStack pa' sa' : Nat)
    (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hpa' : physAvail - deps.physNeedU bs ≤ pa') (hsa' : slotsAvail - deps.slotsNeedU bs ≤ sa') :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ProstDecodeErrOwn block boxPtr maxStack ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa' sa') ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      134 [.int .w64 boxPtr, .int .w64 sretPtr] := by
  prog_steps_block
  exact wp_ds_179 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr maxStack
    pa' sa' hlin hdec hab hsret_b hpa' hsa'

/-- `B133`: store `kindTag` at `ab 0 + 0x2c0`, call `DecodeError::from(ab 0 + 0x2c0)`, jump to `B134`. -/
theorem wp_ds_133 (stErr : PqRatchetState) (kindTag : BitVec 64) (tailBytes : List (BitVec 8))
    (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (htail : tailBytes.length ≤ 40)
    (hkind : ∃ k : Nat, k < 11 ∧ kindTag = 0x8000000000000000#64 + BitVec.ofNat 64 k)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
     ptsTo (ab 0 + 0x2c8#64) .full tailBytes ∗
     ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length)) (40 - tailBytes.length) ∗
     ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      133 [.int .w64 kindTag, .int .w64 sretPtr] := by
  have hab0 := hab.1
  have hef_stk : 32 + deps.codec.allocStack ≤ deps.calleeStackU := by
    have h1 := deps.calleeStackU_bounds.2.2.2.2.2.2.1 hlin
    have h2 := deps.codec.baseCalleeStack_bounds.2.2.2.2.1
    omega
  let initBs := leBytes64 kindTag ++ tailBytes
  have hinit_len : initBs.length = 8 + tailBytes.length := by simp [initBs]
  have hef := ds_call_errFrom (mcs := deps.calleeStackU) (ab 0 + 0x2c0#64) initBs 0 pa sa
    deps.codec.allocStack hef_stk
    (err_from_uninit_u_ok deps.codec hlin (ab 0 + 0x2c0#64) initBs 0 pa sa)
  have hjoin_init : (ptsTo (ab 0 + 0x2c0#64) .full (leBytes64 kindTag) ∗ ptsTo (ab 0 + 0x2c8#64) .full tailBytes) =
      ptsTo (ab 0 + 0x2c0#64) .full initBs := by
    have h := (ptsTo_append (addr := ab 0 + 0x2c0#64) (dq := .full) (bs1 := leBytes64 kindTag)
      (bs2 := tailBytes) (by simp; omega)).symm
    rwa [length_leBytes64, show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 8 = ab 0 + 0x2c8#64 by bv_omega] at h
  have hu_addr : (ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length =
      ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length) := by
    rw [hinit_len]; bv_omega
  prog_steps_block
  ipm enter as [h2c0, hpq, hu0, htail_p, hu_tail, hu2f0, ha1, hsret, hvec, hh]
  dsimp only [Val.encodeLE]
  ipm have hinit_p consuming [h2c0, htail_p] by Entails.of_eq hjoin_init
  ipm have hu_tail consuming hu_tail by
    Entails.of_eq (by rw [hu_addr, show 48 - initBs.length = 40 - tailBytes.length by omega] :
      ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + tailBytes.length)) (40 - tailBytes.length) =
      ptsToUninit ((ab 0 + 0x2c0#64) + BitVec.ofNat 64 initBs.length) (48 - initBs.length))
  ipm exit
  prog_ext_call hef with (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
      ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220 ∗ ptsToUninit (ab 1) 8 ∗
      ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs)
  · ipm enter as [_, [[[[[[[[hpq, hu0], hu2f0], ha1], hsret], hvec], hh], hinit_p], hu_tail]]
    ipm goal split left [hinit_p, hu_tail, hh]
    · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      ipm goal split
      · refine ⟨rfl, add_bnd_v5 (p := ab 0) (off := 0x2c0) (sz := 48) (by omega), by omega, by omega, ?_, hp_step, hs_step⟩
        rcases hkind with ⟨k, hk11, rfl⟩
        refine ⟨k, hk11, ?_⟩
        dsimp only [initBs]
        rw [List.take_append_of_le_length (by rw [length_leBytes64]),
            List.take_of_length_le (by rw [length_leBytes64])]
      · ipm frame!
    · ipm frame!
  · intro rets
    rcases rets with _ | ⟨v, rest⟩
    · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim
    · cases v with
      | int w boxPtr =>
        cases w with
        | w64 =>
          rcases rest with _ | ⟨_, _⟩
          · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse, List.cons_append, List.nil_append, wpOps, wpTerm]
            ipm enter as [[hu_48, herr, hh'], [hpq, hu0, hu2f0, ha1, hsret, hvec]]
            have hmerge : (ptsToUninit (ab 0 + 0x2c0#64) 48 ∗ ptsToUninit (ab 0 + 0x2f0#64) 0x220) =
                ptsToUninit (ab 0 + 0x2c0#64) 0x250 := by
              have h := (ptsToUninit_split_len (ab 0 + 0x2c0#64) 48 0x220 (by decide)).symm
              rwa [show (ab 0 + 0x2c0#64) + BitVec.ofNat 64 48 = ab 0 + 0x2f0#64 by bv_omega] at h
            ipm goal apply by wp_ds_134 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr boxPtr 0
              (pa - prostErrStepPhys) (sa - prostErrStepSlots) hlin hdec hab hsret_b hpa_rem hsa_rem
            rw [← hmerge]
            ipm frame!
          · dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
            exact pure_sepConj_elim_left False.elim
        | _ => dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim
      | _ => dsimp only [mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]; exact pure_sepConj_elim_left False.elim

theorem wp_ds_130 (stErr : PqRatchetState) (payWord : BitVec 64)
    (pa sa : Nat) (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      130 [.int .w64 sretPtr, .int .w64 0x8000000000000006#64, .int .w64 payWord] := by
  rw [ep_uninit_split16 (ab 0) payWord]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_133 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr _ (leBytes64 payWord)
    pa sa hlin hdec hab hsret_b (by simp) ⟨4, by decide, by decide⟩ hp_step hs_step hpa_rem hsa_rem)
  dsimp only [Val.encodeLE]; sep_perm

theorem wp_ds_131 (stErr : PqRatchetState) (payWord : BitVec 64)
    (pa sa : Nat) (hlin : mode = .linear) (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab) (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗ ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗ SpqrByteVecOwn block vecHdrPtr dq bs ∗ heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      131 [.int .w64 payWord, .int .w64 sretPtr] := by
  rw [ep_uninit_split16 (ab 0) payWord]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_133 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr _ (leBytes64 payWord)
    pa sa hlin hdec hab hsret_b (by simp) ⟨3, by decide, by decide⟩ hp_step hs_step hpa_rem hsa_rem)
  dsimp only [Val.encodeLE]; sep_perm

/-- `B132`: `tag = 0` error (`InvalidTag`, kindTag `0x8000000000000005`, empty payload). -/
theorem wp_ds_132 (stErr : PqRatchetState)
    (pa sa : Nat) (hlin : mode = .linear)
    (hdec : spqrDecodeState bs = .error .stateDecode)
    (hab : DsAllocaOk ab)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (hp_step : prostErrStepPhys ≤ pa) (hs_step : prostErrStepSlots ≤ sa)
    (hpa_rem : physAvail - deps.physNeedU bs ≤ pa - prostErrStepPhys)
    (hsa_rem : slotsAvail - deps.slotsNeedU bs ≤ sa - prostErrStepSlots) :
    (PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full stErr ∗
     ptsToUninit (ab 0) 0x160 ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit (ab 1) 8 ∗
     ptsToUninit sretPtr 0x160 ∗
     SpqrByteVecOwn block vecHdrPtr dq bs ∗
     heap pa sa) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      132 [.int .w64 sretPtr, .int .w64 0x8000000000000006#64] := by
  have hsplit : ptsToUninit (ab 0 + 0x2c0#64) 0x250 =
      (ptsToUninit (ab 0 + 0x2c0#64) 8 ∗
       ptsToUninit (ab 0 + BitVec.ofNat 64 (0x2c8 + ([] : List (BitVec 8)).length)) 40 ∗
       ptsToUninit (ab 0 + 0x2f0#64) 0x220) := by
    rw [show (0x250 : Nat) = 8 + (40 + 0x220) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
    simp only [List.length_nil, BitVec.add_assoc]; rfl
  rw [hsplit]
  prog_steps_block
  refine Entails.trans ?_ (wp_ds_133 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab stErr _ []
    pa sa hlin hdec hab hsret_b (by decide) ⟨5, by decide, by decide⟩ hp_step hs_step hpa_rem hsa_rem)
  rw [AtomSep.ptsTo_nil]; sep_perm

/-! ## 7. Shared Cursor Forget, Loop Continuation `DsB2Cont`, & `B122..B124` -/

/-- Canonical 10-parameter loop argument vector for `B2` / `B122` in `spqrDecodeState_l2`. -/
abbrev dsLoopArgs (ab : AllocaId → BitVec 64) (sretPtr : BitVec 64) (v8 : BitVec 128) : List Val :=
  [.int .w64 sretPtr, .int .w64 (ab 1 + 8#64), .int .w64 0x8000000000000006#64,
   .int .w64 (ab 0 + 0x160#64), .int .w64 vecNoneNicheWord, .int .w64 (ab 0 + 0x1e0#64),
   .int .w64 8#64, .int .w64 nicheMinus2Word, .int .w64 1#64, .v128 v8]

/-- Forget the stack-allocated `ProstSubCursorOwn` at `(ab 1, ab 0 + 0x150)` back to
`ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8`. -/
theorem forget_sub_cursor (ab : AllocaId → BitVec 64) (dataPtr : BitVec 64)
    (bs cur : List (BitVec 8)) :
    (ptsToUninit (ab 0) 0x150 ∗ ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur) ⊢
      |==> (ptsToUninit (ab 0) 0x160 ∗ ptsToUninit (ab 1) 8) := by
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn]
  ipm enter as [hu150, [pure hsub, [pure hbuf, h1, h150, h158]]]
  ipm update hu1 consuming h1 by ptsTo_u64_to_uninit (ab 1) (ab 0 + 0x150#64)
  ipm update hu_150 consuming h150 by ptsTo_u64_to_uninit (ab 0 + 0x150#64) _
  ipm update hu_158 consuming h158 by ptsTo_u64_to_uninit ((ab 0 + 0x150#64) + 8#64) _
  ipm update intro
  have hm : (ptsToUninit (ab 0) 0x150 ∗ ptsToUninit (ab 0 + 0x150#64) 8 ∗
      ptsToUninit ((ab 0 + 0x150#64) + 8#64) 8) = ptsToUninit (ab 0) 0x160 := by
    rw [show (0x160 : Nat) = 0x150 + (8 + 8) from rfl]
    repeat rw [ptsToUninit_split_len _ _ _ (by decide)]
  rw [← hm]; ipm frame!

omit [SepPersistent ctx] in
/-- `B135` absorbs `|==>` because its first non-pure op is `.load` (wrapped in `uninitBupd`). -/
theorem dsWp_135_bupd (args : List Val) :
    (|==> DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 135 args) ⊢
      DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 135 args := by
  let A := progArch arm64V4Arch .erased dsProg (dsExt onExit pl ctx deps.calleeStackU) {} (fun o _ => onExit o)
  refine Entails.trans (bupd_mono (ProofLib.V4.wpBlockTerm_elim A _ _ _ _ _ _ _ _ _ _)) ?_
  refine Entails.trans ?_ (ProofLib.V4.wpBlockTerm_unfold A _ _ _ _ _ _ _ _ _ _)
  dsimp only [wpBlockStep]
  have ⟨ops, t, h135⟩ : ∃ ops t, spqrDecodeState_l2.blocks[135]? =
      some { params := [.int .w64, .int .w64],
             ops := .pure (.allocaAddr 0 352) [] :: .load .w64 0 :: ops,
             term := t } := ⟨_, _, rfl⟩
  rw [h135]
  dsimp only [A, progArch, ProofLib.Core.V5.midArch]
  rw [arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ wpOps _ _ _ _ _ _ _ _ _)) ⊢ (emp ∗ wpOps _ _ _ _ _ _ _ _ _)
  rw [emp_sepConj]
  dsimp only [wpOps, ProofLib.V4.wpOp]
  rw [arm64V4Arch.emitLeak_erased]
  change (|==> (emp ∗ _)) ⊢ (emp ∗ _)
  rw [emp_sepConj]
  exact uninitBupd_bupd arm64V4Arch.logic _

/-- Continuation contract for the top-level `PqRatchetState` merge loop at `B2`. -/
@[expose] def DsB2Cont (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat) : Prop :=
  ∀ (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128),
    cur ≠ [] →
    cur.length ≤ fuel →
    cur.length ≤ bs.length →
    cur = bs.drop (bs.length - cur.length) →
    pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap →
    pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap →
    v8.truncate 64 = 1#64 →
    TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots →
    mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT →
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 2 (dsLoopArgs ab sretPtr v8)

/-- `B123`: loop-tail dispatch (`cur.length ≠ 0` -> `B2` via `hB2`; `cur.length = 0` -> `B124 -> B135`). -/
theorem wp_ds_123 (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hcur_fuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hcur_drop : cur = bs.drop (bs.length - cur.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab
      123 (dsLoopArgs ab sretPtr v8 ++ [.int .w64 (BitVec.ofNat 64 cur.length)]) := by
  prog_steps_block
  split_ifs with hCond
  · have hcur_ne : cur ≠ [] := fun hnil => by subst hnil; simp at hCond
    exact hB2 curM cur curPhys curSlots v8 hcur_ne hcur_fuel hcur_le hcur_drop
      hvec_cur hlinks_cur hv8 hbud hloop
  · have hcur_nil : cur = [] := by
      have h0 : BitVec.ofNat 64 cur.length = 0#64 := by simpa using hCond
      have hlen0 : cur.length = 0 := by
        have := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this
      exact List.eq_nil_of_length_eq_zero hlen0
    subst hcur_nil
    prog_steps_block
    have ⟨hpa', hsa'⟩ := topLoopBudgetU_exit_ok hbud
    have hdec := spqrDecodeState_ok_of_loopBin hbs_ne hloop
    refine Entails.trans ?_ (dsWp_135_bupd deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab _)
    ipm enter as [hu150, hcur, hdata, hvs, hpq, hu2c0, hsret, hh]
    ipm update [hu160, ha1] consuming [hu150, hcur] by forget_sub_cursor ab dataPtr bs []
    ipm update intro
    ipm have hvec consuming [hdata, hvs] by hreclose_vec
    ipm goal apply by wp_ds_135 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab curM
      curPhys curSlots hdec hab hsret_b hpa' hsa'
    ipm frame!

/-- `B122`: reload `cur.length` from `ab 0 + 0x158` and jump to `B123`. -/
theorem wp_ds_122 (dataPtr : BitVec 64) (VecShell : SepProp) (fuel : Nat)
    (hB2 : DsB2Cont deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel)
    (hreclose_vec : (ptsTo dataPtr dq bs ∗ VecShell) ⊢ SpqrByteVecOwn block vecHdrPtr dq bs)
    (hab : DsAllocaOk ab)
    (hbs_ne : bs ≠ []) (hbs_lt : bs.length < 2 ^ 64)
    (hsret_b : sretPtr.toNat + 0x160 ≤ 2 ^ 64)
    (curM : PqRatchetState) (cur : List (BitVec 8)) (curPhys curSlots : Nat) (v8 : BitVec 128)
    (hcur_fuel : cur.length ≤ fuel) (hcur_le : cur.length ≤ bs.length)
    (hcur_drop : cur = bs.drop (bs.length - cur.length))
    (hvec_cur : pqMaxVecLen curM + cur.length ≤ deps.codec.maxVecCap)
    (hlinks_cur : pqChainLinksLen curM + cur.length ≤ deps.maxEpochCap)
    (hv8 : v8.truncate 64 = 1#64)
    (hbud : TopLoopBudgetU deps bs physAvail slotsAvail curM cur curPhys curSlots)
    (hloop : mergeLoopBin PqRatchetState.mergeField bs.length default bs 0 RECURSION_LIMIT =
      mergeLoopBin PqRatchetState.mergeField cur.length curM cur 0 RECURSION_LIMIT) :
    (ptsToUninit (ab 0) 0x150 ∗
     ProstSubCursorOwn (ab 1) (ab 0 + 0x150#64) dataPtr bs cur ∗
     ptsTo dataPtr dq bs ∗ VecShell ∗
     PqRatchetStatePBOwn block (ab 0 + 0x160#64) .full curM ∗
     ptsToUninit (ab 0 + 0x2c0#64) 0x250 ∗
     ptsToUninit sretPtr 0x160 ∗
     heap curPhys curSlots) ⊢
    DsWp deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab 122 (dsLoopArgs ab sretPtr v8) := by
  ipm enter as [hu150, hcur, hdata, hvs, hpq, hu2c0, hsret, hh]
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
  ipm have [pure hsub, [pure hbuf, h1, h150, h158]] from hyp hcur
  have h158_addr : (ab 0 + 0x150#64) + 8#64 = ab 0 + 0x158#64 := by bv_omega
  ipm have h158 consuming h158 by Entails.of_eq (congrArg (fun a => ptsTo a .full (leBytes64 (BitVec.ofNat 64 cur.length))) h158_addr)
  v5_ipm_do prog_steps_block
  ipm goal apply by wp_ds_123 deps vecHdrPtr sretPtr dq bs physAvail slotsAvail ab dataPtr VecShell fuel
    hB2 hreclose_vec hab hbs_ne hbs_lt hsret_b curM cur curPhys curSlots v8
    hcur_fuel hcur_le hcur_drop hvec_cur hlinks_cur hv8 hbud hloop
  ipm frame!
  dsimp only [ProstSubCursorOwn, ProstBufCursorOwn, ptsToU64]
  ipm goal split
  · exact hsub
  · ipm goal split
    · exact hbuf
    · rw [h158_addr]; ipm frame!

end EpilogueBlocks

end

end LibsignalBinary.Proofs.Spqr.ProtoDecodeStateEpilogue
