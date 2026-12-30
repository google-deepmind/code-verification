/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import ProofLib.Arm64.V5
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChainDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.RelocOwn -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SpqrV5StatesRecvDecomp -- proof-setup: allow-public-import
import ProofLib.Arm64.V4.Arm64WpSteps
import LibsignalBinary.Proofs.Spqr.PolyBase

/-!
# SPQR v1.6.0 `States::recv` Shared ProofLib V5 Infrastructure (`StatesRecvVDecBase`)

Callee environment (`statesRecvEnvCtx`), `Arm64AbiLowerSoundTermNoTpidrWithTailAlloca` ABI bridge
(`statesRecv_lift_abi`), stack-alloca bounds (`StatesRecvAbOk`), jump-table/log-filter helpers,
and shared spatial/byte-packing lemmas for the ProofLib V5 `States::recv` arm proofs in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk AbiFlavor SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_nil ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded TargetRef RelocSite)
open AtomSep.ABI.V2 (
  CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_relocs
  fnSpecAt_of_abiCallOk_conseq
)
open ProofLib.V4 (
  AllocaId AllocaSlot BlockId CallConv CallConvId CallConvTable Op SymId Term Ty Val V4Fn
  V4CallSpec wpFnTerm wpBlockTerm
)
open ProofLib.Arm64.V4 (
  Arm64Loc Arm64EnvCtx Arm64AtomHints Arm64AtomCalleeDesc Arm64DataRefDesc Arm64AtomSymDesc
  FrameChunk FrameChunksAbLayout allocaRes arm64V4Arch aapcs64SretCallSig
  checkArm64Atom fnUsesTlsBase callConvToCallSig? readCallConvArgs readCallConvRets
  Arm64AbiLowerSoundTermNoTpidrWithTailAlloca
  arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca
  abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca
)
open ProofLib.Arm64.V4.Bridges (
  mkV4GprSpec callConvToCallSig?_aapcs64C callConvToCallSig?_aapcs64Sret
)
open ProofLib.Arm64.V5 (mkV4SretSpec aapcs64GprVals)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch EpochSecret Error Chunk Point Poly SortedSetPt PolyDecoder PolyEncoder MlKem
  States StatesResult Message V1Recv spqrPolyApi spqrAuthApi
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord extMemcpySym extMaxLogLevelFilterSym
  spqrPolyDecoderAddChunkSym spqrPolyDecoderDecodedMsgSym
  SpqrByteVecOwn AuthenticatorOwn ChunkOwn PointSliceOwn PolySliceOwn
  SortedSetSliceOwn PolyDecoderOwn PolyEncoderOwn SpqrErrorOwn SpqrErrorBytesMatch MessageOwn
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  Relocatable add_ofNat_bound
  relocatable_polyEncoderOwn relocatable_authenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.PolyBase (reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.ChainDefs (EpochSecretOwn)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn
  ChunkedEkReceivedCt1SampledOwn ChunkedCt2SampledOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvMaxCalleeSN statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx LogFilterOff statesRecvCallOffsets
  ct2SampledRecvNextEpochAtom ekRecvCt1SampledRecvCt1AckAtom
  ct1SentRecvEkAtom ct1SentEkRecvSendCt2Atom sendCt2EncoderAtom
  noHdrRecvHdrChunkAtom ct1AckRecvEkChunkAtom
  keysSampledRecvCt1ChunkAtom headerSentRecvCt1ChunkAtom
  ct1RecvRecvCt2ChunkAtom ekSentCt1RecvRecvCt2ChunkAtom
  statesRecvJtAtom
  dropGluePoly16Atom dropGlueSortedSet16Atom
  dropGlueChunkedCt2SampledAtom dropGlueChunkedEkRecvCt1SampledAtom
  dropGlueChunkedHeaderSentAtom dropGlueChunkedCt1RecvAtom dropGlueChunkedEkSentCt1RecvAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec polyDecoderAddChunkCallSpec polyDecoderDecodedMsgCallSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts
  ct2SampledRecvNextEpochSpec ct1SentRecvEkSpec ct1SentEkRecvSendCt2Spec sendCt2EncoderSpec
  ekRecvCt1SampledRecvCt1AckSpec ct1AckRecvEkChunkSpec noHdrRecvHdrChunkSpec
  keysSampledRecvCt1ChunkSpec headerSentRecvCt1ChunkSpec
  ct1RecvRecvCt2ChunkSpec ekSentCt1RecvRecvCt2ChunkSpec
)

/-! ## 1. Stack-Alloca Layout & Calling-Convention Helpers -/

/-- Exact `FrameChunk` layout of `statesRecvAtom`: one `4096`-byte local alloca plus `20` saved slots. -/
@[expose] def statesRecvChunks : List FrameChunk :=
  FrameChunk.localAlloca 0 4096 :: List.replicate 20 FrameChunk.saved

/-- Entry calling convention of `SpqrV5StatesRecvDecomp` (`[x0, x1, x2, v0, v1, v2, v3] -> []`). -/
@[expose] def statesRecvEntryCc : CallConv Arm64Loc where
  argLocs := [.x 0, .x 1, .x 2, .v 0, .v 1, .v 2, .v 3]
  retLocs := []
  preservedLocs := Arm64Loc.aapcs64Preserved
  argTys := [.int .w64, .int .w64, .int .w64, .v128, .v128, .v128, .v128]
  retTys := []
  stackAlign := 16
  callerReturnSlot := false

/-- Pure stack-alloca bounds for `States::recv` (`16`-byte aligned and non-wrapping over `4096` B). -/
@[expose] def StatesRecvAbOk (ab : AllocaId → BitVec 64) : Prop :=
  (ab 0).toNat % 16 = 0 ∧ (ab 0).toNat + 4096 ≤ 2 ^ 64

theorem ab_mod16_of_layout {ab : AllocaId → BitVec 64}
    (h : FrameChunksAbLayout 4256 statesRecvChunks ab) : (ab 0).toNat % 16 = 0 := by
  rcases h with ⟨sp0, hAlign, rfl⟩
  have h0 : ProofLib.Arm64.V4.frameChunksAb sp0 4256 statesRecvChunks 0 = sp0 - 4256#64 := by
    change sp0 + BitVec.ofInt 64 (-4256) = sp0 - 4256#64
    rw [BitVec.sub_eq_add_neg]; rfl
  rw [h0, BitVec.toNat_sub]
  change (2 ^ 64 - 4256 + sp0.toNat) % 2 ^ 64 % 16 = 0
  omega

theorem hab_4096_bnd {ab : AllocaId → BitVec 64} (hab : StatesRecvAbOk ab) :
    (ab 0).toNat + 4096 ≤ 2 ^ 64 := hab.2

theorem hab_ab_bnd {ab : AllocaId → BitVec 64} (hab : StatesRecvAbOk ab)
    (off n : Nat) (h : off + n ≤ 4096) :
    (ab 0 + BitVec.ofNat 64 off).toNat + n ≤ 2 ^ 64 :=
  add_ofNat_bound (ptr := ab 0) (n1 := off) (n2 := n) (by have := hab.2; omega)

theorem hab_ab_al8 {ab : AllocaId → BitVec 64} (hab : StatesRecvAbOk ab)
    (off : Nat) (h8 : off % 8 = 0) (hle : off < 4096) :
    (ab 0 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have hal := hab.1
  have hbnd := hab.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)]
  omega

theorem hab_ab_ne_zero {ab : AllocaId → BitVec 64} (hab : StatesRecvAbOk ab)
    (off : Nat) (hpos : 0 < off) (hle : off < 4096) :
    ab 0 + BitVec.ofNat 64 off ≠ 0#64 := by
  intro hEq
  have hToNat := congrArg BitVec.toNat hEq
  have hbnd := hab.2
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (ab 0).toNat + off < 2 ^ 64)] at hToNat
  simp at hToNat
  omega

theorem allocaRes_statesRecv_eq (ab : AllocaId → BitVec 64) :
    allocaRes [{ size := 4096, align := 16 }] ab =
      (⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ emp) := rfl

theorem ptsToUninit_to_allocaRes {ab : AllocaId → BitVec 64} (hab : StatesRecvAbOk ab) :
    ptsToUninit (ab 0) 4096 ⊢ allocaRes [{ size := 4096, align := 16 }] ab := by
  rw [allocaRes_statesRecv_eq]
  exact pure_sepConj_intro_left hab.2 (by rw [sepConj_emp]; exact Entails.rfl)

/-! ## 2. V5 `V4CallSpec` Builders & Callee Environment (`statesRecvEnvCtx`) -/

/-- Populate GPRs `x0..x4` from a list of 64-bit argument values. -/
@[expose] def regsOfGprList (xs : List (BitVec 64)) : MachineRegs :=
  { x0 := xs.getD 0 0#64
    x1 := xs.getD 1 0#64
    x2 := xs.getD 2 0#64
    x3 := xs.getD 3 0#64
    x4 := xs.getD 4 0#64 }

/-- Lift a void-return GPR `AbiSpec` into a `V4CallSpec SepProp`. -/
@[expose] def mkV4AbiVoid (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 0
    (fun xs => abi.pre (regsOfGprList xs))
    (fun _ _ => abi.post {} {})

/-- Lift a 1-GPR-return (`x0`) `AbiSpec` into a `V4CallSpec SepProp`. -/
@[expose] def mkV4Abi1 (ccId nArgs : Nat) (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs 1
    (fun xs => abi.pre (regsOfGprList xs))
    (fun xs rs => abi.post (regsOfGprList xs) { x0 := rs.getD 0 0#64 })

/-- Lift an `x8`-sret + 1-GPR-arg (`[x0, x8] -> []`, `ccId = 8`) `AbiSpec` into a `V4CallSpec SepProp`. -/
@[expose] def mkV4AbiSret1 (abi : AbiSpec) : V4CallSpec SepProp :=
  mkV4SretSpec 8 1
    (fun sretPtr xs => abi.pre { x0 := xs.getD 0 0#64, x8 := sretPtr })
    (fun _ _ => abi.post {} {})

/-- Lift `ct2SampledRecvNextEpochSpec` into `ccId = 5` (`[x0, x1, x2] -> [v0, v1, v2, v3]`). -/
@[expose] def mkV4AbiCt2Next (abi : AbiSpec) : V4CallSpec SepProp where
  cc := 5
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
      abi.pre { x0 := x0, x1 := x1, x2 := x2 }
    | _ => ⌜False⌝
  post := fun _ rets =>
    match rets with
    | [.v128 _, .v128 _, .v128 _, .v128 _] => abi.post {} {}
    | _ => ⌜False⌝

/-- Prepend `allocaRes [{ size := 4096, align := 16 }] ab` onto a tail-called callee's precondition
so `Term.tailCall` reclaims `statesRecvAtom`'s local stack frame before jumping. -/
@[expose] def withTailAlloca (ab : AllocaId → BitVec 64) (s : V4CallSpec SepProp) :
    V4CallSpec SepProp where
  cc := s.cc
  pre := fun args => ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 4096 ∗ s.pre args
  post := s.post

/-- Variant of `withTailAlloca` accepting a `|==>` update to reclaim `ab 0` at `Term.tailCall`. -/
@[expose] def withTailAllocaBupd (ab : AllocaId → BitVec 64) (s : V4CallSpec SepProp) :
    V4CallSpec SepProp where
  cc := s.cc
  pre := fun args => ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗ |==> (ptsToUninit (ab 0) 4096 ∗ s.pre args)
  post := s.post

/-- Symbol address map matching every `syms` and `dataRefs` entry of `spqrStatesRecv_hints`. -/
@[expose] def statesRecvSymAddr (pl : LinkPlacement) (s : SymId) : BitVec 64 :=
  match s with
  | 0 => pl.atomAddr statesRecvJtAtom.id
  | 1 => pl.atomAddr statesRecvAtom.id
  | 9 => pl.symAddr extMaxLogLevelFilterSym
  | 10 => pl.atomAddr { unit := "spqr", idx := 732 }
  | 11 => pl.symAddr "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt"
  | 12 => pl.atomAddr { unit := "spqr", idx := 399 }
  | 13 => pl.atomAddr { unit := "spqr", idx := 411 }
  | 20 => pl.atomAddr { unit := "spqr", idx := 723 }
  | 21 => pl.atomAddr { unit := "spqr", idx := 400 }
  | 22 => pl.atomAddr { unit := "spqr", idx := 724 }
  | 23 => pl.atomAddr { unit := "spqr", idx := 401 }
  | 25 => pl.atomAddr { unit := "spqr", idx := 721 }
  | 26 => pl.atomAddr { unit := "spqr", idx := 398 }
  | 29 => pl.atomAddr { unit := "spqr", idx := 730 }
  | 30 => pl.atomAddr { unit := "spqr", idx := 408 }
  | 38 => pl.atomAddr { unit := "spqr", idx := 726 }
  | 39 => pl.atomAddr { unit := "spqr", idx := 404 }
  | 40 => pl.atomAddr { unit := "spqr", idx := 728 }
  | 41 => pl.atomAddr { unit := "spqr", idx := 406 }
  | 42 => pl.atomAddr { unit := "spqr", idx := 727 }
  | 43 => pl.atomAddr { unit := "spqr", idx := 405 }
  | 44 => pl.atomAddr { unit := "spqr", idx := 729 }
  | 45 => pl.atomAddr { unit := "spqr", idx := 407 }
  | 46 => pl.atomAddr { unit := "spqr", idx := 725 }
  | 47 => pl.atomAddr { unit := "spqr", idx := 403 }
  | 48 => pl.atomAddr { unit := "spqr", idx := 731 }
  | 49 => pl.atomAddr { unit := "spqr", idx := 409 }
  | 50 => pl.atomAddr { unit := "spqr", idx := 410 }
  | 52 => pl.atomAddr { unit := "spqr", idx := 402 }
  | _ => 0#64

/-- Callee stack-need lookup indexed by `Arm64AtomCalleeDesc.sym` for `States::recv`. -/
@[expose] def statesRecvCalleeStack {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (d : Arm64AtomCalleeDesc) : Nat :=
  match d.sym with
  | 2 => deps.deallocSN
  | 3 => deps.dropEkSentCt1RecvSN
  | 4 => 0
  | 5 => deps.dropSortedSet16SN
  | 6 => deps.dropHeaderSentSN
  | 7 => deps.dropPoly16SN
  | 8 => deps.dropCt1RecvSN
  | 15 => contracts.ct2NextSN
  | 16 => deps.dropEkRecvCt1SampledSN
  | 17 => contracts.ekSentCt1SN
  | 18 => contracts.ct1AckSN
  | 19 => contracts.hdrSentSN
  | 24 => contracts.ct1RecvSN
  | 27 => contracts.keysSampledSN
  | 28 => contracts.noHdrSN
  | 31 => contracts.ekRecvAckSN
  | 32 => deps.dropCt2SampledSN
  | 33 => deps.addChunkSN
  | 34 => deps.decodedMsgSN
  | 35 => contracts.ct1RecvEkSN
  | 36 => contracts.sendCt2SN
  | 37 => contracts.sendCt2EncSN
  | 902 => deps.deallocSN
  | 905 => deps.dropSortedSet16SN
  | _ => 0

/-- External callee-contract predicate for `States::recv` (all 11 arms: `sym 2` / `sym 5` for
non-tail `Op.call`, `sym 902` / `sym 905` for split tail-calls, and `sym 3, 6, 32` for tail-only
drop glues). -/
@[expose] def statesRecvCalls {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (sym : SymId) (cc : CallConvId) (s : V4CallSpec SepProp) : Prop :=
  match sym, cc with
  | 2, 1 => ∃ ptr req pa sa,
      s = mkV4AbiVoid 1 3 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN)
  | 3, 2 => ∃ ptr st pa sa,
      s = withTailAlloca ab (mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedEkSentCt1ReceivedOwn (F := F) m.Block ptr .full st)
          pa sa deps.dropEkSentCt1RecvSN))
  | 4, 3 => ∃ dq srcBs,
      s = mkV4Abi1 3 3 (memcpyUninitSpec dq srcBs)
  | 5, 2 => ∃ (ptr : BitVec 64) (sets : List SortedSetPt) (pa sa : Nat), sets.length = 16 ∧
      s = mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x180 (SortedSetSliceOwn m.Block ptr .full sets)
          pa sa deps.dropSortedSet16SN)
  | 6, 2 => ∃ ptr st pa sa,
      s = withTailAlloca ab (mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x370 (ChunkedHeaderSentOwn (F := F) m.Block ptr .full st)
          pa sa deps.dropHeaderSentSN))
  | 7, 2 =>
      (∃ (ptr : BitVec 64) (pts : List Point) (pa sa : Nat), pts.length = 16 ∧
        s = mkV4AbiVoid 2 1
          (dropGlueSpec m.Heap ptr 0x180 (PointSliceOwn m.Block ptr .full pts)
            pa sa deps.dropPoly16SN)) ∨
      (∃ (ptr : BitVec 64) (polys : List Poly) (pa sa : Nat), polys.length = 16 ∧
        s = mkV4AbiVoid 2 1
          (dropGlueSpec m.Heap ptr 0x180 (PolySliceOwn m.Block ptr .full polys)
            pa sa deps.dropPoly16SN))
  | 8, 2 => ∃ ptr st pa sa,
      s = mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x1f8 (ChunkedCt1ReceivedOwn (F := F) m.Block ptr .full st)
          pa sa deps.dropCt1RecvSN)
  | 15, 5 => ∃ outPtr selfPtr self ep res pa sa,
      s = mkV4AbiCt2Next (ct2SampledRecvNextEpochSpec F m.Heap m.Block outPtr selfPtr self ep res
        pa sa contracts.ct2NextSN)
  | 16, 2 => ∃ ptr st pa sa,
      s = mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x210 (ChunkedEkReceivedCt1SampledOwn (F := F) m.Block ptr .full st)
          pa sa deps.dropEkRecvCt1SampledSN)
  | 17, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
      s = mkV4AbiVoid 6 4 (ekSentCt1RecvRecvCt2ChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk pa sa (contracts.ekSentCt1PN self) (contracts.ekSentCt1SlN self)
        contracts.ekSentCt1SN)
  | 18, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk dqLog logVal pa sa,
      s = mkV4AbiVoid 6 4 (ct1AckRecvEkChunkSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk (LogFilterOff pl dqLog logVal) pa sa (contracts.ct1AckPN self)
        (contracts.ct1AckSlN self) contracts.ct1AckSN)
  | 19, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = mkV4AbiVoid 6 4 (headerSentRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk res pa sa (contracts.hdrSentPN self) (contracts.hdrSentSlN self)
        contracts.hdrSentSN)
  | 24, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = mkV4AbiVoid 6 4 (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk res pa sa contracts.ct1RecvPN contracts.ct1RecvSlN contracts.ct1RecvSN)
  | 27, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk res pa sa,
      s = mkV4AbiVoid 6 4 (keysSampledRecvCt1ChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr
        dqChunk self ep chunk res pa sa (contracts.keysSampledPN self)
        (contracts.keysSampledSlN self) contracts.keysSampledSN)
  | 28, 6 => ∃ outPtr selfPtr chunkPtr dqChunk self ep chunk pa sa,
      s = mkV4AbiVoid 6 4 (noHdrRecvHdrChunkSpec F m.Heap m.Block outPtr selfPtr chunkPtr dqChunk
        self ep chunk pa sa (contracts.noHdrPN self) (contracts.noHdrSlN self) contracts.noHdrSN)
  | 31, 1 => ∃ outPtr selfPtr self ep res dqLog logVal pa sa,
      s = mkV4AbiVoid 1 3 (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block outPtr selfPtr self ep
        res (LogFilterOff pl dqLog logVal) pa sa (contracts.ekRecvAckPN self.uc.ct1.length)
        contracts.ekRecvAckSlN contracts.ekRecvAckSN)
  | 32, 2 => ∃ ptr st pa sa,
      s = withTailAlloca ab (mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x1c8 (ChunkedCt2SampledOwn (F := F) m.Block ptr .full st)
          pa sa deps.dropCt2SampledSN))
  | 33, 7 => ∃ selfPtr chunkPtr dqChunk dec dec' chunk pa sa,
      s = mkV4AbiVoid 7 2 (polyDecoderAddChunkCallSpec m.Heap m.Block selfPtr chunkPtr dqChunk
        dec dec' chunk pa sa deps.addChunkPhysNeed deps.addChunkSlotsNeed deps.addChunkSN)
  | 34, 8 => ∃ selfPtr sretPtr dqDec dec optMsg pa sa,
      s = mkV4AbiSret1 (polyDecoderDecodedMsgCallSpec m.Heap m.Block selfPtr sretPtr dqDec
        dec optMsg pa sa (deps.decodedMsgPhysNeed dec.ptsNeeded)
        (deps.decodedMsgSlotsNeed dec.ptsNeeded) deps.decodedMsgSN)
  | 35, 6 => ∃ outPtr selfPtr ekVecPtr self ep ek pa sa,
      s = mkV4AbiVoid 6 4 (ct1SentRecvEkSpec F K m.Heap m.Block outPtr selfPtr ekVecPtr self ep ek
        pa sa contracts.ct1RecvEkSN)
  | 36, 7 => ∃ outPtr selfPtr self res dqLog logVal pa sa,
      s = mkV4AbiVoid 7 2 (ct1SentEkRecvSendCt2Spec F K m.Heap m.Block outPtr selfPtr self res
        (LogFilterOff pl dqLog logVal) pa sa (contracts.sendCt2PN self.ct1.length)
        contracts.sendCt2SlN contracts.sendCt2SN)
  | 37, 9 => ∃ outPtr ct2Ptr macPtr dqCt2 dqMac ct2 mac enc pa sa,
      ct2.length = 128 ∧ mac.length = 32 ∧
      s = mkV4Abi1 9 5 (sendCt2EncoderSpec m.Heap m.Block outPtr ct2Ptr macPtr dqCt2 dqMac
        ct2 mac enc pa sa contracts.sendCt2EncPN contracts.sendCt2EncSlN contracts.sendCt2EncSN)
  | 902, 1 => ∃ ptr req pa sa,
      s = withTailAlloca ab (mkV4AbiVoid 1 3
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN)) ∨
      s = withTailAllocaBupd ab (mkV4AbiVoid 1 3
        (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN))
  | 905, 2 => ∃ (ptr : BitVec 64) (sets : List SortedSetPt) (pa sa : Nat), sets.length = 16 ∧
      s = withTailAlloca ab (mkV4AbiVoid 2 1
        (dropGlueSpec m.Heap ptr 0x180 (SortedSetSliceOwn m.Block ptr .full sets)
          pa sa deps.dropSortedSet16SN))
  | _, _ => False

/-- `Arm64EnvCtx` for `States::recv`, parameterized by the carved alloca base map `ab` and
`ccTable`. -/
@[expose] def statesRecvEnvCtx {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ccTable : CallConvTable Arm64Loc)
    (ab : AllocaId → BitVec 64) : Arm64EnvCtx where
  symAddr := statesRecvSymAddr pl
  calls := statesRecvCalls deps contracts ab
  callsInd := fun _ _ _ => False
  callConvs := ccTable

private theorem fnSpecAt_mkV4AbiVoid {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId nArgs sn : Nat} {abi : AbiSpec}
    (hSig : nArgs ≤ 8) (hStack : abi.stackNeed ≤ sn)
    (hPre : ∀ rb : MachineRegs, abi.pre (regsOfGprList (aapcs64GprVals nArgs rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ abi.post {} {})
    (hOk : AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c nArgs 0 sn .sysv) (mkV4AbiVoid ccId nArgs abi)) :=
  FnSpecAt.ofAbiCallOk hStack hPre (fun rb rb' => hPost rb rb') hOk hSig (by omega)

private theorem fnSpecAt_mkV4Abi1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {ccId nArgs sn : Nat} {abi : AbiSpec}
    (hSig : nArgs ≤ 8) (hStack : abi.stackNeed ≤ sn)
    (hPre : ∀ rb : MachineRegs, abi.pre (regsOfGprList (aapcs64GprVals nArgs rb)) ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ abi.post (regsOfGprList (aapcs64GprVals nArgs rb)) { x0 := rb'.x0 })
    (hOk : AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec (CallSig.c nArgs 1 sn .sysv) (mkV4Abi1 ccId nArgs abi)) :=
  FnSpecAt.ofAbiCallOk hStack hPre
    (fun rb rb' => by
      simpa [aapcs64GprVals] using hPost rb rb')
    hOk hSig (by omega)

private theorem fnSpecAt_mkV4AbiCt2Next {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {sn : Nat} {abi : AbiSpec}
    (hStack : abi.stackNeed ≤ sn)
    (hPre : ∀ rb : MachineRegs, abi.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ abi.post {} {})
    (hOk : AbiCallOk onExit entry ctx abi .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
        { argLocs := [.x 0, .x 1, .x 2]
          retLocs := [.v 0, .v 1, .v 2, .v 3]
          stackNeed := sn
          flavor := .sysv }
        (mkV4AbiCt2Next abi)) := by
  refine fnSpecAt_of_abiCallOk_conseq hStack ?_ ?_ hOk
  · intro rb
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, mkV4AbiCt2Next, CallSig.readArgs,
      AtomSep.ABI.V2.RegLoc.read, List.map]
    exact hPre rb
  · intro rb rb' _
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toCallSpec, mkV4AbiCt2Next, CallSig.readRets,
      AtomSep.ABI.V2.RegLoc.read, List.map]
    exact hPost rb rb'

local macro "solve_max_sn" : tactic =>
  `(tactic| (repeat first
    | exact Nat.le_refl _
    | exact Nat.le_max_left _ _
    | exact Nat.le_max_right _ _
    | exact Nat.le_trans (by decide : 0 ≤ 16) (Nat.le_max_left _ _)
    | refine Nat.le_trans ?_ (Nat.le_max_right _ _)))

/-- Exact `Arm64AtomCalleeDesc` list of `spqrStatesRecv_hints.callees`. -/
@[expose] def statesRecvCalleesDesc : List Arm64AtomCalleeDesc :=
  [ { sym := 2, target := .sym rustDeallocSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 3, target := .atom dropGlueChunkedEkSentCt1RecvAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 4, target := .sym extMemcpySym false, addend := 0, ccId := 3, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 5, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 6, target := .atom dropGlueChunkedHeaderSentAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 7, target := .atom dropGluePoly16Atom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 8, target := .atom dropGlueChunkedCt1RecvAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 14, target := .atom { unit := "spqr", idx := 28 } 0, addend := 0, ccId := 4, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 15, target := .atom ct2SampledRecvNextEpochAtom.id 0, addend := 0, ccId := 5, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 16, target := .atom dropGlueChunkedEkRecvCt1SampledAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 17, target := .atom ekSentCt1RecvRecvCt2ChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 18, target := .atom ct1AckRecvEkChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 19, target := .atom headerSentRecvCt1ChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 24, target := .atom ct1RecvRecvCt2ChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 27, target := .atom keysSampledRecvCt1ChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 28, target := .atom noHdrRecvHdrChunkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 31, target := .atom ekRecvCt1SampledRecvCt1AckAtom.id 0, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [8, 9, 10, 11, 12, 13, 14, 15] },
    { sym := 32, target := .atom dropGlueChunkedCt2SampledAtom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 33, target := .sym spqrPolyDecoderAddChunkSym false, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 34, target := .sym spqrPolyDecoderDecodedMsgSym false, addend := 0, ccId := 8, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 35, target := .atom ct1SentRecvEkAtom.id 0, addend := 0, ccId := 6, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 36, target := .atom ct1SentEkRecvSendCt2Atom.id 0, addend := 0, ccId := 7, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 37, target := .atom sendCt2EncoderAtom.id 0, addend := 0, ccId := 9, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 51, target := .sym "_RNvNtNtCs2kXltWtc1W_4core9panicking11panic_const24panic_const_add_overflow" false, addend := 0, ccId := 10, stackNeed := 0, flavor := .sysv, preserveDRegs := [] } ]

/-- Exact `Arm64DataRefDesc` list of `spqrStatesRecv_hints.dataRefs`. -/
@[expose] def statesRecvDataRefsDesc : List Arm64DataRefDesc :=
  [ { sym := 1, target := .atom statesRecvAtom.id 0, addend := 0, symAddend := 0 },
    { sym := 9, target := .sym extMaxLogLevelFilterSym false, addend := 0, symAddend := 0 } ]

/-- Exact `Arm64AtomSymDesc` list of `spqrStatesRecv_hints.syms`. -/
@[expose] def statesRecvSymsDesc : List Arm64AtomSymDesc :=
  [ { sym := 0, target := .atom statesRecvJtAtom.id 0, addend := 0 },
    { sym := 10, target := .atom { unit := "spqr", idx := 732 } 0, addend := 0 },
    { sym := 11, target := .sym "_RNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmt" false, addend := 0 },
    { sym := 12, target := .atom { unit := "spqr", idx := 399 } 0, addend := 0 },
    { sym := 13, target := .atom { unit := "spqr", idx := 411 } 0, addend := 0 },
    { sym := 20, target := .atom { unit := "spqr", idx := 723 } 0, addend := 0 },
    { sym := 21, target := .atom { unit := "spqr", idx := 400 } 0, addend := 0 },
    { sym := 22, target := .atom { unit := "spqr", idx := 724 } 0, addend := 0 },
    { sym := 23, target := .atom { unit := "spqr", idx := 401 } 0, addend := 0 },
    { sym := 25, target := .atom { unit := "spqr", idx := 721 } 0, addend := 0 },
    { sym := 26, target := .atom { unit := "spqr", idx := 398 } 0, addend := 0 },
    { sym := 29, target := .atom { unit := "spqr", idx := 730 } 0, addend := 0 },
    { sym := 30, target := .atom { unit := "spqr", idx := 408 } 0, addend := 0 },
    { sym := 38, target := .atom { unit := "spqr", idx := 726 } 0, addend := 0 },
    { sym := 39, target := .atom { unit := "spqr", idx := 404 } 0, addend := 0 },
    { sym := 40, target := .atom { unit := "spqr", idx := 728 } 0, addend := 0 },
    { sym := 41, target := .atom { unit := "spqr", idx := 406 } 0, addend := 0 },
    { sym := 42, target := .atom { unit := "spqr", idx := 727 } 0, addend := 0 },
    { sym := 43, target := .atom { unit := "spqr", idx := 405 } 0, addend := 0 },
    { sym := 44, target := .atom { unit := "spqr", idx := 729 } 0, addend := 0 },
    { sym := 45, target := .atom { unit := "spqr", idx := 407 } 0, addend := 0 },
    { sym := 46, target := .atom { unit := "spqr", idx := 725 } 0, addend := 0 },
    { sym := 47, target := .atom { unit := "spqr", idx := 403 } 0, addend := 0 },
    { sym := 48, target := .atom { unit := "spqr", idx := 731 } 0, addend := 0 },
    { sym := 49, target := .atom { unit := "spqr", idx := 409 } 0, addend := 0 },
    { sym := 50, target := .atom { unit := "spqr", idx := 410 } 0, addend := 0 },
    { sym := 52, target := .atom { unit := "spqr", idx := 402 } 0, addend := 0 } ]

private theorem statesRecv_atomVeneersLoaded {pl : LinkPlacement} {ctx : SepProp}
    (hpl : SpqrRecvPlacement pl) :
    ctx ⊢ AtomVeneersLoaded statesRecvAtom pl := by
  have hcov : ∀ r ∈ statesRecvAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ statesRecvCallOffsets := by
    have hall : (statesRecvAtom.relocs.all fun r =>
        !(r.kind == .call26 || r.kind == .jump26) || statesRecvCallOffsets.contains r.offset) = true := by
      decide +kernel
    intro r hr hk
    have h1 := List.all_eq_true.mp hall r hr
    rcases hk with hk | hk <;> simp [hk] at h1 <;> exact h1
  have hEmp : ctx ⊢ emp := by
    rw [← emp_sepConj ctx]; exact AtomSep.sepConj_elim_left emp ctx
  exact Entails.trans hEmp
    (atomVeneersLoaded_of_relocs fun r hr hk => hpl.ven_states_recv r.offset (hcov r hr hk))

/-- Extra callee descriptors appended to split overlapping `Term.tailCall` sites (`sym 2` -> `902`,
`sym 5` -> `905`) from non-tail `Op.call` sites (`sym 2`, `sym 5`). -/
@[expose] def statesRecvTailExtraCallees : List Arm64AtomCalleeDesc :=
  [ { sym := 902, target := .sym rustDeallocSym false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv, preserveDRegs := [] },
    { sym := 905, target := .atom dropGlueSortedSet16Atom.id 0, addend := 0, ccId := 2, stackNeed := 0, flavor := .sysv, preserveDRegs := [] } ]

/-- Hints with `statesRecvTailExtraCallees` appended to `hints.callees`. -/
@[expose] def statesRecvHintsSplit (hints : Arm64AtomHints) : Arm64AtomHints :=
  { hints with callees := hints.callees ++ statesRecvTailExtraCallees }

/-- Whether `b` is one of the two blocks (`blk 5`, `blk 40`) whose `Term.tailCall` sym is split. -/
@[expose] def statesRecvPatchNeeded (b : ProofLib.V4.V4Block) : Bool :=
  match b.term with
  | .tailCall 2 1 _ => true
  | .tailCall 5 2 _ => true
  | _ => false

/-- Patch `Term.tailCall 2 1` -> `902` and `Term.tailCall 5 2` -> `905`, leaving all other blocks unchanged. -/
@[expose] def statesRecvPatchBlock (b : ProofLib.V4.V4Block) : ProofLib.V4.V4Block :=
  match b.term with
  | .tailCall 2 1 args => { b with term := .tailCall 902 1 args }
  | .tailCall 5 2 args => { b with term := .tailCall 905 2 args }
  | _ => b

/-- Patch `fn.blocks` with `statesRecvPatchBlock`. -/
@[expose] def statesRecvPatchFn (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map statesRecvPatchBlock }

/-- Decidable check that no `Op.call` in `b` targets a tail-only callee (`3, 6, 32, 902, 905`). -/
@[expose] def statesRecvOpCallNotTail (b : ProofLib.V4.V4Block) : Bool :=
  b.ops.all fun op =>
    match op with
    | .call sym _ _ => sym != 3 && sym != 6 && sym != 32 && sym != 902 && sym != 905
    | _ => true

/-- Decidable check that `b.term` is not a `.tailCall` to a non-tail callee (after patching `2, 5`). -/
@[expose] def statesRecvTermNotNonTail (b : ProofLib.V4.V4Block) : Bool :=
  match b.term with
  | .tailCall sym _ _ => sym == 3 || sym == 6 || sym == 32 || sym == 902 || sym == 905
  | _ => true

private theorem list_find?_append_of_some {α : Type} (p : α → Bool)
    (xs ys : List α) {a : α} (h : xs.find? p = some a) :
    (xs ++ ys).find? p = some a := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hx : p x <;> rw [hx] at h
    · exact ih h
    · exact h

private theorem list_find?_append_of_forall_false {α : Type} (p : α → Bool)
    (xs ys : List α) (h : ∀ y ∈ ys, p y = false) :
    (xs ++ ys).find? p = xs.find? p := by
  induction xs with
  | nil =>
    simp only [List.nil_append, List.find?_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.find?_cons, h y (List.mem_cons_self ..)]
      exact ih fun z hz => h z (List.mem_cons_of_mem y hz)
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons]
    cases p x <;> [exact ih; rfl]

private theorem ite_bool_mono {c : Bool} {a b a' b' : Bool}
    (ht : c = true → a = true → a' = true)
    (hf : c = false → b = true → b' = true)
    (h : (if c then a else b) = true) :
    (if c then a' else b') = true := by
  cases hc : c with
  | true =>
    have ha : a = true := by simpa [hc] using h
    simpa [hc] using ht hc ha
  | false =>
    have hb : b = true := by simpa [hc] using h
    simpa [hc] using hf hc hb

private theorem ite_prop_mono {P : Prop} [Decidable P] {a b a' b' : Bool}
    (ht : P → a = true → a' = true)
    (hf : ¬P → b = true → b' = true)
    (h : (if P then a else b) = true) :
    (if P then a' else b') = true := by
  by_cases hp : P
  · have ha : a = true := by simpa [hp] using h
    simpa [hp] using ht hp ha
  · have hb : b = true := by simpa [hp] using h
    simpa [hp] using hf hp hb

private theorem statesRecv_checkAtomTailJump26Rem_mono
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (initFreeSlots : List Int)
    (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : ProofLib.Arm64.V4.Arm64StepState) (fs : List Int) (ops : List Op) (term : Term)
    (h : ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem ccTable cc hints initFreeSlots off r w0 st fs ops term = true) :
    ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem ccTable cc (statesRecvHintsSplit hints) initFreeSlots off r w0 st fs ops term = true := by
  have hAlloc :
      ProofLib.Arm64.V4.checkArm64AtomTailJump26AllocRem ccTable cc (statesRecvHintsSplit hints)
        initFreeSlots off r w0 st fs ops term =
      ProofLib.Arm64.V4.checkArm64AtomTailJump26AllocRem ccTable cc hints
        initFreeSlots off r w0 st fs ops term := rfl
  unfold ProofLib.Arm64.V4.checkArm64AtomTailJump26Rem at h ⊢
  rw [hAlloc]
  dsimp only [statesRecvHintsSplit] at h ⊢
  refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
  refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
  cases ops with
  | cons _ _ => exact h
  | nil =>
    cases term with
    | tailCall sym ccId argVars =>
      dsimp only [] at h ⊢
      cases hF : hints.callees.find? (fun c =>
          (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
      | none => rw [hF] at h; simp at h
      | some desc =>
        rw [hF] at h
        rw [list_find?_append_of_some _ _ _ hF]
        exact h
    | br _ _ | condBr _ _ _ _ _ | switch _ _ _ | ret _ | tailCallInd _ _ _ | unreachable => exact h

private theorem statesRecv_checkAtomCall26OpsRem_mono
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (r : RelocSite) (w0 : BitVec 32)
    (st : ProofLib.Arm64.V4.Arm64StepState) (ops : List Op)
    {res : ProofLib.Arm64.V4.Arm64StepState × List Op}
    (h : ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem ccTable cc hints off r w0 st ops = some res) :
    ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem ccTable cc (statesRecvHintsSplit hints) off r w0 st ops = some res := by
  unfold ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem ProofLib.Arm64.V4.checkArm64AtomCall26D64Rem at h ⊢
  dsimp only [statesRecvHintsSplit] at h ⊢
  cases ops with
  | nil => exact h
  | cons op opsRest =>
    cases op with
    | call sym ccId argVars =>
      dsimp only [] at h ⊢
      cases hF : hints.callees.find? (fun c =>
          (c.sym == sym) && (c.ccId == ccId) && (c.target == r.target) && (c.addend == r.addend)) with
      | none => rw [hF] at h; simp at h
      | some desc =>
        rw [hF] at h
        rw [list_find?_append_of_some _ _ _ hF]
        exact h
    | _ => exact h

private theorem statesRecv_checkAtomSelfCall_eq
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (off : Nat) (disp : BitVec 64)
    (st : ProofLib.Arm64.V4.Arm64StepState) (op : Op) :
    ProofLib.Arm64.V4.checkArm64AtomSelfCall statesRecvAtom ccTable cc
      (statesRecvHintsSplit hints) off disp st op =
    ProofLib.Arm64.V4.checkArm64AtomSelfCall statesRecvAtom ccTable cc
      hints off disp st op := by
  cases op with
  | call sym ccId argVars =>
    have hEq : (hints.callees ++ statesRecvTailExtraCallees).find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) &&
        (c.target == .atom statesRecvAtom.id 0) && (c.addend == 0)) =
      hints.callees.find? (fun c =>
        (c.sym == sym) && (c.ccId == ccId) &&
        (c.target == .atom statesRecvAtom.id 0) && (c.addend == 0)) := by
      refine list_find?_append_of_forall_false _ _ _ fun y hy => ?_
      simp only [statesRecvTailExtraCallees, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;>
        (simp only [Bool.and_eq_false_iff]; left; right; decide +kernel)
    unfold ProofLib.Arm64.V4.checkArm64AtomSelfCall
    dsimp only [statesRecvHintsSplit]
    rw [hEq]
    rfl
  | _ => rfl

private theorem statesRecv_checkAtomNonRelocStepFast_eq
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool)
    (n curOff : Nat) (w : BitVec 32) (remRest : List (BitVec 8))
    (insn : Arm64.Instr) (st : ProofLib.Arm64.V4.Arm64StepState)
    (freeSlots : List Int) (d64Spills : List (Arm64Loc × Int)) (remOps : List Op) :
    ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast statesRecvAtom ccTable cc
      (statesRecvHintsSplit hints) localBaseOff anyBlkD64 forbidTpidr n curOff w remRest
      insn st freeSlots d64Spills remOps =
    ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast statesRecvAtom ccTable cc
      hints localBaseOff anyBlkD64 forbidTpidr n curOff w remRest
      insn st freeSlots d64Spills remOps := by
  cases insn with
  | bl disp =>
    cases remOps with
    | nil => rfl
    | cons op opsRest =>
      dsimp only [ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast]
      rw [statesRecv_checkAtomSelfCall_eq]
  | blr _ =>
    cases remOps with
    | nil => rfl
    | cons op opsRest =>
      unfold ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast ProofLib.Arm64.V4.checkArm64AtomBlr
      rfl
  | adr page _ _ =>
    cases page <;> cases remOps <;>
      (unfold ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast ProofLib.Arm64.V4.checkArm64AtomSelfAdr; rfl)
  | _ => rfl

private theorem statesRecv_checkAtomBlockInsnsFastLoop_mono
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int)
    (entryLocs : BlockId → ProofLib.V4.L1.LocMap Arm64Loc)
    (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → ProofLib.V4.L1.PreservedMap Arm64Loc)
    (blkRetState : BlockId → ProofLib.V4.L1.SavedLocState)
    (localBaseOff : Option Int) (anyBlkD64 forbidTpidr : Bool) (term : Term) :
    ∀ (n curOff : Nat) (prevW? : Option (BitVec 32)) (remBytes : List (BitVec 8))
      (st : ProofLib.Arm64.V4.Arm64StepState) (freeSlots : List Int)
      (d64Spills : List (Arm64Loc × Int)) (remOps : List Op),
      ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop statesRecvAtom ccTable cc
        hints mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState
        localBaseOff anyBlkD64 forbidTpidr term n curOff prevW? remBytes st freeSlots d64Spills remOps = true →
      ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop statesRecvAtom ccTable cc
        (statesRecvHintsSplit hints) mcfg0 initFreeSlots entryLocs blkSpOff blkSaved blkRetState
        localBaseOff anyBlkD64 forbidTpidr term n curOff prevW? remBytes st freeSlots d64Spills remOps = true := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro curOff prevW? remBytes st freeSlots d64Spills remOps h
    cases n with
    | zero => exact h
    | succ n =>
      unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsnsFastLoop at h ⊢
      cases hR : AtomSep.ObjLink.relocSiteAt statesRecvAtom.relocs curOff with
      | some r =>
        rw [hR] at h; dsimp only [] at h ⊢
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · simp only [Bool.and_eq_true] at h ⊢
          exact ⟨h.1, statesRecv_checkAtomTailJump26Rem_mono ccTable cc hints initFreeSlots _ _ _ _ _ _ _ h.2⟩
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · rw [show ProofLib.Arm64.V4.checkArm64AtomJumpTableRem statesRecvAtom cc (statesRecvHintsSplit hints)
              mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4))
              st term =
            ProofLib.Arm64.V4.checkArm64AtomJumpTableRem statesRecvAtom cc hints
              mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff remBytes
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4))
              st term from rfl]
          refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
          rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc (statesRecvHintsSplit hints)
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
            ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc hints
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
          cases h1 : ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc hints curOff r prevW?
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
          | some p => rw [h1] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
          | none =>
            rw [h1] at h; cases n with
            | zero => exact h
            | succ n' =>
              cases remOps with
              | nil => exact h
              | cons op opsRest =>
                dsimp only [] at h ⊢
                rw [show ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem statesRecvAtom cc (statesRecvHintsSplit hints)
                    curOff r remBytes (ProofLib.Arm64.V4.word32OfRem remBytes)
                    (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st op =
                  ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem statesRecvAtom cc hints
                    curOff r remBytes (ProofLib.Arm64.V4.word32OfRem remBytes)
                    (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st op from rfl]
                cases h2 : ProofLib.Arm64.V4.checkArm64AtomAdrpAddRem statesRecvAtom cc hints curOff r remBytes
                    (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st op with
                | some st' => rw [h2] at h; exact ih n' (by omega) _ _ _ _ _ _ _ h
                | none => rw [h2] at h; exact h
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem statesRecvAtom cc (statesRecvHintsSplit hints)
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
            ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem statesRecvAtom cc hints
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
          cases h1 : ProofLib.Arm64.V4.checkArm64AtomSingleAddLo12Rem statesRecvAtom cc hints curOff r prevW?
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
          | some p => rw [h1] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
          | none =>
            rw [h1] at h
            rw [show ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc (statesRecvHintsSplit hints)
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
              ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc hints
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
            cases h2 : ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc hints curOff r prevW?
                (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
            | some p => rw [h2] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
            | none => rw [h2] at h; exact h
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem statesRecvAtom cc (statesRecvHintsSplit hints)
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
            ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem statesRecvAtom cc hints
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
          cases h1 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12Rem statesRecvAtom cc hints curOff r prevW?
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
          | some p => rw [h1] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
          | none =>
            rw [h1] at h
            rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc (statesRecvHintsSplit hints)
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
              ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc hints
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
            cases h2 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc hints curOff r prevW?
                (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
            | some p => rw [h2] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
            | none =>
              rw [h2] at h; dsimp only [] at h ⊢
              rw [show ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc (statesRecvHintsSplit hints)
                  curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                  (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
                ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc hints
                  curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                  (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
              cases h3 : ProofLib.Arm64.V4.checkArm64AtomStandaloneRelocRem statesRecvAtom cc hints curOff r prevW?
                  (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
              | some p => rw [h3] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
              | none => rw [h3] at h; exact h
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · rw [show ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem statesRecvAtom cc (statesRecvHintsSplit hints)
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
            ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem statesRecvAtom cc hints
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
          cases h1 : ProofLib.Arm64.V4.checkArm64AtomAdrpGotRem statesRecvAtom cc hints curOff r prevW?
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
          | some p => rw [h1] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
          | none =>
            rw [h1] at h
            rw [show ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc (statesRecvHintsSplit hints)
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
              ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc hints
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
            cases h2 : ProofLib.Arm64.V4.checkArm64AtomSingleAdrpRem statesRecvAtom cc hints curOff r prevW?
                (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
            | some p => rw [h2] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
            | none =>
              rw [h2] at h; cases n with
              | zero => exact h
              | succ n' =>
                dsimp only [] at h ⊢
                rw [show ProofLib.Arm64.V4.checkArm64AtomGotPairRem statesRecvAtom cc (statesRecvHintsSplit hints)
                    curOff (ProofLib.Arm64.V4.word32OfRem remBytes)
                    (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
                  ProofLib.Arm64.V4.checkArm64AtomGotPairRem statesRecvAtom cc hints
                    curOff (ProofLib.Arm64.V4.word32OfRem remBytes)
                    (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
                cases h3 : ProofLib.Arm64.V4.checkArm64AtomGotPairRem statesRecvAtom cc hints curOff
                    (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
                | some p => rw [h3] at h; exact ih n' (by omega) _ _ _ _ _ _ _ h
                | none => rw [h3] at h; exact h
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · rw [show ProofLib.Arm64.V4.checkArm64AtomGotLdrRem statesRecvAtom cc (statesRecvHintsSplit hints)
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
            ProofLib.Arm64.V4.checkArm64AtomGotLdrRem statesRecvAtom cc hints
              curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
              (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
          cases h1 : ProofLib.Arm64.V4.checkArm64AtomGotLdrRem statesRecvAtom cc hints curOff r prevW?
              (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
          | some p => rw [h1] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
          | none =>
            rw [h1] at h
            rw [show ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc (statesRecvHintsSplit hints)
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps =
              ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc hints
                curOff r prevW? (ProofLib.Arm64.V4.word32OfRem remBytes)
                (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps from rfl]
            cases h2 : ProofLib.Arm64.V4.checkArm64AtomLdstLo12ExtRem statesRecvAtom cc hints curOff r prevW?
                (ProofLib.Arm64.V4.word32OfRem remBytes) (ProofLib.Arm64.V4.word32OfRem (remBytes.drop 4)) st remOps with
            | some p => rw [h2] at h; exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
            | none => rw [h2] at h; exact h
        refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
        · cases n with
          | zero => exact h
          | succ n1 =>
            cases n1 with
            | zero => exact h
            | succ n2 =>
              cases n2 with
              | zero => exact h
              | succ n' =>
                cases remOps with
                | nil => exact h
                | cons op opsRest =>
                  dsimp only [] at h ⊢
                  rw [show ProofLib.Arm64.V4.checkArm64AtomTlsDesc statesRecvAtom cc (statesRecvHintsSplit hints) curOff st op =
                    ProofLib.Arm64.V4.checkArm64AtomTlsDesc statesRecvAtom cc hints curOff st op from rfl]
                  cases h1 : ProofLib.Arm64.V4.checkArm64AtomTlsDesc statesRecvAtom cc hints curOff st op with
                  | some st' => rw [h1] at h; exact ih n' (by omega) _ _ _ _ _ _ _ h
                  | none => rw [h1] at h; exact h
        cases h1 : ProofLib.Arm64.V4.checkArm64AtomCall26OpsRem ccTable cc hints curOff r
            (ProofLib.Arm64.V4.word32OfRem remBytes) st remOps with
        | none => rw [h1] at h; exact Bool.noConfusion h
        | some p =>
          rw [h1] at h
          rw [statesRecv_checkAtomCall26OpsRem_mono ccTable cc hints curOff r _ st remOps h1]
          exact ih n (Nat.lt_succ_self n) _ _ _ _ _ _ _ h
      | none =>
        rw [hR] at h
        cases remBytes with
        | nil => exact h
        | cons b0 rem1 =>
        cases rem1 with
        | nil => exact h
        | cons b1 rem2 =>
        cases rem2 with
        | nil => exact h
        | cons b2 rem3 =>
        cases rem3 with
        | nil => exact h
        | cons b3 remRest =>
          dsimp only [] at h ⊢
          cases hD : Arm64.decode (b3 ++ b2 ++ b1 ++ b0) with
          | none => rw [hD] at h; exact h
          | some insn =>
            rw [hD] at h; dsimp only [] at h ⊢
            cases n with
            | zero =>
              dsimp only [] at h ⊢
              rw [show ProofLib.Arm64.V4.checkArm64AtomTailBrFast ccTable cc (statesRecvHintsSplit hints)
                    curOff insn st remOps term =
                  ProofLib.Arm64.V4.checkArm64AtomTailBrFast ccTable cc hints curOff insn st remOps term from rfl,
                  show ProofLib.Arm64.V4.checkArm64AtomSwitchFast statesRecvAtom (statesRecvHintsSplit hints)
                    mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term =
                  ProofLib.Arm64.V4.checkArm64AtomSwitchFast statesRecvAtom hints
                    mcfg0 entryLocs blkSpOff blkSaved blkRetState curOff insn st remOps term from rfl]
              refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
              refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
              refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
              refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
              rw [statesRecv_checkAtomNonRelocStepFast_eq]
              cases hS : ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast statesRecvAtom ccTable cc hints
                  localBaseOff anyBlkD64 forbidTpidr 0 curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn st
                  freeSlots d64Spills remOps with
              | step1 st' fs' d64' opsRest =>
                rw [hS] at h; exact ih 0 (Nat.lt_succ_self 0) _ _ _ _ _ _ _ h
              | probe5 _ _ _ => rw [hS] at h; exact h
              | goMulti _ _ _ _ => rw [hS] at h; exact h
              | fail => rw [hS] at h; exact h
            | succ m =>
              dsimp only [] at h ⊢
              rw [statesRecv_checkAtomNonRelocStepFast_eq]
              cases hS : ProofLib.Arm64.V4.checkArm64AtomNonRelocStepFast statesRecvAtom ccTable cc hints
                  localBaseOff anyBlkD64 forbidTpidr (m + 1) curOff (b3 ++ b2 ++ b1 ++ b0) remRest insn st
                  freeSlots d64Spills remOps with
              | step1 st' fs' d64' opsRest =>
                rw [hS] at h; exact ih (m + 1) (Nat.lt_succ_self _) _ _ _ _ _ _ _ h
              | probe5 remRest20 st' opsRest =>
                rw [hS] at h
                cases m with
                | zero => exact h
                | succ m1 => cases m1 with | zero => exact h | succ m2 => cases m2 with | zero => exact h | succ n' => exact ih n' (by omega) _ _ _ _ _ _ _ h
              | goMulti extra remAfter st' fs' =>
                rw [hS] at h
                cases extra with
                | zero => exact h
                | succ e1 =>
                  cases e1 with
                  | zero => exact ih m (by omega) _ _ _ _ _ _ _ h
                  | succ e2 =>
                    cases e2 with
                    | zero =>
                      cases m with
                      | zero => exact h
                      | succ n' => exact ih n' (by omega) _ _ _ _ _ _ _ h
                    | succ e3 =>
                      cases e3 with
                      | zero =>
                        cases m with
                        | zero => exact h
                        | succ m1 => cases m1 with | zero => exact h | succ n' => exact ih n' (by omega) _ _ _ _ _ _ _ h
                      | succ e4 =>
                        cases e4 with
                        | zero =>
                          cases m with
                          | zero => exact h
                          | succ m1 => cases m1 with | zero => exact h | succ m2 => cases m2 with | zero => exact h | succ n' => exact ih n' (by omega) _ _ _ _ _ _ _ h
                        | succ _ => exact h
              | fail => rw [hS] at h; exact h

private theorem statesRecv_checkAtomBlock_mono
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int) (bh : ProofLib.Arm64.V4.Arm64AtomBlockHint) (b : ProofLib.V4.V4Block)
    (h : ProofLib.Arm64.V4.checkArm64AtomBlock statesRecvAtom ccTable cc hints mcfg0 initFreeSlots bh b = true) :
    ProofLib.Arm64.V4.checkArm64AtomBlock statesRecvAtom ccTable cc (statesRecvHintsSplit hints)
      mcfg0 initFreeSlots bh b = true := by
  unfold ProofLib.Arm64.V4.checkArm64AtomBlock at h ⊢
  refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
  refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
  dsimp +zetaHave only [] at h ⊢
  rw [show (statesRecvHintsSplit hints).spills = hints.spills from rfl]
  cases hU : ProofLib.Arm64.V4.checkArm64AtomUndefLocs cc bh.undefLocs
      { locMap := bh.entryLocs, spOffset := bh.spOff, savedMap := bh.saved,
        retState := bh.retState, spills := hints.spills } b.ops with
  | none => rw [hU] at h; dsimp only [] at h ⊢; exact h
  | some p =>
    rw [hU] at h; dsimp only [] at h ⊢
    unfold ProofLib.Arm64.V4.checkArm64AtomBlockInsns at h ⊢
    refine ite_bool_mono (fun _ h => ?_) (fun _ h => ?_) h
    · exact statesRecv_checkAtomBlockInsnsFastLoop_mono ccTable cc hints mcfg0 initFreeSlots
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    refine ite_bool_mono (fun _ h => h) (fun _ h => ?_) h
    refine ite_prop_mono (fun _ h => ?_) (fun _ h => ?_) h
    · exact statesRecv_checkAtomBlockInsnsFastLoop_mono ccTable cc hints mcfg0 initFreeSlots
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    · exact statesRecv_checkAtomBlockInsnsFastLoop_mono ccTable cc hints mcfg0 initFreeSlots
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h

private theorem statesRecv_checkAtomBlocksAux_patch
    (ccTable : CallConvTable Arm64Loc) (cc : CallConv Arm64Loc)
    (hints : Arm64AtomHints) (mcfg0 : ProofLib.V4.MachCFG Arm64.Instr)
    (initFreeSlots : List Int) :
    ∀ (hs : List ProofLib.Arm64.V4.Arm64AtomBlockHint) (bs : List ProofLib.V4.V4Block),
      ProofLib.Arm64.V4.checkArm64AtomBlocksAux statesRecvAtom ccTable cc hints mcfg0 initFreeSlots hs bs = true →
      (List.zip hs bs).all (fun p =>
        !statesRecvPatchNeeded p.2 ||
          ProofLib.Arm64.V4.checkArm64AtomBlock statesRecvAtom ccTable cc
            (statesRecvHintsSplit hints) mcfg0 initFreeSlots p.1 (statesRecvPatchBlock p.2)) = true →
      ProofLib.Arm64.V4.checkArm64AtomBlocksAux statesRecvAtom ccTable cc (statesRecvHintsSplit hints)
        mcfg0 initFreeSlots hs (bs.map statesRecvPatchBlock) = true
  | [], [], _, _ => rfl
  | h :: hs, b :: bs, hChk, hPatch => by
    simp only [ProofLib.Arm64.V4.checkArm64AtomBlocksAux, List.map_cons, Bool.and_eq_true] at hChk ⊢
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at hPatch
    constructor
    · rcases hPatch.1 with hNo | hYes
      · have hEq : statesRecvPatchBlock b = b := by
          unfold statesRecvPatchNeeded at hNo
          unfold statesRecvPatchBlock
          cases hT : b.term with
          | tailCall s c a =>
            rw [hT] at hNo
            cases s with
            | zero => rfl
            | succ s1 =>
              cases s1 with
              | zero => rfl
              | succ s2 =>
                cases s2 with
                | zero =>
                  cases c with
                  | zero => rfl
                  | succ c1 => cases c1 with | zero => simp at hNo | succ _ => rfl
                | succ s3 =>
                  cases s3 with
                  | zero => rfl
                  | succ s4 =>
                    cases s4 with
                    | zero => rfl
                    | succ s5 =>
                      cases s5 with
                      | zero =>
                        cases c with
                        | zero => rfl
                        | succ c1 =>
                          cases c1 with
                          | zero => rfl
                          | succ c2 => cases c2 with | zero => simp at hNo | succ _ => rfl
                      | succ _ => rfl
          | _ => rfl
        rw [hEq]
        exact statesRecv_checkAtomBlock_mono ccTable cc hints mcfg0 initFreeSlots h b hChk.1
      · exact hYes
    · exact statesRecv_checkAtomBlocksAux_patch ccTable cc hints mcfg0 initFreeSlots hs bs hChk.2 hPatch.2
  | [], _ :: _, hChk, _ => by simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at hChk
  | _ :: _, [], hChk, _ => by simp [ProofLib.Arm64.V4.checkArm64AtomBlocksAux] at hChk

private theorem statesRecv_checkAtom_split
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (l1 : V4Fn)
    (hcc : ccTable.lookup l1.cc = some statesRecvEntryCc)
    (hChk : checkArm64Atom statesRecvAtom ccTable hints l1 = true)
    (hPatch : (List.zip hints.blocks l1.blocks).all (fun p =>
      !statesRecvPatchNeeded p.2 ||
        ProofLib.Arm64.V4.checkArm64AtomBlock statesRecvAtom ccTable statesRecvEntryCc
          (statesRecvHintsSplit hints)
          (ProofLib.Arm64.V4.mcfgOfBase 0#64 l1.entry hints.blocks)
          (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
          p.1 (statesRecvPatchBlock p.2)) = true) :
    checkArm64Atom statesRecvAtom ccTable (statesRecvHintsSplit hints) (statesRecvPatchFn l1) = true := by
  unfold checkArm64Atom at hChk ⊢
  dsimp only [statesRecvPatchFn, statesRecvHintsSplit]
  rw [hcc] at hChk ⊢
  simp only [Bool.and_eq_true] at hChk ⊢
  constructor
  · have hHdr := hChk.1
    unfold ProofLib.Arm64.V4.checkArm64AtomHeaderFor at hHdr ⊢
    simp only [List.length_map, List.getElem?_map]
    cases hE : l1.blocks[l1.entry]? with
    | none => rw [hE] at hHdr; exact hHdr
    | some eb =>
      rw [hE] at hHdr
      have hParams : (statesRecvPatchBlock eb).params = eb.params := by
        unfold statesRecvPatchBlock
        cases eb.term <;> try rfl
        rename_i s c a
        split <;> rfl
      cases hH : hints.blocks[l1.entry]? with
      | none => rw [hH] at hHdr; exact hHdr
      | some eh =>
        rw [hH] at hHdr
        simpa only [Option.map_some, hParams] using hHdr
  · exact statesRecv_checkAtomBlocksAux_patch ccTable statesRecvEntryCc hints
      (ProofLib.Arm64.V4.mcfgOfBase 0#64 l1.entry hints.blocks)
      (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
      hints.blocks l1.blocks hChk.2 hPatch

private theorem fnUsesTlsBase_statesRecvPatchFn (fn : V4Fn) :
    fnUsesTlsBase (statesRecvPatchFn fn) = fnUsesTlsBase fn := by
  unfold fnUsesTlsBase statesRecvPatchFn
  simp only [List.any_map]
  congr 1; funext b
  have hOps : (statesRecvPatchBlock b).ops = b.ops := by
    unfold statesRecvPatchBlock
    cases b.term <;> try rfl
    split <;> rfl
  simp [hOps]

set_option maxHeartbeats 800000 in
/-- Generic ProofLib V5 ABI lift for `statesRecvAtom` using
`arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca` + L2 refinement, framing
`statesRecvJtAtom` into the V5 precondition. -/
theorem statesRecv_lift_abi {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ccTable : CallConvTable Arm64Loc) (hints : Arm64AtomHints) (l1 l2 : V4Fn)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (hcc : ccTable.lookup l1.cc = some statesRecvEntryCc)
    (hcc1 : ccTable.lookup 1 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 0 0 0 false))
    (hcc2 : ccTable.lookup 2 = some (ProofLib.Arm64.V4.aapcs64CallConv 1 0 0 0 false))
    (hcc3 : ccTable.lookup 3 = some (ProofLib.Arm64.V4.aapcs64CallConv 3 1 0 0 false))
    (hcc5 : ccTable.lookup 5 = some { argLocs := [.x 0, .x 1, .x 2], retLocs := [.v 0, .v 1, .v 2, .v 3], preservedLocs := Arm64Loc.aapcs64Preserved, argTys := [.int .w64, .int .w64, .int .w64], retTys := [.v128, .v128, .v128, .v128], stackAlign := 16, callerReturnSlot := false })
    (hcc6 : ccTable.lookup 6 = some (ProofLib.Arm64.V4.aapcs64CallConv 4 0 0 0 false))
    (hcc7 : ccTable.lookup 7 = some (ProofLib.Arm64.V4.aapcs64CallConv 2 0 0 0 false))
    (hcc8 : ccTable.lookup 8 = some (ProofLib.Arm64.V4.aapcs64Sret 1))
    (hcc9 : ccTable.lookup 9 = some (ProofLib.Arm64.V4.aapcs64CallConv 5 1 0 0 false))
    (hNoTls : fnUsesTlsBase l1 = false)
    (hChk : checkArm64Atom statesRecvAtom ccTable hints l1 = true)
    (hPatch : (List.zip hints.blocks l1.blocks).all (fun p =>
      !statesRecvPatchNeeded p.2 ||
        ProofLib.Arm64.V4.checkArm64AtomBlock statesRecvAtom ccTable statesRecvEntryCc
          (statesRecvHintsSplit hints)
          (ProofLib.Arm64.V4.mcfgOfBase 0#64 l1.entry hints.blocks)
          (ProofLib.Arm64.V4.frameChunksInitSlots (-(hints.frameSize : Int)) hints.chunks)
          p.1 (statesRecvPatchBlock p.2)) = true)
    (hL2 : l2 = ProofLib.V4.L2.raiseFn .erased (statesRecvPatchFn l1) {})
    (hAlloc1 : l1.allocas = [{ size := 4096, align := 16 }])
    (hAlloc2 : l2.allocas = l1.allocas)
    (hFrame : hints.frameSize = 4256)
    (hChunks : hints.chunks = statesRecvChunks)
    (hCallees : hints.callees = statesRecvCalleesDesc)
    (hDataRefs : hints.dataRefs = statesRecvDataRefsDesc)
    (hSyms : hints.syms = statesRecvSymsDesc)
    (hNoInd : hints.indCalls = [])
    (hNoIndC : hints.indCallees = [])
    (hNoGot : hints.gotRefs = [])
    (hNoGotP : hints.gotPairs = [])
    (hNoTlsD : hints.tlsDescRefs = [])
    (hNoTailA : hints.tailAllocCallees = [])
    (hNoIndExt : hints.indCalleesExt = [])
    (hNoTailInd : hints.tailAllocIndCallees = [])
    (hNoJtExt : hints.jumpTablesExt = [])
    (hNoOpCallTailB : l1.blocks.all statesRecvOpCallNotTail = true)
    (hNoTailCallNonTailB : (statesRecvPatchFn l1).blocks.all statesRecvTermNotNonTail = true)
    (abiSpec : AbiSpec)
    (hstack : abiSpec.stackNeed = 0x10a0 + statesRecvMaxCalleeSN deps contracts)
    (hpre_args : ∀ rb, abiSpec.pre rb = abiSpec.pre { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 })
    (hpost_indep : ∀ rb rb', abiSpec.post rb rb' = abiSpec.post {} {})
    (hok : ∀ (ab : AllocaId → BitVec 64) (x0 x1 x2 : BitVec 64) (v0 v1 v2 v3 : BitVec 128),
      StatesRecvAbOk ab →
      (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
        abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗
        ptsToUninit (ab 0) 4096) ⊢
        wpFnTerm arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
          { tlsBase := 0#64 } l2 ab
          (fun _ => |==> (ptsToUninit (ab 0) 4096 ∗ abiSpec.post {} {}))
          (fun _ => |==> abiSpec.post {} {})
          (fun o _ => onExit o)
          [.int .w64 x0, .int .w64 x1, .int .w64 x2, .v128 v0, .v128 v1, .v128 v2, .v128 v3])
    (hNoStxr : ProofLib.V4.fnHasNoStoreExcl (statesRecvPatchFn l1) = true := by decide +kernel) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx abiSpec := by
  have hNoOpCallTail : ∀ sym ∈ ([3, 6, 32, 902, 905] : List SymId),
      ∀ b ∈ (statesRecvPatchFn l1).blocks, ∀ ccId argVars, Op.call sym ccId argVars ∉ b.ops := by
    intro sym hsym b hb ccId argVars hIn
    rcases List.mem_map.mp hb with ⟨b0, hb0, rfl⟩
    have hOps : (statesRecvPatchBlock b0).ops = b0.ops := by
      unfold statesRecvPatchBlock
      cases b0.term <;> try rfl
      split <;> rfl
    rw [hOps] at hIn
    have h1 := List.all_eq_true.mp hNoOpCallTailB b0 hb0
    have h2 := List.all_eq_true.mp h1 (Op.call sym ccId argVars) hIn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
    rcases hsym with rfl | rfl | rfl | rfl | rfl <;> simp at h2
  have hNoTailCallNonTail :
      ∀ sym ∈ ([2, 4, 5, 7, 8, 15, 16, 17, 18, 19, 24, 27, 28, 31, 33, 34, 35, 36, 37] : List SymId),
      ∀ b ∈ (statesRecvPatchFn l1).blocks, ∀ ccId argVars, b.term ≠ .tailCall sym ccId argVars := by
    intro sym hsym b hb ccId argVars hTerm
    have h1 := List.all_eq_true.mp hNoTailCallNonTailB b hb
    simp only [statesRecvTermNotNonTail, hTerm] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsym
    rcases hsym with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h1
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl :=
    Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hjt_pts : ctx ⊢ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes :=
    Entails.trans hjt (Entails.trans
      (LibsignalBinary.Proofs.Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds (atom := statesRecvJtAtom))
      (AtomSep.sepConj_elim_right _ _))
  have hven : ctx ⊢ AtomVeneersLoaded statesRecvAtom pl := statesRecv_atomVeneersLoaded hpl
  let mcs := statesRecvMaxCalleeSN deps contracts
  have hStackLeAll : ∀ d ∈ (statesRecvHintsSplit hints).callees, statesRecvCalleeStack deps contracts d ≤ mcs := by
    intro d hd
    rw [statesRecvHintsSplit, hCallees] at hd
    simp only [statesRecvCalleesDesc, statesRecvTailExtraCallees, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · exact Nat.zero_le _
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · exact Nat.zero_le _
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · exact Nat.zero_le _
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
    · dsimp only [statesRecvCalleeStack, mcs, statesRecvMaxCalleeSN]; solve_max_sn
  have hLowerL1 :
      Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvEnvCtx deps contracts ccTable) statesRecvEntryCc
        (hints.frameSize + mcs) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) (statesRecvPatchFn l1) := by
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWithTailAlloca
      onExit statesRecvAtom pl ctx ccTable statesRecvEntryCc
      (statesRecvHintsSplit hints) (statesRecvPatchFn l1)
      (statesRecvEnvCtx deps contracts ccTable) mcs (statesRecvCalleeStack deps contracts)
      (hcc := hcc) (hPres := fun _ h => h)
      (hNoTls := by rw [fnUsesTlsBase_statesRecvPatchFn]; exact hNoTls) (hCode := hcode)
      (hVen := hven) (hChk := statesRecv_checkAtom_split ccTable hints l1 hcc hChk hPatch)
      (hStackLe := fun d hd _ => hStackLeAll d hd)
      (hTailStackLe := fun d hd _ => Nat.le_trans (hStackLeAll d hd) (Nat.le_add_left _ _))
      (hIndStackLe := fun d hd => by rw [statesRecvHintsSplit, hNoInd] at hd; cases hd)
      (hCalls := ?_) (hTailCalls := ?_)
      (hDataRefs := ?_)
      (hIndCalls := fun _ d _ _ _ _ hd => by rw [statesRecvHintsSplit, hNoInd] at hd; cases hd)
      (hGotRefs := fun _ d _ hd => by rw [statesRecvHintsSplit, hNoGot] at hd; cases hd)
      (hSyms := ?_)
      (hIndCalleesLe := fun d hd => by rw [statesRecvHintsSplit, hNoIndC] at hd; cases hd)
      (hTailIndCalleesLe := fun d hd => by rw [statesRecvHintsSplit, hNoIndC] at hd; cases hd)
      (hCallsInd := fun _ d _ _ _ _ _ hd => by rw [statesRecvHintsSplit, hNoIndC] at hd; cases hd)
      (hGotPairs := fun _ d _ hd => by rw [statesRecvHintsSplit, hNoGotP] at hd; cases hd)
      (hTlsDescRefs := fun _ d _ hd => by rw [statesRecvHintsSplit, hNoTlsD] at hd; cases hd)
      (hNoTailAlloc := fun d hd => by rw [statesRecvHintsSplit, hNoTailA] at hd; cases hd)
      (hNoIndExt := fun d hd => by rw [statesRecvHintsSplit, hNoIndExt] at hd; cases hd)
      (hNoTailInd := fun d hd => by rw [statesRecvHintsSplit, hNoTailInd] at hd; cases hd)
      (hJumpTablesExt := fun _ d _ hd => by rw [statesRecvHintsSplit, hNoJtExt] at hd; cases hd)
      (hNoStxr := hNoStxr)
    · -- hCalls: non-tail Op.call sites
      intro ab desc calleeCc sig spec _ hOpCall hMem hLk hSig hCall
      rw [statesRecvHintsSplit, hCallees] at hMem
      simp only [statesRecvCalleesDesc, statesRecvTailExtraCallees, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- sym 2: __rust_dealloc (3->0, non-tail)
        rcases hCall with ⟨ptr, req, pa, sa, rfl⟩
        rw [hcc1] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 3 0 deps.deallocSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [freeBlockNoRefundSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.dealloc_no_refund_ok ptr req pa sa)
      · rcases hOpCall with ⟨b, hb, args, hIn⟩
        exact False.elim (hNoOpCallTail 3 (by simp) b hb 2 args hIn)
      · -- sym 4: memcpy (3->1)
        rcases hCall with ⟨dq, srcBs, rfl⟩
        rw [hcc3] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 3 1 0 .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simpa [AtomSep.ObjLink.LinkPlacement.resolveTarget, BitVec.add_zero] using
          fnSpecAt_mkV4Abi1 (by omega) (Nat.le_refl 0)
            (fun rb => by dsimp only [memcpyUninitSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun rb rb' => by dsimp only [memcpyUninitSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (deps.memcpy_ok dq srcBs)
      · -- sym 5: dropGlueSortedSet16Atom (1->0, non-tail)
        rcases hCall with ⟨ptr, sets, pa, sa, h16, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropSortedSet16SN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.drop_sorted_set16_ok ptr sets pa sa h16)
      · rcases hOpCall with ⟨b, hb, args, hIn⟩
        exact False.elim (hNoOpCallTail 6 (by simp) b hb 2 args hIn)
      · -- sym 7: dropGluePoly16Atom (1->0)
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropPoly16SN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        rcases hCall with ⟨ptr, pts, pa, sa, h16, rfl⟩ | ⟨ptr, polys, pa, sa, h16, rfl⟩
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_poly16_pts_ok ptr pts pa sa h16)
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_poly16_polys_ok ptr polys pa sa h16)
      · -- sym 8: dropGlueChunkedCt1RecvAtom (1->0)
        rcases hCall with ⟨ptr, st, pa, sa, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropCt1RecvSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.drop_chunked_ct1_recv_ok ptr st pa sa)
      · exact False.elim hCall
      · -- sym 15: ct2SampledRecvNextEpochAtom ([x0,x1,x2] -> [v0..v3])
        rcases hCall with ⟨outPtr, selfPtr, self, ep, res, pa, sa, rfl⟩
        rw [hcc5] at hLk; cases hLk
        have hSigEq : sig = CallSig.mk [.x 0, .x 1, .x 2] [.v 0, .v 1, .v 2, .v 3]
            contracts.ct2NextSN .sysv := by
          dsimp only [statesRecvCalleeStack] at hSig
          exact Option.some.inj hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiCt2Next (Nat.le_refl _)
          (fun _ => by dsimp only [ct2SampledRecvNextEpochSpec]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ct2_next_ok outPtr selfPtr self ep res pa sa)
      · -- sym 16: dropGlueChunkedEkRecvCt1SampledAtom (1->0)
        rcases hCall with ⟨ptr, st, pa, sa, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropEkRecvCt1SampledSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.drop_chunked_ek_recv_ct1_sampled_ok ptr st pa sa)
      · -- sym 17: ekSentCt1RecvRecvCt2ChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.ekSentCt1SN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ekSentCt1RecvRecvCt2ChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ek_sent_ct1_ok op sp cp dqC self ep ch pa sa)
      · -- sym 18: ct1AckRecvEkChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, dqL, lv, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.ct1AckSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ct1AckRecvEkChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ct1_ack_ok op sp cp dqC self ep ch dqL lv pa sa)
      · -- sym 19: headerSentRecvCt1ChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.hdrSentSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [headerSentRecvCt1ChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.hdr_sent_ok op sp cp dqC self ep ch res pa sa)
      · -- sym 24: ct1RecvRecvCt2ChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.ct1RecvSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ct1RecvRecvCt2ChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ct1_recv_ok op sp cp dqC self ep ch res pa sa)
      · -- sym 27: keysSampledRecvCt1ChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, res, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.keysSampledSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [keysSampledRecvCt1ChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.keys_sampled_ok op sp cp dqC self ep ch res pa sa)
      · -- sym 28: noHdrRecvHdrChunkAtom (4->0)
        rcases hCall with ⟨op, sp, cp, dqC, self, ep, ch, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.noHdrSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [noHdrRecvHdrChunkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.no_hdr_ok op sp cp dqC self ep ch pa sa)
      · -- sym 31: ekRecvCt1SampledRecvCt1AckAtom (3->0)
        rcases hCall with ⟨op, sp, self, ep, res, dqL, lv, pa, sa, rfl⟩
        rw [hcc1] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 3 0 contracts.ekRecvAckSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ekRecvCt1SampledRecvCt1AckSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ek_recv_ack_ok op sp self ep res dqL lv pa sa)
      · rcases hOpCall with ⟨b, hb, args, hIn⟩
        exact False.elim (hNoOpCallTail 32 (by simp) b hb 2 args hIn)
      · -- sym 33: PolyDecoder::add_chunk (2->0)
        rcases hCall with ⟨sp, cp, dqC, dec, dec', ch, pa, sa, rfl⟩
        rw [hcc7] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 2 0 deps.addChunkSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [polyDecoderAddChunkCallSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.poly_add_chunk_ok sp cp dqC dec dec' ch pa sa)
      · -- sym 34: PolyDecoder::decoded_message (sret x8 + 1->0)
        rcases hCall with ⟨sp, srp, dqD, dec, optM, pa, sa, rfl⟩
        rw [hcc8] at hLk; cases hLk
        have hSigEq : sig = aapcs64SretCallSig 1 deps.decodedMsgSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64Sret] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact FnSpecAt.ofAbiCallOk_sret (Nat.le_refl _)
          (fun rb => by
            dsimp only [polyDecoderDecodedMsgCallSpec, aapcs64GprVals]
            exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (deps.poly_decoded_msg_ok sp srp dqD dec optM pa sa) (by omega)
      · -- sym 35: ct1SentRecvEkAtom (4->0)
        rcases hCall with ⟨op, sp, evp, self, ep, ek, pa, sa, rfl⟩
        rw [hcc6] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 4 0 contracts.ct1RecvEkSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ct1SentRecvEkSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.ct1_recv_ek_ok op sp evp self ep ek pa sa)
      · -- sym 36: ct1SentEkRecvSendCt2Atom (2->0)
        rcases hCall with ⟨op, sp, self, res, dqL, lv, pa, sa, rfl⟩
        rw [hcc7] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 2 0 contracts.sendCt2SN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
          (fun _ => by dsimp only [ct1SentEkRecvSendCt2Spec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun _ _ => Entails.rfl)
          (contracts.send_ct2_ok op sp self res dqL lv pa sa)
      · -- sym 37: sendCt2EncoderAtom (5->1)
        rcases hCall with ⟨op, c2p, mp, dq2, dqM, ct2, mac, enc, pa, sa, hc2, hmc, rfl⟩
        rw [hcc9] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 5 1 contracts.sendCt2EncSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨rfl, ?_⟩
        simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
        exact fnSpecAt_mkV4Abi1 (by omega) (Nat.le_refl _)
          (fun rb => by dsimp only [sendCt2EncoderSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (fun rb rb' => by dsimp only [sendCt2EncoderSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
          (contracts.send_ct2_enc_ok op c2p mp dq2 dqM ct2 mac enc pa sa hc2 hmc)
      · exact False.elim hCall
      · rcases hOpCall with ⟨b, hb, args, hIn⟩
        exact False.elim (hNoOpCallTail 902 (by simp) b hb 1 args hIn)
      · rcases hOpCall with ⟨b, hb, args, hIn⟩
        exact False.elim (hNoOpCallTail 905 (by simp) b hb 2 args hIn)
    · -- hTailCalls: Term.tailCall sites (`sym ∈ {3, 6, 32, 902, 905}`)
      intro ab desc calleeCc sig spec _ hTail hMem hLk hSig hCall
      rw [statesRecvHintsSplit, hCallees] at hMem
      simp only [statesRecvCalleesDesc, statesRecvTailExtraCallees, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 2 (by simp) b hb 1 args hTerm)
      · -- sym 3: dropGlueChunkedEkSentCt1RecvAtom (tail call)
        rcases hCall with ⟨ptr, st, pa, sa, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropEkSentCt1RecvSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨mkV4AbiVoid 2 1 (dropGlueSpec m.Heap ptr 504
            (ChunkedEkSentCt1ReceivedOwn m.Block ptr .full st) pa sa deps.dropEkSentCt1RecvSN),
          fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · dsimp only [withTailAlloca, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
          exact Entails.trans (by sep_perm) (bupd_intro _)
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_chunked_ek_sent_ct1_recv_ok ptr st pa sa)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 4 (by simp) b hb 3 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 5 (by simp) b hb 2 args hTerm)
      · -- sym 6: dropGlueChunkedHeaderSentAtom (tail call)
        rcases hCall with ⟨ptr, st, pa, sa, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropHeaderSentSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨mkV4AbiVoid 2 1 (dropGlueSpec m.Heap ptr 880
            (ChunkedHeaderSentOwn m.Block ptr .full st) pa sa deps.dropHeaderSentSN),
          fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · dsimp only [withTailAlloca, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
          exact Entails.trans (by sep_perm) (bupd_intro _)
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_chunked_header_sent_ok ptr st pa sa)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 7 (by simp) b hb 2 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 8 (by simp) b hb 2 args hTerm)
      · exact False.elim hCall
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 15 (by simp) b hb 5 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 16 (by simp) b hb 2 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 17 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 18 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 19 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 24 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 27 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 28 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 31 (by simp) b hb 1 args hTerm)
      · -- sym 32: dropGlueChunkedCt2SampledAtom (tail call)
        rcases hCall with ⟨ptr, st, pa, sa, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropCt2SampledSN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨mkV4AbiVoid 2 1 (dropGlueSpec m.Heap ptr 0x1c8
            (ChunkedCt2SampledOwn m.Block ptr .full st) pa sa deps.dropCt2SampledSN),
          fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · dsimp only [withTailAlloca, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
          exact Entails.trans (by sep_perm) (bupd_intro _)
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_chunked_ct2_sampled_ok ptr st pa sa)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 33 (by simp) b hb 7 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 34 (by simp) b hb 8 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 35 (by simp) b hb 6 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 36 (by simp) b hb 7 args hTerm)
      · rcases hTail with ⟨b, hb, args, hTerm⟩
        exact False.elim (hNoTailCallNonTail 37 (by simp) b hb 9 args hTerm)
      · exact False.elim hCall
      · -- sym 902: __rust_dealloc (tail call)
        rcases hCall with ⟨ptr, req, pa, sa, rfl | rfl⟩
        · rw [hcc1] at hLk; cases hLk
          have hSigEq : sig = CallSig.c 3 0 deps.deallocSN .sysv := by
            simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
          subst hSigEq
          refine ⟨mkV4AbiVoid 1 3 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN),
            fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
          · dsimp only [withTailAlloca, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
            exact Entails.trans (by sep_perm) (bupd_intro _)
          · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
            exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
              (fun _ => by dsimp only [freeBlockNoRefundSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
              (fun _ _ => Entails.rfl)
              (deps.dealloc_no_refund_ok ptr req pa sa)
        · rw [hcc1] at hLk; cases hLk
          have hSigEq : sig = CallSig.c 3 0 deps.deallocSN .sysv := by
            simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
          subst hSigEq
          refine ⟨mkV4AbiVoid 1 3 (freeBlockNoRefundSpec m.Heap m.Block ptr req pa sa deps.deallocSN),
            fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
          · dsimp only [withTailAllocaBupd, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
            exact pure_sepConj_elim_left fun hbnd =>
              AtomSep.bupd_mono (Entails.trans (by sep_perm)
                (sepConj_mono_left _ (pure_sepConj_intro_left hbnd Entails.rfl)))
          · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
            exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
              (fun _ => by dsimp only [freeBlockNoRefundSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
              (fun _ _ => Entails.rfl)
              (deps.dealloc_no_refund_ok ptr req pa sa)
      · -- sym 905: dropGlueSortedSet16Atom (tail call)
        rcases hCall with ⟨ptr, sets, pa, sa, h16, rfl⟩
        rw [hcc2] at hLk; cases hLk
        have hSigEq : sig = CallSig.c 1 0 deps.dropSortedSet16SN .sysv := by
          simpa [statesRecvCalleeStack, callConvToCallSig?_aapcs64C] using hSig.symm
        subst hSigEq
        refine ⟨mkV4AbiVoid 2 1 (dropGlueSpec m.Heap ptr 0x180
            (SortedSetSliceOwn m.Block ptr .full sets) pa sa deps.dropSortedSet16SN),
          fun args => ?_, fun _ _ => Entails.rfl, rfl, ?_⟩
        · dsimp only [withTailAlloca, statesRecvPatchFn]; rw [hAlloc1, allocaRes_statesRecv_eq]
          exact Entails.trans (by sep_perm) (bupd_intro _)
        · simp [AtomSep.ObjLink.LinkPlacement.resolveTarget, AtomSep.ObjLink.LinkPlacement.targetBase]
          exact fnSpecAt_mkV4AbiVoid (by omega) (Nat.le_refl _)
            (fun _ => by dsimp only [dropGlueSpec, regsOfGprList, aapcs64GprVals]; exact Entails.rfl)
            (fun _ _ => Entails.rfl)
            (deps.drop_sorted_set16_ok ptr sets pa sa h16)
    · -- hDataRefs
      intro _ desc _ hMem
      rw [statesRecvHintsSplit, hDataRefs] at hMem
      simp only [statesRecvDataRefsDesc, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · simp [statesRecvEnvCtx, statesRecvSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
      · simp [statesRecvEnvCtx, statesRecvSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
    · -- hSyms
      intro _ desc _ hMem
      rw [statesRecvHintsSplit, hSyms] at hMem
      simp only [statesRecvSymsDesc, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [statesRecvEnvCtx, statesRecvSymAddr, AtomSep.ObjLink.LinkPlacement.resolveTarget]
  have hLowerL2 :
      Arm64AbiLowerSoundTermNoTpidrWithTailAlloca onExit (pl.atomAddr statesRecvAtom.id) ctx
        (statesRecvEnvCtx deps contracts ccTable) statesRecvEntryCc
        (hints.frameSize + mcs) .sysv
        (FrameChunksAbLayout hints.frameSize hints.chunks) l2 := by
    have hEmpPers : arm64V4Arch.logic.Persistent emp :=
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
    have hRef : ProofLib.V4.FnRefinesTerm arm64V4Arch .erased emp hEmpPers l2 (statesRecvPatchFn l1) := by
      rw [hL2]
      exact ProofLib.V4.L2.raiseFn_refines_term arm64V4Arch .erased emp hEmpPers (statesRecvPatchFn l1) {}
        (fun _ _ h => False.elim (List.not_mem_nil h))
        (fun _ _ h => by simp [ProofLib.V4.L2.rawTableLookup] at h)
    have hCtxEmp : ctx ⊢ emp := by
      rw [← emp_sepConj ctx]; exact AtomSep.sepConj_elim_left emp ctx
    have hAlloc2' : l2.allocas = (statesRecvPatchFn l1).allocas := hAlloc2
    exact Arm64AbiLowerSoundTermNoTpidrWithTailAlloca.of_refines hAlloc2' hCtxEmp hRef hLowerL1
  let v4Spec : V4CallSpec SepProp :=
    { cc := 0
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .v128 _, .v128 _, .v128 _, .v128 _] =>
          ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
            abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 }
        | _ => ⌜False⌝
      post := fun _ _ => abiSpec.post {} {} }
  have habiV4 : AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec statesRecvEntryCc (hints.frameSize + mcs) v4Spec) .sysv := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrWithTailAlloca hLowerL2 ?_
    intro args ab hLay
    have hMod16 : (ab 0).toNat % 16 = 0 :=
      ab_mod16_of_layout (by rw [← hFrame, ← hChunks]; exact hLay)
    rw [hAlloc2, hAlloc1]
    by_cases hMatch : ∃ x0 x1 x2 v0 v1 v2 v3,
        args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .v128 v0, .v128 v1, .v128 v2, .v128 v3]
    · rcases hMatch with ⟨x0, x1, x2, v0, v1, v2, v3, rfl⟩
      dsimp only [v4Spec]
      rw [allocaRes_statesRecv_eq]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 4096 ≤ 2 ^ 64⌝ ∗
        (ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
          abiSpec.pre { x0 := x0, x1 := x1, x2 := x2 } ∗ ptsToUninit (ab 0) 4096)) ?_
      refine pure_sepConj_elim_left fun hBnd => ?_
      have hab : StatesRecvAbOk ab := ⟨hMod16, hBnd⟩
      exact Entails.trans (hok ab x0 x1 x2 v0 v1 v2 v3 hab)
        (ProofLib.V4.wpFnTerm_mono arm64V4Arch .erased
          (statesRecvEnvCtx deps contracts ccTable ab) { tlsBase := 0#64 } l2 ab
          (fun _ => AtomSep.bupd_mono (sepConj_mono_left _ (by rw [← allocaRes_statesRecv_eq]; exact ptsToUninit_to_allocaRes hab)))
          (fun _ => Entails.rfl) (fun _ _ h => h) _)
    · have hFalse : v4Spec.pre args = ⌜False⌝ := by
        dsimp only [v4Spec]
        split
        · exfalso; exact hMatch ⟨_, _, _, _, _, _, _, rfl⟩
        · rfl
      rw [hFalse]
      exact pure_sepConj_elim_left False.elim
  intro rb cap hsp hneed
  have hStackEq : hints.frameSize + mcs = abiSpec.stackNeed := by
    rw [hFrame, hstack]
  have hdup : (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗ abiSpec.pre rb) ⊢
      (ctx ∗ AtomSep.regsOwn rb ∗ AtomSep.StackBelow rb.sp cap ∗
        (ProofLib.Arm64.V4.V4CallSpec.toAbiSpec statesRecvEntryCc (hints.frameSize + mcs) v4Spec).pre rb) := by
    have h1 : ctx ⊢ ctx ∗ ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes := by
      conv_lhs => rw [AtomSep.pers_dup ctx]
      exact sepConj_mono_right _ hjt_pts
    refine Entails.trans (sepConj_mono_left _ h1) ?_
    dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec, readCallConvArgs,
      statesRecvEntryCc, Arm64Loc.readMachineRegs, List.map]
    rw [hpre_args rb]
    sep_perm
  refine AtomSep.Reaches.conseq hdup (fun _ => ?_)
    (habiV4 rb cap hsp (by rw [hStackEq]; exact hneed))
  refine sepConj_mono_right _ (sepExists_elim fun rb' => ?_)
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  dsimp only [ProofLib.Arm64.V4.V4CallSpec.toAbiSpec, v4Spec]
  rw [hpost_indep rb rb']
  exact Entails.rfl

/-! ## 3. Shared Pure, Jump-Table, & Separation-Logic Helpers -/

/-- Split `MessageOwn` for `.ct1Ack b` exposing the explicit `u8` payload byte `0`/`1` and `38` B tail. -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧ tail38.length = 38⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
  ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
  ptsTo (msgPtr + 0x0a#64) dqMsg tail38

/-- Owned tail of a `SpqrByteVecOwn` (heap allocation + capacity slack when `cap ≠ 0`). -/
@[expose] def ByteVecTail (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (bufPtr : BitVec 64) (len : Nat) : SepProp :=
  if cap = 0 then emp
  else ptsToUninit (bufPtr + BitVec.ofNat 64 len) (cap - len) ∗ block bufPtr cap

theorem spqrByteVecOwn_unpack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr : BitVec 64) (bs : List (BitVec 8)) :
    SpqrByteVecOwn block hdrPtr .full bs ⊢
      ∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗
        ByteVecTail block cap bufPtr bs.length := by
  unfold SpqrByteVecOwn ByteVecTail
  refine sepExists_elim fun cap => sepExists_elim fun bufPtr => pure_sepConj_elim_left fun hp => ?_
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left hp Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

theorem spqrByteVecOwn_pack (block : BitVec 64 → Nat → SepProp)
    (hdrPtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hbnd : hdrPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63)
    (hne : bufPtr ≠ 0#64) (hbuf : bufPtr.toNat + cap ≤ 2 ^ 64) :
    (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
      ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length) ⊢
      SpqrByteVecOwn block hdrPtr .full bs := by
  unfold SpqrByteVecOwn ByteVecTail
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (pure_sepConj_intro_left ⟨hbnd, hle, hcap, hne, hbuf⟩ Entails.rfl)
  by_cases hc : cap = 0
  · subst hc; have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega); subst hbs
    simp only [↓reduceIte, ptsTo_nil, sepConj_emp]; exact Entails.rfl
  · simp only [hc, ↓reduceIte]; sep_perm

theorem byteVecTail_zero {block : BitVec 64 → Nat → SepProp}
    {bufPtr : BitVec 64} {bs : List (BitVec 8)} (hle : bs.length ≤ 0) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail block 0 bufPtr bs.length) ⊢ emp := by
  have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hnil]; unfold ByteVecTail
  simp only [↓reduceIte, ptsTo_nil, emp_sepConj]; exact Entails.rfl

theorem byteVecTail_reclaim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {bufPtr : BitVec 64} {bs : List (BitVec 8)}
    (hc : cap ≠ 0) (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo bufPtr .full bs ∗ ByteVecTail m.Block cap bufPtr bs.length) ⊢
      |==> (ptsToUninit bufPtr cap ∗ m.Block bufPtr cap) := by
  unfold ByteVecTail; simp only [hc, ↓reduceIte]; exact reclaim_byteVec_buf m hle hcap

theorem cap_eq_zero_of_bv {cap : Nat} (hcap : cap < 2 ^ 63) (h : BitVec.ofNat 64 cap = 0#64) :
    cap = 0 := by
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht
  exact ht

theorem statesRecvJtAtom_bytes_len : statesRecvJtAtom.bytes.length = 22 := by decide +kernel

theorem statesRecvJtAtom_entry_eq :
    ∀ idx : Nat, idx < 11 →
    word16OfBytesLE statesRecvJtAtom.bytes (2 * idx) =
      match idx with
      | 0 => 0x0000#16 | 1 => 0x012d#16 | 2 => 0x0089#16 | 3 => 0x00c0#16
      | 4 => 0x0024#16 | 5 => 0x015a#16 | 6 => 0x017b#16 | 7 => 0x00e7#16
      | 8 => 0x0237#16 | 9 => 0x0058#16 | _ => 0x019c#16
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ => by decide +kernel
  | _ + 11, h => by omega

/-- Pack `StatesRecvResultOwn (.error (.err (.epochOutOfRange ep)))` from `outPtr` writes. -/
theorem statesRecvResultOwn_err_epochOutOfRange {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64) (ep : Epoch)
    (pad7 : List (BitVec 8)) (pad8 : List (BitVec 8)) (tail928 : List (BitVec 8))
    (hbnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (h7 : pad7.length = 7) (h8 : pad8.length = 8) (h928 : tail928.length = 928) :
    (ptsToU64 outPtr .full vecNoneNicheWord ∗
      ptsToU8 (outPtr + 8#64) .full 4#8 ∗
      ptsTo (outPtr + 9#64) .full pad7 ∗
      ptsToU64 (outPtr + 16#64) .full ep ∗
      ptsTo (outPtr + 24#64) .full pad8 ∗
      ptsTo (outPtr + 32#64) .full tail928) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.error (.err (.epochOutOfRange ep))) := by
  unfold StatesRecvResultOwn SpqrErrorOwn
  refine Entails.trans ?_ (sepExists_intro _ tail928)
  refine pure_sepConj_intro_left ⟨hbnd, h928⟩ ?_
  let bs : List (BitVec 8) := [4#8] ++ pad7 ++ leBytes64 ep ++ pad8
  have herr :
      (ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
        ptsToU64 (outPtr + 16#64) .full ep ∗ ptsTo (outPtr + 24#64) .full pad8) ⊢
        ∃ₛ bs : List (BitVec 8),
          ⌜(outPtr + 8#64).toNat + 24 ≤ 2 ^ 64 ∧ SpqrErrorBytesMatch bs (.epochOutOfRange ep)⌝ ∗
          ptsTo (outPtr + 8#64) .full bs ∗ emp := by
    refine Entails.trans ?_ (sepExists_intro _ bs)
    have hmatch : SpqrErrorBytesMatch bs (.epochOutOfRange ep) := by
      dsimp only [SpqrErrorBytesMatch, bs]
      refine ⟨by simp [h7, h8], rfl, ?_⟩
      rw [List.extract_eq_take_drop]
      have hdrop : (([4#8] ++ pad7) ++ leBytes64 ep ++ pad8).drop 8 = leBytes64 ep ++ pad8 := by
        rw [List.append_assoc, List.drop_append_of_le_length (by simp [h7])]
        simp [h7]
      rw [hdrop, List.take_append_of_le_length (by simp)]
      exact List.take_of_length_le (by simp)
    have hbnd8 : (outPtr + 8#64).toNat + 24 ≤ 2 ^ 64 :=
      add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)
    refine pure_sepConj_intro_left ⟨hbnd8, hmatch⟩ ?_
    have hjoin :
        (ptsToU8 (outPtr + 8#64) .full 4#8 ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
          ptsToU64 (outPtr + 16#64) .full ep ∗ ptsTo (outPtr + 24#64) .full pad8) =
          ptsTo (outPtr + 8#64) .full bs := by
      change (ptsTo (outPtr + 8#64) .full [4#8] ∗ ptsTo (outPtr + 9#64) .full pad7 ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 ep) ∗ ptsTo (outPtr + 24#64) .full pad8) =
        ptsTo (outPtr + 8#64) .full ([4#8] ++ pad7 ++ leBytes64 ep ++ pad8)
      rw [ptsTo_append (by simp [h7, h8]), List.length_append, List.length_append,
          List.length_singleton, h7, AtomSep.Pure.leBytes64_length,
          ptsTo_append (by simp [h7]), List.length_append, List.length_singleton, h7,
          ptsTo_append (by simp [h7]), List.length_singleton]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_perm
    rw [hjoin, sepConj_emp]; exact Entails.rfl
  dsimp only
  sep_rw [herr]; sep_perm

/-! ## 4. Shared Epilogue Output & Byte-Joining Helpers -/

/-- Exact 42-cell post-epilogue memory state written by the epilogue on `outPtr + 0x00..0x3c0`. -/
@[expose] def EpilogueOut (outPtr : BitVec 64)
    (p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8)) : SepProp :=
  (ptsToU64 outPtr .full p3 ∗ ptsToU64 (outPtr + 8#64) .full p4 ∗
  ptsToU64 (outPtr + 0x10#64) .full w424 ∗ ptsToU64 (outPtr + 0x18#64) .full p2 ∗
  ptsToU64 (outPtr + 0x20#64) .full p5 ∗ ptsTo (outPtr + 0x28#64) .full (leBytes128 p6) ∗
  ptsToU64 (outPtr + 0x38#64) .full p7 ∗ ptsTo (outPtr + 0x40#64) .full (leBytes128 p8) ∗
  ptsToU64 (outPtr + 0x50#64) .full w408 ∗ ptsTo (outPtr + 0x58#64) .full (leBytes128 p9) ∗
  ptsToU64 (outPtr + 0x68#64) .full p10 ∗ ptsTo (outPtr + 0x70#64) .full (leBytes128 p11) ∗
  ptsToU64 (outPtr + 0x80#64) .full p12 ∗ ptsTo (outPtr + 0x88#64) .full (leBytes128 p13) ∗
  ptsTo (outPtr + 0x98#64) .full (leBytes128 p14) ∗ ptsTo (outPtr + 0xa8#64) .full (leBytes128 p15) ∗
  ptsTo (outPtr + 0xb8#64) .full (leBytes128 p16) ∗ ptsTo (outPtr + 0xc8#64) .full (leBytes128 p17) ∗
  ptsTo (outPtr + 0xd8#64) .full (leBytes128 p18) ∗ ptsTo (outPtr + 0xe8#64) .full (leBytes128 p19) ∗
  ptsTo (outPtr + 0xf8#64) .full (leBytes128 p20) ∗
  ptsTo (outPtr + 0x108#64) .full (leBytes128 p22) ∗ ptsTo (outPtr + 0x118#64) .full (leBytes128 p23) ∗
  ptsTo (outPtr + 0x128#64) .full (leBytes128 p24) ∗ ptsTo (outPtr + 0x138#64) .full (leBytes128 p25) ∗
  ptsTo (outPtr + 0x148#64) .full (leBytes128 p26) ∗ ptsTo (outPtr + 0x158#64) .full (leBytes128 p27) ∗
  ptsTo (outPtr + 0x168#64) .full (leBytes128 p28) ∗ ptsTo (outPtr + 0x178#64) .full (leBytes128 p29) ∗
  ptsTo (outPtr + 0x188#64) .full (leBytes128 p30) ∗ ptsTo (outPtr + 0x198#64) .full (leBytes128 p31) ∗
  ptsTo (outPtr + 0x1a8#64) .full (leBytes128 p32) ∗ ptsTo (outPtr + 0x1b8#64) .full (leBytes128 p33) ∗
  ptsToU64 (outPtr + 0x1c8#64) .full w416 ∗ ptsToU64 (outPtr + 0x1d0#64) .full w400 ∗
  ptsToU64 (outPtr + 0x1d8#64) .full p34 ∗ ptsToU64 (outPtr + 0x1e0#64) .full p35 ∗
  ptsTo (outPtr + 0x1e8#64) .full b880 ∗ ptsToU64 (outPtr + 0x1f8#64) .full p1 ∗
  ptsTo (outPtr + 0x200#64) .full b496 ∗ ptsTo (outPtr + 0x378#64) .full b448 ∗
  ptsToU64 (outPtr + 0x398#64) .full w480) ∗
  (ptsToU64 (outPtr + 0x3a0#64) .full p36 ∗
  ptsToU64 (outPtr + 0x3a8#64) .full p35 ∗ ptsTo (outPtr + 0x3b0#64) .full b432)

theorem ptsTo_join_off (base : BitVec 64) {o1 o2 : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (ho : o1 + BitVec.ofNat 64 bs1.length = o2) (hlen : bs1.length + bs2.length < 2 ^ 64) :
    (ptsTo (base + o1) .full bs1 ∗ ptsTo (base + o2) .full bs2) =
      ptsTo (base + o1) .full (bs1 ++ bs2) := by
  rw [← ho, ← BitVec.add_assoc, ptsTo_append (by omega)]

theorem ptsTo_join_u64 (base : BitVec 64) {o1 o2 : BitVec 64} (w : BitVec 64) {bs : List (BitVec 8)}
    (ho : o1 + 8#64 = o2) (hlen : 8 + bs.length < 2 ^ 64) :
    (ptsToU64 (base + o1) .full w ∗ ptsTo (base + o2) .full bs) =
      ptsTo (base + o1) .full (leBytes64 w ++ bs) :=
  ptsTo_join_off base (bs1 := leBytes64 w) (bs2 := bs) (by simpa using ho) (by simpa using hlen)

theorem ptsTo_join_u128 (base : BitVec 64) {o1 o2 : BitVec 64} (w : BitVec 128) {bs : List (BitVec 8)}
    (ho : o1 + 16#64 = o2) (hlen : 16 + bs.length < 2 ^ 64) :
    (ptsTo (base + o1) .full (leBytes128 w) ∗ ptsTo (base + o2) .full bs) =
      ptsTo (base + o1) .full (leBytes128 w ++ bs) :=
  ptsTo_join_off base (bs1 := leBytes128 w) (bs2 := bs) (by simpa using ho) (by simpa using hlen)

theorem ptsTo_discarded_elim (p : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo p .discarded bs ⊢ emp := by
  rw [← emp_sepConj (ptsTo p .discarded bs)]
  exact AtomSep.sepConj_elim_left _ _

theorem ptsTo_bytes8_eq_u64 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 8) :
    ptsTo p .full bs = ptsToU64 p .full (word64OfBytesLE bs 0) := by
  change _ = ptsTo _ _ (leBytes64 _)
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (by omega)]

theorem ptsTo_take_drop_eq (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (n : Nat)
    (hle : n ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega)]
  have hlen : (bs.take n).length = n := List.length_take_of_le hle
  rw [hlen]

theorem slice_append_contig {α : Type} (bs : List α) {off1 n1 off2 n2 : Nat}
    (ho : off1 + n1 = off2) (hbnd : off2 + n2 ≤ bs.length) :
    (bs.drop off1).take n1 ++ (bs.drop off2).take n2 = (bs.drop off1).take (n1 + n2) := by
  subst ho
  rw [List.take_add, List.drop_drop]

/-- `MessageOwn` payload sub-predicate (`[ptr + 8 .. ptr + 0x30)`), keeping `MessageOwn`
folded in postconditions while letting arms read `msg.epoch` at `ptr + 0`. -/
@[expose] def MessagePayloadOwn (ptr : BitVec 64) (dq : Dfrac)
    (pay : CryptoVerification.LibsignalSpqrV1.MessagePayload spqrPolyApi) : SepProp :=
  match pay with
  | .none =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 0#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .hdr c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 1#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ek c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 2#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ekCt1Ack c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 3#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct1Ack _ =>
    ∃ₛ tail : List (BitVec 8),
      ⌜tail.length = 39⌝ ∗ ptsToU8 (ptr + 8#64) dq 4#8 ∗ ptsTo (ptr + 9#64) dq tail
  | .ct1 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 5#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1
  | .ct2 c =>
    ∃ₛ p0 p1 : List (BitVec 8),
      ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
      ptsToU8 (ptr + 8#64) dq 6#8 ∗ ptsTo (ptr + 9#64) dq p0 ∗
      ChunkOwn (ptr + 0x0a#64) dq c ∗ ptsTo (ptr + 0x2c#64) dq p1

theorem messageOwn_eq_split (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi) :
    MessageOwn ptr dq msg =
      (⌜ptr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 ptr dq msg.epoch ∗ MessagePayloadOwn ptr dq msg.payload) :=
  rfl

theorem messageOwn_of_split (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi)
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) :
    (ptsToU64 ptr dq msg.epoch ∗ MessagePayloadOwn ptr dq msg.payload) ⊢ MessageOwn ptr dq msg :=
  pure_sepConj_intro_left hbnd Entails.rfl

theorem messageOwn_close_chunk (ptr : BitVec 64) (dq : Dfrac) (msg : Message spqrPolyApi)
    (tag : BitVec 8) (c : Chunk) (p0 p1 : List (BitVec 8))
    (hbnd : ptr.toNat + 0x30 ≤ 2 ^ 64) (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (hpay : (msg.payload = .hdr c ∧ tag = 1#8) ∨ (msg.payload = .ek c ∧ tag = 2#8) ∨
      (msg.payload = .ekCt1Ack c ∧ tag = 3#8) ∨ (msg.payload = .ct1 c ∧ tag = 5#8) ∨
      (msg.payload = .ct2 c ∧ tag = 6#8)) :
    (ptsToU64 ptr dq msg.epoch ∗ ptsToU8 (ptr + 8#64) dq tag ∗
      ptsTo (ptr + 9#64) dq p0 ∗ ChunkOwn (ptr + 0x0a#64) dq c ∗
      ptsTo (ptr + 0x2c#64) dq p1) ⊢ MessageOwn ptr dq msg := by
  dsimp only [MessageOwn]
  rcases hpay with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> (
    rw [h]
    refine pure_sepConj_intro_left hbnd ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p0))
    refine Entails.trans ?_ (sepConj_mono_right _ (sepExists_intro _ p1))
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left ⟨hp0, hp1⟩ Entails.rfl))
    sep_perm)

/-- Right-associated 928-byte state payload written by the epilogue (`EpilogueOut`). -/
@[expose] def epilogueStateBytes
    (p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b448 b496 b880 : List (BitVec 8)) : List (BitVec 8) :=
  leBytes64 p3 ++ (leBytes64 p4 ++ (leBytes64 w424 ++ (leBytes64 p2 ++
  (leBytes64 p5 ++ (leBytes128 p6 ++ (leBytes64 p7 ++ (leBytes128 p8 ++
  (leBytes64 w408 ++ (leBytes128 p9 ++ (leBytes64 p10 ++ (leBytes128 p11 ++
  (leBytes64 p12 ++ (leBytes128 p13 ++ (leBytes128 p14 ++ (leBytes128 p15 ++
  (leBytes128 p16 ++ (leBytes128 p17 ++ (leBytes128 p18 ++ (leBytes128 p19 ++
  (leBytes128 p20 ++ (leBytes128 p22 ++ (leBytes128 p23 ++ (leBytes128 p24 ++
  (leBytes128 p25 ++ (leBytes128 p26 ++ (leBytes128 p27 ++ (leBytes128 p28 ++
  (leBytes128 p29 ++ (leBytes128 p30 ++ (leBytes128 p31 ++ (leBytes128 p32 ++
  (leBytes128 p33 ++ (leBytes64 w416 ++ (leBytes64 w400 ++ (leBytes64 p34 ++
  (leBytes64 p35 ++ (b880 ++ (leBytes64 p1 ++ (b496 ++ (b448 ++ leBytes64 w480))))))))))))))))))))))))))))))))))))))))

theorem epilogueStateBytes_length
    {p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 : BitVec 64}
    {p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128}
    {p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128}
    {w400 w408 w416 w424 w480 : BitVec 64}
    {b448 b496 b880 : List (BitVec 8)}
    (h448 : b448.length = 32) (h496 : b496.length = 376) (h880 : b880.length = 16) :
    (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b448 b496 b880).length = 928 := by
  simp [epilogueStateBytes, h448, h496, h880]

set_option maxRecDepth 2000 in
/-- Merge all 44 spatial cells of `EpilogueOut` into two contiguous slices:
`ptsTo outPtr .full (epilogueStateBytes ...)` (`928` B) and
`ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432))` (`32` B). -/
theorem epilogueOut_to_raw
    (outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (h432 : b432.length = 16) (h448 : b448.length = 32)
    (h496 : b496.length = 376) (h880 : b880.length = 16) :
    EpilogueOut outPtr p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 =
      (ptsTo outPtr .full (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
          p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
          p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
          w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432))) := by
  unfold EpilogueOut epilogueStateBytes
  have hopt :
      (ptsToU64 (outPtr + 0x3a0#64) .full p36 ∗ ptsToU64 (outPtr + 0x3a8#64) .full p35 ∗
        ptsTo (outPtr + 0x3b0#64) .full b432) =
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) := by
    rw [ptsTo_join_u64 outPtr p35 (by decide +kernel) (by omega),
        ptsTo_join_u64 outPtr p36 (by decide +kernel) (by simp [h432])]
  rw [hopt]; congr 1
  have hlast : ptsToU64 (outPtr + 0x398#64) .full w480 =
      ptsTo (outPtr + 0x398#64) .full (leBytes64 w480) := rfl
  rw [hlast,
      ptsTo_join_off outPtr (o1 := 0x378#64) (o2 := 0x398#64) (bs1 := b448) (bs2 := leBytes64 w480)
        (by rw [h448]; decide +kernel) (by simp [h448]),
      ptsTo_join_off outPtr (o1 := 0x200#64) (o2 := 0x378#64) (bs1 := b496)
        (by rw [h496]; decide +kernel) (by simp [h496, h448]),
      ptsTo_join_u64 outPtr p1 (by decide +kernel) (by simp [h496, h448]),
      ptsTo_join_off outPtr (o1 := 0x1e8#64) (o2 := 0x1f8#64) (bs1 := b880)
        (by rw [h880]; decide +kernel) (by simp [h880, h496, h448])]
  repeat first
    | rw [ptsTo_join_u64 outPtr _ (by decide +kernel) (by simp [h880, h496, h448])]
    | rw [ptsTo_join_u128 outPtr _ (by decide +kernel) (by simp [h880, h496, h448])]
  change (ptsTo outPtr .full (leBytes64 p3) ∗ ptsTo (outPtr + 8#64) .full _) = _
  have hlen8 : BitVec.ofNat 64 (leBytes64 p3).length = 8#64 := by simp
  rw [← hlen8, ← ptsTo_append (by simp [h880, h496, h448])]

theorem relocatable_unchunkedCt2SentOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent (spqrAuthApi F)) :
    Relocatable 0x38 (fun p =>
      LibsignalBinary.Proofs.Spqr.StatesDefs.UnchunkedCt2SentOwn block p .full u) :=
  (relocatable_authenticatorOwn block u.auth).seq (RelocOwn.relocatable_ptsToU64 u.epoch)
    |>.bound_left

theorem relocatable_chunkedCt2SampledOwn {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F)) :
    Relocatable 0x1c8 (fun p => ChunkedCt2SampledOwn block p .full s) :=
  (relocatable_polyEncoderOwn block s.sending_ct2).seq (relocatable_unchunkedCt2SentOwn block s.uc)
    |>.bound_left

/-- Open any `Relocatable sz P` predicate inside a separation-logic entailment into its flat
`ptsTo ptr .full bs` (`bs.length = sz`) + pointer-independent heap ownership `H`. -/
theorem wp_reloc_open {Q : SepProp} {sz : Nat} {P : BitVec 64 → SepProp}
    {ptr : BitVec 64} {rest : SepProp}
    (hrel : Relocatable sz P) (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hk : ∀ (bs : List (BitVec 8)) (H : SepProp),
      bs.length = sz →
      (∀ dst : BitVec 64, dst.toNat + sz ≤ 2 ^ 64 → (ptsTo dst .full bs ∗ H) ⊢ P dst) →
      (ptsTo ptr .full bs ∗ H ∗ rest) ⊢ Q) :
    (P ptr ∗ rest) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left rest (hrel ptr hbnd)) ?_
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun bs => sepExists_elim fun H => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜bs.length = sz ∧ ∀ dst, dst.toNat + sz ≤ 2 ^ 64 →
    (ptsTo dst .full bs ∗ H) ⊢ P dst⌝ ∗ (ptsTo ptr .full bs ∗ H ∗ rest)) ?_
  exact pure_sepConj_elim_left fun ⟨hlen, hrec⟩ => hk bs H hlen hrec

/-! ## 6. Shared V5 L2, Epilogue 174, Blk 108, Call/Tail-Call, ByteVec Drop, & Cell Helpers -/

/-- L2-raised V5 IR function for `statesRecvAtom` (with `sym 2, 5` tail calls split to `902, 905`). -/
abbrev statesRecvL2 : V4Fn :=
  ProofLib.V4.L2.raiseFn .erased
    (statesRecvPatchFn GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1) {}

private theorem statesRecvL2_blk174_step :
    statesRecvL2.blocks[174]? =
      some (ProofLib.V4.L2.raiseBlock .erased {}
        (statesRecvPatchFn GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1).blocks[174]!) ∧
    (ProofLib.V4.L2.raiseBlock .erased {}
        (statesRecvPatchFn GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1).blocks[174]!).ops =
      .pure (.allocaAddr 0 448) [] :: .load .w64 0 ::
        ((ProofLib.V4.L2.raiseBlock .erased {}
          (statesRecvPatchFn GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1).blocks[174]!).ops.drop 2) :=
  ⟨ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock .erased
      (statesRecvPatchFn GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_l1) {} 174
      (Or.inl rfl) rfl rfl,
   by decide +kernel⟩

theorem epilogue_174_elimUninit {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (args : List Val) :
    AtomSep.IPM.ElimUninit
      (wpBlockTerm arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts
          GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
        statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args) := by
  constructor
  intro addr len R h
  have ⟨hblk, hops⟩ := statesRecvL2_blk174_step
  have heq := ProofLib.V4.wpBlockTerm_eq_step arm64V4Arch .erased
    (statesRecvEnvCtx deps contracts
      GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
    statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args
  rw [heq] at h ⊢
  simp only [ProofLib.V4.wpBlockStep, hblk, arm64V4Arch.emitLeak_erased,
    AtomSep.IPM.IpmLogic.emp_sepConj] at h ⊢
  rw [hops] at h ⊢
  exact AtomSep.IPM.ElimUninit.elim_uninit addr len R h

theorem epilogue_174_elimBupd {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (args : List Val) :
    AtomSep.IPM.ElimBupd
      (wpBlockTerm arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts
          GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
        statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args) := by
  constructor
  have ⟨hblk, hops⟩ := statesRecvL2_blk174_step
  have heq := ProofLib.V4.wpBlockTerm_eq_step arm64V4Arch .erased
    (statesRecvEnvCtx deps contracts
      GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
    statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args
  rw [heq]
  simp only [ProofLib.V4.wpBlockStep, hblk, arm64V4Arch.emitLeak_erased,
    AtomSep.IPM.IpmLogic.emp_sepConj]
  rw [hops]
  exact AtomSep.IPM.ElimBupd.elim_bupd

theorem bupd_elim_blk174 {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp) (args : List Val) :
    (|==> wpBlockTerm arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts
          GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
        statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args) ⊢
      wpBlockTerm arm64V4Arch .erased
        (statesRecvEnvCtx deps contracts
          GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab) {}
        statesRecvL2 ab post tailPost (fun o _ => onExit o) 174 args :=
  (epilogue_174_elimBupd deps contracts ab post tailPost args).elim_bupd

/-- Eliminate `|==>` on the left of a `∗` against any `ElimBupd` goal. -/
theorem bupd_elim_left {A B R Q : SepProp} [hQ : AtomSep.IPM.ElimBupd Q]
    (h : A ⊢ |==> B) (hk : (B ∗ R) ⊢ Q) : (A ∗ R) ⊢ Q :=
  Entails.trans (sepConj_mono_left R h)
    (Entails.trans (AtomSep.bupd_frame_r B R)
      (Entails.trans (AtomSep.bupd_mono hk) hQ.elim_bupd))

theorem bupd_apply_left {A B R Q : SepProp} [hQ : AtomSep.IPM.ElimBupd Q]
    (h : A ⊢ |==> B) (hcont : (B ∗ R) ⊢ Q) : (A ∗ R) ⊢ Q :=
  bupd_elim_left h hcont

theorem pull_pure_mid {φ : Prop} {A B C Q : SepProp}
    (h : φ → (A ∗ B ∗ C) ⊢ Q) : (A ∗ (⌜φ⌝ ∗ B) ∗ C) ⊢ Q :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

theorem sepExists_left {α : Type} {P : α → SepProp} {R Q : SepProp}
    (h : ∀ x, (P x ∗ R) ⊢ Q) : ((∃ₛ x, P x) ∗ R) ⊢ Q := by
  rw [AtomSep.sepExists_sepConj_left]
  exact sepExists_elim h

theorem uninit_materialize_left {addr : BitVec 64} {n : Nat} {R Q : SepProp}
    [AtomSep.IPM.ElimUninit Q]
    (hk : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo addr .full bs ∗ R) ⊢ Q) :
    (ptsToUninit addr n ∗ R) ⊢ Q := by
  have hm := (AtomSep.IPM.instElimModalPtsToUninitAtomSep addr n Q).elim_modal (R := R)
  refine hm ?_
  change ((AtomSep.sepExists fun bs => ⌜bs.length = n⌝ ∗ ptsTo addr .full bs) ∗ R) ⊢ Q
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun bs => ?_
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left (hk bs)

theorem bupd_uninit_step {addr : BitVec 64} {m n : Nat} {A B : SepProp}
    (h64 : m + n ≤ 2 ^ 64)
    (hA : A ⊢ |==> ptsToUninit addr m) (hB : B ⊢ |==> ptsToUninit (addr + BitVec.ofNat 64 m) n) :
    (A ∗ B) ⊢ |==> ptsToUninit addr (m + n) :=
  Entails.trans (sepConj_mono hA hB)
    (Entails.trans (AtomSep.bupd_sepConj _ _)
      (AtomSep.bupd_mono (Entails.of_eq (RelocOwn.ptsToUninit_split2 addr m n h64).symm)))

theorem reclaim_uninit_pair (base : BitVec 64) {n1 n2 : Nat} {A B : SepProp}
    (hA : A ⊢ |==> ptsToUninit base n1) (hB : B ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 n1) n2)
    (h64 : n1 + n2 ≤ 2 ^ 64) : (A ∗ B) ⊢ |==> ptsToUninit base (n1 + n2) :=
  bupd_uninit_step h64 hA hB

private theorem base_ptsTo_bupd_uninit_len {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hlen : bs.length = n) : ptsTo addr .full bs ⊢ |==> ptsToUninit addr n := by
  subst hlen; exact ptsTo_uninit_of_full addr bs

private theorem base_ptsToU64_bupd_uninit (addr : BitVec 64) (w : BitVec 64) :
    ptsToU64 addr .full w ⊢ |==> ptsToUninit addr 8 :=
  base_ptsTo_bupd_uninit_len (bs := leBytes64 w) (by simp)

private theorem base_bupd_elim_3_left {A1 A2 A3 B1 B2 B3 R Q : SepProp}
    (h1 : A1 ⊢ |==> B1) (h2 : A2 ⊢ |==> B2) (h3 : A3 ⊢ |==> B3)
    (h : (B1 ∗ B2 ∗ B3 ∗ R) ⊢ |==> Q) : (A1 ∗ A2 ∗ A3 ∗ R) ⊢ |==> Q := by
  have h12 := Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _)
  have h123 := Entails.trans (sepConj_mono h12 h3) (AtomSep.bupd_sepConj _ _)
  refine Entails.trans (by sep_perm : _ ⊢ ((A1 ∗ A2) ∗ A3) ∗ R)
    (AtomSep.goal_bupd_trans _ _ _ (Entails.trans (sepConj_mono_left R h123)
      (AtomSep.bupd_frame_r _ _)) ?_)
  exact Entails.trans (by sep_perm) h

private theorem base_matchGprList_intro_eq {n : Nat} {xs : List (BitVec 64)}
    {f : List (BitVec 64) → SepProp} (hlen : xs.length = n) :
    ProofLib.Arm64.V4.Bridges.matchGprList n (xs.map (.int .w64)) f = f xs := by
  induction n generalizing xs f with
  | zero => cases xs with | nil => rfl | cons _ _ => simp at hlen
  | succ k ih =>
    cases xs with
    | nil => simp at hlen
    | cons x rest =>
      simp only [List.map_cons, ProofLib.Arm64.V4.Bridges.matchGprList]
      exact ih (by simpa using hlen)

private theorem base_matchGprList_elim_sep {n : Nat} {vs : List Val}
    {f : List (BitVec 64) → SepProp} {F Q : SepProp}
    (h : ∀ xs : List (BitVec 64), xs.length = n → vs = xs.map (.int .w64) → (f xs ∗ F) ⊢ Q) :
    (ProofLib.Arm64.V4.Bridges.matchGprList n vs f ∗ F) ⊢ Q := by
  induction n generalizing vs f with
  | zero =>
    cases vs with
    | nil => exact h [] rfl rfl
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
  | succ k ih =>
    cases vs with
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | cons v rest =>
      cases v with
      | int w x =>
        cases w with
        | w64 =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          exact ih fun xs hlen hvs => h (x :: xs) (by simpa using hlen) (by simp [hvs])
        | w8 | w16 | w32 =>
          dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
          exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
      | v128 _ | bool _ =>
        dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
        exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)

/-- V5 call rule for `mkV4AbiSret1` (`[sretPtr, x0] -> []`). -/
theorem wpOps_call_v5_sret1_args {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q F : SepProp} {abi : AbiSpec} {x0 sretPtr : BitVec 64}
    (hCall : envCtx.calls sym 8 (mkV4AbiSret1 abi))
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 x0, .int .w64 sretPtr])
    (hAbiPre : Q ⊢ abi.pre { x0 := x0, x8 := sretPtr })
    (hFrame : P ⊢ Q ∗ F)
    (hCont : (abi.post {} {} ∗ F) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.call sym 8 argVars :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_call_erased_rule
    (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg) (ab := ab) (onExit := onExit)
    (spec := mkV4AbiSret1 abi) (F := F) hCall ?_ ?_
  · rw [hArgs]
    dsimp only [mkV4AbiSret1, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.getD_cons_zero]
    exact Entails.trans hFrame (sepConj_mono_left F hAbiPre)
  · intro rets
    rw [hArgs]
    dsimp only [mkV4AbiSret1, mkV4SretSpec, ProofLib.Arm64.V4.Bridges.mkV4GprSpec,
      ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, List.reverse_nil, List.nil_append]
      exact hCont
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact pure_sepConj_elim_left False.elim

private theorem base_wpOps_call_v5_1_args
    {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {ccId nArgs : Nat} {argVars : List ProofLib.V4.VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q F : SepProp} {abi : AbiSpec} {xs : List (BitVec 64)}
    (hCall : envCtx.calls sym ccId (mkV4Abi1 ccId nArgs abi))
    (hArgs : ProofLib.V4.envGetList env argVars = xs.map (.int .w64))
    (hLen : xs.length = nArgs)
    (hAbiPre : Q ⊢ abi.pre (regsOfGprList xs))
    (hFrame : P ⊢ Q ∗ F)
    (hCont : ∀ rv : BitVec 64,
      (abi.post (regsOfGprList xs) { x0 := rv } ∗ F) ⊢
        ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k) :
    P ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.call sym ccId argVars :: rest) env k := by
  refine Entails.trans hFrame (Entails.trans (sepConj_mono_left F ?_)
    (ProofLib.Arm64.V4.wpOps_cons_call_erased hCall fun rets => ?_))
  · dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [hArgs, base_matchGprList_intro_eq hLen]
    exact hAbiPre
  · dsimp only [mkV4Abi1, mkV4GprSpec]
    rw [AtomSep.sepConj_comm F]
    refine base_matchGprList_elim_sep fun xs' _ hxs' => ?_
    refine base_matchGprList_elim_sep fun ys hys hrets => ?_
    match ys with
    | [rv] =>
      simp only [List.map_cons, List.map_nil] at hrets
      subst hrets
      have hxs_eq : xs' = xs := by
        rw [hArgs] at hxs'
        have hmap := congrArg (List.map ProofLib.V4.Val.as64) hxs'
        have hid : (ProofLib.V4.Val.as64 ∘ Val.int .w64) = id := funext fun _ => rfl
        simpa [List.map_map, hid] using hmap.symm
      subst hxs_eq
      exact hCont rv
    | [] | _ :: _ :: _ => simp at hys

/-- Shared V5 epilogue `blk 174 → blk 175 → Term.ret []` proof for all `States::recv` arms. -/
theorem epilogue_174_finish_ok
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : StatesRecvAbOk ab)
    (outPtr selfPtr : BitVec 64)
    (p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36 : BitVec 64)
    (p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20 : BitVec 128)
    (p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : BitVec 128)
    (w400 w408 w416 w424 w480 : BitVec 64)
    (b432 b448 b496 b880 : List (BitVec 8))
    (abLo abHi selfFrame : SepProp)
    (stIn : States spqrPolyApi (spqrAuthApi F))
    (res : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)))
    (Hpay msgFull extraPost : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (hout_bnd : outPtr.toNat + 0x3c0 ≤ 2 ^ 64)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hpa : physAvail - statesRecvPhysNeed deps contracts stIn ≤ physAfter)
    (hsa : slotsAvail - statesRecvSlotsNeed deps contracts stIn ≤ slotsAfter)
    (habLo : abLo ⊢ |==> ptsToUninit (ab 0) 432)
    (habHi : abHi ⊢ |==> ptsToUninit (ab 0 + 928#64) 3168)
    (hself : selfFrame ⊢ |==> ptsToUninit selfPtr 928)
    (hpack :
      (ptsTo outPtr .full
          (epilogueStateBytes p1 p2 p3 p4 p5 p7 p10 p12 p34 p35
            p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
            p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
            w400 w408 w416 w424 w480 b448 b496 b880) ∗
        ptsTo (outPtr + 0x3a0#64) .full (leBytes64 p36 ++ (leBytes64 p35 ++ b432)) ∗
        Hpay) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full res) :
    (ptsToUninit outPtr 0x3c0 ∗
      abLo ∗
      ptsToU64 (ab 0 + 432#64) .full w400 ∗ ptsToU64 (ab 0 + 440#64) .full w408 ∗
      ptsToU64 (ab 0 + 448#64) .full w416 ∗ ptsToU64 (ab 0 + 456#64) .full w424 ∗
      ptsTo (ab 0 + 464#64) .full b432 ∗ ptsTo (ab 0 + 480#64) .full b448 ∗
      ptsToU64 (ab 0 + 512#64) .full w480 ∗ ptsToUninit (ab 0 + 520#64) 8 ∗
      ptsTo (ab 0 + 528#64) .full b496 ∗ ptsToUninit (ab 0 + 904#64) 8 ∗
      ptsTo (ab 0 + 912#64) .full b880 ∗ abHi ∗
      (selfFrame ∗ Hpay ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost)) ⊢
    wpBlockTerm arm64V4Arch .erased
      (statesRecvEnvCtx deps contracts
        GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab)
      { tlsBase := 0#64 } statesRecvL2 ab
      (fun _ =>
        |==> (ptsToUninit (ab 0) 4096 ∗
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - statesRecvPhysNeed deps contracts stIn ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts stIn ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn (F := F) m.Block outPtr .full res ∗
            ptsToUninit selfPtr 928 ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost))
      (fun _ =>
        |==> (∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - statesRecvPhysNeed deps contracts stIn ≤ physAfter ∧
            slotsAvail - statesRecvSlotsNeed deps contracts stIn ≤ slotsAfter⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full res ∗
          ptsToUninit selfPtr 928 ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost))
      (fun o _ => onExit o) 174
      [.int .w64 p1, .v128 p31, .v128 p33, .int .w64 (outPtr + 0x108#64), .int .w64 outPtr,
       .int .w64 p35, .int .w64 p12, .int .w64 p34, .int .w64 p36, .int .w64 p3, .int .w64 p4,
       .int .w64 p7, .int .w64 p5, .int .w64 p2, .int .w64 p10, .v128 p16, .v128 p6, .v128 p8,
       .v128 p9, .v128 p11, .v128 p13, .v128 p14, .v128 p15, .v128 p23, .v128 p25, .v128 p27,
       .v128 p29, .v128 p17, .v128 p18, .v128 p19, .v128 p20, .v128 p22, .v128 p24, .v128 p26,
       .v128 p28, .v128 p30, .v128 p32] := by
  prog_alloca_split outPtr into
    [8, 8, 8, 8, 8,
     16, 8, 16, 8, 16, 8, 16, 8,
     16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
     8, 8, 8, 8, 16, 8,
     376, 16, 16, 8, 8, 8, 16]
  prog_enter
  prog_steps
  -- `memcpy(outPtr + 0x200, ab 0 + 528, 376)`
  apply base_wpOps_call_v5_1_args
    (nArgs := 3) (abi := memcpyUninitSpec .full b496)
    (xs := [outPtr + 0x200#64, ab 0 + 528#64, 376#64])
    (Q := ptsToUninit (outPtr + 0x200#64) 376 ∗ ptsTo (ab 0 + 528#64) .full b496)
  · exact ⟨.full, b496, rfl⟩
  · rfl
  · rfl
  · dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact pure_sepConj_intro_left
      ⟨hb496, add_ofNat_bound (ptr := outPtr) (n1 := 0x200) (n2 := 376) (by omega),
       hab_ab_bnd hab 528 376 (by omega)⟩ Entails.rfl
  · sep_frame; exact Entails.rfl
  · intro _rv
    dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    sep_rw [ptsTo_take_drop_eq (ab 0 + 480#64) .full b448 16 (by omega) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have _hb448_lo_len : (b448.take 16).length = 16 := by simp [hb448]
    have _hb448_hi_len : (b448.drop 16).length = 16 := by simp [hb448]
    prog_steps
    have _h448_0 :
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 (b448.take 16)))) =
        b448.take 16 := by
      rw [Val.encodeLE_decodeLE .w128 (by simp [hb448]), List.drop_zero,
        List.take_of_length_le (by simp [hb448])]
    have _h448_16 :
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 (b448.drop 16)))) =
        b448.drop 16 := by
      rw [Val.encodeLE_decodeLE .w128 (by simp [hb448]), List.drop_zero,
        List.take_of_length_le (by simp [hb448])]
    have _h880_0 :
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 b880))) = b880 := by
      rw [Val.encodeLE_decodeLE .w128 (by simp [hb880]), List.drop_zero,
        List.take_of_length_le (by omega)]
    have _h432_0 :
        Val.encodeLE .w128 (Val.decodeLE .w128 (List.take 16 (List.drop 0 b432))) = b432 := by
      rw [Val.encodeLE_decodeLE .w128 (by simp [hb432]), List.drop_zero,
        List.take_of_length_le (by omega)]
    have _h448_join :
        (ptsTo (outPtr + 0x378#64) .full (b448.take 16) ∗
         ptsTo (outPtr + 0x388#64) .full (b448.drop 16)) =
        ptsTo (outPtr + 0x378#64) .full b448 := by
      have _h := ptsTo_take_drop_eq (outPtr + 0x378#64) .full b448 16 (by omega) (by omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at _h
      exact _h.symm
    have hle64_u64 : ∀ (a : BitVec 64) (dq : Dfrac) (w : BitVec 64),
        ptsTo a dq (leBytes64 w) = ptsToU64 a dq w := fun _ _ _ => rfl
    simp only [ProofLib.V4.MemW.bytes, _h448_0, _h448_16, _h880_0, _h432_0,
      ProofLib.V4.Tactics.val_encodeLE_w64, ProofLib.V4.Tactics.val_encodeLE_w128, hle64_u64]
    sep_rw [_h448_join]
    have _hep := epilogueOut_to_raw outPtr
      p1 p2 p3 p4 p5 p7 p10 p12 p34 p35 p36
      p6 p8 p9 p11 p13 p14 p15 p16 p17 p18 p19 p20
      p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33
      w400 w408 w416 w424 w480 b432 b448 b496 b880 hb432 hb448 hb496 hb880
    dsimp only [EpilogueOut] at _hep
    sep_rw [_hep]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜_rv = outPtr + 512#64⌝ ∗ _)
      (pure_sepConj_elim_left fun _ => ?_)
    refine Entails.trans (by sep_perm : _ ⊢ (abLo ∗ abHi ∗ selfFrame ∗ _))
      (base_bupd_elim_3_left habLo habHi hself ?_)
    prog_alloca_reclaim
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
    refine pure_sepConj_intro_left ⟨hpa, hsa⟩ ?_
    sep_rw [hpack]
    sep_cancel

/-- Shared `blk 108 → blk 175 → Term.ret []` error-return proof for all `States::recv` arms. -/
theorem blk108_err_ok
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr w0 w1 w2 : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (err : Error)
    (msgFull extraPost : SepProp)
    (physAvail slotsAvail physAfter slotsAfter : Nat) (Rerr abLo abHi selfFrame : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa' : physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter)
    (habLo : abLo ⊢ |==> ptsToUninit (ab 0) 456)
    (habHi : abHi ⊢ |==> ptsToUninit (ab 0 + 464#64) 3632)
    (hself : selfFrame ⊢ |==> ptsToUninit selfPtr 928)
    (hpackErr : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
        ptsToU64 (dst + 16#64) .full w2 ∗ Rerr ⊢ SpqrErrorOwn dst .full err)) :
    (ptsToUninit outPtr 960 ∗ abLo ∗ ptsToU64 (ab 0 + 456#64) .full w1 ∗ abHi ∗
      Rerr ∗ selfFrame ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost) ⊢
    wpBlockTerm arm64V4Arch .erased
      (statesRecvEnvCtx deps contracts
        GeneratedLean.VDec.SpqrV5StatesRecvDecomp.spqrStatesRecv_ccTable ab)
      { tlsBase := 0#64 } statesRecvL2 ab
      (fun _ =>
        |==> (ptsToUninit (ab 0) 4096 ∗
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter ∧
              slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter⌝ ∗
            StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) ∗
            ptsToUninit selfPtr 928 ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost))
      (fun _ =>
        |==> (∃ₛ physAfter slotsAfter : Nat,
          ⌜physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter ∧
            slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter⌝ ∗
          StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) ∗
          ptsToUninit selfPtr 928 ∗ msgFull ∗ m.Heap physAfter slotsAfter ∗ extraPost))
      (fun o _ => onExit o) 108 [.int .w64 outPtr, .int .w64 w0, .int .w64 w2] := by
  prog_alloca_split outPtr into [8, 8, 8, 8, 928]
  prog_enter
  prog_materialize (outPtr + 32#64)
  intro tail928 htail928
  prog_steps
  have hle64_u64 : ∀ (a : BitVec 64) (dq : Dfrac) (w : BitVec 64),
      ptsTo a dq (leBytes64 w) = ptsToU64 a dq w := fun _ _ _ => rfl
  conv_lhs => simp only [ProofLib.V4.Tactics.val_encodeLE_w64, hle64_u64]
  refine Entails.trans (by sep_perm : _ ⊢ abLo ∗ abHi ∗ selfFrame ∗ _)
    (base_bupd_elim_3_left habLo habHi hself ?_)
  prog_alloca_reclaim
  refine Entails.trans ?_ (sepExists_intro _ physAfter)
  refine Entails.trans ?_ (sepExists_intro _ slotsAfter)
  refine pure_sepConj_intro_left ⟨hpa', hsa'⟩ ?_
  have herr := hpackErr (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at herr
  have hres : (ptsToU64 outPtr .full 18446744073709551615#64 ∗
      ptsToU64 (outPtr + 8#64) .full w0 ∗ ptsToU64 (outPtr + 16#64) .full w1 ∗
      ptsToU64 (outPtr + 24#64) .full w2 ∗ Rerr ∗ ptsTo (outPtr + 32#64) .full tail928) ⊢
      StatesRecvResultOwn (F := F) m.Block outPtr .full (.error (.err err)) := by
    dsimp only [StatesRecvResultOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail928)
    refine pure_sepConj_intro_left ⟨hout_bnd, htail928⟩ ?_
    sep_rw [herr]; sep_perm
  sep_rw [hres]; sep_cancel

/-- Split a 960-byte `outPtr` slice into the `epochOutOfRange` error-write layout
`[8, 1, 7, 8, 8, 928]`. -/
theorem ptsTo_split_out960_err (outPtr : BitVec 64) (outBs : List (BitVec 8))
    (hout : outBs.length = 960) :
    ptsTo outPtr .full outBs =
      (ptsTo outPtr .full (outBs.take 8) ∗
       ptsTo (outPtr + 8#64) .full ((outBs.drop 8).take 1) ∗
       ptsTo (outPtr + 9#64) .full ((outBs.drop 9).take 7) ∗
       ptsTo (outPtr + 16#64) .full ((outBs.drop 16).take 8) ∗
       ptsTo (outPtr + 24#64) .full ((outBs.drop 24).take 8) ∗
       ptsTo (outPtr + 32#64) .full (outBs.drop 32)) := by
  rw [ptsTo_take_drop_eq outPtr .full outBs 8 (by omega) (by omega)]
  rw [ptsTo_take_drop_eq (outPtr + 8#64) .full (outBs.drop 8) 1 (by simp [hout]) (by simp [hout])]
  rw [ptsTo_take_drop_eq (outPtr + 8#64 + 1#64) .full ((outBs.drop 8).drop 1) 7
    (by simp [hout]) (by simp [hout])]
  rw [ptsTo_take_drop_eq (outPtr + 8#64 + 1#64 + 7#64) .full (((outBs.drop 8).drop 1).drop 7) 8
    (by simp [hout]) (by simp [hout])]
  rw [ptsTo_take_drop_eq (outPtr + 8#64 + 1#64 + 7#64 + 8#64) .full
    ((((outBs.drop 8).drop 1).drop 7).drop 8) 8 (by simp [hout]) (by simp [hout])]
  simp only [List.drop_drop, BitVec.add_assoc, BitVec.reduceAdd]

theorem ptsTo_take8_drop_eq_u64 (p : BitVec 64) (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    ptsTo p .full (List.take 8 (List.drop off bs)) = ptsToU64 p .full (word64OfBytesLE bs off) := by
  have h1 : leBytes64 (word64OfBytesLE bs off) = List.take 8 (List.drop off bs) :=
    AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h
  rw [← h1]; rfl

theorem take_drop_prefix_only {α : Type*} (a b : List α) {k n : Nat} (hle : k + n ≤ a.length) :
    List.take n (List.drop k (a ++ b)) = List.take n (List.drop k a) := by
  rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]

theorem val_decodeLE_w128_leBytes128 (w : BitVec 128) :
    Val.decodeLE .w128 (List.take 16 (List.drop 0 (leBytes128 w))) = .v128 w := by
  rw [List.drop_zero, List.take_of_length_le (by simp)]
  simpa only [ProofLib.V4.Tactics.val_encodeLE_w128] using
    Val.decodeLE_encodeLE (w := .w128) (v := .v128 w) rfl

theorem ptsTo_full_eq_halves (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs =
      (ptsTo addr (.own AtomSep.Qp.half) bs ∗ ptsTo addr (.own AtomSep.Qp.half) bs) := by
  change ptsTo addr (.own AtomSep.Qp.full) bs = _
  rw [AtomSep.Qp.full_eq_half_add_half, AtomSep.ptsTo_split_own]

theorem ptsTo_split_at (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (n : Nat) (hn : n ≤ bs.length) (h64 : bs.length < 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) dq (bs.drop n)) :=
  ptsTo_take_drop_eq addr dq bs n hn h64

/-- Uniform `8`-byte (`ptsToU64`) and `16`-byte (`leBytes128`) cell decomposition of a byte slice
`bs` at `base + off`, parameterized by a list of widths `ws` (`w ∈ {8, 16}`). -/
@[expose] def ptsToCells (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    Nat → List Nat → SepProp
  | _, [] => emp
  | off, [8] => ptsToU64 (base + BitVec.ofNat 64 off) dq (word64OfBytesLE bs off)
  | off, [16] => ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs off))
  | off, 8 :: ws => ptsToU64 (base + BitVec.ofNat 64 off) dq (word64OfBytesLE bs off) ∗
      ptsToCells base dq bs (off + 8) ws
  | off, 16 :: ws => ptsTo (base + BitVec.ofNat 64 off) dq (leBytes128 (word128OfBytesLE bs off)) ∗
      ptsToCells base dq bs (off + 16) ws
  | _, _ :: _ => emp

private theorem base_leBytes128_word128OfBytesLE (bs : List (BitVec 8)) (off : Nat)
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = List.take 16 (List.drop off bs) :=
  AtomSep.Pure.leBytes128_word128OfBytesLE (xs := bs) (off := off) h

private theorem base_leBytes64_word64OfBytesLE (bs : List (BitVec 8)) (off : Nat)
    (h : off + 8 ≤ bs.length) :
    leBytes64 (word64OfBytesLE bs off) = List.take 8 (List.drop off bs) :=
  AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice h

/-- Split `ptsTo (base + off) dq ((bs.drop off).take ws.sum)` into `ptsToCells base dq bs off ws`. -/
theorem ptsTo_eq_ptsToCells (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ∀ (ws : List Nat) (off : Nat),
      (∀ w ∈ ws, w = 8 ∨ w = 16) →
      off + ws.sum ≤ bs.length →
      ws.sum < 2 ^ 64 →
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take ws.sum) =
        ptsToCells base dq bs off ws
  | [], off, _, _, _ => by simp [ptsToCells]
  | [w], off, hall, hle, _ => by
    rcases hall w (by simp) with rfl | rfl
    · simp only [List.sum_cons, List.sum_nil, Nat.add_zero, ptsToCells] at hle ⊢
      rw [← base_leBytes64_word64OfBytesLE bs off (by omega)]; rfl
    · simp only [List.sum_cons, List.sum_nil, Nat.add_zero, ptsToCells] at hle ⊢
      rw [base_leBytes128_word128OfBytesLE bs off (by omega)]
  | w :: w' :: ws, off, hall, hle, h64 => by
    have hw : w = 8 ∨ w = 16 := hall w (by simp)
    have hrest : ∀ x ∈ w' :: ws, x = 8 ∨ x = 16 := fun x hx => hall x (by simp [hx])
    have hsum : (w :: w' :: ws).sum = w + (w' :: ws).sum := rfl
    rw [hsum] at hle h64 ⊢
    have hsplit := ptsTo_take_drop_eq
      (base + BitVec.ofNat 64 off) dq ((bs.drop off).take (w + (w' :: ws).sum)) w
      (by simp only [List.length_take, List.length_drop]; omega)
      (by simp only [List.length_take, List.length_drop]; omega)
    rw [List.take_take, Nat.min_eq_left (by omega), List.drop_take, List.drop_drop,
      Nat.add_comm off w, show w + (w' :: ws).sum - w = (w' :: ws).sum by omega] at hsplit
    rw [hsplit]
    have haddr : base + BitVec.ofNat 64 off + BitVec.ofNat 64 w =
        base + BitVec.ofNat 64 (off + w) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [haddr, Nat.add_comm w off,
      ptsTo_eq_ptsToCells base dq bs (w' :: ws) (off + w) hrest (by omega) (by omega)]
    rcases hw with rfl | rfl
    · simp only [ptsToCells]
      rw [← base_leBytes64_word64OfBytesLE bs off (by omega)]; rfl
    · simp only [ptsToCells]
      rw [base_leBytes128_word128OfBytesLE bs off (by omega)]

/-- Whole-slice specialization of `ptsTo_eq_ptsToCells` when `ws.sum = bs.length`. -/
theorem ptsTo_split_cells_full (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (ws : List Nat) (hall : ∀ w ∈ ws, w = 8 ∨ w = 16) (hsum : ws.sum = bs.length)
    (h64 : ws.sum < 2 ^ 64) :
    ptsTo base dq bs = ptsToCells base dq bs 0 ws := by
  have h := ptsTo_eq_ptsToCells base dq bs ws 0 hall (by omega) h64
  simpa only [hsum, List.drop_zero, List.take_of_length_le (Nat.le_refl _), BitVec.add_zero] using h

/-- Open a `SpqrByteVecOwn` on the left of a `∗` with all pure bounds introduced directly. -/
theorem open_byteVec {block : BitVec 64 → Nat → SepProp} {hdrPtr : BitVec 64}
    {bs : List (BitVec 8)} {R Q : SepProp}
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsTo bufPtr .full bs ∗ ByteVecTail block cap bufPtr bs.length ∗ R) ⊢ Q) :
    (SpqrByteVecOwn block hdrPtr .full bs ∗ R) ⊢ Q := by
  refine Entails.trans (sepConj_mono_left R (spqrByteVecOwn_unpack block hdrPtr bs)) ?_
  refine sepExists_left fun cap => sepExists_left fun bufPtr => ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hbnd, hle, hcap, hnn, hbuf⟩ => ?_
  exact Entails.trans (by sep_perm) (hk cap bufPtr hbnd hle hcap hnn hbuf)

@[expose] def vecReady {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (cap : Nat) (ptr : BitVec 64) : SepProp :=
  if cap = 0 then emp else ptsToUninit ptr cap ∗ m.Block ptr cap

theorem vecReady_zero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) : vecReady m 0 ptr = emp := rfl

theorem vecReady_nz {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} (ptr : BitVec 64) (h : cap ≠ 0) :
    vecReady m cap ptr = (ptsToUninit ptr cap ∗ m.Block ptr cap) := by
  simp [vecReady, h]

theorem byteVec_bupd_ready {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hle : bs.length ≤ cap) (hcap : cap < 2 ^ 63) :
    (ptsTo ptr .full bs ∗ ByteVecTail m.Block cap ptr bs.length) ⊢ |==> vecReady m cap ptr := by
  by_cases hc : cap = 0
  · subst hc
    simpa [vecReady] using Entails.trans
      (byteVecTail_zero (block := m.Block) (bufPtr := ptr) hle) (bupd_intro emp)
  · simpa [vecReady, hc] using byteVecTail_reclaim m (bufPtr := ptr) hc hle hcap

theorem bv64_beq_zero_false_of_ne {cap : Nat} (hcap : cap < 2 ^ 63) (hne : cap ≠ 0) :
    (BitVec.ofNat 64 cap == 0#64) = false := by
  cases h : (BitVec.ofNat 64 cap == 0#64) with
  | false => rfl
  | true => exact absurd (cap_eq_zero_of_bv hcap (beq_iff_eq.mp h)) hne

theorem reclaim_ab_probe_4096 (ab : AllocaId → BitVec 64) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 4088) ⊢ |==> ptsToUninit (ab 0) 4096 := by
  prog_alloca_reclaim

theorem reclaim_16_4 (base : BitVec 64) (v0 v1 v2 v3 : BitVec 128) :
    (ptsTo base .full (leBytes128 v0) ∗ ptsTo (base + 16#64) .full (leBytes128 v1) ∗
     ptsTo (base + 32#64) .full (leBytes128 v2) ∗ ptsTo (base + 48#64) .full (leBytes128 v3)) ⊢
      |==> ptsToUninit base 64 := by
  prog_alloca_reclaim

theorem reclaim_16_4_off (base off : BitVec 64) (v0 v1 v2 v3 : BitVec 128) :
    (ptsTo (base + off) .full (leBytes128 v0) ∗ ptsTo (base + (off + 16#64)) .full (leBytes128 v1) ∗
     ptsTo (base + (off + 32#64)) .full (leBytes128 v2) ∗
     ptsTo (base + (off + 48#64)) .full (leBytes128 v3)) ⊢
      |==> ptsToUninit (base + off) 64 := by
  simpa only [BitVec.add_assoc] using reclaim_16_4 (base + off) v0 v1 v2 v3

theorem reclaim_3_u64 (base w0 w1 w2 : BitVec 64) :
    (ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗ ptsToU64 (base + 16#64) .full w2) ⊢
      |==> ptsToUninit base 24 := by
  prog_alloca_reclaim

theorem reclaim_4_u64 (base w0 w1 w2 w3 : BitVec 64) :
    (ptsToU64 base .full w0 ∗ ptsToU64 (base + 8#64) .full w1 ∗
     ptsToU64 (base + 16#64) .full w2 ∗ ptsToU64 (base + 24#64) .full w3) ⊢
      |==> ptsToUninit base 32 := by
  prog_alloca_reclaim

theorem reclaim_self_tag_bs_tail (selfPtr tag : BitVec 64) (n m : Nat) (bs tail : List (BitVec 8))
    (hbs : bs.length = n) (htail : tail.length = m) (hsum : 8 + n + m = 928) :
    (ptsToU64 selfPtr .full tag ∗ ptsTo (selfPtr + 8#64) .full bs ∗
      ptsTo (selfPtr + BitVec.ofNat 64 (8 + n)) .full tail) ⊢
      |==> ptsToUninit selfPtr 928 := by
  have h1 := base_ptsToU64_bupd_uninit selfPtr tag
  have h2 := base_ptsTo_bupd_uninit_len (addr := selfPtr + 8#64) hbs
  have h3 := base_ptsTo_bupd_uninit_len (addr := selfPtr + BitVec.ofNat 64 (8 + n)) htail
  have h12 := Entails.trans (sepConj_mono h1 h2) (AtomSep.bupd_sepConj _ _)
  have h123 := Entails.trans (sepConj_mono h12 h3) (AtomSep.bupd_sepConj _ _)
  refine Entails.trans (by sep_perm) (Entails.trans h123 (AtomSep.bupd_mono ?_))
  have ha := RelocOwn.ptsToUninit_split2 (selfPtr + 8#64) n m (by omega)
  have hb := RelocOwn.ptsToUninit_split2 selfPtr 8 (n + m) (by omega)
  have hsum2 : 8 + (n + m) = 928 := by omega
  rw [hsum2] at hb
  have hadd : selfPtr + 8#64 + BitVec.ofNat 64 n = selfPtr + BitVec.ofNat 64 (8 + n) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hadd] at ha
  exact Entails.trans (by sep_perm)
    (Entails.trans (sepConj_mono_right _ (Entails.of_eq ha.symm)) (Entails.of_eq hb.symm))

theorem reclaim_abLo_24_spills (ab : AllocaId → BitVec 64)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
     v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 : BitVec 128) :
    (ptsToU64 (ab 0) .full 0#64 ∗ ptsToUninit (ab 0 + 8#64) 40 ∗
      ptsTo (ab 0 + 48#64) .full (leBytes128 v0) ∗ ptsTo (ab 0 + 64#64) .full (leBytes128 v1) ∗
      ptsTo (ab 0 + 80#64) .full (leBytes128 v2) ∗ ptsTo (ab 0 + 96#64) .full (leBytes128 v3) ∗
      ptsTo (ab 0 + 112#64) .full (leBytes128 v4) ∗ ptsTo (ab 0 + 128#64) .full (leBytes128 v5) ∗
      ptsTo (ab 0 + 144#64) .full (leBytes128 v6) ∗ ptsTo (ab 0 + 160#64) .full (leBytes128 v7) ∗
      ptsTo (ab 0 + 176#64) .full (leBytes128 v8) ∗ ptsTo (ab 0 + 192#64) .full (leBytes128 v9) ∗
      ptsTo (ab 0 + 208#64) .full (leBytes128 v10) ∗ ptsTo (ab 0 + 224#64) .full (leBytes128 v11) ∗
      ptsTo (ab 0 + 240#64) .full (leBytes128 v12) ∗ ptsTo (ab 0 + 256#64) .full (leBytes128 v13) ∗
      ptsTo (ab 0 + 272#64) .full (leBytes128 v14) ∗ ptsTo (ab 0 + 288#64) .full (leBytes128 v15) ∗
      ptsTo (ab 0 + 304#64) .full (leBytes128 v16) ∗ ptsTo (ab 0 + 320#64) .full (leBytes128 v17) ∗
      ptsTo (ab 0 + 336#64) .full (leBytes128 v18) ∗ ptsTo (ab 0 + 352#64) .full (leBytes128 v19) ∗
      ptsTo (ab 0 + 368#64) .full (leBytes128 v20) ∗ ptsTo (ab 0 + 384#64) .full (leBytes128 v21) ∗
      ptsTo (ab 0 + 400#64) .full (leBytes128 v22) ∗ ptsTo (ab 0 + 416#64) .full (leBytes128 v23)) ⊢
      |==> ptsToUninit (ab 0) 432 := by
  prog_alloca_reclaim

/-- One-shot V5 non-tail call rule for `sym 2` (`freeBlockNoRefundSpec`). -/
theorem wpOps_call_freeBlockNoRefund
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrRecvDeps F K onExit pl ctx m}
    {contracts : SpqrChunkedRecvContracts F K onExit pl ctx m}
    {ccTable : CallConvTable Arm64Loc}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (ptr : BitVec 64) (cap physAvail slotsAvail : Nat)
    (hnn : ptr ≠ 0#64)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 1#64])
    (hFrame : P ⊢ (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap physAvail slotsAvail) ∗ Frame)
    (hCont : (m.Heap physAvail slotsAvail ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
        cfg ab (fun o _ => onExit o) rest env k) :
    P ⊢ ProofLib.V4.wpOps arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
      cfg ab (fun o _ => onExit o) (.call 2 1 argVars :: rest) env k := by
  have hCall : (statesRecvEnvCtx deps contracts ccTable ab).calls 2 1
      (mkV4AbiVoid 1 3 (freeBlockNoRefundSpec m.Heap m.Block ptr cap physAvail slotsAvail deps.deallocSN)) :=
    ⟨ptr, cap, physAvail, slotsAvail, rfl⟩
  refine Entails.trans hFrame (Entails.trans (sepConj_mono_left Frame ?_)
    (ProofLib.Arm64.V4.wpOps_cons_call_erased hCall fun rets => ?_))
  · rw [hArgs]
    dsimp only [mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      freeBlockNoRefundSpec, regsOfGprList]
    simp only [List.getD_cons_zero]
    exact pure_sepConj_intro_left ⟨trivial, hnn⟩ Entails.rfl
  · rw [AtomSep.sepConj_comm Frame, hArgs]
    dsimp only [mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, freeBlockNoRefundSpec]
      exact hCont

/-- One-shot V5 tail-call rule for `sym 902` (`freeBlockNoRefundSpec`). -/
theorem wpTerm_tailCall_freeBlockNoRefund
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrRecvDeps F K onExit pl ctx m}
    {contracts : SpqrChunkedRecvContracts F K onExit pl ctx m}
    {ccTable : CallConvTable Arm64Loc}
    {bid : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId} {env : List Val}
    {P Frame : SepProp}
    (hab : StatesRecvAbOk ab) (ptr : BitVec 64) (cap physAvail slotsAvail : Nat)
    (hnn : ptr ≠ 0#64)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 1#64])
    (hFrame : P ⊢ (ptsToUninit (ab 0) 4096 ∗
      (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap physAvail slotsAvail)) ∗ Frame)
    (hTail : (m.Heap physAvail slotsAvail ∗ Frame) ⊢ tailPost []) :
    P ⊢ ProofLib.V4.wpTerm arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
      bid jump post tailPost (.tailCall 902 1 argVars) env := by
  have hCall : (statesRecvEnvCtx deps contracts ccTable ab).calls 902 1
      (withTailAlloca ab (mkV4AbiVoid 1 3
        (freeBlockNoRefundSpec m.Heap m.Block ptr cap physAvail slotsAvail deps.deallocSN))) :=
    ⟨ptr, cap, physAvail, slotsAvail, Or.inl rfl⟩
  refine Entails.trans hFrame (Entails.trans (sepConj_mono_left Frame ?_)
    (ProofLib.Arm64.V4.wpTerm_tailCall_erased hCall fun rets => ?_))
  · rw [hArgs]
    dsimp only [withTailAlloca, mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      freeBlockNoRefundSpec, regsOfGprList]
    simp only [List.getD_cons_zero]
    refine pure_sepConj_intro_left (hab_4096_bnd hab) ?_
    exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨trivial, hnn⟩ Entails.rfl)
  · rw [AtomSep.sepConj_comm Frame, hArgs]
    dsimp only [withTailAlloca, mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, freeBlockNoRefundSpec]
      exact hTail

/-- One-shot V5 tail-call rule for `sym 902` (`freeBlockNoRefundSpec`) with `|==>` stack reclaim. -/
theorem wpTerm_tailCall_freeBlockNoRefund_bupd
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrRecvDeps F K onExit pl ctx m}
    {contracts : SpqrChunkedRecvContracts F K onExit pl ctx m}
    {ccTable : CallConvTable Arm64Loc}
    {bid : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64} {argVars : List ProofLib.V4.VarId} {env : List Val}
    {P AbPre Frame : SepProp}
    (hab : StatesRecvAbOk ab) (ptr : BitVec 64) (cap physAvail slotsAvail : Nat)
    (hnn : ptr ≠ 0#64)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 cap), .int .w64 1#64])
    (hAbRecl : AbPre ⊢ |==> ptsToUninit (ab 0) 4096)
    (hFrame : P ⊢ (AbPre ∗
      (ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap physAvail slotsAvail)) ∗ Frame)
    (hTail : (m.Heap physAvail slotsAvail ∗ Frame) ⊢ tailPost []) :
    P ⊢ ProofLib.V4.wpTerm arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
      bid jump post tailPost (.tailCall 902 1 argVars) env := by
  have hCall : (statesRecvEnvCtx deps contracts ccTable ab).calls 902 1
      (withTailAllocaBupd ab (mkV4AbiVoid 1 3
        (freeBlockNoRefundSpec m.Heap m.Block ptr cap physAvail slotsAvail deps.deallocSN))) :=
    ⟨ptr, cap, physAvail, slotsAvail, Or.inr rfl⟩
  refine Entails.trans hFrame (Entails.trans (sepConj_mono_left Frame ?_)
    (ProofLib.Arm64.V4.wpTerm_tailCall_erased hCall fun rets => ?_))
  · rw [hArgs]
    dsimp only [withTailAllocaBupd, mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      freeBlockNoRefundSpec, regsOfGprList]
    simp only [List.getD_cons_zero]
    refine pure_sepConj_intro_left (hab_4096_bnd hab) ?_
    refine Entails.trans (sepConj_mono_left _ hAbRecl)
      (Entails.trans (AtomSep.bupd_frame_r _ _) (AtomSep.bupd_mono ?_))
    exact sepConj_mono_right _ (pure_sepConj_intro_left ⟨trivial, hnn⟩ Entails.rfl)
  · rw [AtomSep.sepConj_comm Frame, hArgs]
    dsimp only [withTailAllocaBupd, mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, freeBlockNoRefundSpec]
      exact hTail

/-- One-shot V5 non-tail call rule for `sym 4` (`memcpyUninitSpec`). -/
theorem wpOps_call_memcpy
    {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl}
    {deps : SpqrRecvDeps F K onExit pl ctx m}
    {contracts : SpqrChunkedRecvContracts F K onExit pl ctx m}
    {ccTable : CallConvTable Arm64Loc}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P Frame : SepProp}
    (dq : Dfrac) (dst src : BitVec 64) (n : Nat) (srcBs : List (BitVec 8))
    (hlen : srcBs.length = n) (hdst : dst.toNat + n ≤ 2 ^ 64) (hsrc : src.toNat + n ≤ 2 ^ 64)
    (hn64 : n < 2 ^ 64 := by omega)
    (hArgs : ProofLib.V4.envGetList env argVars =
      [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)])
    (hFrame : P ⊢ (ptsToUninit dst n ∗ ptsTo src dq srcBs) ∗ Frame)
    (hCont : (ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ Frame) ⊢
      ProofLib.V4.wpOps arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
        cfg ab (fun o _ => onExit o) rest (.int .w64 dst :: env) k) :
    P ⊢ ProofLib.V4.wpOps arm64V4Arch .erased (statesRecvEnvCtx deps contracts ccTable ab)
      cfg ab (fun o _ => onExit o) (.call 4 3 argVars :: rest) env k := by
  refine base_wpOps_call_v5_1_args (nArgs := 3) (abi := memcpyUninitSpec dq srcBs)
    (xs := [dst, src, BitVec.ofNat 64 n]) (Q := ptsToUninit dst n ∗ ptsTo src dq srcBs) (F := Frame)
    ⟨dq, srcBs, rfl⟩ hArgs rfl ?_ hFrame fun rv => ?_
  · dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    have hn : (BitVec.ofNat 64 n).toNat = n := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hn]
    exact pure_sepConj_intro_left ⟨hlen, hdst, hsrc⟩ Entails.rfl
  · dsimp only [memcpyUninitSpec, regsOfGprList]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rv = dst⌝ ∗ _) (pure_sepConj_elim_left fun hrv => ?_)
    subst hrv
    exact Entails.trans (by sep_perm) hCont

/-- One-shot V5 non-tail call rule for any `dropGlueSpec` callee (`ccId = 2`, 1 arg). -/
theorem wpOps_call_dropGlue
    {envCtx : Arm64EnvCtx} {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {argVars : List ProofLib.V4.VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P Frame Own : SepProp}
    {heap : Nat → Nat → SepProp} (ptr : BitVec 64) (sz physAvail slotsAvail sn : Nat)
    (hCall : envCtx.calls sym 2 (mkV4AbiVoid 2 1 (dropGlueSpec heap ptr sz Own physAvail slotsAvail sn)))
    (hbnd : ptr.toNat + sz ≤ 2 ^ 64)
    (hArgs : ProofLib.V4.envGetList env argVars = [.int .w64 ptr])
    (hFrame : P ⊢ (Own ∗ heap physAvail slotsAvail) ∗ Frame)
    (hCont : ∀ physAfter : Nat, physAvail ≤ physAfter →
      (ptsToUninit ptr sz ∗ heap physAfter slotsAvail ∗ Frame) ⊢
        ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ ProofLib.V4.wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (.call sym 2 argVars :: rest) env k := by
  refine Entails.trans hFrame (Entails.trans (sepConj_mono_left Frame ?_)
    (ProofLib.Arm64.V4.wpOps_cons_call_erased hCall fun rets => ?_))
  · rw [hArgs]
    dsimp only [mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList,
      dropGlueSpec, regsOfGprList]
    simp only [List.getD_cons_zero]
    exact pure_sepConj_intro_left ⟨trivial, hbnd⟩ Entails.rfl
  · rw [AtomSep.sepConj_comm Frame, hArgs]
    dsimp only [mkV4AbiVoid, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    cases rets with
    | cons _ _ =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
      exact Entails.trans (by sep_perm) (pure_sepConj_elim_left False.elim)
    | nil =>
      dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList, dropGlueSpec]
      rw [AtomSep.sepExists_sepConj_left]
      refine sepExists_elim fun physAfter => ?_
      rw [sepConj_assoc]
      refine pure_sepConj_elim_left fun hpa => ?_
      exact Entails.trans (by sep_perm) (hCont physAfter hpa)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
