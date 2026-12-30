/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.CliV5SpqrInitialStateDecomp
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Spqr.InitApiInner

/-!
# Null-Guard-Free `spqr::initial_state` Entrypoint (`Cli.LinkExtSpqrPoolInit`)

Part of [LibsignalBinary](../../../README.md).

Verifies `spqrInitialStateSym` (`spqr::initial_state`) against `spqrInitialStateNoNullSpec`
(requiring only `sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64` and `ParamsOwn`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs
  affine_elim emp ptsTo ptsToU32 ptsToU64 ptsToUninit ptsTo_append leBytes64_eq_append32
  pers_dup pure_sepConj_elim_left pure_sepConj_intro_left sepConj_assoc sepConj_elim_left
  sepConj_elim_right sepConj_mono_left sepConj_mono_right sepExists_elim sepExists_intro)
open AtomSep.ABI.V2 (FnSpecAt)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open ProofLib.V4 (AllocaId SymId V4CallSpec V4Fn Val)
open ProofLib.Arm64.V4 (
  Arm64AtomHints Arm64EnvCtx Arm64Loc AtomLiveVeneersLoaded FrameChunksAbLayout
  aapcs64CallConv arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers arm64V4Arch
  atomLiveVeneersLoaded_of_relocs checkArm64Atom fnUsesTlsBase isLiveAtomOffset
)
open ProofLib.Arm64.V4.Bridges (mkV4GprSpec)
open ProofLib.Arm64.V5 (
  Arm64ExtSound Arm64ProgLinked abiCallOk_of_wpProgCall_sret_first arm64ProgLinked_add
  arm64ProgLinked_empty fnSpecAt_of_abiCallOk_gpr
)
open ProofLib.Core.V5 (MidProg progArch)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open VerifiedLibraries.RustStd (rustAllocSym rustNoAllocShimSpec rustNoAllocShimSym rdlAllocSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version ChainParams Params DEFAULT_CHAIN_PARAMS)
open LibsignalBinary.Generated.Spqr (cst8_off10Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (add_ofNat_bound ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Spqr.Defs (spqrInitialStateSym extMaxLogLevelFilterSym
  extMemcpySym vecNoneNicheWord SpqrByteVecOwn OptChainParamsPBOwn OptChainPBOwn
  VersionNegotiationPBOwn OptVersionNegotiationPBOwn ParamsOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (pqRatchetEncodeToVecSpec)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrInitInnerAtom spqrInitialStateAtom
  spqrInitInnerSpec initInnerPbVal initialStateRes)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrInitApiPlacement SpqrInitApiCodeCtx
  SpqrMaxLogOffCtx SpqrInitApiDeps dropGluePqRatchetStatePbAtom pqRatchetEncodeToVecAtom
  optAllocPhysCost optAllocSlotsCost initInnerPhysNeed initInnerSlotsNeed initInnerStackNeed
  initPqRatchetState initialStatePhysNeed initialStateSlotsNeed initialStateStackNeed
  initialStateRes_v0 initialStateRes_v1 initPqRatchetState_encode_len_lt req_le_max_of_phys_avail
  pack_cloned_byteVec ofNat64_ne_zero_of_pos)
open LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok split_uninit_zero)
open GeneratedLean.VDec.CliV5SpqrInitialStateDecomp (
  cliSpqrInitialState_cc cliSpqrInitialState_ccTable cliSpqrInitialState_hints
  cliSpqrInitialState_l1
)

/-! ## 1. `spqrInitialStateNoNullSpec` & NEON/Packing Helpers -/

/-- `AbiSpec` for `spqr::initial_state` without redundant `paramsPtr ≠ 0#64` / `sretPtr ≠ 0#64`
preconditions, matching both `Protocol.DefsSpecsWire.spqrInitialStateB2ACallSpec` and
`Spqr.StatesRecvDefs.spqrInitialStateSpec`. -/
@[expose] def spqrInitialStateNoNullSpec (F : ShaCompress) (K : MlKem)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (extraPre extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = paramsPtr ∧ rb.x8 = sretPtr ∧
      sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
      params.authKey.length < 2 ^ 61 ∧
      physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit sretPtr 0x20 ∗
    ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
    heap physAvail slotsAvail ∗
    extraPre
  post := fun _ _ =>
    ∃ₛ physAfter slotsAfter : Nat,
      ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
      ByteVecResultOwn block sretPtr .full (initialStateRes F K params) ∗
      ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
      heap physAfter slotsAfter ∗
      extraPost

private theorem cst8_off10_bytes : cst8_off10Atom.bytes = leBytes64 0x000007d0000061a8#64 := by decide

private theorem ptsToU32_pair_eq (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) = ptsToU64 addr dq (hi ++ lo) := by
  have hcat : leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
    rw [leBytes64_eq_append32]; congr 1 <;> (congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi32)
    · rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
      simp only [hi32, decide_true, Bool.true_and, ↓reduceIte]
    · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp only [hi32, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega,
        decide_true, Bool.true_and, ↓reduceIte]
  unfold ptsToU32 ptsToU64
  rw [hcat, ptsTo_append (addr := addr) (bs1 := leBytes32 lo) (bs2 := leBytes32 hi)
    (by rw [show (leBytes32 lo).length = 4 from rfl, show (leBytes32 hi).length = 4 from rfl]; decide),
    show (leBytes32 lo).length = 4 from rfl]

private theorem neon_chainParams_d8_eq (cp : ChainParams) :
    let v0 : BitVec 128 := (cp.maxOooKeys ++ cp.maxJump).zeroExtend 128
    let v1 : BitVec 128 := 0x000007d0000061a8#128
    let m1 := zipSimdLanes false 32 v0 v1 (fun a b => if (a == b) = true then 0xffffffff#128 else 0#128)
    (((v0 &&& ~~~m1).truncate 64).zeroExtend 128).truncate 64 = cp.intoPb.maxOooKeys ++ cp.intoPb.maxJump := by
  intro v0 v1 m1
  have hm32 : ∀ k : Fin 128, (0xffffffff#128 : BitVec 128).getLsbD k.val = decide (k.val < 32) := by decide
  have ha0 : (v0 >>> 0) &&& 0xffffffff#128 = cp.maxJump.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v0, BitVec.zeroExtend, BitVec.ushiftRight_zero, BitVec.getLsbD_and, hm32 ⟨i, hi⟩,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32 <;> simp [h32, BitVec.getLsbD_of_ge, show ¬(i < 32) → 32 ≤ i by omega]
  have ha1 : (v0 >>> 32) &&& 0xffffffff#128 = cp.maxOooKeys.zeroExtend 128 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [v0, BitVec.zeroExtend, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, hm32 ⟨i, hi⟩,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    by_cases h32 : i < 32 <;>
      [simp [h32, show 32 + i < 128 by omega, show ¬(32 + i < 32) by omega];
       simp [h32, cp.maxOooKeys.getLsbD_of_ge i (by omega)]]
  have hb0 : (v1 >>> 0) &&& 0xffffffff#128 = (25000#32).zeroExtend 128 := by decide
  have hb1 : (v1 >>> 32) &&& 0xffffffff#128 = (2000#32).zeroExtend 128 := by decide
  have hlane : ∀ (x y : BitVec 32), (x.zeroExtend 128 == y.zeroExtend 128) = (x == y) := fun x y => by
    by_cases h : x = y
    · subst h; simp
    · have hne : x.zeroExtend 128 ≠ y.zeroExtend 128 := fun heq => h (BitVec.eq_of_toNat_eq (by
        have h' := congrArg BitVec.toNat heq; have := x.isLt; have := y.isLt
        dsimp only [BitVec.zeroExtend] at h'; rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at h'; omega))
      simp [h, hne]
  have hfold : m1 = (if (cp.maxJump == 25000#32) then 0xffffffff#128 else 0#128) |||
      ((if (cp.maxOooKeys == 2000#32) then 0xffffffff#128 else 0#128) <<< 32) := by
    have hf : m1 = (List.range 2).foldl (fun acc idx => acc |||
        (((if (((v0 >>> (idx * 32)) &&& 0xffffffff#128) == ((v1 >>> (idx * 32)) &&& 0xffffffff#128)) = true
           then 0xffffffff#128 else 0#128) &&& 0xffffffff#128) <<< (idx * 32))) 0#128 := by
      dsimp only [m1, zipSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl
    rw [hf, show List.range 2 = [0, 1] from rfl]; dsimp only [List.foldl, Nat.zero_mul, Nat.one_mul]
    rw [BitVec.zero_or, ha0, ha1, hb0, hb1, hlane, hlane]
    cases (cp.maxJump == 25000#32) <;> cases (cp.maxOooKeys == 2000#32) <;> decide
  have hlo : ∀ (b : Bool) (k : Fin 64),
      (if b then (0xffffffff#128 : BitVec 128) else 0#128).getLsbD k.val = (b && decide (k.val < 32)) := by decide
  have hhi : ∀ (b : Bool) (k : Fin 64),
      ((if b then (0xffffffff#128 : BitVec 128) else 0#128) <<< 32).getLsbD k.val = (b && decide (32 ≤ k.val)) := by decide
  dsimp only [ChainParams.intoPb, DEFAULT_CHAIN_PARAMS]; rw [hfold]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64; have hi128 : i < 128 := by omega
  simp only [v0, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or,
    hlo (cp.maxJump == 25000#32) ⟨i, hi64⟩, hhi (cp.maxOooKeys == 2000#32) ⟨i, hi64⟩,
    hi64, hi128, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · by_cases hj : cp.maxJump = 25000#32 <;> simp [hj, h32, show ¬(32 ≤ i) by omega]
  · by_cases ho : cp.maxOooKeys = 2000#32 <;> simp [ho, h32, show 32 ≤ i by omega]

private theorem pack_init_post {F : ShaCompress} {K : MlKem}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {paramsPtr authKeyPtr sretPtr : BitVec 64} {dqParams dqKey : Dfrac}
    {params : Params} {pad resBs : List (BitVec 8)} {extraPre : SepProp} {pa sa paN saN : Nat}
    (pa' sa' : Nat)
    (hres : initialStateRes F K params = .ok resBs) (hpa' : pa - paN ≤ pa') (hsa' : sa - saN ≤ sa')
    (hsret : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hpBnd : paramsPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (hakNz : authKeyPtr ≠ 0#64) (hakLt : params.authKey.length < 2 ^ 63)
    (hakBnd : authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full 0#64 ∗ SpqrByteVecOwn block (sretPtr + 8#64) .full resBs ∗
      ptsToU64 paramsPtr dqParams authKeyPtr ∗
      ptsToU64 (paramsPtr + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
      ptsToU32 (paramsPtr + 0x10#64) dqParams params.chainParams.maxJump ∗
      ptsToU32 (paramsPtr + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
      ptsToU32 (paramsPtr + 0x18#64) dqParams params.direction.toI32 ∗
      ptsToU32 (paramsPtr + 0x1c#64) dqParams params.version.toI32 ∗
      ptsToU32 (paramsPtr + 0x20#64) dqParams params.minVersion.toI32 ∗
      ptsTo (paramsPtr + 0x24#64) dqParams pad ∗
      ptsTo authKeyPtr dqKey params.authKey ∗ heap pa' sa' ∗ extraPre) ⊢
    (∃ₛ physAfter slotsAfter : Nat, ⌜pa - paN ≤ physAfter ∧ sa - saN ≤ slotsAfter⌝ ∗
      ByteVecResultOwn block sretPtr .full (initialStateRes F K params) ∗
      ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗ heap physAfter slotsAfter ∗ extraPre) := by
  rw [hres]; dsimp only [ByteVecResultOwn]
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine pure_sepConj_intro_left ⟨hpa', hsa'⟩
    (Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsret Entails.rfl)))
  unfold ParamsOwn
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨hpBnd, hpad, hakNz, hakLt, hakBnd⟩ Entails.rfl)))
  simp only [ptsToU64, ptsToU32]; sep_cancel

private theorem pack_pq_ratchet_state_pb {F : ShaCompress} {K : MlKem}
    {block : BitVec 64 → Nat → SepProp}
    {a bufPtr : BitVec 64} {params : Params} {vnPad chainTail : List (BitVec 8)}
    (hlt63 : params.authKey.length < 2 ^ 63)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + params.authKey.length ≤ 2 ^ 64)
    (ha32_bnd : (a + 32#64).toNat + 0x160 ≤ 2 ^ 64)
    (ha56_bnd : (a + 56#64).toNat + 12 ≤ 2 ^ 64)
    (ha80_bnd : (a + 80#64).toNat + 0x50 ≤ 2 ^ 64)
    (hvnPad : vnPad.length = 4) (hchainTail : chainTail.length = 72) :
    (ptsTo (a + 32#64) .full (leBytes64 (BitVec.ofNat 64 params.authKey.length)) ∗
      ptsTo (a + 40#64) .full (leBytes64 bufPtr) ∗
      ptsTo (a + 48#64) .full (leBytes64 (BitVec.ofNat 64 params.authKey.length)) ∗
      (if params.authKey.length = 0 then emp else ptsTo bufPtr .full params.authKey ∗ block bufPtr params.authKey.length) ∗
      ptsTo (a + 56#64) .full (leBytes32 1#32) ∗
      ptsTo (a + 60#64) .full (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) ∗
      ptsTo (a + 68#64) .full (leBytes32 params.direction.toI32) ∗
      ptsTo (a + 72#64) .full (leBytes32 params.minVersion.toI32) ∗
      ptsTo (a + 76#64) .full vnPad ∗
      ptsTo (a + 80#64) .full (leBytes64 (-1#64)) ∗
      ptsTo (a + 88#64) .full chainTail ∗
      Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn block (a + 160#64) .full (initInnerPbVal F K .v1 params.direction params.authKey)) ⊢
    Spqr.ProtoPBDefs.PqRatchetStatePBOwn block (a + 32#64) .full (initPqRatchetState F K params) := by
  have hbv := pack_cloned_byteVec block (a + 32#64) bufPtr params.authKey
    (by omega) (by omega) hbuf_nz hbuf_bnd
  rw [show (a + 32#64) + 8#64 = a + 40#64 by bv_omega,
      show (a + 32#64) + 16#64 = a + 48#64 by bv_omega] at hbv
  sep_rw [hbv]
  have hcpOut : ptsTo (a + 60#64) .full (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) =
      (ptsToU32 (a + 60#64) .full params.chainParams.intoPb.maxJump ∗
       ptsToU32 (a + 64#64) .full params.chainParams.intoPb.maxOooKeys) := by
    rw [show a + 64#64 = (a + 60#64) + 4#64 by bv_omega, ptsToU32_pair_eq]; rfl
  rw [hcpOut]
  unfold Spqr.ProtoPBDefs.PqRatchetStatePBOwn initPqRatchetState OptVersionNegotiationPBOwn
    VersionNegotiationPBOwn OptChainParamsPBOwn OptChainPBOwn vecNoneNicheWord
  simp only [show (a + 32#64) + 24#64 = a + 56#64 by bv_omega,
    show (a + 32#64) + 36#64 = a + 68#64 by bv_omega,
    show (a + 32#64) + 40#64 = a + 72#64 by bv_omega,
    show (a + 32#64) + 44#64 = a + 76#64 by bv_omega,
    show (a + 32#64) + 48#64 = a + 80#64 by bv_omega,
    show (a + 32#64) + 128#64 = a + 160#64 by bv_omega,
    show (a + 56#64) + 4#64 = a + 60#64 by bv_omega,
    show (a + 56#64) + 8#64 = a + 64#64 by bv_omega,
    show (a + 80#64) + 8#64 = a + 88#64 by bv_omega]
  refine pure_sepConj_intro_left ha32_bnd ?_
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ vnPad))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, hvnPad⟩ Entails.rfl))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ha56_bnd Entails.rfl))))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ chainTail)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨ha80_bnd, hchainTail⟩ Entails.rfl)))
  simp only [ptsToU64, ptsToU32]; sep_cancel

/-! ## 2. V5 Lowering & Dead-Block Masking for `spqr::initial_state` -/

private def initStateEntrySym : SymId := 18

private def initStateDeadOffs : List Nat := [0x38, 0xcc, 0xd0]

private def initStateHints : Arm64AtomHints :=
  { cliSpqrInitialState_hints with
    callees := cliSpqrInitialState_hints.callees.filter (fun d => d.sym != 9 && d.sym != 10)
    dataRefs := cliSpqrInitialState_hints.dataRefs.filter (fun d => d.sym == 0 || d.sym == 14)
    syms := []
    blocks := cliSpqrInitialState_hints.blocks.map fun b =>
      if initStateDeadOffs.contains b.off then { b with insnsLen := 0, dead := true } else b }

private def initStateFn : V4Fn :=
  { cliSpqrInitialState_l1 with
    blocks := (cliSpqrInitialState_hints.blocks.zip cliSpqrInitialState_l1.blocks).map fun (h, b) =>
      if initStateDeadOffs.contains h.off then { params := b.params, ops := [], term := .unreachable } else b }

private theorem initState_atom_ok :
    checkArm64Atom spqrInitialStateAtom cliSpqrInitialState_ccTable initStateHints initStateFn = true := by
  decide +kernel

private theorem initState_no_tls : fnUsesTlsBase initStateFn = false := by decide +kernel

private theorem initState_live_veneers_ok {pl : LinkPlacement} (hpl : SpqrInitApiPlacement pl) :
    emp ⊢ AtomLiveVeneersLoaded spqrInitialStateAtom initStateHints pl := by
  have hall : spqrInitialStateAtom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      initStateHints.blocks.all (fun b => b.dead || !(b.off ≤ r.offset && r.offset < b.off + b.insnsLen * 4)) ||
      r.offset ∈ ([0x0f8, 0x108, 0x11c, 0x15c, 0x184, 0x190] : List Nat)) = true := by
    decide +kernel
  refine atomLiveVeneersLoaded_of_relocs (by
    intro r hr hbr hlive
    have h1 := List.all_eq_true.mp hall r hr
    have hk : (r.kind == .call26 || r.kind == .jump26) = true := by
      rcases hbr with h | h <;> simp [h]
    rw [hk] at h1
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true] at h1
    rcases h1 with hdead | hmem
    · exfalso
      rcases hlive with ⟨b, hb, hnd, hlo, hhi⟩
      have h2 := List.all_eq_true.mp hdead b hb
      rw [hnd] at h2
      have hlt : (decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true := by
        simp [hlo, hhi]
      simp [hlt] at h2
    · simp only [decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;> rw [h]
      · exact hpl.ven_is_shim
      · exact hpl.ven_is_alloc
      · exact hpl.ven_is_memcpy
      · exact hpl.ven_is_init_inner
      · exact hpl.ven_is_encode
      · exact hpl.ven_is_drop)

private def initStateProg : MidProg :=
  MidProg.empty.add initStateEntrySym
    { fn := initStateFn
      cc := 0
      abPred := FrameChunksAbLayout initStateHints.frameSize initStateHints.chunks }

private def initStateSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr extMaxLogLevelFilterSym
  | 11 => pl.symAddr rustNoAllocShimSym
  | 12 => pl.symAddr rustAllocSym
  | 13 => pl.symAddr extMemcpySym
  | 14 => pl.atomAddr cst8_off10Atom.id
  | 15 => pl.atomAddr spqrInitInnerAtom.id
  | 16 => pl.atomAddr pqRatchetEncodeToVecAtom.id
  | 17 => pl.atomAddr dropGluePqRatchetStatePbAtom.id
  | _ => pl.atomAddr spqrInitialStateAtom.id

private def initStateMaxCalleeStack (allocSN authNewSN intoPbSN encSN dropPqSN : Nat) : Nat :=
  max 16 (max allocSN (max (initInnerStackNeed allocSN authNewSN intoPbSN) (max encSN dropPqSN)))

private def initStateStackOf (allocSN authNewSN intoPbSN encSN dropPqSN : Nat) : SymId → Nat
  | 11 => 0
  | 12 => allocSN
  | 13 => 0
  | 15 => initInnerStackNeed allocSN authNewSN intoPbSN
  | 16 => encSN
  | 17 => dropPqSN
  | 18 => initialStateStackNeed allocSN authNewSN intoPbSN encSN dropPqSN
  | _ => 0

private def shimV4Spec : V4CallSpec SepProp :=
  mkV4GprSpec 3 0 0
    (fun xs => match xs with | [] => emp | _ => ⌜False⌝)
    (fun _ rs => match rs with | [] => emp | _ => ⌜False⌝)

private def allocV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => match xs with
      | [x0, x1] =>
        let req := x0.toNat
        let align := x1.toNat
        ⌜1 ≤ req ∧ req ≤ MAX_MALLOC_REQ ∧ align ≤ 16 ∧ align ≤ req ∧
          mallocPhysCost req ≤ pa ∧ mallocSlotsCost req ≤ sa⌝ ∗ m.Heap pa sa
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0, _], [ptr] =>
        let req := x0.toNat
        ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
          ptr.toNat + req ≤ USER_VA_LIMIT ∧
          ptr.toNat + req ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr req ∗ m.Block ptr req ∗
        m.Heap (pa - mallocPhysCost req) (sa - mallocSlotsCost req)
      | _, _ => ⌜False⌝)

private def memcpyV4Spec (dq : Dfrac) (srcBs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 4 3 1
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜srcBs.length = x2.toNat ∧ x0.toNat + x2.toNat ≤ 2 ^ 64 ∧ x1.toNat + x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit x0 x2.toNat ∗ ptsTo x1 dq srcBs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [x0, x1, _], [r0] => ptsTo x0 .full srcBs ∗ ptsTo x1 dq srcBs ∗ ⌜r0 = x0⌝
      | _, _ => ⌜False⌝)

private def initInnerV4Spec (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outPtr authPtr : BitVec 64) (dqKey : Dfrac)
    (d : CryptoVerification.LibsignalSpqrV1.Direction) (authKey : List (BitVec 8))
    (pa sa paN saN : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 5 5 0
    (fun xs => match xs with
      | [x0, x1, x2, x3, x4] =>
        ⌜x0 = outPtr ∧ x1.truncate 32 = Version.v1.toI32 ∧ x2.truncate 32 = d.toI32 ∧
          x3 = authPtr ∧ x4 = BitVec.ofNat 64 authKey.length ∧
          outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0xe0 ≤ 2 ^ 64 ∧
          authPtr ≠ 0#64 ∧ authKey.length < 2 ^ 62 ∧ authPtr.toNat + authKey.length ≤ 2 ^ 64 ∧
          paN ≤ pa ∧ saN ≤ sa⌝ ∗
        ptsToUninit outPtr 0xe0 ∗ ptsTo authPtr dqKey authKey ∗ m.Heap pa sa ∗ emp
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [] =>
        ∃ₛ pa' sa' : Nat, ⌜pa - paN ≤ pa' ∧ sa - saN ≤ sa'⌝ ∗
        Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn m.Block outPtr .full (initInnerPbVal F K .v1 d authKey) ∗
        ptsTo authPtr dqKey authKey ∗ m.Heap pa' sa' ∗ emp
      | _ => ⌜False⌝)

private def encodeToVecV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (outVecPtr selfPtr : BitVec 64)
    (st : CryptoVerification.LibsignalSpqrV1.PqRatchetState) (pa sa paN saN : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 6 2 0
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = outVecPtr ∧ x1 = selfPtr ∧
          outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
          selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
          (CryptoVerification.LibsignalSpqrV1.Proto.encodeState st).length < 2 ^ 62 ∧
          paN ≤ pa ∧ saN ≤ sa⌝ ∗
        ptsToUninit outVecPtr 24 ∗
        Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block selfPtr .full st ∗
        m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [] =>
        ∃ₛ pa' sa' : Nat, ⌜pa - paN ≤ pa' ∧ sa - saN ≤ sa'⌝ ∗
        SpqrByteVecOwn m.Block outVecPtr .full (CryptoVerification.LibsignalSpqrV1.Proto.encodeState st) ∗
        Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block selfPtr .full st ∗
        m.Heap pa' sa'
      | _ => ⌜False⌝)

private def dropPqV4Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64)
    (st : CryptoVerification.LibsignalSpqrV1.PqRatchetState) (pa sa : Nat) : V4CallSpec SepProp :=
  mkV4GprSpec 7 1 0
    (fun xs => match xs with
      | [x0] =>
        ⌜x0 = ptr ∧ ptr.toNat + 0x160 ≤ 2 ^ 64⌝ ∗
        Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block ptr .full st ∗
        m.Heap pa sa
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [] => ∃ₛ pa' : Nat, ⌜pa ≤ pa'⌝ ∗ ptsToUninit ptr 0x160 ∗ m.Heap pa' sa
      | _ => ⌜False⌝)

private theorem allocaInit_dup_bound (ab : AllocaId → BitVec 64) :
    ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic initStateFn.allocas ab ⊢
      ⌜(ab 0).toNat + 384 ≤ 2 ^ 64⌝ ∗
      ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic initStateFn.allocas ab := by
  rw [ProofLib.Arm64.V5.midAllocaRes_arm64_eq]
  change (⌜(ab 0).toNat + 384 ≤ 2 ^ 64⌝ ∗ _) ⊢ _
  exact pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)

private theorem initState_ab0_props {ab : AllocaId → BitVec 64}
    (hLay : FrameChunksAbLayout initStateHints.frameSize initStateHints.chunks ab)
    (hBd : (ab 0).toNat + 384 ≤ 2 ^ 64) :
    (ab 0 + 32#64).toNat % 8 = 0 ∧ (ab 0 + 32#64).toNat + 0x160 ≤ 2 ^ 64 ∧
    (ab 0 + 160#64) ≠ 0#64 ∧ (ab 0 + 160#64).toNat % 8 = 0 ∧ (ab 0 + 160#64).toNat + 0xe0 ≤ 2 ^ 64 ∧
    (ab 0 + 56#64).toNat + 12 ≤ 2 ^ 64 ∧ (ab 0 + 80#64).toNat + 0x50 ≤ 2 ^ 64 := by
  rcases hLay with ⟨sp0, hAl, rfl⟩
  have hab : ProofLib.Arm64.V4.frameChunksAb sp0 initStateHints.frameSize initStateHints.chunks 0 =
      sp0 - 480#64 := by
    change sp0 + BitVec.ofInt 64 (-480) = sp0 - 480#64
    bv_omega
  rw [hab] at hBd ⊢
  have hMod : (sp0 - 480#64).toNat % 16 = 0 := by
    have hlt := sp0.isLt
    rw [BitVec.toNat_sub]
    have h480 : (480#64 : BitVec 64).toNat = 480 := rfl
    rw [h480]; omega
  set a := sp0 - 480#64
  have h160 : (a + 160#64).toNat = a.toNat + 160 := by bv_omega
  refine ⟨by bv_omega, by bv_omega, fun h => by
    have h0 : (a + 160#64).toNat = 0 := congrArg BitVec.toNat h
    omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

private theorem val_encodeLE_w64 (x : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 x) = leBytes64 x := rfl

private theorem val_encodeLE_w32 (x : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 x) = leBytes32 x := rfl

private theorem spqr_initial_state_blk11_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp}
    (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)
    (ext : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (paramsPtr authKeyPtr sretPtr bufPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (pad : List (BitVec 8)) (extraPre : SepProp) (physAvail slotsAvail paC saC : Nat)
    (hSym14 : ext.symAddr 14 = pl.atomAddr cst8_off10Atom.id)
    (hCall15 : ext.calls 15 5
      (initInnerV4Spec F K m (ab 0 + 160#64) authKeyPtr dqKey params.direction params.authKey paC saC
        (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey)
        (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey)))
    (hCall16 : ∀ pa_ii sa_ii,
      ext.calls 16 6
        (encodeToVecV4Spec m (sretPtr + 8#64) (ab 0 + 32#64) (initPqRatchetState F K params)
          pa_ii sa_ii (deps.encPhys (initPqRatchetState F K params))
          (deps.encSlots (initPqRatchetState F K params))))
    (hCall17 : ∀ pa_enc sa_enc,
      ext.calls 17 7
        (dropPqV4Spec m (ab 0 + 32#64) (initPqRatchetState F K params) pa_enc sa_enc))
    (hver : params.version = .v1)
    (hsret_al : sretPtr.toNat % 8 = 0) (hsret_bnd : sretPtr.toNat + 0x20 ≤ 2 ^ 64)
    (hak_lt61 : params.authKey.length < 2 ^ 61) (hlt63 : params.authKey.length < 2 ^ 63)
    (hparams_bnd : paramsPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (hak_nz : authKeyPtr ≠ 0#64) (hak_bnd : authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64)
    (hab32_al : (ab 0 + 32#64).toNat % 8 = 0) (hab32_bnd : (ab 0 + 32#64).toNat + 0x160 ≤ 2 ^ 64)
    (hab160_nz : ab 0 + 160#64 ≠ 0#64) (hab160_al : (ab 0 + 160#64).toNat % 8 = 0)
    (hab160_bnd : (ab 0 + 160#64).toNat + 0xe0 ≤ 2 ^ 64)
    (hab56_bnd : (ab 0 + 56#64).toNat + 12 ≤ 2 ^ 64) (hab80_bnd : (ab 0 + 80#64).toNat + 0x50 ≤ 2 ^ 64)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + params.authKey.length ≤ 2 ^ 64)
    (hpa_cl : physAvail - optAllocPhysCost params.authKey.length ≤ paC)
    (hsa_cl : slotsAvail - optAllocSlotsCost params.authKey.length ≤ saC)
    (hphys_rem : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey +
      deps.encPhys (initPqRatchetState F K params) ≤ paC)
    (hslots_rem : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey +
      deps.encSlots (initPqRatchetState F K params) ≤ saC) :
    (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic initStateFn.allocas ab ∗
      ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded (leBytes64 0x000007d0000061a8#64) ∗
      ptsToUninit sretPtr 0x20 ∗
      ptsToU64 paramsPtr dqParams authKeyPtr ∗
      ptsToU64 (paramsPtr + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
      ptsToU32 (paramsPtr + 0x10#64) dqParams params.chainParams.maxJump ∗
      ptsToU32 (paramsPtr + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
      ptsToU32 (paramsPtr + 0x18#64) dqParams params.direction.toI32 ∗
      ptsToU32 (paramsPtr + 0x1c#64) dqParams 1#32 ∗
      ptsToU32 (paramsPtr + 0x20#64) dqParams params.minVersion.toI32 ∗
      ptsTo (paramsPtr + 0x24#64) dqParams pad ∗
      ptsTo authKeyPtr dqKey params.authKey ∗
      (if params.authKey.length = 0 then emp else ptsTo bufPtr .full params.authKey ∗ m.Block bufPtr params.authKey.length) ∗
      m.Heap paC saC ∗ extraPre) ⊢
    ProofLib.V4.wpBlockTerm
      (progArch arm64V4Arch .erased initStateProg ext { tlsBase := 0#64 } (fun o _ => onExit o))
      .erased ext { tlsBase := 0#64 } initStateFn ab
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic initStateFn.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAfter ∧
              slotsAvail - initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAfter⌝ ∗
            ByteVecResultOwn m.Block sretPtr .full (initialStateRes F K params) ∗
            ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
            m.Heap physAfter slotsAfter ∗ extraPre))
      (fun rets => |==> (ProofLib.Core.V5.midAllocaRes arm64V4Arch.logic initStateFn.allocas ab ∗
        ProofLib.Arm64.V4.Bridges.matchGprList 0 rets fun _ =>
          ∃ₛ physAfter slotsAfter : Nat,
            ⌜physAvail - initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAfter ∧
              slotsAvail - initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAfter⌝ ∗
            ByteVecResultOwn m.Block sretPtr .full (initialStateRes F K params) ∗
            ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
            m.Heap physAfter slotsAfter ∗ extraPre))
      (fun o _ => onExit o) 11
      [.int .w64 sretPtr, .int .w64 paramsPtr, .int .w64 (BitVec.ofNat 64 params.authKey.length),
       .int .w64 authKeyPtr, .int .w64 1#64, .int .w64 bufPtr] := by
  have hcp_pair : (ptsToU32 (paramsPtr + 0x10#64) dqParams params.chainParams.maxJump ∗
        ptsToU32 (paramsPtr + 0x14#64) dqParams params.chainParams.maxOooKeys) =
      ptsToU64 (paramsPtr + 0x10#64) dqParams (params.chainParams.maxOooKeys ++ params.chainParams.maxJump) := by
    rw [show paramsPtr + 0x14#64 = (paramsPtr + 0x10#64) + 4#64 by bv_omega, ptsToU32_pair_eq]
  sep_rw [Entails.of_eq hcp_pair]
  prog_alloca_split (ab 0) into [32, 8, 8, 8, 4, 8, 4, 4, 4, 8, 72, 224]
  rw [split_uninit_zero sretPtr 8#64 8 24 32]
  have hsret8_bnd : (sretPtr + 8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd
  have hsret8_al : (sretPtr + 8#64).toNat % 8 = 0 := by bv_omega
  rw [← hSym14]
  prog_steps
  -- Call 15: `spqr::init_inner`
  prog_ext_call! hCall15
  · exact ⟨rfl, rfl, by bv_omega, rfl, rfl, hab160_nz, hab160_al, hab160_bnd,
      hak_nz, by omega, hak_bnd, by omega, by omega⟩
  intro rets
  cases rets with
  | cons _ _ =>
    dsimp only [initInnerV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
    exact pure_sepConj_elim_left False.elim
  | nil =>
  dsimp only [initInnerV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pa_ii => sepExists_elim fun sa_ii => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜paC - initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey ≤ pa_ii ∧
        saC - initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey ≤ sa_ii⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hpa_ii, hsa_ii⟩ => ?_
  prog_steps
  -- Materialize `vnPad` (4B at `ab 0 + 76#64`) and `chainTail` (72B at `ab 0 + 88#64`)
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 76#64) 4 ∗ _) ?_
  refine (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 76#64) 4 _ fun vnPad hvnPad => ?_
  change (ptsTo (ab 0 + 76#64) .full vnPad ∗ _) ⊢ _
  refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit (ab 0 + 88#64) 72 ∗ _) ?_
  refine (ProofLib.Arm64.V5.instElimUninitArm64WpOpsProgCall ..).elim_uninit (ab 0 + 88#64) 72 _ fun chainTail hchainTail => ?_
  change (ptsTo (ab 0 + 88#64) .full chainTail ∗ _) ⊢ _
  simp only [val_encodeLE_w64, val_encodeLE_w32]
  rw [show BitVec.truncate 64 _ = params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump from
    (‹BitVec.truncate 64 _ = _›).trans (neon_chainParams_d8_eq params.chainParams)]
  sep_rw [pack_pq_ratchet_state_pb hlt63 hbuf_nz hbuf_bnd hab32_bnd hab56_bnd hab80_bnd hvnPad hchainTail]
  -- Call 16: `PqRatchetState::encode_to_vec`
  have henc_len := initPqRatchetState_encode_len_lt F K params hak_lt61
  have hres_v1 := initialStateRes_v1 F K params hver
  generalize hst : initPqRatchetState F K params = st at henc_len hres_v1 hCall16 hCall17 hphys_rem hslots_rem ⊢
  refine Entails.trans (by sep_perm : _ ⊢
      (ptsToUninit (sretPtr + 8#64) 24 ∗
        Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block (ab 0 + 32#64) .full st ∗
        m.Heap pa_ii sa_ii) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [sretPtr + 8#64, ab 0 + 32#64])
    (by decide) (hCall16 pa_ii sa_ii) rfl rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨rfl, rfl, hsret8_bnd, hsret8_al, hab32_bnd, hab32_al, henc_len, by omega, by omega⟩ Entails.rfl)) ?_
  dsimp only
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pa_enc => sepExists_elim fun sa_enc => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜pa_ii - deps.encPhys st ≤ pa_enc ∧
        sa_ii - deps.encSlots st ≤ sa_enc⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hpa_enc, hsa_enc⟩ => ?_
  prog_steps
  -- Call 17: `drop_glue<PqRatchetState>`
  refine Entails.trans (by sep_perm : _ ⊢
      (Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block (ab 0 + 32#64) .full st ∗
        m.Heap pa_enc sa_enc) ∗ _) ?_
  refine ProofLib.Arm64.V5.wpProgOps_call_ext_gpr0 (xs := [ab 0 + 32#64])
    (by decide) (hCall17 pa_enc sa_enc) rfl rfl
    (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hab32_bnd⟩ Entails.rfl)) ?_
  dsimp only
  simp only [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pa_dr => ?_
  refine Entails.trans (by sep_perm : _ ⊢ ⌜pa_enc ≤ pa_dr⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hpa_dr => ?_
  prog_steps
  prog_reclaim
  dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
  simp only [val_encodeLE_w64]
  sep_rw [Entails.of_eq hcp_pair.symm]
  refine Entails.trans ?_ (pack_init_post
    (paN := initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params)
    (saN := initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params)
    pa_dr sa_enc hres_v1
    (by dsimp only [initialStatePhysNeed]; rw [hver, hst]; dsimp only; omega)
    (by dsimp only [initialStateSlotsNeed]; rw [hver, hst]; dsimp only; omega)
    hsret_bnd hparams_bnd hpad hak_nz hlt63 hak_bnd)
  rw [hver]; dsimp only [Version.toI32]; simp only [ptsToU64, ptsToU32]; sep_cancel

/-! ## 3. `spqr_initial_state_noNull_sym_ok` -/

set_option maxHeartbeats 800000 in
/-- Verifies `spqrInitialStateSym` against `spqrInitialStateNoNullSpec` (`0` `sorry`). -/
theorem spqr_initial_state_noNull_sym_ok (F : ShaCompress) (K : MlKem)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (deps : SpqrInitApiDeps F onExit pl ctx m)
    (paramsPtr authKeyPtr sretPtr : BitVec 64) (dqParams dqKey : Dfrac) (params : Params)
    (extraPre : SepProp) (physAvail slotsAvail : Nat)
    (hpl : SpqrInitApiPlacement pl) (hcode : ctx ⊢ SpqrInitApiCodeCtx pl) (hlog : ctx ⊢ SpqrMaxLogOffCtx pl)
    (hmax : params.authKey.length ≤ MAX_MALLOC_REQ ∨ physAvail ≤ MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.symAddr spqrInitialStateSym) ctx
      (spqrInitialStateNoNullSpec F K m.Heap m.Block paramsPtr authKeyPtr sretPtr dqParams dqKey
        params extraPre extraPre physAvail slotsAvail
        (initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params)
        (initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params)
        (initialStateStackNeed deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN)) := by
  have hcode_ii : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl :=
    Entails.trans hcode (sepConj_elim_left _ _)
  have hcode_is : ctx ⊢ CodeAtomLoaded spqrInitialStateAtom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_cst : ctx ⊢ RODataAtomLoaded cst8_off10Atom pl :=
    Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hVen : ctx ⊢ AtomLiveVeneersLoaded spqrInitialStateAtom initStateHints pl :=
    Entails.trans (affine_elim ctx) (initState_live_veneers_ok hpl)
  let stackOf := initStateStackOf deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN
  let maxCallee := initStateMaxCalleeStack deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN
  let ext : Arm64EnvCtx :=
    { symAddr := initStateSymAddr pl
      callConvs := cliSpqrInitialState_ccTable
      calls := fun s cc sp =>
        (s = 11 ∧ cc = 3 ∧ sp = shimV4Spec) ∨
        (s = 12 ∧ cc = 1 ∧ ∃ pa sa, sp = allocV4Spec m pa sa) ∨
        (s = 13 ∧ cc = 4 ∧ sp = memcpyV4Spec dqKey params.authKey) ∨
        (s = 15 ∧ cc = 5 ∧ ∃ outPtr pa sa,
          (params.authKey.length ≤ MAX_MALLOC_REQ ∨ pa ≤ MAX_MALLOC_REQ) ∧
          sp = initInnerV4Spec F K m outPtr authKeyPtr dqKey params.direction params.authKey pa sa
            (initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey)
            (initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey)) ∨
        (s = 16 ∧ cc = 6 ∧ ∃ outVecPtr selfPtr pa sa,
          outVecPtr.toNat + 24 ≤ 2 ^ 64 ∧ outVecPtr.toNat % 8 = 0 ∧
          selfPtr.toNat + 0x160 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
          sp = encodeToVecV4Spec m outVecPtr selfPtr (initPqRatchetState F K params) pa sa
            (deps.encPhys (initPqRatchetState F K params))
            (deps.encSlots (initPqRatchetState F K params))) ∨
        (s = 17 ∧ cc = 7 ∧ ∃ ptr pa sa,
          ptr.toNat + 0x160 ≤ 2 ^ 64 ∧ ptr.toNat % 8 = 0 ∧
          sp = dropPqV4Spec m ptr (initPqRatchetState F K params) pa sa)
      callsInd := fun _ _ _ => False }
  have hExt : Arm64ExtSound onExit ctx ext stackOf .sysv := by
    intro s cId c sig sp hcall hcc hsig
    rcases hcall with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, pa, sa, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, outPtr, pa, sa, hmax_ii, rfl⟩ |
      ⟨rfl, rfl, outVecPtr, selfPtr, pa, sa, hoB, hoA, hsB, hsA, rfl⟩ |
      ⟨rfl, rfl, ptr, pa, sa, hpB, hpA, rfl⟩
    · have hlu : cliSpqrInitialState_ccTable.lookup 3 = some (aapcs64CallConv 0 0 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 0) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp [rustNoAllocShimSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [rustNoAllocShimSpec]; exact Entails.rfl)
        deps.shim_ok
    · have hlu : cliSpqrInitialState_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 1 deps.allocSN .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 1) (Nat.le_refl _)
        (fun _ => by dsimp [rdlAllocSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [rdlAllocSpec]; exact Entails.rfl)
        (deps.alloc_ok pa sa)
    · have hlu : cliSpqrInitialState_ccTable.lookup 4 = some (aapcs64CallConv 3 1 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 3) (nRets := 1) (Nat.le_refl _)
        (fun _ => by dsimp [memcpyUninitSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [memcpyUninitSpec]; exact Entails.rfl)
        (deps.memcpy_ok dqKey params.authKey)
    · have hlu : cliSpqrInitialState_ccTable.lookup 5 = some (aapcs64CallConv 5 0 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 5 0
          (initInnerStackNeed deps.allocSN deps.authNewSN deps.intoPbSN) .sysv :=
        Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 5) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp [spqrInitInnerSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [spqrInitInnerSpec]; exact Entails.rfl)
        (spqr_init_inner_atom_ok F K m deps outPtr authKeyPtr dqKey .v1 params.direction
          params.authKey emp pa sa hpl hcode_ii hmax_ii)
    · have hlu : cliSpqrInitialState_ccTable.lookup 6 = some (aapcs64CallConv 2 0 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 2 0 deps.encSN .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 2) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp [pqRatchetEncodeToVecSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [pqRatchetEncodeToVecSpec]; exact Entails.rfl)
        (deps.encode_to_vec_ok outVecPtr selfPtr .full (initPqRatchetState F K params) pa sa hoB hoA hsB hsA)
    · have hlu : cliSpqrInitialState_ccTable.lookup 7 = some (aapcs64CallConv 1 0 0 0 false) := by decide
      have hc := Option.some.inj (hcc.symm.trans hlu); subst hc
      have hs : sig = AtomSep.ABI.V2.CallSig.c 1 0 deps.dropPqSN .sysv := Option.some.inj (hsig.symm.trans rfl); subst hs
      exact fnSpecAt_of_abiCallOk_gpr (nArgs := 1) (nRets := 0) (Nat.le_refl _)
        (fun _ => by dsimp [dropGlueSpec]; exact Entails.rfl)
        (fun _ _ => by dsimp [dropGlueSpec]; exact Entails.rfl)
        (deps.drop_pq_state_ok ptr (initPqRatchetState F K params) pa sa hpB hpA)
  have hLinked : Arm64ProgLinked onExit ctx initStateProg ext stackOf .sysv := by
    refine arm64ProgLinked_add (arm64ProgLinked_empty hExt) (cc := cliSpqrInitialState_cc)
      (show cliSpqrInitialState_ccTable.lookup 0 = some cliSpqrInitialState_cc by decide) ?_
    intro envCtx hSym hInd _ hCalls
    refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit spqrInitialStateAtom pl ctx
      cliSpqrInitialState_ccTable cliSpqrInitialState_cc initStateHints initStateFn envCtx
      maxCallee (fun d => stackOf d.sym) (by decide) (fun _ h => h) initState_no_tls hcode_is hVen
      initState_atom_ok
      (fun d hd => by
        have hlist : initStateHints.callees = cliSpqrInitialState_hints.callees.drop 2 := rfl
        rw [hlist] at hd
        simp only [cliSpqrInitialState_hints, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Nat.zero_le _
        · dsimp only [stackOf, initStateStackOf, maxCallee, initStateMaxCalleeStack]
          exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        · exact Nat.zero_le _
        · dsimp only [stackOf, initStateStackOf, maxCallee, initStateMaxCalleeStack]
          exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
        · dsimp only [stackOf, initStateStackOf, maxCallee, initStateMaxCalleeStack]
          exact Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
        · dsimp only [stackOf, initStateStackOf, maxCallee, initStateMaxCalleeStack]
          exact Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
      (fun desc calleeCc sig spec hmem hLk hSig hCall => by
        have hlist : initStateHints.callees = cliSpqrInitialState_hints.callees.drop 2 := rfl
        rw [hlist] at hmem
        simp only [cliSpqrInitialState_hints, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_sym_zero]
          exact hCalls 11 3 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_sym_zero]
          exact hCalls 12 1 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩; rw [LinkPlacement.resolveTarget_sym_zero]
          exact hCalls 13 4 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
          exact hCalls 15 5 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
          exact hCalls 16 6 calleeCc sig spec hLk hSig hCall
        · refine ⟨rfl, ?_⟩; simp only [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero]
          exact hCalls 17 7 calleeCc sig spec hLk hSig hCall)
      (hDataRefs := fun desc hmem => by
        have hlist : initStateHints.dataRefs =
            [{ sym := 0, target := .sym extMaxLogLevelFilterSym false, addend := 0, symAddend := 0 },
             { sym := 14, target := .atom cst8_off10Atom.id 0, addend := 0, symAddend := 0 }] := rfl
        rw [hlist] at hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rw [hSym]; dsimp only [ext, initStateSymAddr]
          change pl.symAddr extMaxLogLevelFilterSym + 0#64 = _
          rw [BitVec.add_zero, LinkPlacement.resolveTarget_sym_zero]
        · rw [hSym]; dsimp only [ext, initStateSymAddr]
          change pl.atomAddr cst8_off10Atom.id + 0#64 = _
          simp [LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_atom_zero])
      (hIndCalls := fun _ _ _ _ _ _ hcall => by rw [hInd] at hcall; exact hcall.elim)
      (hSyms := fun desc hmem => by simp [initStateHints] at hmem)
      (hTailTop := Or.inr (Or.inr fun d hd hJmp _ => by
        have hlist : initStateHints.callees = cliSpqrInitialState_hints.callees.drop 2 := rfl
        rw [hlist] at hd
        simp only [cliSpqrInitialState_hints, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact absurd hJmp (by decide)))
  rw [hpl.sym_initial_state]
  refine abiCallOk_of_wpProgCall_sret_first (P := initStateProg) (ext := ext) (tp := 0#64)
    (stackOf := stackOf) (flavor := .sysv) (sym := initStateEntrySym) (ccId := 0)
    (cc := cliSpqrInitialState_cc) (nArgs := 1) hLinked
    (show cliSpqrInitialState_ccTable.lookup 0 = some cliSpqrInitialState_cc by decide)
    (Nat.le_refl _)
    (fun sret xs => match xs with
      | [p0] =>
        ⌜p0 = paramsPtr ∧ sret = sretPtr ∧
          sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
          params.authKey.length < 2 ^ 61 ∧
          initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAvail ∧
          initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAvail⌝ ∗
        ptsToUninit sretPtr 0x20 ∗
        ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
        m.Heap physAvail slotsAvail ∗ extraPre
      | _ => ⌜False⌝)
    (fun _ _ =>
      ∃ₛ physAfter slotsAfter : Nat,
        ⌜physAvail - initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAfter ∧
          slotsAvail - initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAfter⌝ ∗
        ByteVecResultOwn m.Block sretPtr .full (initialStateRes F K params) ∗
        ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗
        m.Heap physAfter slotsAfter ∗ extraPre)
    (fun _ => by dsimp [spqrInitialStateNoNullSpec]; exact Entails.rfl)
    (fun _ _ => by dsimp [spqrInitialStateNoNullSpec]; exact Entails.rfl) ?_
    (hSig := by rfl)
  intro sretP xs hLen
  rcases xs with _ | ⟨p0, _ | _⟩ <;> simp at hLen
  dsimp only
  have hlogPers : ctx ⊢ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) .discarded 0#64 := hlog
  have hcstPers : ctx ⊢ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded (leBytes64 0x000007d0000061a8#64) := by
    rw [← cst8_off10_bytes]
    exact Entails.trans hro_cst
      (Entails.trans (Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds (atom := cst8_off10Atom))
        (sepConj_elim_right _ _))
  have hpersBoth : ctx ⊢
      ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64) ∗
      ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded (leBytes64 0x000007d0000061a8#64) :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (AtomSep.sepConj_mono hlogPers hcstPers)
  refine Entails.trans (sepConj_mono_left _ hpersBoth) ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜p0 = paramsPtr ∧ sretP = sretPtr ∧
        sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 0x20 ≤ 2 ^ 64 ∧
        params.authKey.length < 2 ^ 61 ∧
        initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAvail ∧
        initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAvail⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hp0, hsretP, hsret_al, hsret_bnd, hak_lt61, hphys, hslots⟩ => ?_
  subst p0 sretP
  have hUnpackParams : ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ⊢
      ∃ₛ pad : List (BitVec 8),
        ⌜paramsPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
          authKeyPtr ≠ 0#64 ∧ params.authKey.length < 2 ^ 63 ∧
          authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64⌝ ∗
        ptsToU64 paramsPtr dqParams authKeyPtr ∗
        ptsToU64 (paramsPtr + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
        ptsToU32 (paramsPtr + 0x10#64) dqParams params.chainParams.maxJump ∗
        ptsToU32 (paramsPtr + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
        ptsToU32 (paramsPtr + 0x18#64) dqParams params.direction.toI32 ∗
        ptsToU32 (paramsPtr + 0x1c#64) dqParams params.version.toI32 ∗
        ptsToU32 (paramsPtr + 0x20#64) dqParams params.minVersion.toI32 ∗
        ptsTo (paramsPtr + 0x24#64) dqParams pad ∗
        ptsTo authKeyPtr dqKey params.authKey := Entails.rfl
  refine Entails.trans (by sep_perm : _ ⊢ ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗ _) ?_
  refine Entails.trans (sepConj_mono_left _ hUnpackParams) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine sepExists_elim fun pad => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜paramsPtr.toNat + 0x28 ≤ 2 ^ 64 ∧ pad.length = 4 ∧
        authKeyPtr ≠ 0#64 ∧ params.authKey.length < 2 ^ 63 ∧
        authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun ⟨hparams_bnd, hpad, hak_nz, hlt63, hak_bnd⟩ => ?_
  prog_inline; intro ab hLay
  sep_rw [allocaInit_dup_bound ab]
  refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 384 ≤ 2 ^ 64⌝ ∗ _) ?_
  refine pure_sepConj_elim_left fun hAbBd => ?_
  have ⟨hab32_al, hab32_bnd, hab160_nz, hab160_al, hab160_bnd, hab56_bnd, hab80_bnd⟩ :=
    initState_ab0_props hLay hAbBd
  -- Block 0: MAX_LOG_LEVEL_FILTER == 0 < 3 -> jump to Block 2
  prog_steps
  -- Block 2: load params.version at paramsPtr + 0x1c
  cases hver : params.version with
  | v0 =>
    rw [ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    dsimp only [Version.toI32]
    have hsretSplit : ptsToUninit sretPtr 0x20 =
        (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
         ptsToUninit (sretPtr + 16#64) 8 ∗ ptsToUninit (sretPtr + 24#64) 8) := by
      rw [split_uninit_zero sretPtr 8#64 8 24 32,
          split_uninit_zero (sretPtr + 8#64) 8#64 8 16 24,
          split_uninit_zero (sretPtr + 8#64 + 8#64) 8#64 8 8 16,
          show sretPtr + 8#64 + 8#64 = sretPtr + 16#64 by bv_omega,
          show sretPtr + 16#64 + 8#64 = sretPtr + 24#64 by bv_omega]
    rw [hsretSplit]
    prog_steps
    prog_reclaim
    dsimp only [ProofLib.Arm64.V4.Bridges.matchGprList]
    simp only [val_encodeLE_w64]
    have hpv0 := pack_cloned_byteVec m.Block (sretPtr + 8#64) 1#64 []
      (add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd) (by decide) (by decide) (by decide)
    simp only [List.length_nil, ↓reduceIte] at hpv0
    have h16 : (sretPtr + 8#64) + 8#64 = sretPtr + 16#64 := by bv_omega
    have h24 : (sretPtr + 8#64) + 16#64 = sretPtr + 24#64 := by bv_omega
    rw [h16, h24] at hpv0
    sep_rw [hpv0]
    refine Entails.trans ?_ (pack_init_post
      (paN := initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params)
      (saN := initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params)
      physAvail slotsAvail (initialStateRes_v0 F K params hver)
      (by dsimp only [initialStatePhysNeed]; rw [hver]; omega)
      (by dsimp only [initialStateSlotsNeed]; rw [hver]; omega)
      hsret_bnd hparams_bnd hpad hak_nz hlt63 hak_bnd)
    rw [hver]; dsimp only [Version.toI32]; simp only [ptsToU64, ptsToU32]; sep_cancel
  | v1 =>
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    dsimp only [initialStatePhysNeed, initialStateSlotsNeed] at hphys hslots
    rw [hver] at hphys hslots
    dsimp only [Version.toI32]
    have hlt64 : params.authKey.length < 2 ^ 64 := by omega
    have htoNat : (BitVec.ofNat 64 params.authKey.length).toNat = params.authKey.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hmsb0 : (BitVec.ofNat 64 params.authKey.length &&& 9223372036854775808#64) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero]
      by_cases h63 : i = 63
      · subst h63; simp [Nat.testBit_lt_two_pow hlt63]
      · have hfin : ∀ k : Fin 63, (9223372036854775808#64 : BitVec 64).getLsbD k.val = false := by decide
        rw [hfin ⟨i, by omega⟩, Bool.and_false]
    -- Shared continuation for Block 11 (`0x128`), parameterized by `(bufPtr, paC, saC)`.
    have hBlk11 := fun (bufPtr : BitVec 64) (paC saC : Nat)
        (hmax_ii : params.authKey.length ≤ MAX_MALLOC_REQ ∨ paC ≤ MAX_MALLOC_REQ)
        (hbuf_nz : bufPtr ≠ 0#64) (hbuf_bnd : bufPtr.toNat + params.authKey.length ≤ 2 ^ 64)
        (hpa_cl : physAvail - optAllocPhysCost params.authKey.length ≤ paC)
        (hsa_cl : slotsAvail - optAllocSlotsCost params.authKey.length ≤ saC)
        (hphys_rem : initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey +
          deps.encPhys (initPqRatchetState F K params) ≤ paC)
        (hslots_rem : initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey +
          deps.encSlots (initPqRatchetState F K params) ≤ saC) =>
      spqr_initial_state_blk11_ok F K m deps ext ab paramsPtr authKeyPtr sretPtr bufPtr
        dqParams dqKey params pad extraPre physAvail slotsAvail paC saC rfl
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ab 0 + 160#64, paC, saC, hmax_ii, rfl⟩))))
        (fun pa_ii sa_ii => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, sretPtr + 8#64, ab 0 + 32#64, pa_ii, sa_ii,
          add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd, by bv_omega, hab32_bnd, hab32_al, rfl⟩)))))
        (fun pa_enc sa_enc => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0 + 32#64, pa_enc, sa_enc,
          hab32_bnd, hab32_al, rfl⟩)))))
        hver hsret_al hsret_bnd hak_lt61 hlt63 hparams_bnd hpad hak_nz hak_bnd
        hab32_al hab32_bnd hab160_nz hab160_al hab160_bnd hab56_bnd hab80_bnd
        hbuf_nz hbuf_bnd hpa_cl hsa_cl hphys_rem hslots_rem
    -- Now step Blocks 2 -> 3 -> 7 -> {10 | 8 -> 9} -> 11
    prog_steps
    rw [hmsb0, ite_eq_left_of_eq_true _ _ (eq_true (by decide))]
    prog_steps
    by_cases hkz : params.authKey.length = 0
    · have hcond : ((BitVec.ofNat 64 params.authKey.length == 0#64) = true) = True :=
        eq_true (by rw [hkz]; rfl)
      rw [ite_eq_left_of_eq_true _ _ hcond]
      prog_enter
      prog_steps_block
      dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
      simp only [hkz, ↓reduceIte, Nat.zero_add] at hphys hslots
      refine Entails.trans ?_ (hBlk11 1#64 physAvail slotsAvail (Or.inl (by omega))
        (by decide) (by rw [hkz]; decide)
        (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
        (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
        (by omega) (by omega))
      simp only [hkz, ↓reduceIte]; sep_cancel
    · dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots
      simp only [hkz, ↓reduceIte] at hphys hslots
      have hreq_max := req_le_max_of_phys_avail (req := params.authKey.length) (by omega) hmax
      have hne0 : (BitVec.ofNat 64 params.authKey.length == 0#64) = false :=
        beq_false_of_ne (ofNat64_ne_zero_of_pos hkz hlt64)
      prog_branch_false by simpa [bne] using hne0
      prog_steps
      -- Call 11: shim
      have hCall11 : ext.calls 11 3 shimV4Spec := Or.inl ⟨rfl, rfl, rfl⟩
      prog_ext_call! hCall11
      intro rets
      cases rets with
      | cons _ _ =>
        dsimp only [shimV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
        exact pure_sepConj_elim_left False.elim
      | nil =>
      dsimp only [shimV4Spec, mkV4GprSpec, ProofLib.Arm64.V4.Bridges.matchGprList]
      prog_steps
      -- Call 12: alloc
      have hCall12 : ext.calls 12 1 (allocV4Spec m physAvail slotsAvail) :=
        Or.inr (Or.inl ⟨rfl, rfl, physAvail, slotsAvail, rfl⟩)
      prog_ext_call! hCall12 => bufPtr
      · exact ⟨by rw [htoNat]; omega, by rw [htoNat]; omega, by decide, by rw [htoNat]; change 1 ≤ _; omega,
          by rw [htoNat]; omega, by rw [htoNat]; omega⟩
      refine Entails.trans (by sep_perm : _ ⊢
          ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + (BitVec.ofNat 64 params.authKey.length).toNat ≤
              USER_VA_LIMIT ∧
            bufPtr.toNat + (BitVec.ofNat 64 params.authKey.length).toNat ≤ 2 ^ 64⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun ⟨hbuf_nz, _, _, hbuf_bnd⟩ => ?_
      prog_steps
      prog_branch_false by simp [hbuf_nz]
      prog_steps
      -- Call 13: memcpy
      have hCall13 : ext.calls 13 4 (memcpyV4Spec dqKey params.authKey) :=
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      prog_ext_call! hCall13 => rMc
      prog_steps 2
      rw [htoNat] at hbuf_bnd ⊢
      refine Entails.trans ?_ (hBlk11 bufPtr
        (physAvail - mallocPhysCost params.authKey.length)
        (slotsAvail - mallocSlotsCost params.authKey.length)
        (Or.inl hreq_max) hbuf_nz hbuf_bnd
        (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega)
        (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega)
        (by omega) (by omega))
      simp only [hkz, ↓reduceIte]; sep_cancel

end LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit
