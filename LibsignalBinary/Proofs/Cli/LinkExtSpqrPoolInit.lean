/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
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
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved
  emp ptsTo ptsToU32 ptsToU64 ptsToUninit regsOwn StackBelow Reaches ptsTo_append leBytes64_eq_append32
  sepConj_assoc sepConj_elim_left sepConj_elim_right sepConj_mono_left sepConj_mono_right
  sepExists_intro pure_sepConj_intro_left pers_dup bupd_intro)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (MlKem Version ChainParams Params DEFAULT_CHAIN_PARAMS)
open LibsignalBinary.Generated.Spqr (cst8_off10Atom)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (add_ofNat_bound bv_add_ofNat_add ptsToU64_pair_eq
  UninitSegments listNatSum ptsToUninit_eq_segments reaches_mat_uninit)
open LibsignalBinary.Proofs.Spqr.Defs (spqrInitialStateSym extMaxLogLevelFilterSym vecNoneNicheWord
  SpqrByteVecOwn OptChainParamsPBOwn OptChainPBOwn VersionNegotiationPBOwn OptVersionNegotiationPBOwn
  ParamsOwn ByteVecResultOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (spqrInitInnerAtom spqrInitialStateAtom initInnerPbVal initialStateRes)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrInitApiPlacement SpqrInitApiCodeCtx SpqrMaxLogOffCtx
  SpqrInitApiDeps optAllocPhysCost optAllocSlotsCost initInnerPhysNeed initInnerSlotsNeed
  initPqRatchetState initialStatePhysNeed initialStateSlotsNeed initialStateStackNeed
  initialStateRes_v0 initialStateRes_v1 initPqRatchetState_encode_len_lt req_le_max_of_phys_avail
  pack_cloned_byteVec sp_off_props ofNat64_ne_zero_of_pos)
open LibsignalBinary.Proofs.Spqr.InitApiInner (spqr_init_inner_atom_ok split_uninit_zero split_uninit_off
  simd_step1 simd_stepN)

attribute [local simp]
  VerifiedLibraries.RustStd.rustNoAllocShimSpec_frameX16 VerifiedLibraries.RustStd.rustNoAllocShimSpec_frameX30
  VerifiedLibraries.RustStd.rdlAllocSpec_frameX16 VerifiedLibraries.RustStd.rdlAllocSpec_frameX30
  VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX16 VerifiedLibraries.MuslRust.memcpyUninitSpec_frameX30
  Spqr.StatesRecvDefs.spqrInitInnerSpec_frameX16 Spqr.StatesRecvDefs.spqrInitInnerSpec_frameX30
  Spqr.ProtoCodecDefs.pqRatchetEncodeToVecSpec_frameX16 Spqr.ProtoCodecDefs.pqRatchetEncodeToVecSpec_frameX30
  Spqr.StatesDefs.dropGlueSpec_frameX16 Spqr.StatesDefs.dropGlueSpec_frameX30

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

private theorem zext_trunc32_1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
private theorem cst8_off10_bytes : cst8_off10Atom.bytes = leBytes64 0x000007d0000061a8#64 := by decide

private theorem ptsToU32_pair_eq (addr : BitVec 64) (dq : Dfrac) (lo hi : BitVec 32) :
    (ptsToU32 addr dq lo ∗ ptsToU32 (addr + 4#64) dq hi) = ptsToU64 addr dq (hi ++ lo) := by
  have hcat : leBytes64 (hi ++ lo) = leBytes32 lo ++ leBytes32 hi := by
    rw [leBytes64_eq_append32]; congr 1 <;> (congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi32)
    · rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]; simp only [hi32, decide_true, Bool.true_and, ↓reduceIte]
    · rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp only [hi32, show ¬(32 + i < 32) by omega, show 32 + i - 32 = i by omega, decide_true, Bool.true_and, ↓reduceIte]
  unfold ptsToU32 ptsToU64
  rw [hcat, ptsTo_append (addr := addr) (bs1 := leBytes32 lo) (bs2 := leBytes32 hi)
    (by rw [show (leBytes32 lo).length = 4 from rfl, show (leBytes32 hi).length = 4 from rfl]; decide),
    show (leBytes32 lo).length = 4 from rfl]

private theorem reaches_with_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P R : SepProp} [SepPersistent C] {post : BitVec 64 → SepProp}
    (hp : C ⊢ P) (hk : Reaches onExit pc (C ∗ P ∗ R) post) : Reaches onExit pc (C ∗ R) post :=
  Reaches.mono_pre (Entails.trans (sepConj_mono_left R (Entails.of_eq (pers_dup C)))
    (by rw [sepConj_assoc]; exact sepConj_mono_right C (sepConj_mono_left R hp))) hk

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
    by_cases h32 : i < 32 <;> [simp [h32, show 32 + i < 128 by omega, show ¬(32 + i < 32) by omega]; simp [h32, cp.maxOooKeys.getLsbD_of_ge i (by omega)]]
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
  have hlo : ∀ (b : Bool) (k : Fin 64), (if b then (0xffffffff#128 : BitVec 128) else 0#128).getLsbD k.val = (b && decide (k.val < 32)) := by decide
  have hhi : ∀ (b : Bool) (k : Fin 64), ((if b then (0xffffffff#128 : BitVec 128) else 0#128) <<< 32).getLsbD k.val = (b && decide (32 ≤ k.val)) := by decide
  dsimp only [ChainParams.intoPb, DEFAULT_CHAIN_PARAMS]; rw [hfold]
  apply BitVec.eq_of_getLsbD_eq; intro i hi64; have hi128 : i < 128 := by omega
  simp only [v0, BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_or, hlo (cp.maxJump == 25000#32) ⟨i, hi64⟩, hhi (cp.maxOooKeys == 2000#32) ⟨i, hi64⟩, hi64, hi128, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h32 : i < 32
  · by_cases hj : cp.maxJump = 25000#32 <;> simp [hj, h32, show ¬(32 ≤ i) by omega]
  · by_cases ho : cp.maxOooKeys = 2000#32 <;> simp [ho, h32, show 32 ≤ i by omega]

private theorem pack_init_post {F : ShaCompress} {K : MlKem}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {paramsPtr authKeyPtr sretPtr : BitVec 64} {dqParams dqKey : Dfrac}
    {params : Params} {pad resBs : List (BitVec 8)} {extraPre : SepProp} {pa sa paN saN : Nat} (pa' sa' : Nat)
    (hres : initialStateRes F K params = .ok resBs) (hpa' : pa - paN ≤ pa') (hsa' : sa - saN ≤ sa')
    (hsret : sretPtr.toNat + 0x20 ≤ 2 ^ 64) (hpBnd : paramsPtr.toNat + 0x28 ≤ 2 ^ 64) (hpad : pad.length = 4)
    (hakNz : authKeyPtr ≠ 0#64) (hakLt : params.authKey.length < 2 ^ 63) (hakBnd : authKeyPtr.toNat + params.authKey.length ≤ 2 ^ 64) :
    (ptsToU64 sretPtr .full 0#64 ∗ SpqrByteVecOwn block (sretPtr + 8#64) .full resBs ∗
      ptsToU64 paramsPtr dqParams authKeyPtr ∗ ptsToU64 (paramsPtr + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
      ptsToU32 (paramsPtr + 0x10#64) dqParams params.chainParams.maxJump ∗ ptsToU32 (paramsPtr + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
      ptsToU32 (paramsPtr + 0x18#64) dqParams params.direction.toI32 ∗ ptsToU32 (paramsPtr + 0x1c#64) dqParams params.version.toI32 ∗
      ptsToU32 (paramsPtr + 0x20#64) dqParams params.minVersion.toI32 ∗ ptsTo (paramsPtr + 0x24#64) dqParams pad ∗
      ptsTo authKeyPtr dqKey params.authKey ∗ heap pa' sa' ∗ extraPre) ⊢
    |==> (∃ₛ physAfter slotsAfter : Nat, ⌜pa - paN ≤ physAfter ∧ sa - saN ≤ slotsAfter⌝ ∗
      ByteVecResultOwn block sretPtr .full (initialStateRes F K params) ∗
      ParamsOwn paramsPtr authKeyPtr dqParams dqKey params ∗ heap physAfter slotsAfter ∗ extraPre) := by
  rw [hres]; dsimp only [ByteVecResultOwn]; refine Entails.trans ?_ (bupd_intro _)
  refine Entails.trans ?_ (sepExists_intro _ pa'); refine Entails.trans ?_ (sepExists_intro _ sa')
  refine pure_sepConj_intro_left ⟨hpa', hsa'⟩ (Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left hsret Entails.rfl)))
  unfold ParamsOwn
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ pad)))
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpBnd, hpad, hakNz, hakLt, hakBnd⟩ Entails.rfl)))
  simp only [ptsToU64, ptsToU32]; sep_cancel

/-! ## 2. `spqr_initial_state_noNull_sym_ok` -/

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
  have hven_s := hpl.ven_is_shim; have hven_a := hpl.ven_is_alloc; have hven_m := hpl.ven_is_memcpy
  have hven_ii := hpl.ven_is_init_inner; have hven_enc := hpl.ven_is_encode; have hven_drop := hpl.ven_is_drop
  have hcode_ii : ctx ⊢ CodeAtomLoaded spqrInitInnerAtom pl := Entails.trans hcode (sepConj_elim_left _ _)
  have hcode_is : ctx ⊢ CodeAtomLoaded spqrInitialStateAtom pl := Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hro_cst : ctx ⊢ RODataAtomLoaded cst8_off10Atom pl := Entails.trans hcode (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  rw [hpl.sym_initial_state]; apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [spqrInitialStateNoNullSpec]
  sym_open_inv as ⟨hx0, hx8, hsret_al, hsret_bnd, hak_lt61, hphys, hslots⟩; subst hx0 hx8
  sym_open_inv [ParamsOwn] as ⟨pad, hparams_bnd, hpad, hak_nz, _, hak_bnd⟩
  refine reaches_with_pers (show ctx ⊢ ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64) from hlog) ?_
  have hcode_is_log : (ctx ∗ ptsTo (pl.symAddr extMaxLogLevelFilterSym) .discarded (leBytes64 0#64)) ⊢
      CodeAtomLoaded spqrInitialStateAtom pl := Entails.trans (sepConj_elim_left _ _) hcode_is
  have hlog_bnd : (pl.symAddr extMaxLogLevelFilterSym).toNat + 8 ≤ 2 ^ 64 := by have := hpl.max_log_bound; omega
  dsimp only [initialStateStackNeed]; sym_stack_alloc 0x1e0; sym_steps
  cases hver : params.version with
  | v0 =>
    dsimp only [Version.toI32]; rw [split_uninit_zero rb.x8 16#64 16 16 32]
    sym_steps; simp only [zext_trunc32_1]; sym_stack_free; sym_ret
    dsimp only [initialStatePhysNeed, initialStateSlotsNeed]; rw [hver]; dsimp only
    rw [← ptsToU64_pair_eq rb.x8 0#64 0#64, ← ptsToU64_pair_eq (rb.x8 + 16#64) 1#64 0#64,
        show (rb.x8 + 16#64) + 8#64 = (rb.x8 + 8#64) + 16#64 by simp [BitVec.add_assoc],
        show rb.x8 + 16#64 = (rb.x8 + 8#64) + 8#64 by rw [BitVec.add_assoc]; rfl]
    have hpv0 := pack_cloned_byteVec m.Block (rb.x8 + 8#64) 1#64 [] (add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd) (by decide) (by decide) (by decide)
    simp only [List.length_nil, ↓reduceIte] at hpv0; sep_rw [hpv0]
    refine Entails.trans ?_ (pack_init_post physAvail slotsAvail (initialStateRes_v0 F K params hver)
      (by omega) (by omega) hsret_bnd (by omega) hpad hak_nz (by omega) hak_bnd)
    rw [hver]; dsimp only [Version.toI32]; simp only [ptsToU64, ptsToU32]; sep_cancel
  | v1 =>
    dsimp only [initialStatePhysNeed, initialStateSlotsNeed] at hphys hslots; rw [hver] at hphys hslots; dsimp only [Version.toI32]
    have hlt63 : params.authKey.length < 2 ^ 63 := by omega
    have hlt64 : params.authKey.length < 2 ^ 64 := by omega
    have htoNat : (BitVec.ofNat 64 params.authKey.length).toNat = params.authKey.length := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    let spF := rb.sp - 480#64; let sn := initialStateStackNeed deps.allocSN deps.authNewSN deps.intoPbSN deps.encSN deps.dropPqSN
    let savedFrame : SepProp := ptsTo (spF + 384#64) .full (leBytes64 (rb.simd.v8.truncate 64)) ∗ ptsToUninit (spF + 392#64) 8 ∗
      ptsTo (spF + 400#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗ ptsTo (spF + 392#64 + 24#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x25) ∗
      ptsTo (spF + 392#64 + 24#64 + 16#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
      ptsTo (spF + 392#64 + 24#64 + 16#64 + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
      ptsTo (spF + 392#64 + 24#64 + 16#64 + 16#64 + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19) ∗ StackBelow spF (sn - 480)
    have h128 : ∀ (rbM : MachineRegs) (bufPtr : BitVec 64) (paC saC : Nat),
        (params.authKey.length ≤ MAX_MALLOC_REQ ∨ paC ≤ MAX_MALLOC_REQ) → bufPtr ≠ 0#64 → bufPtr.toNat + params.authKey.length ≤ 2 ^ 64 →
        physAvail - optAllocPhysCost params.authKey.length ≤ paC → slotsAvail - optAllocSlotsCost params.authKey.length ≤ saC →
        initInnerPhysNeed F deps.authNewPhys deps.intoPbPhys .v1 params.direction params.authKey + deps.encPhys (initPqRatchetState F K params) ≤ paC →
        initInnerSlotsNeed F deps.authNewSlots deps.intoPbSlots .v1 params.direction params.authKey + deps.encSlots (initPqRatchetState F K params) ≤ saC →
        CalleeSavedPreserved
          { rb with sp := spF, x19 := rb.x8, x20 := rb.x0, x21 := BitVec.ofNat 64 params.authKey.length,
                    x22 := authKeyPtr, x23 := bufPtr, x24 := rbM.x24, x25 := 1#64, x28 := rbM.x28, x29 := rbM.x29 } rbM →
        Reaches onExit (pl.atomAddr spqrInitialStateAtom.id + 0x128#64)
          (ctx ∗ regsOwn rbM ∗ ptsToUninit spF 32 ∗ ptsToUninit (spF + 0x20#64) 128 ∗ ptsToUninit (spF + 0xa0#64) 0xe0 ∗
            savedFrame ∗ ptsToUninit rb.x8 0x20 ∗ ptsToU64 rb.x0 dqParams authKeyPtr ∗
            ptsToU64 (rb.x0 + 8#64) dqParams (BitVec.ofNat 64 params.authKey.length) ∗
            ptsToU32 (rb.x0 + 0x10#64) dqParams params.chainParams.maxJump ∗ ptsToU32 (rb.x0 + 0x14#64) dqParams params.chainParams.maxOooKeys ∗
            ptsToU32 (rb.x0 + 0x18#64) dqParams params.direction.toI32 ∗ ptsToU32 (rb.x0 + 0x1c#64) dqParams params.version.toI32 ∗
            ptsToU32 (rb.x0 + 0x20#64) dqParams params.minVersion.toI32 ∗ ptsTo (rb.x0 + 0x24#64) dqParams pad ∗
            ptsTo authKeyPtr dqKey params.authKey ∗
            (if params.authKey.length = 0 then emp else ptsTo bufPtr .full params.authKey ∗ m.Block bufPtr params.authKey.length) ∗
            m.Heap paC saC ∗ extraPre)
          (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp sn ∗
            (∃ₛ physAfter slotsAfter : Nat,
              ⌜physAvail - initialStatePhysNeed F K deps.authNewPhys deps.intoPbPhys deps.encPhys params ≤ physAfter ∧
                slotsAvail - initialStateSlotsNeed F K deps.authNewSlots deps.intoPbSlots deps.encSlots params ≤ slotsAfter⌝ ∗
              ByteVecResultOwn m.Block rb.x8 .full (initialStateRes F K params) ∗
              ParamsOwn rb.x0 authKeyPtr dqParams dqKey params ∗ m.Heap physAfter slotsAfter ∗ extraPre)) := by
      intro rbM bufPtr paC saC hmax_ii hbuf_nz hbuf_bnd hpa_cl hsa_cl hphys_rem hslots_rem hcsM
      dsimp only [savedFrame, sn, spF, initialStateStackNeed] at *
      have hrbM : rbM =
          { rbM with sp := rb.sp - 480#64, x19 := rb.x8, x20 := rb.x0,
                     x21 := BitVec.ofNat 64 params.authKey.length, x22 := authKeyPtr, x23 := bufPtr, x25 := 1#64 } := by
        have := hcsM.sp_eq; have := hcsM.x19_eq; have := hcsM.x20_eq; have := hcsM.x21_eq
        have := hcsM.x22_eq; have := hcsM.x23_eq; have := hcsM.x25_eq; cases rbM; simp_all
      conv in regsOwn _ => rw [hrbM]
      refine reaches_with_pers (Entails.trans hro_cst (Spqr.ChainDefs.roDataAtomLoaded_ptsTo_bounds (atom := cst8_off10Atom))) ?_
      sym_open_inv as ⟨_, hcst_bnd48⟩; have hro_bnd : (pl.atomAddr cst8_off10Atom.id).toNat + 8 ≤ 2 ^ 64 := by omega
      rw [cst8_off10_bytes]
      have hcode_is_cst : (ctx ∗ ptsTo (pl.atomAddr cst8_off10Atom.id) .discarded (leBytes64 0x000007d0000061a8#64)) ⊢
          CodeAtomLoaded spqrInitialStateAtom pl := Entails.trans (sepConj_elim_left _ _) hcode_is
      have hcp_pair : (ptsToU32 (rb.x0 + 0x10#64) dqParams params.chainParams.maxJump ∗ ptsToU32 (rb.x0 + 0x14#64) dqParams params.chainParams.maxOooKeys) =
          ptsToU64 (rb.x0 + 0x10#64) dqParams (params.chainParams.maxOooKeys ++ params.chainParams.maxJump) := by
        rw [show rb.x0 + 0x14#64 = (rb.x0 + 0x10#64) + 4#64 by rw [BitVec.add_assoc]; rfl, ptsToU32_pair_eq]
      sep_rw [Entails.of_eq hcp_pair]
      obtain ⟨_, hsp20_al, hsp20_bnd⟩ := sp_off_props rb.sp 0x1e0 0x20 0x160 hsp hsp_bound (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨hspa0_nz, hspa0_al, hspa0_bnd⟩ := sp_off_props rb.sp 0x1e0 0xa0 0xe0 hsp hsp_bound (by decide) (by decide) (by decide) (by decide) (by decide)
      have hsret8_bnd : (rb.x8 + 8#64).toNat + 24 ≤ 2 ^ 64 := add_ofNat_bound (n1 := 8) (n2 := 24) hsret_bnd
      have hsret8_al : (rb.x8 + 8#64).toNat % 8 = 0 := by rw [BitVec.toNat_add]; change (rb.x8.toNat + 8) % 18446744073709551616 % 8 = 0; omega
      sym_steps; simp only [zext_trunc32_1]
      sym_call (spqr_init_inner_atom_ok F K m deps ((rb.sp - 480#64) + 0xa0#64) authKeyPtr dqKey .v1 params.direction params.authKey emp paC saC hpl hcode_ii hmax_ii)
      have hd8_ii : _ = _ := CalleeSavedPreserved.d8_eq (by assumption); sym_open_inv as ⟨pa_ii, sa_ii, hpa_ii, hsa_ii⟩
      conv in ptsToUninit ((rb.sp - 480#64) + 0x20#64) 128 =>
        rw [show (128 : Nat) = listNatSum [16, 8, 4, 8, 8, 4, 8, 72] from rfl, ptsToUninit_eq_segments _ _ (by decide)]
      simp only [UninitSegments, bv_add_ofNat_add]
      refine reaches_mat_uninit ((rb.sp - 480#64) + 0x4c#64) 4 (by sep_frame; exact Entails.rfl) fun vnPad hvnPad => ?_
      refine reaches_mat_uninit ((rb.sp - 480#64) + 0x58#64) 72 (by sep_frame; exact Entails.rfl) fun chainTail hchainTail => ?_
      sym_steps; rw [hd8_ii]; dsimp only; rw [neon_chainParams_d8_eq params.chainParams]
      have hpack_pq :
          (ptsTo ((rb.sp - 480#64) + 0x20#64) .full (leBytes64 (BitVec.ofNat 64 params.authKey.length) ++ leBytes64 bufPtr) ∗
            ptsTo ((rb.sp - 480#64) + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 params.authKey.length)) ∗
            (if params.authKey.length = 0 then emp else ptsTo bufPtr .full params.authKey ∗ m.Block bufPtr params.authKey.length) ∗
            ptsTo ((rb.sp - 480#64) + 0x38#64) .full (leBytes32 (BitVec.truncate 32 1#64)) ∗
            ptsTo ((rb.sp - 480#64) + 0x3c#64) .full (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) ∗
            ptsTo ((rb.sp - 480#64) + 0x44#64) .full (leBytes32 params.direction.toI32 ++ leBytes32 params.minVersion.toI32) ∗
            ptsTo ((rb.sp - 480#64) + 0x4c#64) .full vnPad ∗ ptsTo ((rb.sp - 480#64) + 0x50#64) .full (leBytes64 (-1#64)) ∗
            ptsTo ((rb.sp - 480#64) + 0x58#64) .full chainTail ∗
            Spqr.ProtoPBDefs.OptPqRatchetInnerPBOwn m.Block ((rb.sp - 480#64) + 0xa0#64) .full (initInnerPbVal F K .v1 params.direction params.authKey)) ⊢
          Spqr.ProtoPBDefs.PqRatchetStatePBOwn m.Block ((rb.sp - 480#64) + 0x20#64) .full (initPqRatchetState F K params) := by
        rw [← ptsToU64_pair_eq ((rb.sp - 480#64) + 0x20#64) (BitVec.ofNat 64 params.authKey.length) bufPtr,
            show (rb.sp - 480#64) + 0x30#64 = ((rb.sp - 480#64) + 0x20#64) + 16#64 by rw [BitVec.add_assoc]; rfl]
        sep_rw [pack_cloned_byteVec m.Block ((rb.sp - 480#64) + 0x20#64) bufPtr params.authKey (by omega) (by omega) hbuf_nz hbuf_bnd]
        rw [show ptsTo ((rb.sp - 480#64) + 0x3c#64) .full (leBytes64 (params.chainParams.intoPb.maxOooKeys ++ params.chainParams.intoPb.maxJump)) =
              (ptsToU32 ((rb.sp - 480#64) + 0x3c#64) .full params.chainParams.intoPb.maxJump ∗ ptsToU32 ((rb.sp - 480#64) + 0x40#64) .full params.chainParams.intoPb.maxOooKeys) by
              rw [show (rb.sp - 480#64) + 0x40#64 = ((rb.sp - 480#64) + 0x3c#64) + 4#64 by rw [BitVec.add_assoc]; rfl, ptsToU32_pair_eq]; rfl,
            show ptsTo ((rb.sp - 480#64) + 0x44#64) .full (leBytes32 params.direction.toI32 ++ leBytes32 params.minVersion.toI32) =
              (ptsToU32 ((rb.sp - 480#64) + 0x44#64) .full params.direction.toI32 ∗ ptsToU32 ((rb.sp - 480#64) + 0x48#64) .full params.minVersion.toI32) by
              unfold ptsToU32; rw [ptsTo_append (by rw [show (leBytes32 params.direction.toI32).length = 4 from rfl, show (leBytes32 params.minVersion.toI32).length = 4 from rfl]; decide),
                show (leBytes32 params.direction.toI32).length = 4 from rfl, BitVec.add_assoc]; rfl]
        unfold Spqr.ProtoPBDefs.PqRatchetStatePBOwn initPqRatchetState OptVersionNegotiationPBOwn VersionNegotiationPBOwn OptChainParamsPBOwn OptChainPBOwn vecNoneNicheWord
        have hcp_bnd := (sp_off_props rb.sp 0x1e0 0x38 12 hsp hsp_bound (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
        have hch_bnd := (sp_off_props rb.sp 0x1e0 0x50 0x50 hsp hsp_bound (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
        simp only [BitVec.add_assoc]; refine pure_sepConj_intro_left hsp20_bnd ?_
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ vnPad))
        refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨by omega, hvnPad⟩ Entails.rfl))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left hcp_bnd Entails.rfl))))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ chainTail)))
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hch_bnd, hchainTail⟩ Entails.rfl)))
        simp only [ptsToU64, ptsToU32]; sep_cancel
      sep_rw [hpack_pq]; rw [split_uninit_zero rb.x8 8#64 8 24 32]
      have henc_len := initPqRatchetState_encode_len_lt F K params hak_lt61
      sym_call (deps.encode_to_vec_ok (rb.x8 + 8#64) ((rb.sp - 480#64) + 0x20#64) .full (initPqRatchetState F K params) pa_ii sa_ii hsret8_bnd hsret8_al hsp20_bnd hsp20_al)
      sym_open_inv as ⟨pa_enc, sa_enc, hpa_enc, hsa_enc⟩; sym_steps
      sym_call (deps.drop_pq_state_ok ((rb.sp - 480#64) + 0x20#64) (initPqRatchetState F K params) pa_enc sa_enc hsp20_bnd hsp20_al)
      sym_open_inv as ⟨pa_dr, hpa_dr⟩; sym_steps; sym_stack_free; sym_ret
      rw [← hcp_pair]; dsimp only [initialStatePhysNeed, initialStateSlotsNeed]; rw [hver]; dsimp only
      refine Entails.trans ?_ (pack_init_post pa_dr sa_enc (initialStateRes_v1 F K params hver) (by omega) (by omega) hsret_bnd hparams_bnd hpad hak_nz (by omega) hak_bnd)
      rw [hver]; simp only [ptsToU64, ptsToU32]; sep_cancel
    rw [split_uninit_zero (rb.sp - 480#64) 0x20#64 32 352 384, split_uninit_off (rb.sp - 480#64) 0x20#64 0xa0#64 128 224 352]
    sym_steps; sym_branch htbz63
    · sym_steps; simp only [zext_trunc32_1]
      by_cases hkz : params.authKey.length = 0
      · have hbv0 : BitVec.ofNat 64 params.authKey.length = 0#64 := by rw [hkz]
        rw [hbv0]; sym_steps to 0x128; simp only [zext_trunc32_1, ← hbv0]
        dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots; simp only [hkz, ↓reduceIte, Nat.zero_add] at hphys hslots
        sym_bind_regs rbCur
        refine Reaches.mono_pre ?_ (h128 rbCur 1#64 physAvail slotsAvail (Or.inl (by omega)) (by decide) (by rw [hkz]; decide)
          (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega) (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega) (by omega) (by omega) {})
        dsimp only [savedFrame, sn, spF, Version.toI32, initialStateStackNeed]; rw [hver]; simp only [hkz, ↓reduceIte]; sep_cancel
      · dsimp only [optAllocPhysCost, optAllocSlotsCost] at hphys hslots; simp only [hkz, ↓reduceIte] at hphys hslots
        have hreq_max := req_le_max_of_phys_avail (req := params.authKey.length) (by omega) hmax
        sym_branch hcbz
        · exfalso; exact ofNat64_ne_zero_of_pos hkz hlt64 (beq_iff_eq.mp hcbz)
        · sym_call deps.shim_ok; have hs1 := simd_step1 rb (by assumption); sym_steps; simp only [zext_trunc32_1]
          have hreq1 : 1 ≤ (BitVec.ofNat 64 params.authKey.length).toNat := by rw [htoNat]; omega
          have hreqM : (BitVec.ofNat 64 params.authKey.length).toNat ≤ MAX_MALLOC_REQ := by rw [htoNat]; exact hreq_max
          have hreqP : mallocPhysCost (BitVec.ofNat 64 params.authKey.length).toNat ≤ physAvail := by rw [htoNat]; omega
          have hreqS : mallocSlotsCost (BitVec.ofNat 64 params.authKey.length).toNat ≤ slotsAvail := by rw [htoNat]; omega
          sym_call (deps.alloc_ok physAvail slotsAvail); have hs2 := simd_stepN (by assumption) hs1
          sym_open_inv as ⟨hbuf_nz, _, hbuf_bnd, _⟩; sym_branch hcbz_oom
          · exfalso; exact hbuf_nz (beq_iff_eq.mp hcbz_oom)
          · sym_steps; simp only [htoNat] at hbuf_bnd ⊢
            have hsrc_mc : authKeyPtr.toNat + (BitVec.ofNat 64 params.authKey.length).toNat ≤ 2 ^ 64 := by rw [htoNat]; exact hak_bnd
            have hlen_mc : params.authKey.length = (BitVec.ofNat 64 params.authKey.length).toNat := htoNat.symm
            sym_call (deps.memcpy_ok dqKey params.authKey); have hs3 := simd_stepN (by assumption) hs2
            sym_open_inv as ⟨_⟩; sym_steps to 0x128; sym_bind_regs rbCur
            refine Reaches.mono_pre ?_ (h128 rbCur rbCur.x23 (physAvail - mallocPhysCost params.authKey.length)
              (slotsAvail - mallocSlotsCost params.authKey.length) (Or.inl hreq_max) hbuf_nz
              (by dsimp only [rbCur]; exact Nat.le_trans hbuf_bnd (by decide))
              (by dsimp only [optAllocPhysCost]; simp only [hkz, ↓reduceIte]; omega) (by dsimp only [optAllocSlotsCost]; simp only [hkz, ↓reduceIte]; omega) (by omega) (by omega)
              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                d8_eq := hs3.d8_eq, d9_eq := hs3.d9_eq, d10_eq := hs3.d10_eq, d11_eq := hs3.d11_eq, d12_eq := hs3.d12_eq, d13_eq := hs3.d13_eq, d14_eq := hs3.d14_eq, d15_eq := hs3.d15_eq })
            dsimp only [savedFrame, sn, spF, Version.toI32, initialStateStackNeed, rbCur]; rw [hver]; simp only [hkz, ↓reduceIte]; sep_cancel
    · exfalso; rw [BitVec.getLsbD_ofNat] at htbz63; simp [Nat.testBit_lt_two_pow hlt63] at htbz63

end LibsignalBinary.Proofs.Cli.LinkExtSpqrPoolInit
