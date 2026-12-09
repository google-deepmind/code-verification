/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Contracts -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Loop
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.EdwardsLookupFromDecomp
meta import ProofLib.VDec.IR.Tactics
meta import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

/-!
# Verification of `LookupTable<ProjectiveNielsPoint>::from` (`EdwardsTablesFromLookup`)

Proves `proj_lookup_from_atom_ok` (`0-sorry`) for constructing the 8-entry radix-16
`ProjectiveNielsPoint` lookup table `[1·P, 2·P, ..., 8·P]` via `ProofLib.VDec` `LowIR` in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 sepExists
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right
  ptsToUninit_add bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edOnCurve edAdd edSmul)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes length_fe51Bytes fe51Add fe51Sub fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point ed51Bytes Ed51Valid
  Completed51Point completed51Bytes Completed51Valid
  ProjNiels51 projNiels51Bytes ProjNiels51Valid
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec edAddProjNielsSym edAddProjNielsSpec
  ProjNielsTable8 projNielsTableBytes projLookupFromSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51EdD2_tight completedAsExtended_valid bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  lit_bias16_0 lit_bias16_k lit_mask51 zext64_trunc32_19
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  roData_edD2_ent ed51Valid_onCurve ed51Valid_T_wide completed51Valid_wide
  edAsProjNiels_addXY_valid edSmul_one_eq edAdd_edSmul_succ ab_slot_bnd
  ptsTo_fe51_u64x5 ptsTo_fe51_u128x2_u64 ptsTo_ed51Bytes_4 ptsTo_completed51Bytes_4
  ptsTo_projNiels51_10u128 length_projNielsTableBytes projNielsTableBytes_singleton
  ptsTo_projNielsTable_append ptsToUninit_160_5x32 ptsToUninit_160_10x16
  ptsToUninit_160_4x40 ptsToUninit_80_10x8 ptsToUninit_40_16_16_8 ptsToUninit_40_5x8 ptsToUninit_32_2x16
  bupd_ptsTo_uninit bupd_cons
  irFnOk_abiSret1 irReaches_nat_loop_tail bias16_0_lit_eq mod64_51_eq
)
open GeneratedLean.VDec.EdwardsLookupFromDecomp (
  edwardsLookupFromMachCFG edwardsLookupFromHints edwardsLookupFromIR
  edwardsLookupFrom_decompiled edwardsLookupFrom_all64
)

/-- Call-site byte offsets in `LookupTable<ProjectiveNielsPoint>::from`. -/
@[expose] def projLookupFromCallOffsets : List Nat :=
  [0xe4, 0x320, 0x334, 0x348, 0x358, 0x368, 0x43c, 0x4e8]

attribute [local irreducible]
  Ed51Valid Completed51Valid ProjNiels51Valid ProjNielsTable8 edSmul edOnCurve

private abbrev lookupFromAtom :=
  rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom

private def lookupCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsLookupFromMachCFG.symSigs [
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dq srcBs, s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun _ => False
  ]

private theorem uninit1776_init_split (p : BitVec 64) :
    ptsToUninit p 1776 =
      (ptsToUninit p 160 ∗ ptsToUninit (p + 160#64) 160 ∗ ptsToUninit (p + 320#64) 160 ∗
       ptsToUninit (p + 480#64) 160 ∗ ptsToUninit (p + 640#64) 160 ∗ ptsToUninit (p + 800#64) 160 ∗
       ptsToUninit (p + 960#64) 160 ∗ ptsToUninit (p + 1120#64) 160 ∗
       ptsToUninit (p + 1280#64) 328 ∗
       ptsToUninit (p + 1608#64) 16 ∗ ptsToUninit (p + 1624#64) 16 ∗ ptsToUninit (p + 1640#64) 16 ∗
       ptsToUninit (p + 1656#64) 16 ∗ ptsToUninit (p + 1672#64) 16 ∗
       ptsToUninit (p + 1688#64) 16 ∗ ptsToUninit (p + 1704#64) 16 ∗ ptsToUninit (p + 1720#64) 8 ∗
       ptsToUninit (p + 1728#64) 40 ∗ ptsToUninit (p + 1768#64) 8) := by
  rw [show (1776 : Nat) = 160 + (160 + (160 + (160 + (160 + (160 + (160 + (160 +
    (328 + (16 + (16 + (16 + (16 + (16 + (16 + (16 + (8 + (40 + 8))))))))))))))))) from rfl]
  iterate 18 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit496_loop_split (p : BitVec 64) :
    ptsToUninit (p + 1280#64) 496 =
      (ptsToUninit (p + 1280#64) 8 ∗ ptsToUninit (p + 1288#64) 80 ∗
       ptsToUninit (p + 1368#64) 32 ∗ ptsToUninit (p + 1400#64) 8 ∗ ptsToUninit (p + 1408#64) 40 ∗
       ptsToUninit (p + 1448#64) 160 ∗ ptsToUninit (p + 1608#64) 160 ∗ ptsToUninit (p + 1768#64) 8) := by
  rw [show (496 : Nat) = 8 + (80 + (32 + (8 + (40 + (160 + (160 + 8)))))) from rfl]
  iterate 7 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit1120_7x160 (p : BitVec 64) :
    ptsToUninit (p + 160#64) 1120 =
      (ptsToUninit (p + 160#64) 160 ∗ ptsToUninit (p + 320#64) 160 ∗ ptsToUninit (p + 480#64) 160 ∗
       ptsToUninit (p + 640#64) 160 ∗ ptsToUninit (p + 800#64) 160 ∗ ptsToUninit (p + 960#64) 160 ∗
       ptsToUninit (p + 1120#64) 160) := by
  rw [show (1120 : Nat) = 160 + (160 + (160 + (160 + (160 + (160 + 160))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit496_from_init (p : BitVec 64) :
    ptsToUninit (p + 1280#64) 496 =
      (ptsToUninit (p + 1280#64) 328 ∗ ptsToUninit (p + 1608#64) 80 ∗
       ptsToUninit (p + 1688#64) 40 ∗ ptsToUninit (p + 1728#64) 40 ∗ ptsToUninit (p + 1768#64) 8) := by
  rw [show (496 : Nat) = 328 + (80 + (40 + (40 + 8))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wpOps_call_mul {pl ab argIdxs rest env P R dst pA pB dqA dqB a b kCont}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 pA, .i64 pB] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → Field51Base.fe51ToFp t = VerifiedLibraries.Common.fpMul (Field51Base.fe51ToFp a) (Field51Base.fe51ToFp b) →
      VDec.IR.wpOps (lookupCallees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) kCont) :
    VDec.IR.wpOps (lookupCallees pl) ab (.call 0 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dqA dqB a b)) (R := R)
    ⟨dst, pA, pB, dqA, dqB, a, b, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    have hp : dst = dst ∧ pA = pA ∧ pB = pB ∧ Fe51Wide a ∧ Fe51Wide b ∧
        dst.toNat + 40 ≤ 2 ^ 64 ∧ pA.toNat + 40 ≤ 2 ^ 64 ∧ pB.toNat + 40 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, ha, hb, hdst, hpA, hpB⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hp hent) (by sep_perm)
  · rw [hargs]; ir_abi_simp; dsimp only [fe51MulSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro t
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; rintro ⟨ht, hfp⟩
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext t ht hfp)

private theorem bv64_mul160_succ (k : Nat) :
    BitVec.ofNat 64 (160 * k) + 160#64 = BitVec.ofNat 64 (160 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_mod]

private theorem lookup_relocs_mem :
    ∀ r ∈ lookupFromAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ projLookupFromCallOffsets := by
  decide

set_option maxHeartbeats 800000 in
/-- Unified-`ctx` `AbiCallOk` contract for `LookupTable<ProjectiveNielsPoint>::from`. -/
theorem proj_lookup_from_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
      pl)
    (hro_d2 : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
    (hmul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hadd_proj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ projLookupFromCallOffsets,
      pl.veneerAt
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      ctx
      (projLookupFromSpec outPtr selfPtr dqSelf pt P) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro_d2)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit lookupFromAtom pl ctx 576
      edwardsLookupFromMachCFG.symSigs (lookupCallees pl) edwardsLookupFromMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_4
      (VDec.Lift.calleeEntryOk_abi_sret rfl
        (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨dst, pA, pB, dA, dB, a, b, hs⟩ =>
          ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul dst pA pB dA dB a b⟩))
      (VDec.Lift.calleeEntryOk_abi_sret rfl
        (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
          ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj dst sPtr oPtr dS dO p n Q R⟩))
      (VDec.Lift.calleeEntryOk_abi rfl
        (fun r hr hk _ => hven r.offset (lookup_relocs_mem r hr hk))
        (fun _ ⟨dq, srcBs, hs⟩ =>
          ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, hmemcpy dq srcBs⟩))
      VDec.Lift.calleeEntryOk_data
  refine VDec.Lift.liftFnAtom_abi_sret_sound
    lookupFromAtom edwardsLookupFromMachCFG
    { edwardsLookupFromHints with layout := { edwardsLookupFromHints.layout with maxCalleeStack := 576 } }
    edwardsLookupFromIR (lookupCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
      (projLookupFromSpec outPtr selfPtr dqSelf pt P))
    1 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 576 edwardsLookupFrom_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 576 edwardsLookupFrom_all64)
    rfl rfl rfl (by dsimp [AbiSpec.withPersCtx, projLookupFromSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab a8 a0
  have halloc : VDec.IR.allocasUninit ab edwardsLookupFromIR.allocas 0 = ptsToUninit (ab 0) 1776 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, projLookupFromSpec]
  rw [halloc]
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜a8 = outPtr ∧ a0 = selfPtr ∧ Ed51Valid pt P ∧
        outPtr.toNat + 1280 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
      ptsToUninit (ab 0) 1776 ∗ ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by sep_perm) ?_
  apply VDec.IR.IRReaches.pure_left; rintro ⟨rfl, rfl, hpt, hout_bnd, hself_bnd⟩
  have hP : edOnCurve P = true := ed51Valid_onCurve hpt
  let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜d2Addr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 1776 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (Entails.trans (sepConj_mono_left _ (roData_edD2_ent pl)) (by sep_perm)) ?_
  apply VDec.IR.IRReaches.pure_left; intro hd2_bnd
  refine VDec.IR.IRReaches.ptsToUninit_va_bound (len := 1776) (by decide) fun hab_bnd => ?_
  have hself120_bnd : (a0 + 120#64).toNat + 40 ≤ 2 ^ 64 := by
    have := a0.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Block 0: compute `n0 = P.as_projective_niels()` and broadcast into table slots 0..3
  ir_enter
  apply VDec.IR.wpOps.conseq (Q :=
      ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 160 ∗ ptsToUninit (ab 0 + 320#64) 160 ∗
      ptsToUninit (ab 0 + 480#64) 160 ∗ ptsToUninit (ab 0 + 640#64) 160 ∗ ptsToUninit (ab 0 + 800#64) 160 ∗
      ptsToUninit (ab 0 + 960#64) 160 ∗ ptsToUninit (ab 0 + 1120#64) 160 ∗
      ptsToUninit (ab 0 + 1280#64) 328 ∗
      ptsToUninit (ab 0 + 1608#64) 16 ∗ ptsToUninit (ab 0 + 1624#64) 16 ∗ ptsToUninit (ab 0 + 1640#64) 16 ∗
      ptsToUninit (ab 0 + 1656#64) 16 ∗ ptsToUninit (ab 0 + 1672#64) 16 ∗
      ptsToUninit (ab 0 + 1688#64) 16 ∗ ptsToUninit (ab 0 + 1704#64) 16 ∗ ptsToUninit (ab 0 + 1720#64) 8 ∗
      ptsToUninit (ab 0 + 1728#64) 40 ∗ ptsToUninit (ab 0 + 1768#64) 8 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗
      ptsToU64 a0 dqSelf pt.X.l0 ∗ ptsToU64 (a0 + 8#64) dqSelf pt.X.l1 ∗
      ptsToU64 (a0 + 16#64) dqSelf pt.X.l2 ∗ ptsToU64 (a0 + 24#64) dqSelf pt.X.l3 ∗
      ptsToU64 (a0 + 32#64) dqSelf pt.X.l4 ∗
      ptsToU64 (a0 + 40#64) dqSelf pt.Y.l0 ∗ ptsToU64 (a0 + 48#64) dqSelf pt.Y.l1 ∗
      ptsToU64 (a0 + 56#64) dqSelf pt.Y.l2 ∗ ptsToU64 (a0 + 64#64) dqSelf pt.Y.l3 ∗
      ptsToU64 (a0 + 72#64) dqSelf pt.Y.l4 ∗
      ptsToU128 (a0 + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (a0 + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsToU64 (a0 + 112#64) dqSelf pt.Z.l4 ∗
      ptsTo (a0 + 120#64) dqSelf (fe51Bytes pt.T))
  · rw [uninit1776_init_split (ab 0), ptsTo_ed51Bytes_4 a0 dqSelf pt,
        ptsTo_fe51_u64x5 a0 dqSelf pt.X, ptsTo_fe51_u64x5 (a0 + 40#64) dqSelf pt.Y,
        ptsTo_fe51_u128x2_u64 (a0 + 80#64) dqSelf pt.Z]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1728#64) (pA := a0 + 120#64) (pB := d2Addr)
    (a := pt.T) (b := fe51EdD2) (dqA := dqSelf) (dqB := .discarded)
    (ed51Valid_T_wide hpt) fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1728) (by decide)) hself120_bnd hd2_bnd
    (hargs := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, lookupCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsLookupFromMachCFG, LinkPlacement.targetBase, d2Addr]; rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d0 hT2d0_t hT2d0_fp
  let n0 : ProjNiels51 := ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d0⟩
  have hn0 : ProjNiels51Valid n0 P := edAsProjNiels_addXY_valid hpt hT2d0_t hT2d0_fp
  -- Unfold `T2d0` to 5×u64 and split slots 0..7 to 10×16 so `ir_steps_q` finishes BLK 0 + BLK 1
  conv =>
    arg 5
    rw [ptsTo_fe51_u64x5 (ab 0 + 1728#64) .full T2d0,
        ptsToUninit_160_10x16 (ab 0), ptsToUninit_160_10x16 (ab 0 + 160#64),
        ptsToUninit_160_10x16 (ab 0 + 320#64), ptsToUninit_160_10x16 (ab 0 + 480#64),
        ptsToUninit_160_10x16 (ab 0 + 640#64), ptsToUninit_160_10x16 (ab 0 + 800#64),
        ptsToUninit_160_10x16 (ab 0 + 960#64), ptsToUninit_160_10x16 (ab 0 + 1120#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps_q
  -- Block 1: broadcast remaining slots 4..7
  ir_enter; ir_steps_q
  -- Reclaim slots 1..7 and scratch `ab+1608..1768`, fold slot 0 to `projNielsTableBytes [n0]` and `self` to `ed51Bytes pt`
  have hslot0_eq :
      (ptsToU128 (ab 0) .full (n0.Y_plus_X.l1 ++ n0.Y_plus_X.l0) ∗
       ptsToU128 (ab 0 + 16#64) .full (n0.Y_plus_X.l3 ++ n0.Y_plus_X.l2) ∗
       ptsToU128 (ab 0 + 32#64) .full (n0.Y_minus_X.l0 ++ n0.Y_plus_X.l4) ∗
       ptsToU128 (ab 0 + 48#64) .full (n0.Y_minus_X.l2 ++ n0.Y_minus_X.l1) ∗
       ptsToU128 (ab 0 + 64#64) .full (n0.Y_minus_X.l4 ++ n0.Y_minus_X.l3) ∗
       ptsToU128 (ab 0 + 80#64) .full (n0.Z.l1 ++ n0.Z.l0) ∗
       ptsToU128 (ab 0 + 96#64) .full (n0.Z.l3 ++ n0.Z.l2) ∗
       ptsToU128 (ab 0 + 112#64) .full (n0.T2d.l0 ++ n0.Z.l4) ∗
       ptsToU128 (ab 0 + 128#64) .full (n0.T2d.l2 ++ n0.T2d.l1) ∗
       ptsToU128 (ab 0 + 144#64) .full (n0.T2d.l4 ++ n0.T2d.l3)) =
      ptsTo (ab 0) .full (projNielsTableBytes [n0]) := by
    rw [projNielsTableBytes_singleton, ptsTo_projNiels51_10u128]
  have hself_eq :
      (ptsToU64 a0 dqSelf pt.X.l0 ∗ ptsToU64 (a0 + 8#64) dqSelf pt.X.l1 ∗
       ptsToU64 (a0 + 16#64) dqSelf pt.X.l2 ∗ ptsToU64 (a0 + 24#64) dqSelf pt.X.l3 ∗
       ptsToU64 (a0 + 32#64) dqSelf pt.X.l4 ∗
       ptsToU64 (a0 + 40#64) dqSelf pt.Y.l0 ∗ ptsToU64 (a0 + 48#64) dqSelf pt.Y.l1 ∗
       ptsToU64 (a0 + 56#64) dqSelf pt.Y.l2 ∗ ptsToU64 (a0 + 64#64) dqSelf pt.Y.l3 ∗
       ptsToU64 (a0 + 72#64) dqSelf pt.Y.l4 ∗
       ptsToU128 (a0 + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
       ptsToU128 (a0 + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (a0 + 112#64) dqSelf pt.Z.l4 ∗
       ptsTo (a0 + 120#64) dqSelf (fe51Bytes pt.T)) =
      ptsTo a0 dqSelf (ed51Bytes pt) := by
    rw [ptsTo_ed51Bytes_4 a0 dqSelf pt, ptsTo_fe51_u64x5 a0 dqSelf pt.X,
        ptsTo_fe51_u64x5 (a0 + 40#64) dqSelf pt.Y, ptsTo_fe51_u128x2_u64 (a0 + 80#64) dqSelf pt.Z]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  apply VDec.IR.IRReaches.bupd (P' :=
    ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
    ptsToUninit (ab 0 + 160#64) 1120 ∗
    ptsToUninit (ab 0 + 1280#64) 496 ∗
    ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
    ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
  · rw [← hslot0_eq, ← hself_eq, uninit1120_7x160 (ab 0), uninit496_from_init (ab 0),
        ptsToUninit_160_10x16 (ab 0 + 160#64), ptsToUninit_160_10x16 (ab 0 + 320#64),
        ptsToUninit_160_10x16 (ab 0 + 480#64), ptsToUninit_160_10x16 (ab 0 + 640#64),
        ptsToUninit_160_10x16 (ab 0 + 800#64), ptsToUninit_160_10x16 (ab 0 + 960#64),
        ptsToUninit_160_10x16 (ab 0 + 1120#64), ptsToUninit_80_10x8 (ab 0 + 1608#64),
        ptsToUninit_40_16_16_8 (ab 0 + 1688#64), ptsToUninit_40_5x8 (ab 0 + 1728#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, n0, fe51Add, fe51Sub, Field51Base.fe51WeakReduce,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51,
      BitVec.add_comm pt.Y.l0, BitVec.add_comm pt.Y.l1,
      BitVec.add_comm pt.Y.l2, BitVec.add_comm pt.Y.l3, BitVec.add_comm pt.Y.l4]
    sep_frame
  -- Block 2: loop filling slots 1..7 via `irReaches_nat_loop_tail`
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜1 ≤ ([n0] : List ProjNiels51).length ∧ ([n0] : List ProjNiels51).length ≤ 7 ∧
        ∀ j (hj : j < ([n0] : List ProjNiels51).length),
          ProjNiels51Valid ([n0] : List ProjNiels51)[j] (edSmul (j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ([n0] : List ProjNiels51).length)) (160 * (8 - ([n0] : List ProjNiels51).length)) ∗
      ptsToUninit (ab 0 + 1280#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (AtomSep.pure_sepConj_intro_left
      ⟨by simp, by simp, fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simpa [edSmul_one_eq hP] using hn0⟩ Entails.rfl) ?_
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (160 * (([n0] : List ProjNiels51).length - 1)) from rfl]
  refine irReaches_nat_loop_tail (α := List ProjNiels51)
    (measure := fun ns => 7 - ns.length)
    (argsOf := fun ns => [.i64 (BitVec.ofNat 64 (160 * (ns.length - 1))), .i64 a0, .i64 a8])
    (invOf := fun ns =>
      ⌜1 ≤ ns.length ∧ ns.length ≤ 7 ∧
        ∀ j (hj : j < ns.length), ProjNiels51Valid ns[j] (edSmul (j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) ∗
      ptsToUninit (ab 0 + 1280#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    ?_ [n0]
  intro ns ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hge1, hle7, hvalid⟩
  let k := ns.length - 1
  have hk_len : ns.length = k + 1 := by omega
  have hk_lt7 : k < 7 := by omega
  have hns_split : ns = ns.dropLast ++ [ns[k]'(by omega)] := by
    rw [List.dropLast_eq_take]
    have h1 := List.take_add_one (l := ns) (i := k)
    have h2 : ns.take (k + 1) = ns := List.take_of_length_le (by omega)
    rw [h2, List.getElem?_eq_getElem (by omega)] at h1
    simpa [k] using h1
  let prev := ns[k]'(by omega)
  have hprev : ProjNiels51Valid prev (edSmul (k + 1) P) := hvalid k (by omega)
  have hdl_len : ns.dropLast.length = k := by simp [List.length_dropLast, k]
  have htab_split :
      ptsTo (ab 0) .full (projNielsTableBytes ns) =
        (ptsTo (ab 0) .full (projNielsTableBytes ns.dropLast) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev)) := by
    conv => lhs; rw [hns_split]
    rw [ptsTo_projNielsTable_append (ab 0) .full ns.dropLast [prev] (by simp [hdl_len]; omega),
        hdl_len, projNielsTableBytes_singleton]
  have hslot_addr : ab 0 + BitVec.ofNat 64 (160 * ns.length) = ab 0 + BitVec.ofNat 64 (160 * k) + 160#64 := by
    rw [hk_len, BitVec.add_assoc, bv64_mul160_succ]
  have hrem_split :
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) =
        (ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64) 160 ∗
         ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1)))) := by
    rw [show 160 * (8 - ns.length) = 160 + 160 * (8 - (ns.length + 1)) by omega,
        ptsToUninit_add (by omega), hslot_addr, BitVec.add_assoc, BitVec.add_assoc,
        bv64_mul160_succ, bv64_mul160_succ, ← hk_len]
  ir_enter
  apply VDec.IR.wpOps.conseq (Q :=
      ptsTo (ab 0) .full (projNielsTableBytes ns.dropLast) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64) 160 ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1))) ∗
      ptsToUninit (ab 0 + 1280#64) 8 ∗ ptsToUninit (ab 0 + 1288#64) 80 ∗
      ptsToUninit (ab 0 + 1368#64) 32 ∗ ptsToUninit (ab 0 + 1400#64) 8 ∗ ptsToUninit (ab 0 + 1408#64) 40 ∗
      ptsToUninit (ab 0 + 1448#64) 160 ∗ ptsToUninit (ab 0 + 1608#64) 160 ∗ ptsToUninit (ab 0 + 1768#64) 8 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
  · rw [htab_split, hrem_split, uninit496_loop_split (ab 0)]; sep_perm
  ir_steps_q
  -- Call 1: `edAddProjNiels(ab+1608, self, ab + 160*k)`
  apply VDec.IR.wpOps_call0
    (spec := VDec.Lift.abiCallSpecSret 2 0
      (edAddProjNielsSpec (ab 0 + 1608#64) a0 (ab 0 + BitVec.ofNat 64 (160 * k)) dqSelf .full pt prev P (edSmul (k + 1) P)))
  · exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩
  · ir_abi_simp; dsimp only [edAddProjNielsSpec]
    have hp : ab 0 + 1608#64 = ab 0 + 1608#64 ∧ a0 = a0 ∧
        ab 0 + BitVec.ofNat 64 (160 * k) = ab 0 + BitVec.ofNat 64 (160 * k) ∧
        Ed51Valid pt P ∧ ProjNiels51Valid prev (edSmul (k + 1) P) ∧
        (ab 0 + 1608#64).toNat + 160 ≤ 2 ^ 64 ∧ a0.toNat + 160 ≤ 2 ^ 64 ∧
        (ab 0 + BitVec.ofNat 64 (160 * k)).toNat + 160 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, hpt, hprev,
       ab_slot_bnd hab_bnd (off := 1608) (sz := 160) (by decide),
       hself_bnd, ab_slot_bnd hab_bnd (off := 160 * k) (sz := 160) (by omega)⟩
    refine Entails.trans (AtomSep.pure_sepConj_intro_left hp Entails.rfl) ?_
    sep_frame; exact Entails.rfl
  · ir_abi_simp; dsimp only [edAddProjNielsSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc
    have ⟨hXc, hYc, hZc, hTc⟩ := completed51Valid_wide hc
    conv =>
      arg 5
      rw [ptsTo_completed51Bytes_4 (ab 0 + 1608#64) .full c, ptsToUninit_160_4x40 (ab 0 + 1448#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps_q
    -- Calls 2..5: `c.as_extended()` via 4× `fe51Mul`
    apply wpOps_call_mul (dst := ab 0 + 1448#64) (pA := ab 0 + 1608#64) (pB := ab 0 + 1728#64)
      (a := c.X) (b := c.T) (dqA := .full) (dqB := .full) hXc hTc
      (ab_slot_bnd hab_bnd (off := 1448) (by decide)) (ab_slot_bnd hab_bnd (off := 1608) (by decide)) (ab_slot_bnd hab_bnd (off := 1728) (by decide))
      (hent := by sep_frame; exact Entails.rfl)
    intro X' hX'_t hX'_fp; ir_steps_q
    apply wpOps_call_mul (dst := ab 0 + 1488#64) (pA := ab 0 + 1648#64) (pB := ab 0 + 1688#64)
      (a := c.Y) (b := c.Z) (dqA := .full) (dqB := .full) hYc hZc
      (ab_slot_bnd hab_bnd (off := 1488) (by decide)) (ab_slot_bnd hab_bnd (off := 1648) (by decide)) (ab_slot_bnd hab_bnd (off := 1688) (by decide))
      (hent := by sep_frame; exact Entails.rfl)
    intro Y' hY'_t hY'_fp; ir_steps_q
    apply wpOps_call_mul (dst := ab 0 + 1528#64) (pA := ab 0 + 1688#64) (pB := ab 0 + 1728#64)
      (a := c.Z) (b := c.T) (dqA := .full) (dqB := .full) hZc hTc
      (ab_slot_bnd hab_bnd (off := 1528) (by decide)) (ab_slot_bnd hab_bnd (off := 1688) (by decide)) (ab_slot_bnd hab_bnd (off := 1728) (by decide))
      (hent := by sep_frame; exact Entails.rfl)
    intro Z' hZ'_t hZ'_fp; ir_steps_q
    apply wpOps_call_mul (dst := ab 0 + 1568#64) (pA := ab 0 + 1608#64) (pB := ab 0 + 1648#64)
      (a := c.X) (b := c.Y) (dqA := .full) (dqB := .full) hXc hYc
      (ab_slot_bnd hab_bnd (off := 1568) (by decide)) (ab_slot_bnd hab_bnd (off := 1608) (by decide)) (ab_slot_bnd hab_bnd (off := 1648) (by decide))
      (hent := by sep_frame; exact Entails.rfl)
    intro T' hT'_t hT'_fp
    have hpt' : Ed51Valid ⟨X', Y', Z', T'⟩ (edSmul (k + 2) P) := by
      rw [← edAdd_edSmul_succ hP k hk_lt7]
      exact completedAsExtended_valid hc hX'_t hY'_t hZ'_t hT'_t hX'_fp hY'_fp hZ'_fp hT'_fp
    -- Unfold `X', Y', Z'` and `ab+1288..1368` (10×8) for `as_projective_niels` + copy into `table[k+1]`
    conv =>
      arg 5
      rw [ptsTo_fe51_u64x5 (ab 0 + 1448#64) .full X', ptsTo_fe51_u64x5 (ab 0 + 1488#64) .full Y',
          ptsTo_fe51_u128x2_u64 (ab 0 + 1528#64) .full Z', ptsToUninit_80_10x8 (ab 0 + 1288#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ir_steps_q
    -- Call 6: `T2d' = T' * edD2` into `ab+1408`
    apply wpOps_call_mul (dst := ab 0 + 1408#64) (pA := ab 0 + 1568#64) (pB := d2Addr)
      (a := T') (b := fe51EdD2) (dqA := .full) (dqB := .discarded)
      hT'_t.toWide fe51EdD2_tight.toWide
      (ab_slot_bnd hab_bnd (off := 1408) (by decide)) (ab_slot_bnd hab_bnd (off := 1568) (by decide)) hd2_bnd
      (hargs := by
        simp [VDec.IR.envGetList, VDec.IR.envGet, lookupCallees, VDec.Lift.calleeEnvOfList,
          VDec.Lift.symAddrOfSigs, edwardsLookupFromMachCFG, LinkPlacement.targetBase, d2Addr]; rfl)
      (hent := by sep_frame; exact Entails.rfl)
    intro T2d' hT2d'_t hT2d'_fp
    let nNext : ProjNiels51 := ⟨fe51Add X' Y', fe51Sub Y' X', Z', T2d'⟩
    have hnNext : ProjNiels51Valid nNext (edSmul (k + 2) P) :=
      edAsProjNiels_addXY_valid hpt' hT2d'_t hT2d'_fp
    conv =>
      arg 5
      rw [ptsTo_fe51_u64x5 (ab 0 + 1408#64) .full T2d',
          ← BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (160 * k)) 160#64,
          ptsToUninit_160_5x32 (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      simp only [← BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (160 * k))]
    ir_steps_q
    -- Fold `table[k+1]` into `projNielsTableBytes (ns ++ [nNext])` and reclaim scratch `ab+1280..1776`
    have hns'_len : (ns ++ [nNext]).length = ns.length + 1 := by simp
    have htab_join :
        (ptsTo (ab 0) .full (projNielsTableBytes ns.dropLast) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (160 * k)) .full (projNiels51Bytes prev) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64) .full (nNext.Y_plus_X.l1 ++ nNext.Y_plus_X.l0) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 176#64) .full (nNext.Y_plus_X.l3 ++ nNext.Y_plus_X.l2) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 192#64) .full (nNext.Y_minus_X.l0 ++ nNext.Y_plus_X.l4) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 208#64) .full (nNext.Y_minus_X.l2 ++ nNext.Y_minus_X.l1) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 224#64) .full (nNext.Y_minus_X.l4 ++ nNext.Y_minus_X.l3) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 240#64) .full (nNext.Z.l1 ++ nNext.Z.l0) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 256#64) .full (nNext.Z.l3 ++ nNext.Z.l2) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 272#64) .full (nNext.T2d.l0 ++ nNext.Z.l4) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 288#64) .full (nNext.T2d.l2 ++ nNext.T2d.l1) ∗
         ptsToU128 (ab 0 + BitVec.ofNat 64 (160 * k) + 304#64) .full (nNext.T2d.l4 ++ nNext.T2d.l3)) =
        ptsTo (ab 0) .full (projNielsTableBytes (ns ++ [nNext])) := by
      have h10 := ptsTo_projNiels51_10u128 (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64) .full nNext
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h10
      rw [ptsTo_projNielsTable_append (ab 0) .full ns [nNext] (by simp; omega),
          htab_split, projNielsTableBytes_singleton, hslot_addr]
      simp only [BitVec.add_assoc]
      rw [h10]
      simp only [sepConj_assoc]
    have hvalid' : ∀ j (hj : j < (ns ++ [nNext]).length),
        ProjNiels51Valid (ns ++ [nNext])[j] (edSmul (j + 1) P) := by
      intro j hj
      by_cases hlt : j < ns.length
      · simpa [List.getElem_append_left hlt] using hvalid j hlt
      · have heq : j = ns.length := by simp at hj; omega
        subst heq; simpa [hk_len] using hnNext
    -- Reclaim scratch & fold `table[k+1]` ONCE before branching
    have hz19 : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := by decide
    have hsplit : ∀ {P Q : SepProp} {b : Bool} {fn cal ab post tailPost blk1 args1 blk2 args2},
        (P ⊢ |==> Q) →
        (b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 Q tailPost) →
        (b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 Q tailPost) →
        (b = true → VDec.IR.IRReaches fn cal ab post blk1 args1 P tailPost) ∧
        (b = false → VDec.IR.IRReaches fn cal ab post blk2 args2 P tailPost) :=
      fun hb h1 h2 => ⟨fun h => VDec.IR.IRReaches.bupd hb (h1 h), fun h => VDec.IR.IRReaches.bupd hb (h2 h)⟩
    refine hsplit (Q :=
      ptsTo (ab 0) .full (projNielsTableBytes (ns ++ [nNext])) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1))) ∗
      ptsToUninit (ab 0 + 1280#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt)) ?_ ?_ ?_
    · rw [← htab_join, uninit496_loop_split (ab 0), ptsToUninit_160_4x40 (ab 0 + 1448#64),
          ptsToUninit_160_4x40 (ab 0 + 1608#64), ptsToUninit_80_10x8 (ab 0 + 1288#64),
          ptsToUninit_32_2x16 (ab 0 + 1368#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [ptsToUninit_40_16_16_8 (ab 0 + 1528#64), ptsToUninit_40_5x8 (ab 0 + 1408#64),
          ptsToUninit_40_5x8 (ab 0 + 1448#64), ptsToUninit_40_5x8 (ab 0 + 1488#64)]
      simp only [BitVec.add_assoc, BitVec.reduceAdd, nNext, fe51Add, fe51Sub, Field51Base.fe51WeakReduce,
        bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
        bv64_zext32_trunc32_shr51, hz19]
      sep_frame <;> simp [length_fe51Bytes]
    · -- Taken: `160 * k + 160 ≠ 1120`, so `ns.length + 1 ≤ 7`
      intro hbr
      have hlt7 : ns.length + 1 ≤ 7 := by
        rcases Nat.lt_or_eq_of_le hle7 with hlt | heq
        · omega
        · have hk6 : ns.length - 1 = 6 := by omega
          rw [hk6] at hbr
          exact False.elim ((by decide :
            Arm64.ConditionHolds Arm64.CondCode.NE (AtomSep.subPState (BitVec.ofNat 64 (160 * 6) + 160#64) 1120#64) = false) ▸ hbr |> Bool.false_ne_true)
      have harg_eq : BitVec.ofNat 64 (160 * (ns.length - 1)) + 160#64 = BitVec.ofNat 64 (160 * ((ns ++ [nNext]).length - 1)) := by
        rw [hns'_len, hk_len, bv64_mul160_succ]; simp [k]
      rw [harg_eq]
      refine VDec.IR.IRReaches.conseq ?_ (ih (ns ++ [nNext]) (by simp; omega))
      simp only [hns'_len]
      exact AtomSep.pure_sepConj_intro_left ⟨by omega, hlt7, by simpa [hns'_len] using hvalid'⟩ Entails.rfl
    · -- Not taken: `160 * k + 160 = 1120`, so `ns.length = 7` and `(ns ++ [nNext]).length = 8`
      intro hbr
      have hlen7 : ns.length = 7 := by
        have hk_cases : ns.length - 1 = 0 ∨ ns.length - 1 = 1 ∨ ns.length - 1 = 2 ∨
            ns.length - 1 = 3 ∨ ns.length - 1 = 4 ∨ ns.length - 1 = 5 ∨ ns.length - 1 = 6 := by omega
        rcases hk_cases with h | h | h | h | h | h | h
        · rw [h] at hbr; exact absurd hbr (by decide)
        · rw [h] at hbr; exact absurd hbr (by decide)
        · rw [h] at hbr; exact absurd hbr (by decide)
        · rw [h] at hbr; exact absurd hbr (by decide)
        · rw [h] at hbr; exact absurd hbr (by decide)
        · rw [h] at hbr; exact absurd hbr (by decide)
        · omega
      let ns8 := ns ++ [nNext]
      have hns8_len : ns8.length = 8 := by simp [ns8, hlen7]
      have htab8 : ProjNielsTable8 ns8 P := by
        unfold ProjNielsTable8
        refine ⟨hns8_len, fun j hj => ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hvalid' j (by omega)
      -- Block 3: `memcpy(outPtr, ab 0, 1280)` and return
      ir_enter; ir_steps_q
      refine VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec .full (projNielsTableBytes ns8)))
        (R := ptsToUninit (ab 0 + 1280#64) 496 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
              ptsTo a0 dqSelf (ed51Bytes pt) ∗ ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1))))
        ⟨.full, projNielsTableBytes ns8, rfl⟩ ?_ ?_
      · ir_abi_simp; dsimp only [memcpyUninitSpec]
        have h1280 : (BitVec.zeroExtend 64 (0x500#32 : BitVec 32)).toNat = 1280 := by decide
        have hlen_tb : (projNielsTableBytes ns8).length = 1280 := by
          rw [length_projNielsTableBytes, hns8_len]
        have hab1280 : (ab 0).toNat + 1280 ≤ 2 ^ 64 := by
          have := ab_slot_bnd hab_bnd (off := 0) (sz := 1280) (by decide)
          simpa [BitVec.add_zero] using this
        rw [h1280]
        exact Entails.trans (by sep_perm)
          (sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ⟨hlen_tb, hout_bnd, hab1280⟩ Entails.rfl))
      · intro r0; ir_abi_simp; dsimp only [memcpyUninitSpec]
        have hb_ab :
            (ptsTo (ab 0) .full (projNielsTableBytes ns8) ∗ ptsToUninit (ab 0 + 1280#64) 496) ⊢
              |==> ptsToUninit (ab 0) 1776 := by
          rw [show (1776 : Nat) = 1280 + 496 from rfl, ptsToUninit_add (by omega)]
          exact bupd_cons (bupd_ptsTo_uninit (by rw [length_projNielsTableBytes, hns8_len])) (bupd_intro _)
        refine VDec.IR.wpOps_bupd (Q :=
          ptsToUninit (ab 0) 1776 ∗ ptsTo a8 .full (projNielsTableBytes ns8) ∗ ptsTo a0 dqSelf (ed51Bytes pt))
          ?_ ?_
        · refine Entails.trans (Q := (ptsTo (ab 0) .full (projNielsTableBytes ns8) ∗ ptsToUninit (ab 0 + 1280#64) 496) ∗
            (ptsTo a8 .full (projNielsTableBytes ns8) ∗ ptsTo a0 dqSelf (ed51Bytes pt))) ?_ ?_
          · sep_cancel
          · exact Entails.trans (bupd_cons hb_ab (bupd_intro _)) (AtomSep.bupd_mono (by sep_perm))
        · apply VDec.IR.wpOps_nil_ret_intro; ir_abi_simp
          have hex : ptsTo a8 .full (projNielsTableBytes ns8) ⊢
              sepExists fun ns : List ProjNiels51 => ⌜ProjNielsTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns) :=
            Entails.trans (AtomSep.pure_sepConj_intro_left htab8 Entails.rfl)
              (AtomSep.sepExists_intro (fun ns => ⌜ProjNielsTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ns8)
          exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hex) (by sep_perm))

/-- Separated-`ctx` `AbiCallOk` contract for `LookupTable<ProjectiveNielsPoint>::from`. -/
theorem proj_lookup_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul ctxAdd ctxMemcpy : SepProp}
    [SepPersistent ctxMul] [SepPersistent ctxAdd] [SepPersistent ctxMemcpy]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hAddProj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctxAdd
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hMemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ projLookupFromCallOffsets,
      pl.veneerAt
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      (CodeAtomLoaded
          rNvXs9_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_11LookupTableNtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
          pl ∗
        RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
        ctxMul ∗ ctxAdd ∗ ctxMemcpy)
      (projLookupFromSpec outPtr selfPtr dqSelf pt P) := by
  refine proj_lookup_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
    (by sep_cancel) (by sep_cancel)
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_cancel) (hMul dst pA pB dA dB a b))
    (fun dst sPtr oPtr dS dO p n Q R =>
      AbiCallOk.mono_ctx (by sep_cancel) (hAddProj dst sPtr oPtr dS dO p n Q R))
    (fun dq srcBs => AbiCallOk.mono_ctx (by sep_cancel) (hMemcpy dq srcBs))
    hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromLookup
