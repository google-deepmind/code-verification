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
import GeneratedLean.VDec.EdwardsNaf5FromDecomp
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd
import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase

/-!
# Verification of `NafLookupTable5<ProjectiveNielsPoint>::from` (`EdwardsTablesFromNaf`)

Proves `naf_lookup5_from_atom_ok_ctx` and `naf_lookup5_from_atom_ok` (`0-sorry`) for
constructing the 8-entry width-5 NAF `ProjectiveNielsPoint` lookup table `[1·P, 3·P, ..., 15·P]`
in `LibsignalBinary` via VDec (`GeneratedLean.VDec.EdwardsNaf5FromDecomp`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk AbiSpec Entails emp
  ptsTo ptsToUninit ptsToU64 ptsToU128 ptsToUninit_add
  sepConj_assoc sepConj_mono_left sepConj_mono_right sepExists
  bupd_intro
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Common (EdPoint edAdd edSmul edOnCurve)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Generated.Crypto (
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom
)
open GeneratedLean.VDec.EdwardsNaf5FromDecomp (
  edwardsNaf5FromIR edwardsNaf5FromMachCFG edwardsNaf5FromHints
  edwardsNaf5From_decompiled edwardsNaf5From_all64
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 Fe51Tight Fe51Wide fe51Bytes length_fe51Bytes fe51Add fe51Sub fe51MulSym
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (
  Ed51Point Ed51Valid ed51Bytes
  Proj51Point Proj51Valid proj51Bytes
  Completed51Point Completed51Valid completed51Bytes
  ProjNiels51 ProjNiels51Valid projNiels51Bytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsDefs (
  fe51MulSpec projDoubleSym projDoubleSpec edAddProjNielsSym edAddProjNielsSpec
  ProjNielsNafTable8 projNielsTableBytes nafLookup5FromSpec
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsMath (
  fe51EdD2 fe51EdD2_tight completedAsExtended_valid bv64_sub_add_eq bv64_zext32_trunc32_shr51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsModelsAdd (
  lit_bias16_k lit_mask51
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromBase (
  roData_edD2_ent ed51Valid_onCurve ed51Valid_T_wide completed51Valid_wide
  edAsProj_valid edAsProjNiels_addXY_valid edSmul_one_eq edAdd_two_edSmul_naf ab_slot_bnd
  ptsTo_fe51_u64x5 ptsTo_fe51_u128x2_u64 ptsTo_ed51Bytes_4 ptsTo_completed51Bytes_4
  ptsTo_proj51Bytes_3 ptsTo_projNiels51_10u128 length_projNielsTableBytes
  projNielsTableBytes_singleton ptsTo_projNielsTable_append
  ptsToUninit_160_5x32 ptsToUninit_160_10x16 ptsToUninit_160_4x40 ptsToUninit_120_3x40
  ptsToUninit_80_10x8 ptsToUninit_80_5x16 ptsToUninit_40_16_16_8 ptsToUninit_40_5x8
  ptsToUninit_32_2x16 bupd_ptsTo_uninit bupd_cons
  irFnOk_abiSret1 irReaches_nat_loop_tail irReaches_condBr_bupd
  bias16_0_lit_eq mod64_51_eq
)

/-- Call-site byte offsets in `NafLookupTable5<ProjectiveNielsPoint>::from` (13 calls). -/
@[expose] def nafLookup5FromCallOffsets : List Nat :=
  [0xf0, 0x2cc, 0x2e0, 0x2f0, 0x300, 0x310, 0x32c, 0x340, 0x354, 0x364, 0x374, 0x44c, 0x4d0]

attribute [local irreducible]
  Ed51Valid Proj51Valid Completed51Valid ProjNiels51Valid ProjNielsNafTable8 edSmul edOnCurve

local macro (priority := high) "ir_steps_q" : tactic =>
  `(tactic| (
    try dsimp only [VDec.IR.wpBlock, List.reverse, List.reverseAux, List.append]
    repeat (first | ir_step_q | ir_step_mem)
    try (
      (first
        | apply VDec.IR.wpOps_nil_jump_intro
        | apply VDec.IR.wpOps_nil_condBr_intro
        | apply VDec.IR.wpOps_nil_ret_intro
        | apply VDec.IR.wpOps.nil)
      try dsimp only [VDec.IR.evalPureOp, VDec.IR.evalCond, VDec.IR.envGet, VDec.IR.envGetList,
        VDec.IR.Val.as64, VDec.IR.Val.as32, VDec.IR.Val.as128, VDec.IR.Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

private abbrev nafAtom :=
  rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom

private def nafCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl edwardsNaf5FromMachCFG.symSigs [
    fun s => ∃ dst src dIn p Q, s = VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dIn p Q),
    fun s => ∃ dst pA pB dA dB a b, s = VDec.Lift.abiCallSpecSret 2 0 (fe51MulSpec dst pA pB dA dB a b),
    fun s => ∃ dst sPtr oPtr dS dO p n Q R, s = VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R),
    fun s => ∃ dq srcBs, s = VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec dq srcBs),
    fun _ => False
  ]

private theorem zext64_19_eq : BitVec.zeroExtend 64 (19#32 : BitVec 32) = 19#64 := by decide

private theorem bv64_mul160_succ (k : Nat) :
    BitVec.ofNat 64 (160 * k) + 160#64 = BitVec.ofNat 64 (160 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mul_add, Nat.add_mod]

private theorem naf_relocs_mem :
    ∀ r ∈ nafAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) → r.offset ∈ nafLookup5FromCallOffsets := by
  decide

private theorem uninit1936_init_split (p : BitVec 64) :
    ptsToUninit p 1936 =
      (ptsToUninit p 160 ∗ ptsToUninit (p + 160#64) 160 ∗ ptsToUninit (p + 320#64) 160 ∗
       ptsToUninit (p + 480#64) 160 ∗ ptsToUninit (p + 640#64) 160 ∗ ptsToUninit (p + 800#64) 160 ∗
       ptsToUninit (p + 960#64) 160 ∗ ptsToUninit (p + 1120#64) 160 ∗
       ptsToUninit (p + 1280#64) 160 ∗ ptsToUninit (p + 1440#64) 160 ∗
       ptsToUninit (p + 1600#64) 120 ∗ ptsToUninit (p + 1720#64) 40 ∗
       ptsToUninit (p + 1760#64) 80 ∗ ptsToUninit (p + 1840#64) 32 ∗
       ptsToUninit (p + 1872#64) 8 ∗ ptsToUninit (p + 1880#64) 40 ∗
       ptsToUninit (p + 1920#64) 16) := by
  rw [show (1936 : Nat) = 160 + (160 + (160 + (160 + (160 + (160 + (160 + (160 +
      (160 + (160 + (120 + (40 + (80 + (32 + (8 + (40 + 16))))))))))))))) from rfl]
  iterate 16 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit160_1760_split (p : BitVec 64) :
    ptsToUninit (p + 1760#64) 160 =
      (ptsToUninit (p + 1760#64) 80 ∗ ptsToUninit (p + 1840#64) 32 ∗
       ptsToUninit (p + 1872#64) 8 ∗ ptsToUninit (p + 1880#64) 40) := by
  rw [show (160 : Nat) = 80 + (32 + (8 + 40)) from rfl]
  iterate 3 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit1120_7x160 (p : BitVec 64) :
    ptsToUninit (p + 160#64) 1120 =
      (ptsToUninit (p + 160#64) 160 ∗ ptsToUninit (p + 320#64) 160 ∗ ptsToUninit (p + 480#64) 160 ∗
       ptsToUninit (p + 640#64) 160 ∗ ptsToUninit (p + 800#64) 160 ∗ ptsToUninit (p + 960#64) 160 ∗
       ptsToUninit (p + 1120#64) 160) := by
  rw [show (1120 : Nat) = 160 + (160 + (160 + (160 + (160 + (160 + 160))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit496_from_blk1 (p : BitVec 64) :
    ptsToUninit (p + 1440#64) 496 =
      (ptsToUninit (p + 1440#64) 160 ∗ ptsToUninit (p + 1600#64) 120 ∗
       ptsToUninit (p + 1720#64) 40 ∗ ptsToUninit (p + 1760#64) 160 ∗
       ptsToUninit (p + 1920#64) 16) := by
  rw [show (496 : Nat) = 160 + (120 + (40 + (160 + 16))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem uninit496_loop_split (p : BitVec 64) :
    ptsToUninit (p + 1440#64) 496 =
      (ptsToUninit (p + 1440#64) 80 ∗ ptsToUninit (p + 1520#64) 32 ∗
       ptsToUninit (p + 1552#64) 8 ∗ ptsToUninit (p + 1560#64) 40 ∗
       ptsToUninit (p + 1600#64) 160 ∗ ptsToUninit (p + 1760#64) 160 ∗
       ptsToUninit (p + 1920#64) 16) := by
  rw [show (496 : Nat) = 80 + (32 + (8 + (40 + (160 + (160 + 16))))) from rfl]
  iterate 6 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

private theorem wpOps_call_mul {pl ab argIdxs rest env P R dst pA pB dqA dqB a b kCont}
    (ha : Fe51Wide a) (hb : Fe51Wide b)
    (hdst : dst.toNat + 40 ≤ 2 ^ 64) (hpA : pA.toNat + 40 ≤ 2 ^ 64) (hpB : pB.toNat + 40 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 pA, .i64 pB] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 40 ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R)
    (hnext : ∀ t : Fe51, Fe51Tight t → Field51Base.fe51ToFp t = VerifiedLibraries.Common.fpMul (Field51Base.fe51ToFp a) (Field51Base.fe51ToFp b) →
      VDec.IR.wpOps (nafCallees pl) ab rest env
        (ptsTo dst .full (fe51Bytes t) ∗ ptsTo pA dqA (fe51Bytes a) ∗ ptsTo pB dqB (fe51Bytes b) ∗ R) kCont) :
    VDec.IR.wpOps (nafCallees pl) ab (.call 1 argIdxs 0 :: rest) env P kCont := by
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

private theorem wpOps_call_double {pl ab argIdxs rest env P R dst src dqIn p Q kCont}
    (hp : Proj51Valid p Q)
    (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hsrc : src.toNat + 120 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 src] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo src dqIn (proj51Bytes p) ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Q) →
      VDec.IR.wpOps (nafCallees pl) ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo src dqIn (proj51Bytes p) ∗ R) kCont) :
    VDec.IR.wpOps (nafCallees pl) ab (.call 0 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 1 0 (projDoubleSpec dst src dqIn p Q))
    (R := R) ⟨dst, src, dqIn, p, Q, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [projDoubleSpec]
    have hpre : dst = dst ∧ src = src ∧ Proj51Valid p Q ∧ dst.toNat + 160 ≤ 2 ^ 64 ∧ src.toNat + 120 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, hp, hdst, hsrc⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hpre hent) (by sep_perm)
  · rw [hargs]; ir_abi_simp; dsimp only [projDoubleSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc)

private theorem wpOps_call_addProj {pl ab argIdxs rest env P R dst sPtr oPtr dqS dqO p n Q Rpt kCont}
    (hp : Ed51Valid p Q) (hn : ProjNiels51Valid n Rpt)
    (hdst : dst.toNat + 160 ≤ 2 ^ 64) (hs : sPtr.toNat + 160 ≤ 2 ^ 64) (ho : oPtr.toNat + 160 ≤ 2 ^ 64)
    (hargs : VDec.IR.envGetList env argIdxs = [.i64 dst, .i64 sPtr, .i64 oPtr] := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, BitVec.zero_or, BitVec.add_zero])
    (hent : P ⊢ ptsToUninit dst 160 ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n) ∗ R)
    (hnext : ∀ c : Completed51Point, Completed51Valid c (edAdd Q Rpt) →
      VDec.IR.wpOps (nafCallees pl) ab rest env
        (ptsTo dst .full (completed51Bytes c) ∗ ptsTo sPtr dqS (ed51Bytes p) ∗ ptsTo oPtr dqO (projNiels51Bytes n) ∗ R) kCont) :
    VDec.IR.wpOps (nafCallees pl) ab (.call 2 argIdxs 0 :: rest) env P kCont := by
  refine VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpecSret 2 0 (edAddProjNielsSpec dst sPtr oPtr dqS dqO p n Q Rpt))
    (R := R) ⟨dst, sPtr, oPtr, dqS, dqO, p, n, Q, Rpt, rfl⟩ ?_ ?_
  · rw [hargs]; ir_abi_simp; dsimp only [edAddProjNielsSpec]
    have hpre : dst = dst ∧ sPtr = sPtr ∧ oPtr = oPtr ∧ Ed51Valid p Q ∧ ProjNiels51Valid n Rpt ∧
        dst.toNat + 160 ≤ 2 ^ 64 ∧ sPtr.toNat + 160 ≤ 2 ^ 64 ∧ oPtr.toNat + 160 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, rfl, hp, hn, hdst, hs, ho⟩
    exact Entails.trans (AtomSep.pure_sepConj_intro_left hpre hent) (by sep_perm)
  · rw [hargs]; ir_abi_simp; dsimp only [edAddProjNielsSpec]
    refine VDec.IR.wpOps.conseq (by sep_perm) ?_
    rw [AtomSep.sepExists_sepConj_left]; apply VDec.IR.wpOps_exists_left; intro c
    rw [sepConj_assoc]; apply VDec.IR.wpOps_pure_left; intro hc
    exact VDec.IR.wpOps.conseq (by sep_perm) (hnext c hc)

set_option maxHeartbeats 1600000 in
/-- Unified-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
      pl)
    (hro_d2 : ctx ⊢ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
    (hmul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctx (fe51MulSpec dst pA pB dA dB a b))
    (hdouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctx (projDoubleSpec dst src dIn p Q))
    (hadd_proj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctx
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hmemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      ctx
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) := by
  have hdup : ctx ⊢ ctx ∗ RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl :=
    Entails.trans (Entails.of_eq (AtomSep.pers_dup ctx)) (sepConj_mono_right ctx hro_d2)
  refine AbiCallOk.mono_ctx hdup (AbiCallOk.absorb_pers_ctx ?_)
  have hcallees : VDec.Lift.CalleeAbiEnv onExit nafAtom pl ctx 576
      edwardsNaf5FromMachCFG.symSigs (nafCallees pl) edwardsNaf5FromMachCFG.sretSyms :=
    VDec.Lift.calleeAbiEnv_ofList fun i _ h => by
      match i with
      | 0 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨dst, src, dIn, p, Q, hs⟩ =>
            ⟨_, hs, {}, by dsimp [projDoubleSpec]; decide, hdouble dst src dIn p Q⟩)
      | 1 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨dst, pA, pB, dA, dB, a, b, hs⟩ =>
            ⟨_, hs, {}, by dsimp [fe51MulSpec]; decide, hmul dst pA pB dA dB a b⟩)
      | 2 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi_sret rfl
          (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨dst, sPtr, oPtr, dS, dO, p, n, Q, R, hs⟩ =>
            ⟨_, hs, {}, by dsimp [edAddProjNielsSpec]; decide, hadd_proj dst sPtr oPtr dS dO p n Q R⟩)
      | 3 =>
        cases h
        exact VDec.Lift.calleeEntryOk_abi rfl
          (fun r hr hk _ => hven r.offset (naf_relocs_mem r hr hk))
          (fun _ ⟨dq, srcBs, hs⟩ =>
            ⟨_, hs, {}, by dsimp [memcpyUninitSpec]; decide, hmemcpy dq srcBs⟩)
      | 4 =>
        cases h
        exact VDec.Lift.calleeEntryOk_data
      | _ + 5 => cases h
  refine VDec.Lift.liftFnAtom_abi_sret_sound
    nafAtom edwardsNaf5FromMachCFG
    { edwardsNaf5FromHints with layout := { edwardsNaf5FromHints.layout with maxCalleeStack := 576 } }
    edwardsNaf5FromIR (nafCallees pl)
    (AbiSpec.withPersCtx (RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl)
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P))
    1 0 hcode
    (VDec.Lift.checkFnDecompiled_withMaxCalleeStack 576 edwardsNaf5From_decompiled)
    (VDec.Lift.allBlockIn64_withMaxCalleeStack 576 edwardsNaf5From_all64)
    rfl rfl rfl (by dsimp [AbiSpec.withPersCtx, nafLookup5FromSpec]; decide) {} hcallees ?_
  apply irFnOk_abiSret1; intro ab a8 a0
  have halloc : VDec.IR.allocasUninit ab edwardsNaf5FromIR.allocas 0 = ptsToUninit (ab 0) 1936 ∗ emp := rfl
  dsimp only [AbiSpec.withPersCtx, nafLookup5FromSpec]
  rw [halloc]
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜a8 = outPtr ∧ a0 = selfPtr ∧ Ed51Valid pt P ∧
        outPtr.toNat + 1280 ≤ 2 ^ 64 ∧ selfPtr.toNat + 160 ≤ 2 ^ 64⌝ ∗
      RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
      ptsToUninit (ab 0) 1936 ∗ ptsToUninit outPtr 1280 ∗ ptsTo selfPtr dqSelf (ed51Bytes pt))
    (by sep_perm) ?_
  apply VDec.IR.IRReaches.pure_left; rintro ⟨rfl, rfl, hpt, hout_bnd, hself_bnd⟩
  have hP : edOnCurve P = true := ed51Valid_onCurve hpt
  let d2Addr := pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom.id
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜d2Addr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      ptsToUninit (ab 0) 1936 ∗ ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (Entails.trans (sepConj_mono_left _ (roData_edD2_ent pl)) (by sep_perm)) ?_
  apply VDec.IR.IRReaches.pure_left; intro hd2_bnd
  refine VDec.IR.IRReaches.ptsToUninit_va_bound (len := 1936) (by decide) fun hab_bnd => ?_
  have hself120_bnd : (a0 + 120#64).toNat + 40 ≤ 2 ^ 64 := by
    have := a0.isLt; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  -- Block 0: compute `n0 = P.as_projective_niels()` and start broadcasting into slots 0..7
  ir_enter
  apply VDec.IR.wpOps.conseq (Q :=
      ptsToU64 a0 dqSelf pt.X.l0 ∗ ptsToU64 (a0 + 8#64) dqSelf pt.X.l1 ∗
      ptsToU64 (a0 + 16#64) dqSelf pt.X.l2 ∗ ptsToU64 (a0 + 24#64) dqSelf pt.X.l3 ∗
      ptsToU64 (a0 + 32#64) dqSelf pt.X.l4 ∗
      ptsToU64 (a0 + 40#64) dqSelf pt.Y.l0 ∗ ptsToU64 (a0 + 48#64) dqSelf pt.Y.l1 ∗
      ptsToU64 (a0 + 56#64) dqSelf pt.Y.l2 ∗ ptsToU64 (a0 + 64#64) dqSelf pt.Y.l3 ∗
      ptsToU64 (a0 + 72#64) dqSelf pt.Y.l4 ∗
      ptsToU128 (a0 + 80#64) dqSelf (pt.Z.l1 ++ pt.Z.l0) ∗
      ptsToU128 (a0 + 96#64) dqSelf (pt.Z.l3 ++ pt.Z.l2) ∗
      ptsToU64 (a0 + 112#64) dqSelf pt.Z.l4 ∗
      ptsTo (a0 + 120#64) dqSelf (fe51Bytes pt.T) ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit (ab 0) 160 ∗ ptsToUninit (ab 0 + 160#64) 160 ∗ ptsToUninit (ab 0 + 320#64) 160 ∗
      ptsToUninit (ab 0 + 480#64) 160 ∗ ptsToUninit (ab 0 + 640#64) 160 ∗ ptsToUninit (ab 0 + 800#64) 160 ∗
      ptsToUninit (ab 0 + 960#64) 160 ∗ ptsToUninit (ab 0 + 1120#64) 160 ∗
      ptsToUninit (ab 0 + 1280#64) 160 ∗ ptsToUninit (ab 0 + 1440#64) 160 ∗
      ptsToUninit (ab 0 + 1600#64) 16 ∗ ptsToUninit (ab 0 + 1616#64) 16 ∗ ptsToUninit (ab 0 + 1632#64) 8 ∗
      ptsToUninit (ab 0 + 1640#64) 16 ∗ ptsToUninit (ab 0 + 1656#64) 16 ∗ ptsToUninit (ab 0 + 1672#64) 8 ∗
      ptsToUninit (ab 0 + 1680#64) 16 ∗ ptsToUninit (ab 0 + 1696#64) 16 ∗ ptsToUninit (ab 0 + 1712#64) 8 ∗
      ptsToUninit (ab 0 + 1720#64) 40 ∗
      ptsToUninit (ab 0 + 1760#64) 16 ∗ ptsToUninit (ab 0 + 1776#64) 16 ∗ ptsToUninit (ab 0 + 1792#64) 16 ∗
      ptsToUninit (ab 0 + 1808#64) 16 ∗ ptsToUninit (ab 0 + 1824#64) 16 ∗
      ptsToUninit (ab 0 + 1840#64) 16 ∗ ptsToUninit (ab 0 + 1856#64) 16 ∗ ptsToUninit (ab 0 + 1872#64) 8 ∗
      ptsToUninit (ab 0 + 1880#64) 40 ∗ ptsToUninit (ab 0 + 1920#64) 16 ∗
      ptsToUninit a8 1280)
  · rw [ptsTo_ed51Bytes_4 a0 dqSelf pt, ptsTo_fe51_u64x5 a0 dqSelf pt.X,
        ptsTo_fe51_u64x5 (a0 + 40#64) dqSelf pt.Y, ptsTo_fe51_u128x2_u64 (a0 + 80#64) dqSelf pt.Z,
        uninit1936_init_split (ab 0), ptsToUninit_120_3x40 (ab 0 + 1600#64),
        ptsToUninit_80_5x16 (ab 0 + 1760#64), ptsToUninit_32_2x16 (ab 0 + 1840#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_40_16_16_8 (ab 0 + 1600#64), ptsToUninit_40_16_16_8 (ab 0 + 1640#64),
        ptsToUninit_40_16_16_8 (ab 0 + 1680#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_steps_q
  -- Call 0 in BLK 0: `T2d0 = pt.T * edD2` into `ab+1880`
  apply wpOps_call_mul (dst := ab 0 + 1880#64) (pA := a0 + 120#64) (pB := d2Addr)
    (a := pt.T) (b := fe51EdD2) (dqA := dqSelf) (dqB := .discarded)
    (ed51Valid_T_wide hpt) fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) hself120_bnd hd2_bnd
    (hargs := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, nafCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsNaf5FromMachCFG, LinkPlacement.targetBase, d2Addr]; rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d0 hT2d0_t hT2d0_fp
  let n0 : ProjNiels51 := ⟨fe51Add pt.X pt.Y, fe51Sub pt.Y pt.X, pt.Z, T2d0⟩
  have hn0 : ProjNiels51Valid n0 P := edAsProjNiels_addXY_valid hpt hT2d0_t hT2d0_fp
  -- Unfold `T2d0` to 5×u64 and slots 0..7 to 10×16 so `ir_steps_q` finishes BLK 0 + BLK 1 up to `ProjectivePoint::double`
  conv =>
    arg 5
    rw [ptsTo_fe51_u64x5 (ab 0 + 1880#64) .full T2d0,
        ptsToUninit_160_10x16 (ab 0), ptsToUninit_160_10x16 (ab 0 + 160#64),
        ptsToUninit_160_10x16 (ab 0 + 320#64), ptsToUninit_160_10x16 (ab 0 + 480#64),
        ptsToUninit_160_10x16 (ab 0 + 640#64), ptsToUninit_160_10x16 (ab 0 + 800#64),
        ptsToUninit_160_10x16 (ab 0 + 960#64), ptsToUninit_160_10x16 (ab 0 + 1120#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps_q
  -- Block 1: finish broadcast + copy `P.as_projective()` to `ab+1600..1720`, then call `ProjectivePoint::double`
  ir_enter; ir_steps_q
  -- Fold slot 0, `self`, `P.as_projective()` (`ab+1600..1720`), reclaim slots 1..7 & `ab+1760..1920` before `double`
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
  let pProj : Proj51Point := ⟨pt.X, pt.Y, pt.Z⟩
  have hproj_eq :
      (ptsToU128 (ab 0 + 1600#64) .full (pt.X.l1 ++ pt.X.l0) ∗
       ptsToU128 (ab 0 + 1616#64) .full (pt.X.l3 ++ pt.X.l2) ∗
       ptsToU64 (ab 0 + 1632#64) .full pt.X.l4 ∗
       ptsToU128 (ab 0 + 1640#64) .full (pt.Y.l1 ++ pt.Y.l0) ∗
       ptsToU128 (ab 0 + 1656#64) .full (pt.Y.l3 ++ pt.Y.l2) ∗
       ptsToU64 (ab 0 + 1672#64) .full pt.Y.l4 ∗
       ptsToU128 (ab 0 + 1680#64) .full (pt.Z.l1 ++ pt.Z.l0) ∗
       ptsToU128 (ab 0 + 1696#64) .full (pt.Z.l3 ++ pt.Z.l2) ∗
       ptsToU64 (ab 0 + 1712#64) .full pt.Z.l4) =
      ptsTo (ab 0 + 1600#64) .full (proj51Bytes pProj) := by
    rw [ptsTo_proj51Bytes_3 (ab 0 + 1600#64) .full pProj,
        ptsTo_fe51_u128x2_u64 (ab 0 + 1600#64) .full pt.X,
        ptsTo_fe51_u128x2_u64 (ab 0 + 1600#64 + 40#64) .full pt.Y,
        ptsTo_fe51_u128x2_u64 (ab 0 + 1600#64 + 80#64) .full pt.Z]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  apply VDec.IR.wpOps_bupd (Q :=
    ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
    ptsToUninit (ab 0 + 160#64) 1120 ∗
    ptsToUninit (ab 0 + 1280#64) 160 ∗ ptsToUninit (ab 0 + 1440#64) 160 ∗
    ptsTo (ab 0 + 1600#64) .full (proj51Bytes pProj) ∗ ptsToUninit (ab 0 + 1720#64) 40 ∗
    ptsToUninit (ab 0 + 1760#64) 160 ∗ ptsToUninit (ab 0 + 1920#64) 16 ∗
    ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
    ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
  · rw [← hslot0_eq, ← hself_eq, ← hproj_eq, uninit1120_7x160 (ab 0), uninit160_1760_split (ab 0),
        ptsToUninit_160_10x16 (ab 0 + 160#64), ptsToUninit_160_10x16 (ab 0 + 320#64),
        ptsToUninit_160_10x16 (ab 0 + 480#64), ptsToUninit_160_10x16 (ab 0 + 640#64),
        ptsToUninit_160_10x16 (ab 0 + 800#64), ptsToUninit_160_10x16 (ab 0 + 960#64),
        ptsToUninit_160_10x16 (ab 0 + 1120#64), ptsToUninit_80_10x8 (ab 0 + 1760#64),
        ptsToUninit_32_2x16 (ab 0 + 1840#64), ptsToUninit_40_5x8 (ab 0 + 1880#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, n0, fe51Add, fe51Sub, Field51Base.fe51WeakReduce,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_19_eq,
      BitVec.add_comm pt.Y.l0, BitVec.add_comm pt.Y.l1,
      BitVec.add_comm pt.Y.l2, BitVec.add_comm pt.Y.l3, BitVec.add_comm pt.Y.l4]
    sep_frame
  -- Call 1: `c2 = ProjectivePoint::double(P.as_projective())` into `ab+1760`
  apply wpOps_call_double (dst := ab 0 + 1760#64) (src := ab 0 + 1600#64) (dqIn := .full)
    (p := pProj) (Q := P) (edAsProj_valid hpt)
    (ab_slot_bnd hab_bnd (off := 1760) (by decide)) (ab_slot_bnd hab_bnd (off := 1600) (by decide))
    (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro c2 hc2
  obtain ⟨hc2X, hc2Y, hc2Z, hc2T⟩ := completed51Valid_wide hc2
  conv =>
    arg 5
    rw [ptsTo_completed51Bytes_4 (ab 0 + 1760#64) .full c2, ptsToUninit_160_4x40 (ab 0 + 1280#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Calls 2..5: `pt2 = c2.as_extended()` (`2·P`) into `ab+1280..1440`
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1280#64) (pA := ab 0 + 1760#64) (pB := ab 0 + 1880#64)
    (a := c2.X) (b := c2.T) (dqA := .full) (dqB := .full) hc2X hc2T
    (ab_slot_bnd hab_bnd (off := 1280) (by decide)) (ab_slot_bnd hab_bnd (off := 1760) (by decide))
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro X2 hX2_t hX2_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1320#64) (pA := ab 0 + 1800#64) (pB := ab 0 + 1840#64)
    (a := c2.Y) (b := c2.Z) (dqA := .full) (dqB := .full) hc2Y hc2Z
    (ab_slot_bnd hab_bnd (off := 1320) (by decide)) (ab_slot_bnd hab_bnd (off := 1800) (by decide))
    (ab_slot_bnd hab_bnd (off := 1840) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Y2 hY2_t hY2_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1360#64) (pA := ab 0 + 1840#64) (pB := ab 0 + 1880#64)
    (a := c2.Z) (b := c2.T) (dqA := .full) (dqB := .full) hc2Z hc2T
    (ab_slot_bnd hab_bnd (off := 1360) (by decide)) (ab_slot_bnd hab_bnd (off := 1840) (by decide))
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Z2 hZ2_t hZ2_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1400#64) (pA := ab 0 + 1760#64) (pB := ab 0 + 1800#64)
    (a := c2.X) (b := c2.Y) (dqA := .full) (dqB := .full) hc2X hc2Y
    (ab_slot_bnd hab_bnd (off := 1400) (by decide)) (ab_slot_bnd hab_bnd (off := 1760) (by decide))
    (ab_slot_bnd hab_bnd (off := 1800) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro T2 hT2_t hT2_fp
  let pt2 : Ed51Point := ⟨X2, Y2, Z2, T2⟩
  have hpt2 : Ed51Valid pt2 (edAdd P P) :=
    completedAsExtended_valid hc2 hX2_t hY2_t hZ2_t hT2_t hX2_fp hY2_fp hZ2_fp hT2_fp
  iterate 3 (apply VDec.IR.wpOps_pure_intro)
  apply VDec.IR.wpOps_nil_jump_intro
  simp only [VDec.IR.evalPureOp, VDec.IR.envGet, VDec.IR.envGetList, VDec.IR.Val.as64, BitVec.zero_or]
  -- Fold `pt2` at `ab+1280..1440` and reclaim `ab+1440..1936` (`496`B) before entering Block 2 loop
  have hpt2_eq :
      (ptsTo (ab 0 + 1280#64) .full (fe51Bytes X2) ∗ ptsTo (ab 0 + 1320#64) .full (fe51Bytes Y2) ∗
       ptsTo (ab 0 + 1360#64) .full (fe51Bytes Z2) ∗ ptsTo (ab 0 + 1400#64) .full (fe51Bytes T2)) =
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) := by
    rw [ptsTo_ed51Bytes_4 (ab 0 + 1280#64) .full pt2]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl
  apply VDec.IR.IRReaches.bupd (P' :=
    ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
    ptsToUninit (ab 0 + 160#64) 1120 ∗
    ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
    ptsToUninit (ab 0 + 1440#64) 496 ∗
    ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
    ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
  · rw [← hpt2_eq, uninit496_from_blk1 (ab 0), ptsToUninit_160_4x40 (ab 0 + 1760#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_frame <;> simp [length_fe51Bytes, LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.length_proj51Bytes]
  -- Block 2: loop filling slots 1..7 with `(2*j + 1)·P` via `irReaches_nat_loop_tail`
  refine VDec.IR.IRReaches.conseq (P' :=
      ⌜1 ≤ ([n0] : List ProjNiels51).length ∧ ([n0] : List ProjNiels51).length ≤ 7 ∧
        ∀ j (hj : j < ([n0] : List ProjNiels51).length),
          ProjNiels51Valid ([n0] : List ProjNiels51)[j] (edSmul (2 * j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes [n0]) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ([n0] : List ProjNiels51).length)) (160 * (8 - ([n0] : List ProjNiels51).length)) ∗
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
      ptsToUninit (ab 0 + 1440#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    (AtomSep.pure_sepConj_intro_left
      ⟨by simp, by simp, fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simpa [edSmul_one_eq hP] using hn0⟩ Entails.rfl) ?_
  rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (160 * (([n0] : List ProjNiels51).length - 1)) from rfl]
  refine irReaches_nat_loop_tail (α := List ProjNiels51)
    (measure := fun ns => 7 - ns.length)
    (argsOf := fun ns => [.i64 (BitVec.ofNat 64 (160 * (ns.length - 1))), .i64 a8])
    (invOf := fun ns =>
      ⌜1 ≤ ns.length ∧ ns.length ≤ 7 ∧
        ∀ j (hj : j < ns.length), ProjNiels51Valid ns[j] (edSmul (2 * j + 1) P)⌝ ∗
      ptsTo (ab 0) .full (projNielsTableBytes ns) ∗
      ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * ns.length)) (160 * (8 - ns.length)) ∗
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
      ptsToUninit (ab 0 + 1440#64) 496 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
      ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
    ?_ [n0]
  intro ns ih
  apply VDec.IR.IRReaches.pure_left; rintro ⟨hge1, hle7, hvalid⟩
  let k := ns.length - 1
  have hk_len : ns.length = k + 1 := by omega
  have hns_split : ns = ns.dropLast ++ [ns[k]'(by omega)] := by
    rw [List.dropLast_eq_take]
    have h1 := List.take_add_one (l := ns) (i := k)
    have h2 : ns.take (k + 1) = ns := List.take_of_length_le (by omega)
    rw [h2, List.getElem?_eq_getElem (by omega)] at h1
    simpa [k] using h1
  let prev := ns[k]'(by omega)
  have hprev : ProjNiels51Valid prev (edSmul (2 * k + 1) P) := hvalid k (by omega)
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
      ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
      ptsToUninit (ab 0 + 1440#64) 80 ∗ ptsToUninit (ab 0 + 1520#64) 16 ∗ ptsToUninit (ab 0 + 1536#64) 16 ∗
      ptsToUninit (ab 0 + 1552#64) 8 ∗ ptsToUninit (ab 0 + 1560#64) 40 ∗
      ptsToUninit (ab 0 + 1600#64) 160 ∗ ptsToUninit (ab 0 + 1760#64) 160 ∗
      ptsToUninit (ab 0 + 1920#64) 16 ∗
      ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt))
  · rw [htab_split, hrem_split, uninit496_loop_split (ab 0), ptsToUninit_32_2x16 (ab 0 + 1520#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_perm
  ir_steps_q
  -- Call 1: `c = (2·P) + table[k]` into `ab+1760`
  have hk_slot_bnd : (ab 0 + BitVec.ofNat 64 (160 * k)).toNat + 160 ≤ 2 ^ 64 :=
    ab_slot_bnd hab_bnd (off := 160 * k) (sz := 160) (by omega)
  apply wpOps_call_addProj (dst := ab 0 + 1760#64) (sPtr := ab 0 + 1280#64)
    (oPtr := ab 0 + BitVec.ofNat 64 (160 * k)) (dqS := .full) (dqO := .full)
    (p := pt2) (n := prev) (Q := edAdd P P) (Rpt := edSmul (2 * k + 1) P)
    hpt2 hprev (ab_slot_bnd hab_bnd (off := 1760) (by decide))
    (ab_slot_bnd hab_bnd (off := 1280) (by decide)) hk_slot_bnd
    (hargs := by simp [VDec.IR.envGetList, VDec.IR.envGet, k])
    (hent := by sep_frame; exact Entails.rfl)
  intro c hc
  obtain ⟨hcX, hcY, hcZ, hcT⟩ := completed51Valid_wide hc
  conv =>
    arg 5
    rw [ptsTo_completed51Bytes_4 (ab 0 + 1760#64) .full c, ptsToUninit_160_4x40 (ab 0 + 1600#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Calls 2..5: `c.as_extended()` into `ab+1600..1760`
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1600#64) (pA := ab 0 + 1760#64) (pB := ab 0 + 1880#64)
    (a := c.X) (b := c.T) (dqA := .full) (dqB := .full) hcX hcT
    (ab_slot_bnd hab_bnd (off := 1600) (by decide)) (ab_slot_bnd hab_bnd (off := 1760) (by decide))
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro X' hX'_t hX'_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1640#64) (pA := ab 0 + 1800#64) (pB := ab 0 + 1840#64)
    (a := c.Y) (b := c.Z) (dqA := .full) (dqB := .full) hcY hcZ
    (ab_slot_bnd hab_bnd (off := 1640) (by decide)) (ab_slot_bnd hab_bnd (off := 1800) (by decide))
    (ab_slot_bnd hab_bnd (off := 1840) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Y' hY'_t hY'_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1680#64) (pA := ab 0 + 1840#64) (pB := ab 0 + 1880#64)
    (a := c.Z) (b := c.T) (dqA := .full) (dqB := .full) hcZ hcT
    (ab_slot_bnd hab_bnd (off := 1680) (by decide)) (ab_slot_bnd hab_bnd (off := 1840) (by decide))
    (ab_slot_bnd hab_bnd (off := 1880) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro Z' hZ'_t hZ'_fp
  ir_steps_q
  apply wpOps_call_mul (dst := ab 0 + 1720#64) (pA := ab 0 + 1760#64) (pB := ab 0 + 1800#64)
    (a := c.X) (b := c.Y) (dqA := .full) (dqB := .full) hcX hcY
    (ab_slot_bnd hab_bnd (off := 1720) (by decide)) (ab_slot_bnd hab_bnd (off := 1760) (by decide))
    (ab_slot_bnd hab_bnd (off := 1800) (by decide)) (hargs := rfl) (hent := by sep_frame; exact Entails.rfl)
  intro T' hT'_t hT'_fp
  let pt' : Ed51Point := ⟨X', Y', Z', T'⟩
  have hpt' : Ed51Valid pt' (edSmul (2 * (k + 1) + 1) P) := by
    rw [← edAdd_two_edSmul_naf hP k (by omega)]
    exact completedAsExtended_valid hc hX'_t hY'_t hZ'_t hT'_t hX'_fp hY'_fp hZ'_fp hT'_fp
  -- Unfold `X', Y', Z'` and `ab+1440..1520` (10×8) for `as_projective_niels` + copy into `table[k+1]`
  conv =>
    arg 5
    rw [ptsTo_fe51_u64x5 (ab 0 + 1600#64) .full X', ptsTo_fe51_u64x5 (ab 0 + 1640#64) .full Y',
        ptsTo_fe51_u128x2_u64 (ab 0 + 1680#64) .full Z', ptsToUninit_80_10x8 (ab 0 + 1440#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  ir_steps_q
  -- Call 6: `T2d' = T' * edD2` into `ab+1560`
  apply wpOps_call_mul (dst := ab 0 + 1560#64) (pA := ab 0 + 1720#64) (pB := d2Addr)
    (a := T') (b := fe51EdD2) (dqA := .full) (dqB := .discarded)
    hT'_t.toWide fe51EdD2_tight.toWide
    (ab_slot_bnd hab_bnd (off := 1560) (by decide)) (ab_slot_bnd hab_bnd (off := 1720) (by decide)) hd2_bnd
    (hargs := by
      simp [VDec.IR.envGetList, VDec.IR.envGet, nafCallees, VDec.Lift.calleeEnvOfList,
        VDec.Lift.symAddrOfSigs, edwardsNaf5FromMachCFG, LinkPlacement.targetBase, d2Addr]; rfl)
    (hent := by sep_frame; exact Entails.rfl)
  intro T2d' hT2d'_t hT2d'_fp
  let nNext : ProjNiels51 := ⟨fe51Add X' Y', fe51Sub Y' X', Z', T2d'⟩
  have hnNext : ProjNiels51Valid nNext (edSmul (2 * (k + 1) + 1) P) :=
    edAsProjNiels_addXY_valid hpt' hT2d'_t hT2d'_fp
  conv =>
    arg 5
    rw [ptsTo_fe51_u64x5 (ab 0 + 1560#64) .full T2d',
        ← BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (160 * k)) 160#64,
        ptsToUninit_160_5x32 (ab 0 + BitVec.ofNat 64 (160 * k) + 160#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    simp only [← BitVec.add_assoc (ab 0) (BitVec.ofNat 64 (160 * k))]
  ir_steps_q
  -- Fold `table[k+1]` into `projNielsTableBytes (ns ++ [nNext])` and reclaim scratch `ab+1440..1936`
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
      ProjNiels51Valid (ns ++ [nNext])[j] (edSmul (2 * j + 1) P) := by
    intro j hj
    by_cases hlt : j < ns.length
    · simpa [List.getElem_append_left hlt] using hvalid j hlt
    · have heq : j = ns.length := by simp at hj; omega
      subst heq; simpa [hk_len] using hnNext
  refine irReaches_condBr_bupd (Q :=
    ptsTo (ab 0) .full (projNielsTableBytes (ns ++ [nNext])) ∗
    ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1))) ∗
    ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
    ptsToUninit (ab 0 + 1440#64) 496 ∗
    ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗
    ptsToUninit a8 1280 ∗ ptsTo a0 dqSelf (ed51Bytes pt)) ?_ ?_ ?_
  · rw [← htab_join, uninit496_loop_split (ab 0), ptsToUninit_160_4x40 (ab 0 + 1600#64),
        ptsToUninit_160_4x40 (ab 0 + 1760#64), ptsToUninit_80_10x8 (ab 0 + 1440#64),
        ptsToUninit_32_2x16 (ab 0 + 1520#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ptsToUninit_40_16_16_8 (ab 0 + 1680#64), ptsToUninit_40_5x8 (ab 0 + 1560#64),
        ptsToUninit_40_5x8 (ab 0 + 1600#64), ptsToUninit_40_5x8 (ab 0 + 1640#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, nNext, fe51Add, fe51Sub, Field51Base.fe51WeakReduce,
      bias16_0_lit_eq, lit_bias16_k, lit_mask51, mod64_51_eq, bv64_sub_add_eq,
      bv64_zext32_trunc32_shr51, zext64_19_eq]
    sep_frame <;> simp [length_fe51Bytes]
  · -- Taken: `160 * k + 160 ≠ 1120`, so `ns.length + 1 ≤ 7`
    intro hbr
    have hlt7 : ns.length + 1 ≤ 7 := by
      rcases Nat.lt_or_eq_of_le hle7 with hlt | heq
      · omega
      · have hk6 : ns.length - 1 = 6 := by omega
        rw [hk6] at hbr
        exact absurd hbr (by decide)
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
    have htab8 : ProjNielsNafTable8 ns8 P := by
      unfold ProjNielsNafTable8
      refine ⟨hns8_len, fun j hj => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hvalid' j (by omega)
    -- Block 3: `memcpy(outPtr, ab 0, 1280)` and return
    ir_enter; ir_steps_q
    refine VDec.IR.wpOps_call1 (spec := VDec.Lift.abiCallSpec 3 1 (memcpyUninitSpec .full (projNielsTableBytes ns8)))
      (R := ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗ ptsToUninit (ab 0 + 1440#64) 496 ∗
            ptsTo d2Addr .discarded (fe51Bytes fe51EdD2) ∗ ptsTo a0 dqSelf (ed51Bytes pt) ∗
            ptsToUninit (ab 0 + BitVec.ofNat 64 (160 * (ns.length + 1))) (160 * (8 - (ns.length + 1))))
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
          (ptsTo (ab 0) .full (projNielsTableBytes ns8) ∗
           ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗
           ptsToUninit (ab 0 + 1440#64) 496) ⊢
            |==> ptsToUninit (ab 0) 1936 := by
        rw [show (1936 : Nat) = 1280 + (160 + 496) from rfl,
            ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
        exact bupd_cons (bupd_ptsTo_uninit (by rw [length_projNielsTableBytes, hns8_len]))
          (bupd_cons (bupd_ptsTo_uninit (LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs.length_ed51Bytes pt2))
            (bupd_intro _))
      refine VDec.IR.wpOps_bupd (Q :=
        ptsToUninit (ab 0) 1936 ∗ ptsTo a8 .full (projNielsTableBytes ns8) ∗ ptsTo a0 dqSelf (ed51Bytes pt))
        ?_ ?_
      · refine Entails.trans (Q := (ptsTo (ab 0) .full (projNielsTableBytes ns8) ∗
            ptsTo (ab 0 + 1280#64) .full (ed51Bytes pt2) ∗ ptsToUninit (ab 0 + 1440#64) 496) ∗
            (ptsTo a8 .full (projNielsTableBytes ns8) ∗ ptsTo a0 dqSelf (ed51Bytes pt))) ?_ ?_
        · sep_cancel
        · exact Entails.trans (bupd_cons hb_ab (bupd_intro _)) (AtomSep.bupd_mono (by sep_perm))
      · apply VDec.IR.wpOps_nil_ret_intro; ir_abi_simp
        have hex : ptsTo a8 .full (projNielsTableBytes ns8) ⊢
            sepExists fun ns : List ProjNiels51 => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns) :=
          Entails.trans (AtomSep.pure_sepConj_intro_left htab8 Entails.rfl)
            (AtomSep.sepExists_intro (fun ns => ⌜ProjNielsNafTable8 ns P⌝ ∗ ptsTo a8 .full (projNielsTableBytes ns)) ns8)
        exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ hex) (by sep_perm))

/-- Separated-`ctx` `AbiCallOk` contract for `NafLookupTable5<ProjectiveNielsPoint>::from`. -/
theorem naf_lookup5_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMul ctxDouble ctxAdd ctxMemcpy : SepProp}
    [SepPersistent ctxMul] [SepPersistent ctxDouble] [SepPersistent ctxAdd] [SepPersistent ctxMemcpy]
    (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac) (pt : Ed51Point) (P : EdPoint)
    (hMul : ∀ (dst pA pB : BitVec 64) (dA dB : Dfrac) (a b : Fe51),
      AbiCallOk onExit (pl.symAddr fe51MulSym) ctxMul (fe51MulSpec dst pA pB dA dB a b))
    (hDouble : ∀ (dst src : BitVec 64) (dIn : Dfrac) (p : Proj51Point) (Q : EdPoint),
      AbiCallOk onExit (pl.symAddr projDoubleSym) ctxDouble (projDoubleSpec dst src dIn p Q))
    (hAddProj : ∀ (dst sPtr oPtr : BitVec 64) (dS dO : Dfrac) (p : Ed51Point) (n : ProjNiels51)
        (Q R : EdPoint),
      AbiCallOk onExit (pl.symAddr edAddProjNielsSym) ctxAdd
        (edAddProjNielsSpec dst sPtr oPtr dS dO p n Q R))
    (hMemcpy : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctxMemcpy (memcpyUninitSpec dq srcBs))
    (hven : ∀ off ∈ nafLookup5FromCallOffsets,
      pl.veneerAt
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id
        off = none := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom.id)
      (CodeAtomLoaded
          rNvXs0_NtCsk1SDsd9Puwl_16curve25519_dalek6windowINtB5_15NafLookupTable5NtNtNtNtB7_7backend6serial12curve_models20ProjectiveNielsPointEINtNtCs2kXltWtc1W_4core7convert4FromRNtNtB7_7edwards12EdwardsPointE4fromAtom
          pl ∗
        RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_22Atom pl ∗
        ctxMul ∗ ctxDouble ∗ ctxAdd ∗ ctxMemcpy)
      (nafLookup5FromSpec outPtr selfPtr dqSelf pt P) := by
  refine naf_lookup5_from_atom_ok_ctx outPtr selfPtr dqSelf pt P
    (by sep_cancel) (by sep_cancel)
    (fun dst pA pB dA dB a b => AbiCallOk.mono_ctx (by sep_cancel) (hMul dst pA pB dA dB a b))
    (fun dst src dIn p Q => AbiCallOk.mono_ctx (by sep_cancel) (hDouble dst src dIn p Q))
    (fun dst sPtr oPtr dS dO p n Q R =>
      AbiCallOk.mono_ctx (by sep_cancel) (hAddProj dst sPtr oPtr dS dO p n Q R))
    (fun dq srcBs => AbiCallOk.mono_ctx (by sep_cancel) (hMemcpy dq srcBs))
    hven

end LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsTablesFromNaf
