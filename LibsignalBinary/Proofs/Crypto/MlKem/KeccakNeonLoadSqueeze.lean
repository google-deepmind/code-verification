/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
import ProofLib.Arm64.V5
import GeneratedLean.VDec.MlKemV5KeccakLoad136Decomp
import GeneratedLean.VDec.MlKemV5KeccakSqueeze136Decomp

/-!
# Dual-Lane NEON `load_block<136>` & `squeeze2<136>` Proofs (`KeccakNeonLoadSqueeze`)

Proves `0-sorry` AAPCS64 `AbiCallOk` contracts on ProofLib V5 for `loadBlock136Atom`
(`load_block<136>`) and `squeeze2_136Atom` (`squeeze2<136>`, `32`-B and `128`-B outputs)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze

open Arm64 (leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac AbiSpec AbiCallOk Entails SepProp SepPersistent ptsTo ptsToUninit emp)
open AtomSep.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded)
open ProofLib.V4 (V4Fn V4Block Val)
open ProofLib.Arm64.V4 (
  Arm64EnvCtx Arm64AtomHints
  AtomLiveVeneersLoaded atomLiveVeneersLoaded_of_relocs
  Arm64AbiLowerSoundTermNoTpidr
  arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
  checkArm64Atom
)
open ProofLib.Core.V5 (Mem2RegPlan BufCell updateBytes checkMem2Reg_empty instBufRawLeEmpty instBufRawLeRefl)
open ProofLib.Arm64.V5 (
  arm64BufRawSem bufWitness_intro abiCallOk_of_funcIR_buf_noTpidr_conseq
)
open GeneratedLean.VDec.MlKemV5KeccakLoad136Decomp (
  mlkemV5KeccakLoad136_cc mlkemV5KeccakLoad136_ccTable mlkemV5KeccakLoad136_hints
  mlkemV5KeccakLoad136_l2 mlkemV5KeccakLoad136_lowerSoundWith_liveVeneers
)
open GeneratedLean.VDec.MlKemV5KeccakSqueeze136Decomp (
  mlkemV5KeccakSqueeze136_cc mlkemV5KeccakSqueeze136_ccTable mlkemV5KeccakSqueeze136_hints
  mlkemV5KeccakSqueeze136_l1
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState packLane64 unpackLane64 keccakExtractRate
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane64 lane64_pack2x64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64 lane64_xor)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  loadBlock136Atom squeeze2_136Atom keccakXorBlock dualLane packDualState
  lane64_dualLane word64OfBytesLE_eq_packLane64 leBytes128_pack2x64
  zip1_2d_pack zip2_2d_pack ld1_d1_pack ld2_2d_s0 ld2_2d_s1
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccakSlicePairBytes_length
)

/-! ## 1. Prefix Extraction & Dual-State Slot Splitting -/

/-- First `nLanes` little-endian 64-bit lanes of `s` (`8 * nLanes` bytes). -/
@[expose] def keccakExtractPrefix (nLanes : Nat) (s : KeccakState) : List (BitVec 8) :=
  ((List.range nLanes).map fun idx => unpackLane64 (s.getD idx 0#64)).flatten

theorem unpackLane64_length (w : BitVec 64) : (unpackLane64 w).length = 8 := rfl

@[simp] theorem keccakExtractPrefix_length (nLanes : Nat) (s : KeccakState) :
    (keccakExtractPrefix nLanes s).length = 8 * nLanes := by
  unfold keccakExtractPrefix
  simp [List.length_flatten, List.map_map, Function.comp_def, unpackLane64_length]
  omega

theorem keccakExtractPrefix_eq_spongeOut {nLanes rateLanes : Nat} (hle : nLanes ≤ rateLanes)
    (s : KeccakState) :
    keccakExtractPrefix nLanes s =
      (List.range (8 * nLanes)).map fun i => (keccakExtractRate rateLanes s).getD i 0#8 := by
  have hsplit : List.range rateLanes =
      List.range nLanes ++ (List.range (rateLanes - nLanes)).map (nLanes + ·) := by
    have := @List.range_add nLanes (rateLanes - nLanes)
    rwa [Nat.add_sub_of_le hle] at this
  have hrate :
      keccakExtractRate rateLanes s =
        keccakExtractPrefix nLanes s ++
          (((List.range (rateLanes - nLanes)).map (nLanes + ·)).map fun idx =>
            unpackLane64 (s.getD idx 0#64)).flatten := by
    unfold keccakExtractRate keccakExtractPrefix
    rw [hsplit, List.map_append, List.flatten_append]
  have hlen := keccakExtractPrefix_length nLanes s
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 _
    simp only [List.getElem_map, List.getElem_range]
    rw [hrate, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      List.getElem?_eq_getElem (by omega), Option.getD_some]

private abbrev lanePairBytes (s : KeccakState) (k : Nat) : List (BitVec 8) :=
  unpackLane64 (s.getD k 0#64) ++ unpackLane64 (s.getD (k + 1) 0#64)

private theorem ptsTo_split_at (base : BitVec 64) (dq : Dfrac) (xs ys : List (BitVec 8))
    (off : Nat) (hxs : xs.length = off) (hbnd : off + ys.length ≤ 2 ^ 64) :
    ptsTo base dq (xs ++ ys) = (ptsTo base dq xs ∗ ptsTo (base + BitVec.ofNat 64 off) dq ys) := by
  rw [AtomSep.ptsTo_append (by omega), hxs]

private theorem false_elim_entails {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q :=
  AtomSep.Entails.trans (AtomSep.Entails.of_eq (AtomSep.sepConj_emp _).symm)
    (AtomSep.pure_sepConj_elim_left fun h => False.elim h)

private theorem liveVen_of_noLiveCalls (atom : CodeAtom) (hints : Arm64AtomHints)
    (pl : LinkPlacement)
    (hall : atom.relocs.all (fun r =>
      !(r.kind == .call26 || r.kind == .jump26) ||
      !(hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4))) = true) :
    emp ⊢ AtomLiveVeneersLoaded atom hints pl := by
  refine atomLiveVeneersLoaded_of_relocs fun r hr hkind hlive => ?_
  have hmem := List.all_eq_true.mp hall r hr
  rcases Bool.or_eq_true _ _ |>.mp hmem with hnot | hnotlive
  · exfalso; rcases hkind with h | h <;> simp [h] at hnot
  · exfalso
    rcases hlive with ⟨b, hb, hdead, hlo, hhi⟩
    have hany : (hints.blocks.any fun b =>
        !b.dead && decide (b.off ≤ r.offset) && decide (r.offset < b.off + b.insnsLen * 4)) = true :=
      List.any_eq_true.mpr ⟨b, hb, by simp [hdead, hlo, hhi]⟩
    simp [hany] at hnotlive

local macro "buf_isa1" hEv:term : tactic =>
  `(tactic| refine ProofLib.Arm64.V5.buf_step_isaRaw_arm64_simd_eval1 (by decide) (by decide) rfl rfl $hEv ?_)

/-! ## 2. `squeeze2<136>` (`32`-Byte and `128`-Byte Output Contracts) -/

/-- Persistent loaded context for `squeeze2<136>`. -/
@[expose] def Squeeze2_136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded squeeze2_136Atom pl

instance instSepPersistentSqueeze2_136Ctx (pl : LinkPlacement) :
    SepPersistent (Squeeze2_136Ctx pl) := by
  unfold Squeeze2_136Ctx; infer_instance

/-- AAPCS64 contract for `squeeze2<136>` extracting `32` bytes (`4` lanes) per lane. -/
@[expose] def squeeze2_136_32Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 32#64 ∧ rb.x4 = 32#64 ∧ rb.x5 = 32#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 32 ∗ ptsToUninit rb.x3 32
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 4 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 4 s1)

/-- AAPCS64 contract for `squeeze2<136>` extracting `128` bytes (`16` lanes) per lane. -/
@[expose] def squeeze2_136_128Spec (dqS : Dfrac) (s0 s1 : KeccakState) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x2 = 128#64 ∧ rb.x4 = 128#64 ∧ rb.x5 = 128#64⌝ ∗
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsToUninit rb.x1 128 ∗ ptsToUninit rb.x3 128
  post := fun rb _ =>
    ptsTo rb.x0 dqS (packDualState s0 s1) ∗
    ptsTo rb.x1 .full (keccakExtractPrefix 16 s0) ∗
    ptsTo rb.x3 .full (keccakExtractPrefix 16 s1)

private theorem leBytes128_zip1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      lanePairBytes s0 k := by
  rw [zip1_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_zip2_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1))) =
      lanePairBytes s1 k := by
  rw [zip2_2d_pack, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_0_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 0 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      lanePairBytes s0 k := by
  rw [ld2_2d_s0, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem leBytes128_ld2_1_dual (s0 s1 : KeccakState) (k : Nat) :
    leBytes128 (Arm64.simdDeinterleaveReg true 3#2 2 1 (dualLane s0 s1 k) (dualLane s0 s1 (k + 1)) 0#128 0#128) =
      lanePairBytes s1 k := by
  rw [ld2_2d_s1, lane64_dualLane, lane64_dualLane]; exact leBytes128_pack2x64 _ _

private theorem simdEval_2107 (a b : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2107 [.v128 a, .v128 b] =
      some [.v128 (AtomSep.evalSimdPermuteVal true 3#2 3#3 a b)] := by
  exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 2107 _ _ (by decide)).mp
    (ProofLib.Arm64.V4.arm64RawSimdRel_permute true 3#2 3#3 a b (by decide))

private theorem simdEval_2111 (a b : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2111 [.v128 a, .v128 b] =
      some [.v128 (AtomSep.evalSimdPermuteVal true 3#2 7#3 a b)] := by
  exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 2111 _ _ (by decide)).mp
    (ProofLib.Arm64.V4.arm64RawSimdRel_permute true 3#2 7#3 a b (by decide))

private theorem simdEval_899 (a b : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 899 [.v128 a, .v128 b] = some [.v128 (a ^^^ b)] := by
  exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 899 _ _ (by decide)).mp
    ((ProofLib.Arm64.V4.arm64RawSimdRel_threeSame true true 0#2 3#5 (by decide) (by decide) (by decide) _ _).mpr
      ⟨a, b, a ^^^ b, rfl, rfl, rfl⟩)

private theorem simdEval_259 (x : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 259 [.int .w64 x] = some [.v128 (x.zeroExtend 128)] := by
  exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 259 _ _ (by decide)).mp
    (ProofLib.Arm64.V4.arm64RawSimdRel_scalarToV128 .w64 x)

private theorem simdEval_2609 (v : BitVec 128) (x : BitVec 64) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2609 [.v128 v, .int .w64 x] =
      some [.v128 (Arm64.setSimdLane v 64 1 (x.zeroExtend 128))] := by
  exact (ProofLib.Arm64.V4.arm64RawSimdRel_iff_eval 2609 _ _ (by decide)).mp
    (ProofLib.Arm64.V4.arm64RawSimdRel_simdLaneInsert .w64 1#4 v x)

private theorem simdEval_2928 (a b : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2928 [.v128 a, .v128 b] =
      some [.v128 (Arm64.simdDeinterleaveReg true 3#2 2 0 a b 0#128 0#128)] := by
  unfold ProofLib.Arm64.V4.arm64RawSimdEval
  rfl

private theorem simdEval_2929 (a b : BitVec 128) :
    ProofLib.Arm64.V4.arm64RawSimdEval 2929 [.v128 a, .v128 b] =
      some [.v128 (Arm64.simdDeinterleaveReg true 3#2 2 1 a b 0#128 0#128)] := by
  unfold ProofLib.Arm64.V4.arm64RawSimdEval
  rfl

private def isSqueezeTailDead (bid : Nat) : Bool :=
  bid == 23 || bid == 24 || bid == 25 || bid == 27 || bid == 28 || bid == 29 || bid == 30

private def sqzPrunedHints : Arm64AtomHints :=
  { mlkemV5KeccakSqueeze136_hints with
    callees := []
    blocks := mlkemV5KeccakSqueeze136_hints.blocks.mapIdx fun i b =>
      if isSqueezeTailDead i then
        { b with insnsLen := 0, entryLocs := [], dead := true }
      else b }

private def pruneSqzBlock (i : Nat) (b : V4Block) : V4Block :=
  if isSqueezeTailDead i then
    { params := [], ops := [], term := .unreachable }
  else if i == 22 then
    { b with term := .condBr 0 26 [18, 17, 16, 15, 14, 13, 12, 10] 23 [] }
  else if i == 26 then
    { b with term := .condBr 0 31 [9] 27 [] }
  else b

private def sqzPrunedL1 : V4Fn :=
  { mlkemV5KeccakSqueeze136_l1 with
    blocks := mlkemV5KeccakSqueeze136_l1.blocks.mapIdx pruneSqzBlock }

private theorem sqzPruned_liveVen (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded squeeze2_136Atom sqzPrunedHints pl :=
  liveVen_of_noLiveCalls squeeze2_136Atom sqzPrunedHints pl (by decide +kernel)

private def packLanes (f : Nat → BitVec 128) : List (BitVec 8) :=
  ((List.range 25).map fun i => leBytes128 (f i)).flatten

private theorem packLanes_length (f : Nat → BitVec 128) : (packLanes f).length = 400 := by
  unfold packLanes
  simp [List.length_flatten, List.map_map, Function.comp_def, AtomSep.Pure.leBytes128_length]

private theorem packLanes_split (f : Nat → BitVec 128) {k : Nat} (hk : k < 25) :
    packLanes f =
      ((List.range k).map fun i => leBytes128 (f i)).flatten ++
      leBytes128 (f k) ++
      (((List.range (24 - k)).map fun j => leBytes128 (f (k + 1 + j))).flatten) := by
  have hrange : List.range 25 = List.range k ++ [k] ++ (List.range (24 - k)).map (k + 1 + ·) := by
    have h1 : List.range 25 = List.range (k + 1) ++ (List.range (24 - k)).map (k + 1 + ·) := by
      have := @List.range_add (k + 1) (24 - k)
      rwa [show k + 1 + (24 - k) = 25 by omega] at this
    rw [h1, List.range_succ]
  unfold packLanes
  rw [hrange, List.map_append, List.map_append, List.flatten_append, List.flatten_append,
    List.map_map]
  simp [Function.comp_def]

private theorem packLanes_prefix_length (f : Nat → BitVec 128) (k : Nat) :
    (((List.range k).map fun i => leBytes128 (f i)).flatten).length = 16 * k := by
  simp [List.length_flatten, List.map_map, Function.comp_def, AtomSep.Pure.leBytes128_length]
  omega

private theorem word128OfBytesLE_drop_take16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE ((bs.drop off).take 16) 0 = word128OfBytesLE bs off := by
  unfold word128OfBytesLE word64OfBytesLE AsmCore.word32OfBytesLE
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem word128OfBytesLE_packLanes (f : Nat → BitVec 128) {k : Nat} (hk : k < 25) :
    word128OfBytesLE (packLanes f) (16 * k) = f k := by
  rw [← word128OfBytesLE_drop_take16, packLanes_split f hk, List.append_assoc,
    ← packLanes_prefix_length f k, List.drop_left,
    List.take_left' (AtomSep.Pure.leBytes128_length (f k)),
    AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem updateBytes_packLanes (f : Nat → BitVec 128) {k : Nat} (hk : k < 25)
    (v : BitVec 128) :
    updateBytes (packLanes f) (16 * k) (leBytes128 v) =
      packLanes (fun i => if i = k then v else f i) := by
  unfold updateBytes
  have h16 : (leBytes128 v).length = 16 := AtomSep.Pure.leBytes128_length v
  have h16f : (leBytes128 (f k)).length = 16 := AtomSep.Pure.leBytes128_length (f k)
  rw [h16]
  have hpref : (((List.range k).map fun i => leBytes128 (f i)).flatten) =
      (((List.range k).map fun i => leBytes128 (if i = k then v else f i)).flatten) := by
    refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
    rw [List.mem_range] at hi
    simp [show i ≠ k by omega]
  have hsuff : (((List.range (24 - k)).map fun j => leBytes128 (f (k + 1 + j))).flatten) =
      (((List.range (24 - k)).map fun j => leBytes128 (if k + 1 + j = k then v else f (k + 1 + j))).flatten) := by
    refine congrArg List.flatten (List.map_congr_left fun j _ => ?_)
    simp [show k + 1 + j ≠ k by omega]
  have hL := packLanes_split f hk
  have hR := packLanes_split (fun i => if i = k then v else f i) hk
  rw [hL, hR]
  simp only [↓reduceIte, ← hpref, ← hsuff]
  have hpLen := packLanes_prefix_length f k
  rw [← hpLen]
  set pref := ((List.range k).map fun i => leBytes128 (f i)).flatten
  set suff := ((List.range (24 - k)).map fun j => leBytes128 (f (k + 1 + j))).flatten
  rw [List.append_assoc pref (leBytes128 (f k)) suff, List.take_left,
    List.drop_append,
    show pref.length + 16 - pref.length = 16 by omega,
    List.drop_eq_nil_of_le (by omega), List.nil_append,
    ← h16f, List.drop_left, List.append_assoc]

private theorem bufCell_read_packLanes (base : BitVec 64) (dq : Dfrac) (f : Nat → BitVec 128)
    {k : Nat} (hk : k < 25) :
    (BufCell.init base dq (packLanes f)).read (base + BitVec.ofNat 64 (16 * k)) .w128 =
      some (.v128 (f k)) := by
  rw [BufCell.read_init_w128 base dq (packLanes f) (16 * k)
    (by rw [packLanes_length]; decide) (by rw [packLanes_length]; omega),
    word128OfBytesLE_packLanes f hk]

private theorem bufCell_read_packLanes_zero (base : BitVec 64) (dq : Dfrac)
    (f : Nat → BitVec 128) :
    (BufCell.init base dq (packLanes f)).read base .w128 = some (.v128 (f 0)) := by
  have h := bufCell_read_packLanes base dq f (k := 0) (by decide)
  simpa using h

private theorem bufCell_write_packLanes (base : BitVec 64) (f : Nat → BitVec 128)
    {k : Nat} (hk : k < 25) (v : BitVec 128) :
    (BufCell.init base .full (packLanes f)).write (base + BitVec.ofNat 64 (16 * k)) .w128 (.v128 v) =
      some [.init base .full (packLanes (fun i => if i = k then v else f i))] := by
  rw [BufCell.write_init_at base (packLanes f) (16 * k) .w128 (.v128 v)
    (by rw [packLanes_length]; decide) (by rw [packLanes_length]; dsimp [ProofLib.V4.MemW.bytes]; omega)]
  change some [BufCell.init base .full (updateBytes (packLanes f) (16 * k) (leBytes128 v))] = _
  rw [updateBytes_packLanes f hk v]

private theorem sqzPruned_lowerSound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr squeeze2_136Atom.id)
      (Squeeze2_136Ctx pl) envCtx mlkemV5KeccakSqueeze136_cc 96 .sysv sqzPrunedL1 := by
  have hChk : checkArm64Atom squeeze2_136Atom mlkemV5KeccakSqueeze136_ccTable
      sqzPrunedHints sqzPrunedL1 = true := by
    decide +kernel
  have h := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit squeeze2_136Atom pl
    (Squeeze2_136Ctx pl) mlkemV5KeccakSqueeze136_ccTable mlkemV5KeccakSqueeze136_cc
    sqzPrunedHints sqzPrunedL1 envCtx 0 (fun _ => 0)
    rfl (fun _ h => h) (by decide +kernel) Entails.rfl
    (Entails.trans (by sep_frame) (sqzPruned_liveVen pl))
    hChk (fun _ h => nomatch h) (fun _ _ _ _ h => nomatch h)
  exact h.forget

private theorem ptsToUninit_split32 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16) :=
  show ptsToUninit p (16 + 16) = _ from AtomSep.ptsToUninit_add (by decide)

private theorem ptsTo_merge32_unpack (p : BitVec 64) (s : KeccakState) :
    (ptsTo p .full (lanePairBytes s 0) ∗ ptsTo (p + 16#64) .full (lanePairBytes s 2)) =
      ptsTo p .full (keccakExtractPrefix 4 s) := by
  symm
  rw [show keccakExtractPrefix 4 s = lanePairBytes s 0 ++ lanePairBytes s 2 from rfl,
    ptsTo_split_at p .full _ _ 16 (by simp [lanePairBytes, unpackLane64_length])
      (by simp [lanePairBytes, unpackLane64_length])]

local macro "sqz_b0_to_b3" a0:term:max a1:term:max a3:term:max dqS:term:max s0:term:max s1:term:max
    lenBv:term:max nChunks:term:max idx3_0:num idx3_1:num : tactic =>
  `(tactic| (
    buf_enter; buf_pure 1
    buf_load 0; · exact bufCell_read_packLanes_zero $a0 $dqS (dualLane $s0 $s1)
    buf_pure 2
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := 1) (by decide)
    buf_pure 4; buf_isa1 (simdEval_2107 _ _)
    buf_store 1; · exact BufCell.write_uninit_zero_eq $a1 .w128 _
    buf_pure 2; buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide
    rw [show ($lenBv >>> 4) = $nChunks from rfl]
    buf_enter; buf_isa1 (simdEval_2111 _ _)
    buf_pure 14
    buf_store $idx3_0; · exact BufCell.write_uninit_zero_eq $a3 .w128 _
    buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide
    rw [show ($lenBv >>> 4) = $nChunks from rfl]
    buf_enter; buf_pure 9
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := 2) (by decide)
    buf_pure 2
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := 3) (by decide)
    buf_isa1 (simdEval_2928 _ _); buf_isa1 (simdEval_2929 _ _)
    buf_pure 2
    buf_store 2; · exact BufCell.write_uninit_zero_eq ($a1 + 0x10#64) .w128 _
    buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide
    buf_enter; buf_pure 9
    buf_store $idx3_1; · exact BufCell.write_uninit_zero_eq ($a3 + 0x10#64) .w128 _
    buf_branch))

local macro "sqz_tail_ret" : tactic =>
  `(tactic| (
    buf_enter; buf_pure 12; buf_branch
    case isFalse => exfalso; rename_i __h; revert __h; decide
    buf_enter; buf_pure 2; buf_branch
    case isFalse => exfalso; rename_i __h; revert __h; decide
    buf_enter; buf_ret
    refine ⟨⟨_, rfl⟩, ?_⟩
    simp only [Val.encodeLE, leBytes128_zip1_dual, leBytes128_zip2_dual,
      leBytes128_ld2_0_dual, leBytes128_ld2_1_dual]))

theorem squeeze2_136_32_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_32Spec dqS s0 s1) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (envCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr squeeze2_136Atom.id)
      mlkemV5KeccakSqueeze136_ccTable)
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty _) rfl (Nat.le_refl 96)
    (sqzPruned_lowerSound onExit pl _)
    (spec := {
      cc := 0
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] =>
            ⌜a2 = 32#64 ∧ a4 = 32#64 ∧ a5 = 32#64⌝ ∗
            ptsTo a0 dqS (packDualState s0 s1) ∗
            ptsToUninit a1 32 ∗ ptsToUninit a3 32
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [.int .w64 a0, .int .w64 a1, _, .int .w64 a3, _, _] =>
            ptsTo a0 dqS (packDualState s0 s1) ∗
            ptsTo a1 .full (keccakExtractPrefix 4 s0) ∗
            ptsTo a3 .full (keccakExtractPrefix 4 s1)
        | _ => ⌜False⌝
    })
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro args ab; dsimp only; split
  · rename_i a0 a1 a2 a3 a4 a5
    refine AtomSep.pure_sepConj_elim_left fun ⟨h2, h4, h5⟩ => ?_
    subst h2 h4 h5
    refine bufWitness_intro (raw := arm64BufRawSem)
      (rets := [.int .w64 a0])
      (m₀ := [.init a0 dqS (packLanes (dualLane s0 s1)),
              .uninit a1 16, .uninit (a1 + 0x10#64) 16,
              .uninit a3 16, .uninit (a3 + 0x10#64) 16])
      (m₁ := [.init a0 dqS (packLanes (dualLane s0 s1)),
              .init a1 .full (lanePairBytes s0 0), .init (a1 + 0x10#64) .full (lanePairBytes s0 2),
              .init a3 .full (lanePairBytes s1 0), .init (a3 + 0x10#64) .full (lanePairBytes s1 2)])
      (F := emp) ?_ ?_ ?_
    · sqz_b0_to_b3 a0 a1 a3 dqS s0 s1 32#64 2#64 3 4
      · sqz_tail_ret
      · exfalso; rename_i h; revert h; decide
    · rw [ptsToUninit_split32 a1, ptsToUninit_split32 a3]
      simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_uninit, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      change (ptsTo a0 dqS (packLanes (dualLane s0 s1)) ∗ _ ∗ _) ⊢ _
      sep_perm
    · simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      change _ ⊢ (ptsTo a0 dqS (packLanes (dualLane s0 s1)) ∗
        ptsTo a1 .full (keccakExtractPrefix 4 s0) ∗ ptsTo a3 .full (keccakExtractPrefix 4 s1))
      rw [← ptsTo_merge32_unpack a1 s0, ← ptsTo_merge32_unpack a3 s1]
      sep_perm
  · exact false_elim_entails

private theorem ptsToUninit_split128 (p : BitVec 64) :
    ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 0x10#64) 16 ∗ ptsToUninit (p + 0x20#64) 16 ∗
       ptsToUninit (p + 0x30#64) 16 ∗ ptsToUninit (p + 0x40#64) 16 ∗
       ptsToUninit (p + 0x50#64) 16 ∗ ptsToUninit (p + 0x60#64) 16 ∗
       ptsToUninit (p + 0x70#64) 16) := by
  rw [show (128 : Nat) = 16 + (16 + (16 + (16 + (16 + (16 + (16 + 16)))))) from rfl]
  repeat rw [AtomSep.ptsToUninit_add (by decide)]
  simp only [AtomSep.atomAddr_add_off_add]

private theorem ptsTo_merge128_16lanes (p : BitVec 64) (s : KeccakState) :
    (ptsTo p .full (lanePairBytes s 0) ∗ ptsTo (p + 0x10#64) .full (lanePairBytes s 2) ∗
     ptsTo (p + 0x20#64) .full (lanePairBytes s 4) ∗ ptsTo (p + 0x30#64) .full (lanePairBytes s 6) ∗
     ptsTo (p + 0x40#64) .full (lanePairBytes s 8) ∗ ptsTo (p + 0x50#64) .full (lanePairBytes s 10) ∗
     ptsTo (p + 0x60#64) .full (lanePairBytes s 12) ∗ ptsTo (p + 0x70#64) .full (lanePairBytes s 14)) =
    ptsTo p .full (keccakExtractPrefix 16 s) := by
  have h16 : ∀ k, (lanePairBytes s k).length = 16 := fun _ => by simp [lanePairBytes, unpackLane64_length]
  symm
  rw [show keccakExtractPrefix 16 s =
      lanePairBytes s 0 ++ (lanePairBytes s 2 ++ (lanePairBytes s 4 ++ (lanePairBytes s 6 ++
      (lanePairBytes s 8 ++ (lanePairBytes s 10 ++ (lanePairBytes s 12 ++ lanePairBytes s 14)))))) from rfl]
  iterate 7 (
    rw [ptsTo_split_at _ .full _ _ 16 (h16 _) (by simp only [List.length_append, h16]; decide)]
    try simp only [AtomSep.atomAddr_add_off_add])

local macro "sqz128_chunk" a0:term:max a1:term:max a3:term:max dqS:term:max s0:term:max s1:term:max
    k:term:max off:term:max idx1:num idx3:num : tactic =>
  `(tactic| (
    buf_enter; buf_pure 8; buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide
    buf_enter; buf_pure 11
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := $k) (by decide)
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := $k) (by decide)
    buf_pure 2
    buf_load 0; · exact bufCell_read_packLanes $a0 $dqS (dualLane $s0 $s1) (k := $k + 1) (by decide)
    buf_isa1 (simdEval_2928 _ _); buf_isa1 (simdEval_2929 _ _)
    buf_pure 2
    buf_store $idx1; · exact BufCell.write_uninit_zero_eq ($a1 + $off) .w128 _
    buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide
    buf_enter; buf_pure 9
    buf_store $idx3; · exact BufCell.write_uninit_zero_eq ($a3 + $off) .w128 _
    buf_branch
    case isTrue => exfalso; rename_i __h; revert __h; decide))

theorem squeeze2_136_128_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqS : Dfrac) (s0 s1 : KeccakState) :
    AbiCallOk onExit (pl.atomAddr squeeze2_136Atom.id) (Squeeze2_136Ctx pl)
      (squeeze2_136_128Spec dqS s0 s1) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (envCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr squeeze2_136Atom.id)
      mlkemV5KeccakSqueeze136_ccTable)
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty _) rfl (Nat.le_refl 96)
    (sqzPruned_lowerSound onExit pl _)
    (spec := {
      cc := 0
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2, .int .w64 a3, .int .w64 a4, .int .w64 a5] =>
            ⌜a2 = 128#64 ∧ a4 = 128#64 ∧ a5 = 128#64⌝ ∗
            ptsTo a0 dqS (packDualState s0 s1) ∗
            ptsToUninit a1 128 ∗ ptsToUninit a3 128
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [.int .w64 a0, .int .w64 a1, _, .int .w64 a3, _, _] =>
            ptsTo a0 dqS (packDualState s0 s1) ∗
            ptsTo a1 .full (keccakExtractPrefix 16 s0) ∗
            ptsTo a3 .full (keccakExtractPrefix 16 s1)
        | _ => ⌜False⌝
    })
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro args ab; dsimp only; split
  · rename_i a0 a1 a2 a3 a4 a5
    refine AtomSep.pure_sepConj_elim_left fun ⟨h2, h4, h5⟩ => ?_
    subst h2 h4 h5
    refine bufWitness_intro (raw := arm64BufRawSem)
      (rets := [.int .w64 a0])
      (m₀ := [.init a0 dqS (packLanes (dualLane s0 s1)),
              .uninit a1 16, .uninit (a1 + 0x10#64) 16, .uninit (a1 + 0x20#64) 16, .uninit (a1 + 0x30#64) 16,
              .uninit (a1 + 0x40#64) 16, .uninit (a1 + 0x50#64) 16, .uninit (a1 + 0x60#64) 16, .uninit (a1 + 0x70#64) 16,
              .uninit a3 16, .uninit (a3 + 0x10#64) 16, .uninit (a3 + 0x20#64) 16, .uninit (a3 + 0x30#64) 16,
              .uninit (a3 + 0x40#64) 16, .uninit (a3 + 0x50#64) 16, .uninit (a3 + 0x60#64) 16, .uninit (a3 + 0x70#64) 16])
      (m₁ := [.init a0 dqS (packLanes (dualLane s0 s1)),
              .init a1 .full (lanePairBytes s0 0), .init (a1 + 0x10#64) .full (lanePairBytes s0 2),
              .init (a1 + 0x20#64) .full (lanePairBytes s0 4), .init (a1 + 0x30#64) .full (lanePairBytes s0 6),
              .init (a1 + 0x40#64) .full (lanePairBytes s0 8), .init (a1 + 0x50#64) .full (lanePairBytes s0 10),
              .init (a1 + 0x60#64) .full (lanePairBytes s0 12), .init (a1 + 0x70#64) .full (lanePairBytes s0 14),
              .init a3 .full (lanePairBytes s1 0), .init (a3 + 0x10#64) .full (lanePairBytes s1 2),
              .init (a3 + 0x20#64) .full (lanePairBytes s1 4), .init (a3 + 0x30#64) .full (lanePairBytes s1 6),
              .init (a3 + 0x40#64) .full (lanePairBytes s1 8), .init (a3 + 0x50#64) .full (lanePairBytes s1 10),
              .init (a3 + 0x60#64) .full (lanePairBytes s1 12), .init (a3 + 0x70#64) .full (lanePairBytes s1 14)])
      (F := emp) ?_ ?_ ?_
    · sqz_b0_to_b3 a0 a1 a3 dqS s0 s1 128#64 8#64 9 10
      · exfalso; rename_i h; revert h; decide
      · sqz128_chunk a0 a1 a3 dqS s0 s1 4 0x20#64 3 11
        sqz128_chunk a0 a1 a3 dqS s0 s1 6 0x30#64 4 12
        sqz128_chunk a0 a1 a3 dqS s0 s1 8 0x40#64 5 13
        sqz128_chunk a0 a1 a3 dqS s0 s1 10 0x50#64 6 14
        sqz128_chunk a0 a1 a3 dqS s0 s1 12 0x60#64 7 15
        buf_enter; buf_pure 8; buf_branch
        case isTrue => exfalso; rename_i h; revert h; decide
        buf_enter; buf_pure 11
        buf_load 0; · exact bufCell_read_packLanes a0 dqS (dualLane s0 s1) (k := 14) (by decide)
        buf_load 0; · exact bufCell_read_packLanes a0 dqS (dualLane s0 s1) (k := 14) (by decide)
        buf_pure 2
        buf_load 0; · exact bufCell_read_packLanes a0 dqS (dualLane s0 s1) (k := 15) (by decide)
        buf_isa1 (simdEval_2928 _ _); buf_isa1 (simdEval_2929 _ _)
        buf_pure 2
        buf_store 8; · exact BufCell.write_uninit_zero_eq (a1 + 0x70#64) .w128 _
        buf_branch
        case isTrue => exfalso; rename_i h; revert h; decide
        buf_enter; buf_pure 2
        buf_store 16; · exact BufCell.write_uninit_zero_eq (a3 + 0x70#64) .w128 _
        buf_br; sqz_tail_ret
    · rw [ptsToUninit_split128 a1, ptsToUninit_split128 a3]
      simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_uninit, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      change (ptsTo a0 dqS (packLanes (dualLane s0 s1)) ∗ _ ∗ _) ⊢ _
      sep_perm
    · simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init, ProofLib.Arm64.V5.interpBufMem_arm64_nil]
      change _ ⊢ (ptsTo a0 dqS (packLanes (dualLane s0 s1)) ∗
        ptsTo a1 .full (keccakExtractPrefix 16 s0) ∗ ptsTo a3 .full (keccakExtractPrefix 16 s1))
      rw [← ptsTo_merge128_16lanes a1 s0, ← ptsTo_merge128_16lanes a3 s1]
      sep_perm
  · exact false_elim_entails

/-! ## 3. `load_block<136>` (`136`-Byte Dual-Slice Block Absorption) -/

/-- Persistent loaded context for `load_block<136>`. -/
@[expose] def LoadBlock136Ctx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded loadBlock136Atom pl

instance instSepPersistentLoadBlock136Ctx (pl : LinkPlacement) :
    SepPersistent (LoadBlock136Ctx pl) := by
  unfold LoadBlock136Ctx; infer_instance

/-- AAPCS64 contract for `load_block<136>`: absorbs `136`-byte blocks `blk0`, `blk1`. -/
@[expose] def loadBlock136Spec (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
      off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
      p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full (packDualState s0 s1) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
  post := fun rb _ =>
    ptsTo rb.x0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
    ptsTo rb.x1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
    ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
    ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1

private theorem getD_keccakXorBlock17_lt {s : KeccakState} {blk : List (BitVec 8)} {idx : Nat}
    (hidx : idx < 17) :
    (keccakXorBlock 17 s blk).getD idx 0#64 = s.getD idx 0#64 ^^^ packLane64 blk (8 * idx) := by
  unfold keccakXorBlock Array.getD; simp [show idx < 25 by omega, hidx]

theorem lane64_word128 (bs : List (BitVec 8)) (off : Nat) (idx : Fin 2) :
    lane64 (word128OfBytesLE bs off) idx = packLane64 bs (off + 8 * idx.val) := by
  rw [← word64OfBytesLE_eq_packLane64]; unfold lane64 word128OfBytesLE
  fin_cases idx <;> (
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [-BitVec.getLsbD_eq_getElem, hk])

private theorem xor_zip_word128_eq_dualLane (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (offBytes idx : Nat) (hidx : idx < 17) :
    (8 * idx = offBytes →
      AtomSep.evalSimdPermuteVal true 3#2 3#3
        (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) ^^^
        dualLane s0 s1 idx =
      dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx) ∧
    (8 * idx = offBytes + 8 →
      dualLane s0 s1 idx ^^^
        AtomSep.evalSimdPermuteVal true 3#2 7#3
          (word128OfBytesLE blk0 offBytes) (word128OfBytesLE blk1 offBytes) =
      dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) idx) := by
  refine ⟨fun hoff => ?_, fun hoff => ?_⟩
  · apply ext_lane64 <;>
      (rw [lane64_xor, zip1_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
       simp [lane64_word128, getD_keccakXorBlock17_lt hidx, hoff, BitVec.xor_comm])
  · apply ext_lane64 <;>
      (rw [lane64_xor, zip2_2d_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
       simp [lane64_word128, getD_keccakXorBlock17_lt hidx, hoff])

private theorem xor_ld1_word64_eq_dualLane16 (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    Arm64.setSimdLane ((word64OfBytesLE blk0 128).zeroExtend 128) 64 1
        ((word64OfBytesLE blk1 128).zeroExtend 128) ^^^
      dualLane s0 s1 16 =
    dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 16 := by
  apply ext_lane64 <;>
    (rw [lane64_xor, ld1_d1_pack, lane64_pack2x64, lane64_dualLane, lane64_dualLane]
     simp [word64OfBytesLE_eq_packLane64, getD_keccakXorBlock17_lt (by decide : 16 < 17),
       show 8 * 16 = 128 from rfl, BitVec.xor_comm])

private theorem word64OfBytesLE_drop_take8 (bs : List (BitVec 8)) (off : Nat) :
    word64OfBytesLE ((bs.drop off).take 8) 0 = word64OfBytesLE bs off := by
  unfold word64OfBytesLE AsmCore.word32OfBytesLE
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem slicePair_word64 (p0 : BitVec 64) (len0 : Nat) (p1 : BitVec 64) (len1 : Nat) :
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 0 = p0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 8 = BitVec.ofNat 64 len0 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 16 = p1 ∧
    word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) 24 = BitVec.ofNat 64 len1 := by
  have h8 : ∀ w : BitVec 64, (Arm64.leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length
  have hstep : ∀ (xs ys : List (BitVec 8)) (w : BitVec 64) (off : Nat), xs.length = off →
      word64OfBytesLE (xs ++ Arm64.leBytes64 w ++ ys) off = w := fun xs ys w off hoff => by
    subst hoff
    rw [← word64OfBytesLE_drop_take8,
      List.append_assoc, List.drop_left, List.take_left' (h8 w), AtomSep.Pure.word64OfBytesLE_leBytes64]
  unfold keccakSlicePairBytes
  refine ⟨hstep [] _ p0 0 rfl, ?_, ?_, ?_⟩
  · have h := hstep (Arm64.leBytes64 p0)
      (Arm64.leBytes64 p1 ++ Arm64.leBytes64 (BitVec.ofNat 64 len1)) (BitVec.ofNat 64 len0) 8 (h8 p0)
    simp only [List.append_assoc] at h; exact h
  · have h := hstep (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0))
      (Arm64.leBytes64 (BitVec.ofNat 64 len1)) p1 16 (by simp [h8])
    simp only [List.append_assoc] at h; exact h
  · have h := hstep (Arm64.leBytes64 p0 ++ Arm64.leBytes64 (BitVec.ofNat 64 len0) ++ Arm64.leBytes64 p1)
      [] (BitVec.ofNat 64 len1) 24 (by simp [h8])
    simp only [List.append_assoc] at h; exact h

private theorem loadBlock136_liveVen (pl : LinkPlacement) :
    emp ⊢ AtomLiveVeneersLoaded loadBlock136Atom mlkemV5KeccakLoad136_hints pl :=
  liveVen_of_noLiveCalls loadBlock136Atom mlkemV5KeccakLoad136_hints pl (by decide +kernel)

private def xorPrefixLanes (n : Nat) (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8))
    (i : Nat) : BitVec 128 :=
  if i < n then dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) i
  else dualLane s0 s1 i

private theorem xorPrefixLanes_zero (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    xorPrefixLanes 0 s0 s1 blk0 blk1 = dualLane s0 s1 := by
  funext i; simp [xorPrefixLanes]

private theorem packLanes_xorPrefixLanes_17 (s0 s1 : KeccakState) (blk0 blk1 : List (BitVec 8)) :
    packLanes (xorPrefixLanes 17 s0 s1 blk0 blk1) =
      packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) := by
  unfold packLanes packDualState
  refine congrArg List.flatten (List.map_congr_left fun i hi => ?_)
  rw [List.mem_range] at hi
  refine congrArg leBytes128 ?_
  unfold xorPrefixLanes
  by_cases hlt : i < 17
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hge : ∀ s blk, (keccakXorBlock 17 s blk).getD i 0#64 = s.getD i 0#64 := by
      intro s blk; unfold keccakXorBlock Array.getD; simp [hi, hlt]
    apply ext_lane64 <;> rw [lane64_dualLane, lane64_dualLane, hge, hge]

private theorem bufCell_read_xorPrefix (base : BitVec 64) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) (n k : Nat) (hge : n ≤ k) (hk : k < 25) :
    (BufCell.init base .full (packLanes (xorPrefixLanes n s0 s1 blk0 blk1))).read
      (base + BitVec.ofNat 64 (16 * k)) .w128 =
      some (.v128 (dualLane s0 s1 k)) := by
  rw [bufCell_read_packLanes base .full _ hk]
  simp [xorPrefixLanes, show ¬ (k < n) by omega]

private theorem bufCell_read_xorPrefix_zero (base : BitVec 64) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    (BufCell.init base .full (packLanes (xorPrefixLanes 0 s0 s1 blk0 blk1))).read base .w128 =
      some (.v128 (dualLane s0 s1 0)) := by
  rw [bufCell_read_packLanes_zero]; simp [xorPrefixLanes]

private theorem bufCell_write_xorPrefix (base : BitVec 64) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) (n : Nat) (hn : n < 17) (v : BitVec 128)
    (hv : v = dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) n) :
    (BufCell.init base .full (packLanes (xorPrefixLanes n s0 s1 blk0 blk1))).write
      (base + BitVec.ofNat 64 (16 * n)) .w128 (.v128 v) =
      some [.init base .full (packLanes (xorPrefixLanes (n + 1) s0 s1 blk0 blk1))] := by
  rw [bufCell_write_packLanes base _ (by omega) v, hv]
  have hfun : (fun i => if i = n then
        dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) n
      else xorPrefixLanes n s0 s1 blk0 blk1 i) = xorPrefixLanes (n + 1) s0 s1 blk0 blk1 := by
    funext i; unfold xorPrefixLanes
    by_cases h1 : i = n
    · subst h1; simp
    · by_cases h2 : i < n
      · simp [h1, h2, show i < n + 1 by omega]
      · simp [h1, h2, show ¬ (i < n + 1) by omega]
  rw [hfun]

private theorem bufCell_write_xorPrefix_zero (base : BitVec 64) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) (v : BitVec 128)
    (hv : v = dualLane (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1) 0) :
    (BufCell.init base .full (packLanes (xorPrefixLanes 0 s0 s1 blk0 blk1))).write base .w128 (.v128 v) =
      some [.init base .full (packLanes (xorPrefixLanes 1 s0 s1 blk0 blk1))] := by
  have h := bufCell_write_xorPrefix base s0 s1 blk0 blk1 0 (by decide) v hv
  simpa using h

private theorem bufCell_read_desc (a1 p0 p1 : BitVec 64) (dqDesc : Dfrac)
    (len0 len1 offD : Nat) (hoff : offD + 8 ≤ 32) :
    (BufCell.init a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1)).read
      (a1 + BitVec.ofNat 64 offD) .w64 =
      some (.int .w64 (word64OfBytesLE (keccakSlicePairBytes p0 len0 p1 len1) offD)) :=
  BufCell.read_init_w64 a1 dqDesc _ offD
    (by rw [keccakSlicePairBytes_length]; decide)
    (by rw [keccakSlicePairBytes_length]; omega)

private theorem bufCell_read_desc_0 (a1 p0 p1 : BitVec 64) (dqDesc : Dfrac) (len0 len1 : Nat) :
    (BufCell.init a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1)).read a1 .w64 =
      some (.int .w64 p0) := by
  have h := bufCell_read_desc a1 p0 p1 dqDesc len0 len1 0 (by decide)
  rw [(slicePair_word64 p0 len0 p1 len1).1] at h
  simpa using h

private theorem bufCell_read_blk128_zero (p : BitVec 64) (off : Nat) (dq : Dfrac)
    (blk : List (BitVec 8)) (hblk : blk.length = 136) :
    (BufCell.init (p + BitVec.ofNat 64 off) dq blk).read (p + BitVec.ofNat 64 off) .w128 =
      some (.v128 (word128OfBytesLE blk 0)) := by
  have h := BufCell.read_init_w128 (p + BitVec.ofNat 64 off) dq blk 0 (by omega) (by omega)
  simpa using h

private theorem bufCell_read_blk128_off (p : BitVec 64) (off boff : Nat) (dq : Dfrac)
    (blk : List (BitVec 8)) (hblk : blk.length = 136) (hboff : boff + 16 ≤ 136) :
    (BufCell.init (p + BitVec.ofNat 64 off) dq blk).read
      (p + (BitVec.ofNat 64 off + BitVec.ofNat 64 boff)) .w128 =
      some (.v128 (word128OfBytesLE blk boff)) := by
  rw [← BitVec.add_assoc]
  exact BufCell.read_init_w128 (p + BitVec.ofNat 64 off) dq blk boff (by omega) (by omega)

private theorem bufCell_read_blk64_128 (p : BitVec 64) (off : Nat) (dq : Dfrac)
    (blk : List (BitVec 8)) (hblk : blk.length = 136) :
    (BufCell.init (p + BitVec.ofNat 64 off) dq blk).read
      (p + (BitVec.ofNat 64 off + 128#64)) .w64 =
      some (.int .w64 (word64OfBytesLE blk 128)) := by
  rw [← BitVec.add_assoc]
  exact BufCell.read_init_w64 (p + BitVec.ofNat 64 off) dq blk 128 (by omega) (by omega)

private theorem not_hi_v5 {off k len : Nat} (hk : k ≤ 136) (hle : off + 136 ≤ len)
    (hlen : len < 2 ^ 32)
    (hbr : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + BitVec.ofNat 64 k) = true) :
    False := by
  simp only [BitVec.ult, decide_eq_true_eq] at hbr
  have hL : (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = off + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hR : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  omega

private theorem not_hi_v5_and {off k len : Nat} (hk : k ≤ 136) (hle : off + 136 ≤ len)
    (hlen : len < 2 ^ 32)
    (hbr : ((BitVec.ofNat 64 len).ule (BitVec.ofNat 64 off + BitVec.ofNat 64 k) &&
      !(BitVec.ofNat 64 off + BitVec.ofNat 64 k == BitVec.ofNat 64 len)) = true) :
    False := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
    decide_eq_true_eq] at hbr
  have hL : (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = off + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hR : (BitVec.ofNat 64 len).toNat = len := by rw [BitVec.toNat_ofNat]; omega
  have hge : len ≤ off + k := by rw [hL, hR] at hbr; exact hbr.1
  exact hbr.2 (BitVec.eq_of_toNat_eq (by omega))

private theorem loadBlock136_lowerSound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (envCtx : Arm64EnvCtx) :
    Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr loadBlock136Atom.id)
      (LoadBlock136Ctx pl) envCtx mlkemV5KeccakLoad136_cc 16 .sysv mlkemV5KeccakLoad136_l2 :=
  (mlkemV5KeccakLoad136_lowerSoundWith_liveVeneers onExit pl (LoadBlock136Ctx pl) envCtx
    Entails.rfl (Entails.trans (by sep_frame) (loadBlock136_liveVen pl))).forget

local macro "lb_step_mid" a0:term:max p0:term:max p1:term:max off:term:max dq0:term:max dq1:term:max
    s0:term:max s1:term:max blk0:term:max blk1:term:max hblk0:term:max hblk1:term:max
    hle0:term:max hlt0:term:max hle1:term:max hlt1:term:max
    boff:term:max k:term:max : tactic =>
  `(tactic| (
    buf_enter; buf_pure 64; buf_branch
    case isTrue => rename_i __h; exact False.elim (not_hi_v5 (by decide) $hle1 $hlt1 __h)
    buf_enter; buf_pure 64
    buf_load 2; · exact bufCell_read_blk128_off $p0 $off $boff $dq0 $blk0 $hblk0 (by decide)
    buf_pure 64
    buf_load 3; · exact bufCell_read_blk128_off $p1 $off $boff $dq1 $blk1 $hblk1 (by decide)
    buf_pure 64; buf_isa1 (simdEval_2107 _ _); buf_isa1 (simdEval_2111 _ _)
    buf_pure 64
    buf_load 0; · exact bufCell_read_xorPrefix $a0 $s0 $s1 $blk0 $blk1 $k $k (Nat.le_refl _) (by decide)
    buf_pure 64
    buf_load 0; · exact bufCell_read_xorPrefix $a0 $s0 $s1 $blk0 $blk1 $k ($k + 1) (by omega) (by decide)
    buf_isa1 (simdEval_899 _ _); buf_isa1 (simdEval_899 _ _)
    buf_pure 64
    buf_store 0; · exact bufCell_write_xorPrefix $a0 $s0 $s1 $blk0 $blk1 $k (by decide) _ ((xor_zip_word128_eq_dualLane $s0 $s1 $blk0 $blk1 $boff $k (by decide)).1 rfl)
    buf_pure 64
    buf_store 0; · exact bufCell_write_xorPrefix $a0 $s0 $s1 $blk0 $blk1 ($k + 1) (by decide) _ ((xor_zip_word128_eq_dualLane $s0 $s1 $blk0 $blk1 $boff ($k + 1) (by decide)).2 rfl)
    buf_pure 64; buf_branch
    case isTrue => rename_i __h; exact False.elim (not_hi_v5_and (by decide) $hle0 $hlt0 __h)))

theorem load_block_136_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqDesc dq0 dq1 : Dfrac) (p0 : BitVec 64) (len0 : Nat)
    (p1 : BitVec 64) (len1 off : Nat) (s0 s1 : KeccakState)
    (blk0 blk1 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr loadBlock136Atom.id) (LoadBlock136Ctx pl)
      (loadBlock136Spec dqDesc dq0 dq1 p0 len0 p1 len1 off s0 s1 blk0 blk1) := by
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq
    (envCtx := Arm64EnvCtx.empty (fun _ => pl.atomAddr loadBlock136Atom.id)
      mlkemV5KeccakLoad136_ccTable)
    (plan := Mem2RegPlan.empty) (checkMem2Reg_empty _) rfl (Nat.le_refl 16)
    (loadBlock136_lowerSound onExit pl _)
    (spec := {
      cc := 0
      pre := fun args => match args with
        | [.int .w64 a0, .int .w64 a1, .int .w64 a2] =>
            ⌜a2 = BitVec.ofNat 64 off ∧ blk0.length = 136 ∧ blk1.length = 136 ∧
              off + 136 ≤ len0 ∧ off + 136 ≤ len1 ∧ len0 < 2 ^ 32 ∧ len1 < 2 ^ 32 ∧
              p0.toNat + off + 136 ≤ 2 ^ 64 ∧ p1.toNat + off + 136 ≤ 2 ^ 64⌝ ∗
            ptsTo a0 .full (packDualState s0 s1) ∗
            ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
            ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
            ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
        | _ => ⌜False⌝
      post := fun args _ => match args with
        | [.int .w64 a0, .int .w64 a1, _] =>
            ptsTo a0 .full (packDualState (keccakXorBlock 17 s0 blk0) (keccakXorBlock 17 s1 blk1)) ∗
            ptsTo a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1) ∗
            ptsTo (p0 + BitVec.ofNat 64 off) dq0 blk0 ∗
            ptsTo (p1 + BitVec.ofNat 64 off) dq1 blk1
        | _ => ⌜False⌝
    })
    (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  intro args ab
  dsimp only
  split
  · rename_i a0 a1 a2
    refine AtomSep.pure_sepConj_elim_left fun ⟨ha2, hblk0, hblk1, hle0, hle1, hlt0, hlt1, _, _⟩ => ?_
    subst ha2
    have ⟨hsp0, hsp8, hsp16, hsp24⟩ := slicePair_word64 p0 len0 p1 len1
    refine bufWitness_intro (raw := arm64BufRawSem)
      (rets := [])
      (m₀ := [.init a0 .full (packLanes (xorPrefixLanes 0 s0 s1 blk0 blk1)),
              .init a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1),
              .init (p0 + BitVec.ofNat 64 off) dq0 blk0,
              .init (p1 + BitVec.ofNat 64 off) dq1 blk1])
      (m₁ := [.init a0 .full (packLanes (xorPrefixLanes 17 s0 s1 blk0 blk1)),
              .init a1 dqDesc (keccakSlicePairBytes p0 len0 p1 len1),
              .init (p0 + BitVec.ofNat 64 off) dq0 blk0,
              .init (p1 + BitVec.ofNat 64 off) dq1 blk1])
      (F := emp) ?_ ?_ ?_
    · buf_enter; buf_pure 64
      buf_load 1; · rw [bufCell_read_desc a1 p0 p1 dqDesc len0 len1 8 (by decide), hsp8]
      buf_pure 64; buf_branch
      case isTrue => rename_i h; exact False.elim (not_hi_v5 (by decide) hle0 hlt0 h)
      buf_enter; buf_pure 64
      buf_load 1; · rw [bufCell_read_desc a1 p0 p1 dqDesc len0 len1 24 (by decide), hsp24]
      buf_pure 64; buf_branch
      case isTrue => rename_i h; exact False.elim (not_hi_v5 (by decide) hle1 hlt1 h)
      buf_enter; buf_pure 64
      buf_load 1; · rw [bufCell_read_desc a1 p0 p1 dqDesc len0 len1 16 (by decide), hsp16]
      buf_load 1; · exact bufCell_read_desc_0 a1 p0 p1 dqDesc len0 len1
      buf_pure 64
      buf_load 2; · exact bufCell_read_blk128_zero p0 off dq0 blk0 hblk0
      buf_pure 64
      buf_load 3; · exact bufCell_read_blk128_zero p1 off dq1 blk1 hblk1
      buf_isa1 (simdEval_2107 _ _); buf_isa1 (simdEval_2111 _ _)
      buf_load 0; · exact bufCell_read_xorPrefix_zero a0 s0 s1 blk0 blk1
      buf_pure 64
      buf_load 0; · exact bufCell_read_xorPrefix a0 s0 s1 blk0 blk1 0 1 (by decide) (by decide)
      buf_isa1 (simdEval_899 _ _); buf_isa1 (simdEval_899 _ _)
      buf_store 0; · exact bufCell_write_xorPrefix_zero a0 s0 s1 blk0 blk1 _ ((xor_zip_word128_eq_dualLane s0 s1 blk0 blk1 0 0 (by decide)).1 rfl)
      buf_pure 64
      buf_store 0; · exact bufCell_write_xorPrefix a0 s0 s1 blk0 blk1 1 (by decide) _ ((xor_zip_word128_eq_dualLane s0 s1 blk0 blk1 0 1 (by decide)).2 rfl)
      buf_pure 64; buf_branch
      case isTrue => rename_i h; exact False.elim (not_hi_v5_and (by decide) hle0 hlt0 h)
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 16 2
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 32 4
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 48 6
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 64 8
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 80 10
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 96 12
      lb_step_mid a0 p0 p1 off dq0 dq1 s0 s1 blk0 blk1 hblk0 hblk1 hle0 hlt0 hle1 hlt1 112 14
      buf_enter; buf_pure 64; buf_branch
      case isTrue => rename_i h; exact False.elim (not_hi_v5 (by decide) hle1 hlt1 h)
      buf_enter; buf_pure 64
      buf_load 2; · exact bufCell_read_blk64_128 p0 off dq0 blk0 hblk0
      buf_isa1 (simdEval_259 _)
      buf_pure 64
      buf_load 0; · exact bufCell_read_xorPrefix a0 s0 s1 blk0 blk1 16 16 (Nat.le_refl _) (by decide)
      buf_load 3; · exact bufCell_read_blk64_128 p1 off dq1 blk1 hblk1
      buf_isa1 (simdEval_2609 _ _); buf_isa1 (simdEval_899 _ _)
      buf_pure 64
      buf_store 0; · exact bufCell_write_xorPrefix a0 s0 s1 blk0 blk1 16 (by decide) _ (xor_ld1_word64_eq_dualLane16 s0 s1 blk0 blk1)
      buf_ret; exact ⟨⟨_, rfl⟩, rfl⟩
    · simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_nil, xorPrefixLanes_zero]
      change (ptsTo a0 .full (packLanes (dualLane s0 s1)) ∗ _ ∗ _ ∗ _) ⊢ _
      sep_perm
    · dsimp only
      simp only [ProofLib.Arm64.V5.interpBufMem_arm64_init,
        ProofLib.Arm64.V5.interpBufMem_arm64_nil, packLanes_xorPrefixLanes_17]
      sep_perm
  · exact false_elim_entails

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonLoadSqueeze
