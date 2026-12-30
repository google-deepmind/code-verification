/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.F128
public import VerifiedLibraries.Musl.Proofs.Math.Atoms
public import VerifiedLibraries.Musl.Proofs.Math.RodataAtoms
public import VerifiedLibraries.Musl.Proofs.AtomTemplate

import ProofLib.Arm64.V5
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.Object.PlacementTransport
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.MathScalbnlV4

/-!
# Verified `scalbnl` (`VerifiedLibraries.Musl.Proofs.Math.Scalbnl`)

ProofLib V5 (`MidProg`) machine-code verification of stock musl 1.2.5 `scalbnl(long double x, int n)`
(`60` AArch64 instructions, `2` `.rodata` 16-byte scaling constants, calls `__multf3` and
`__extenddftf2`), parameterized over caller-provided `AbiCallOk` contracts for `__multf3` and
`__extenddftf2`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl.Math

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open VerifiedLibraries.Musl VerifiedLibraries.Musl.Pure

public section

/-- Bundle of the 2 `.rodata` 16-byte scaling constants referenced by `scalbnl`. -/
structure ScalbnlRodataBundle where
  cst16Off0 : ObjDataAtom
  cst16Off10 : ObjDataAtom

/-- Canonical `.rodata` bundle for `scalbnl`. -/
@[expose] def ScalbnlRodataBundle.canon : ScalbnlRodataBundle where
  cst16Off0 := scalbnlCst16Off0CanonAtom
  cst16Off10 := scalbnlCst16Off10CanonAtom

/-- Map canonical `scalbnl` code and `.rodata` `AtomId`s onto caller atoms. -/
@[expose] def ScalbnlRodataBundle.idMap (b : ScalbnlRodataBundle) (codeId : AtomId)
    (id : AtomId) : AtomId :=
  if id == scalbnlAtomId then codeId
  else if id == scalbnlCst16Off0CanonId then b.cst16Off0.id
  else if id == scalbnlCst16Off10CanonId then b.cst16Off10.id
  else id

/-- Decidable check that both `.rodata` atoms match the canonical `scalbnl` constants. -/
@[expose] def ScalbnlRodataBundle.matchesRodata (b : ScalbnlRodataBundle)
    (idMap : AtomId → AtomId) : Bool :=
  matchesRODataAtomTemplate idMap scalbnlCst16Off0CanonAtom b.cst16Off0 &&
  matchesRODataAtomTemplate idMap scalbnlCst16Off10CanonAtom b.cst16Off10

/-- Decidable check that `atom` and `b` match the canonical `scalbnl` code and `.rodata` templates. -/
@[expose] def ScalbnlRodataBundle.matchesScalbnl (b : ScalbnlRodataBundle)
    (atom : CodeAtom) : Bool :=
  let idMap := b.idMap atom.id
  matchesCodeAtomTemplate idMap scalbnlCanonAtom atom &&
  b.matchesRodata idMap

/-- Loaded `.rodata` separation-logic predicate for `scalbnl`'s two scaling constants. -/
@[expose] def ScalbnlRodataBundle.loaded (b : ScalbnlRodataBundle) (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded b.cst16Off0 pl ∗ RODataAtomLoaded b.cst16Off10 pl

instance instSepPersistentScalbnlRodataBundleLoaded (b : ScalbnlRodataBundle) (pl : LinkPlacement) :
    SepPersistent (b.loaded pl) := by
  unfold ScalbnlRodataBundle.loaded
  infer_instance

/-- Relational `__multf3` callee contract parameterized by `mulRel` and `stackNeed`. -/
@[expose] def scalbnlMulRelSpec (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜mulRel rb.simd.v0 rb.simd.v1 rb'.simd.v0⌝

/-- Standard `F128ResultEq`-based `__multf3` callee contract guarded by `b.extractLsb' 0 64 = 0#64`
    (satisfied by every power-of-two scaling factor passed by `scalbnl`, so both full IEEE-754
    `__multf3` and carry-safe `__multf3` specifications imply it directly). -/
@[expose] def scalbnlMulSpec (stackNeed : Nat) : AbiSpec :=
  scalbnlMulRelSpec (fun a b r => b.extractLsb' 0 64 = 0#64 → F128ResultEq (f128Mul a b) r)
    stackNeed

/-- Functional `__multf3` callee contract parameterized by `mulFn`. -/
@[expose] def scalbnlMulFnSpec (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (stackNeed : Nat) : AbiSpec :=
  scalbnlMulRelSpec (fun a b r => r = mulFn a b) stackNeed

/-- Exact `__extenddftf2` callee contract. -/
@[expose] def scalbnlExtenddftf2Spec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = f64ToF128 (rb.simd.v0.extractLsb' 0 64)⌝

/-- Total stack requirement for `scalbnl` given callee stack bounds (`80 + max mulStack extStack`). -/
@[expose] def scalbnlStackNeed (mulStack extStack : Nat) : Nat :=
  80 + Nat.max mulStack extStack

/-- Functional `scalbnl` contract parameterized by `mulFn` (`scalbnlModel mulFn`). -/
@[expose] def scalbnlSpecOf (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜rb'.simd.v0 = scalbnlModel mulFn rb.simd.v0 (BitVec.truncate 32 rb.x0)⌝

/-- Standard IEEE-754 `F128ResultEq` `scalbnl` contract (`scalbnlModelStd`). -/
@[expose] def scalbnlSpec (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre _ := emp
  post rb rb' := ⌜F128ResultEq (scalbnlModelStd rb.simd.v0 (BitVec.truncate 32 rb.x0)) rb'.simd.v0⌝

#derive_abi_frames scalbnlSpecOf
#derive_abi_frames scalbnlSpec

end

section Internal

open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Generated.MathScalbnlV4

private def scalbnlCPos : BitVec 128 := 0x7ffe000000000000#64 ++ 0#64
private def scalbnlCNeg : BitVec 128 := 0x0072000000000000#64 ++ 0#64

/-- Relational model of `scalbnl(x, n)` parameterized by an arbitrary `__multf3` relation `mulRel`. -/
private def ScalbnlRel (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop)
    (x : BitVec 128) (n : BitVec 32) (r : BitVec 128) : Prop :=
  if 16383 < n.toInt then
    let n1 := n - 16383#32
    ∃ x1, mulRel x scalbnlCPos x1 ∧
      if 16383 < n1.toInt then
        let n2 := if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32
        ∃ x2, mulRel x1 scalbnlCPos x2 ∧ mulRel x2 (pow2F128Bits (n2 + 16383#32)) r
      else
        mulRel x1 (pow2F128Bits (n1 + 16383#32)) r
  else if -16382 ≤ n.toInt then
    mulRel x (pow2F128Bits (n + 16383#32)) r
  else
    let n1 := n + 16269#32
    ∃ x1, mulRel x scalbnlCNeg x1 ∧
      if -16382 ≤ n1.toInt then
        mulRel x1 (pow2F128Bits (n1 + 16383#32)) r
      else
        let n2 := if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382)
        ∃ x2, mulRel x1 scalbnlCNeg x2 ∧ mulRel x2 (pow2F128Bits (n2 + 16383#32)) r

private def scalbnlSym : SymId := 4

private def scalbnlSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.atomAddr scalbnlCst16Off10CanonId
  | 1 => pl.symAddr "__multf3"
  | 2 => pl.atomAddr scalbnlCst16Off0CanonId
  | 3 => pl.symAddr "__extenddftf2"
  | 4 => pl.atomAddr scalbnlCanonAtom.id
  | _ => 0#64

private def scalbnlStackOf (mulStack extStack : Nat) : SymId → Nat
  | 1 => mulStack
  | 3 => extStack
  | 4 => scalbnlStackNeed mulStack extStack
  | _ => 0

private def scalbnlMulV4Spec (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    V4CallSpec SepProp where
  cc := 1
  pre args := ⌜∃ a b : BitVec 128, args = [.v128 a, .v128 b]⌝
  post args rets :=
    match args, rets with
    | [.v128 a, .v128 b], [.v128 r] => ⌜mulRel a b r⌝
    | _, _ => ⌜False⌝

private def scalbnlExtV4Spec : V4CallSpec SepProp where
  cc := 2
  pre args := ⌜∃ a : BitVec 128, args = [.v128 a]⌝
  post args rets :=
    match args, rets with
    | [.v128 a], [.v128 r] => ⌜r = f64ToF128 (a.extractLsb' 0 64)⌝
    | _, _ => ⌜False⌝

private def scalbnlV4Spec (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    V4CallSpec SepProp where
  cc := 0
  pre args := ⌜∃ (n64 : BitVec 64) (x : BitVec 128), args = [.int .w64 n64, .v128 x]⌝
  post args rets :=
    match args, rets with
    | [.int .w64 n64, .v128 x], [.v128 r] => ⌜ScalbnlRel mulRel x (BitVec.truncate 32 n64) r⌝
    | _, _ => ⌜False⌝

private def scalbnlExt (pl : LinkPlacement)
    (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) : Arm64EnvCtx :=
  ((Arm64EnvCtx.empty (scalbnlSymAddr pl) scalbnl_ccTable).withCall 1 1
    (scalbnlMulV4Spec mulRel)).withCall 3 2 scalbnlExtV4Spec

private def scalbnlProg : MidProg :=
  MidProg.add MidProg.empty scalbnlSym
    { fn := scalbnl_l2, cc := 0,
      abPred := FrameChunksAbLayout scalbnl_hints.frameSize scalbnl_hints.chunks }

private theorem scalbnlProg_fns_1 : scalbnlProg.fns 1 = none := by
  unfold scalbnlProg
  rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]

private theorem scalbnlProg_fns_3 : scalbnlProg.fns 3 = none := by
  unfold scalbnlProg
  rw [MidProg.lookup_add_ne _ _ (by decide), MidProg.lookup_empty]

private theorem scalbnlExt_calls_1 (pl : LinkPlacement)
    (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    (scalbnlExt pl mulRel).calls 1 1 (scalbnlMulV4Spec mulRel) :=
  Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

private theorem scalbnlExt_calls_3 (pl : LinkPlacement)
    (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    (scalbnlExt pl mulRel).calls 3 2 scalbnlExtV4Spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem ptsTo_merge_w64_to_w128 (a : BitVec 64) (lo hi : BitVec 64) :
    (ptsTo a .full (Val.encodeLE .w64 (.int .w64 lo)) ∗
     ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 hi))) ⊢
      ptsTo a .full (Val.encodeLE .w128 (.v128 (hi ++ lo))) := by
  have hApp : Val.encodeLE .w128 (.v128 (hi ++ lo)) =
      Val.encodeLE .w64 (.int .w64 lo) ++ Val.encodeLE .w64 (.int .w64 hi) := by
    simp only [Val.encodeLE, Val.as128, Val.as64, leBytes128_append64]
  rw [hApp]
  have hLen1 : (Val.encodeLE .w64 (.int .w64 lo)).length = 8 := by simp [Val.encodeLE]
  have hLen2 : (Val.encodeLE .w64 (.int .w64 hi)).length = 8 := by simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := Val.encodeLE .w64 (.int .w64 lo)) (bs2 := Val.encodeLE .w64 (.int .w64 hi))
    (by omega)
  rw [hLen1] at hEq
  exact Entails.of_eq hEq.symm

private theorem ptsTo_split_w128_to_w64 (a : BitVec 64) (v : BitVec 128) :
    ptsTo a .full (Val.encodeLE .w128 (.v128 v)) ⊢
      (ptsTo a .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64))) ∗
       ptsTo (a + 8#64) .full (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64)))) := by
  have hSplit : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64, hi]
    · have h64' : i - 64 < 64 := by omega
      have hAdd : 64 + (i - 64) = i := by omega
      simp [h64, h64', hAdd]
  have hApp : Val.encodeLE .w128 (.v128 (v.extractLsb' 64 64 ++ v.extractLsb' 0 64)) =
      Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64)) ++
      Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64)) := by
    simp only [Val.encodeLE, Val.as128, Val.as64, leBytes128_append64]
  rw [← hSplit] at hApp
  rw [hApp]
  have hLen1 : (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64))).length = 8 := by
    simp [Val.encodeLE]
  have hLen2 : (Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64))).length = 8 := by
    simp [Val.encodeLE]
  have hEq := ptsTo_append (addr := a) (dq := .full)
    (bs1 := Val.encodeLE .w64 (.int .w64 (v.extractLsb' 0 64)))
    (bs2 := Val.encodeLE .w64 (.int .w64 (v.extractLsb' 64 64))) (by omega)
  rw [hLen1] at hEq
  exact Entails.of_eq hEq

private theorem sep_pure_left_elim {φ : Prop} {F Q : SepProp} (h : φ → (F ⊢ Q)) :
    (⌜φ⌝ ∗ F) ⊢ Q :=
  sepTree_extract_pure (.node (.leaf ⌜φ⌝) (.leaf F)) (.leaf F) φ Q rfl h

private theorem wpProgOps_call_scalbnlExt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a])
    (hCont : ∀ r : BitVec 128, r = f64ToF128 (a.extractLsb' 0 64) →
      F ⊢ wpOps (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (scalbnlExt pl mulRel) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.v128 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (scalbnlExt pl mulRel) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 3 2 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := scalbnlProg_fns_3)
    (hExt := scalbnlExt_calls_3 pl mulRel) (F := F) ?_ ?_
  · rw [hArgs]
    dsimp only [scalbnlExtV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F))
      (sepConj_mono_left _ (pure_intro ⟨a, rfl⟩))
  · intro rets
    rw [hArgs]
    match rets with
    | [.v128 r] =>
      dsimp only [scalbnlExtV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      dsimp only [scalbnlExtV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem wpProgOps_call_scalbnlMul
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {ab : AllocaId → BitVec 64} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {F : SepProp} {a b : BitVec 128}
    (hArgs : envGetList env argVars = [.v128 a, .v128 b])
    (hCont : ∀ r : BitVec 128, mulRel a b r →
      F ⊢ wpOps (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
            { tlsBase := 0#64 } (fun o _ => onExit o))
          .erased (scalbnlExt pl mulRel) { tlsBase := 0#64 } ab (fun o _ => onExit o)
          rest (.v128 r :: env) k) :
    F ⊢ wpOps (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (scalbnlExt pl mulRel) { tlsBase := 0#64 } ab (fun o _ => onExit o)
        (.call 1 1 argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (hNone := scalbnlProg_fns_1)
    (hExt := scalbnlExt_calls_1 pl mulRel) (F := F) ?_ ?_
  · rw [hArgs]
    dsimp only [scalbnlMulV4Spec]
    exact Entails.trans (by sep_perm : F ⊢ (emp ∗ F))
      (sepConj_mono_left _ (pure_intro ⟨a, b, rfl⟩))
  · intro rets
    rw [hArgs]
    match rets with
    | [.v128 r] =>
      dsimp only [scalbnlMulV4Spec, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append]
      exact sep_pure_left_elim fun hr => hCont r hr
    | [] | .int _ _ :: _ | .bool _ :: _ | .v128 _ :: _ :: _ =>
      dsimp only [scalbnlMulV4Spec]
      exact sep_pure_left_elim fun h => False.elim h

private theorem scalbnl_fmov_one :
    BitVec.zeroExtend 128 (vfpExpandImm64 (BitVec.ofNat 8 ((3952 - 3584) % 256))) =
      BitVec.zeroExtend 128 f64One := by
  decide

private theorem scalbnl_extract_one :
    f64ToF128 ((BitVec.zeroExtend 128 f64One).extractLsb' 0 64) = f128One := by
  decide

private theorem scalbnl_one_lo_bytes :
    Val.encodeLE MemW.w64 (Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes128 f128One)))) =
      Val.encodeLE .w64 (.int .w64 0#64) := by
  decide

private theorem scalbnl_one_hi_decode :
    Val.decodeLE MemW.w64 (List.take 8 (List.drop 0 (leBytes64 (BitVec.extractLsb' 64 64 f128One)))) =
      Val.int .w64 0x3fff000000000000#64 := by
  decide

private theorem scalbnl_bvInsertBits_hi (e : BitVec 32) :
    bvInsertBits 48 16 0x3fff000000000000#64 (BitVec.zeroExtend 64 e) =
      BitVec.zeroExtend 64 (e.extractLsb' 0 16) <<< 48 := by
  unfold bvInsertBits
  dsimp only
  have h1 : (0x3fff000000000000#64 &&& ~~~(BitVec.ofNat 64 (2 ^ 16 - 1) <<< 48)) = 0#64 := by
    decide
  rw [h1, BitVec.zero_or]
  have h2 : BitVec.zeroExtend 64 e &&& BitVec.ofNat 64 (2 ^ 16 - 1) =
      BitVec.zeroExtend 64 (e.extractLsb' 0 16) := by
    apply BitVec.eq_of_toNat_eq
    have hMask : (BitVec.ofNat 64 (2 ^ 16 - 1)).toNat = 2 ^ 16 - 1 := by decide
    simp only [BitVec.toNat_and, hMask, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
      BitVec.extractLsb'_toNat, Nat.shiftRight_zero]
    have he : e.toNat < 2 ^ 32 := e.isLt
    omega
  rw [h2]

private theorem scalbnl_epilogue_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop)
    (ab : AllocaId → BitVec 64)
    (xVal : BitVec 128) (nVal : BitVec 32)
    (post : List Val → SepProp)
    (hPost : ∀ r : BitVec 128, mulRel xVal (pow2F128Bits (nVal + 16383#32)) r →
      (emp : SepProp) ⊢ post [.v128 r]) :
    (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
     ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 xVal)) ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 16) ⊢
      wpBlockTerm (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
          { tlsBase := 0#64 } (fun o _ => onExit o))
        .erased (scalbnlExt pl mulRel) { tlsBase := 0#64 } scalbnl_l2 ab
        (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep scalbnl_l2.allocas ab ∗ post rets))
        (fun rets => |==> (midAllocaRes «IPM».instIpmLogicAtomSep scalbnl_l2.allocas ab ∗ post rets))
        (fun o _ => onExit o) 11
        [.int .w64 (BitVec.zeroExtend 64 nVal), .int .w64 (ab 0 + 48#64)] := by
  prog_steps_block
  rw [scalbnl_fmov_one]
  refine wpProgOps_call_scalbnlExt rfl fun rExt hrExt => ?_
  rw [scalbnl_extract_one] at hrExt
  subst hrExt
  prog_steps_block
  refine Entails.trans (sepConj_mono_left _ (ptsTo_split_w128_to_w64 (ab 0 + 32#64) f128One)) ?_
  have hAddr40 : ab 0 + 32#64 + 8#64 = ab 0 + 40#64 := by bv_omega
  rw [hAddr40]
  prog_steps_block
  rw [scalbnl_one_lo_bytes, scalbnl_one_hi_decode]
  simp only [↓reduceDIte]
  rw [scalbnl_bvInsertBits_hi]
  have hAddr24 : ab 0 + 24#64 = (ab 0 + 16#64) + 8#64 := by bv_omega
  rw [hAddr24]
  refine Entails.trans (by sep_perm : _ ⊢
      ((ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 0#64)) ∗
        ptsTo ((ab 0 + 16#64) + 8#64) .full
          (Val.encodeLE .w64 (.int .w64 (BitVec.zeroExtend 64 ((nVal + 16383#32).extractLsb' 0 16) <<< 48)))) ∗
       (ptsTo (ab 0 + 32#64) .full (leBytes64 (BitVec.extractLsb' 0 64 f128One)) ∗
        ptsTo (ab 0 + 40#64) .full (leBytes64 (BitVec.extractLsb' 64 64 f128One)) ∗
        ⌜(ab 0).toNat + 48 ≤ 2 ^ 64⌝ ∗
        ptsTo (ab 0) .full (leBytes128 xVal)))) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsTo_merge_w64_to_w128 (ab 0 + 16#64) 0#64 _)) ?_
  prog_steps_block
  refine wpProgOps_call_scalbnlMul rfl fun r hr => ?_
  prog_steps_block
  have hPow2 : BitVec.zeroExtend 64 ((nVal + 16383#32).extractLsb' 0 16) <<< 48 ++ 0#64 =
      pow2F128Bits (nVal + 16383#32) := rfl
  rw [hPow2] at hr
  prog_reclaim
  exact Entails.trans (by sep_perm : _ ⊢ emp) (hPost r hr)

private theorem scalbnl_progArch_symAddr_0 (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (scalbnlExt pl mulRel) 0 =
      pl.atomAddr scalbnlCst16Off10CanonId := rfl

private theorem scalbnl_progArch_symAddr_2 (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop) :
    (progArch arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
      { tlsBase := 0#64 } (fun o _ => onExit o)).symAddr (scalbnlExt pl mulRel) 2 =
      pl.atomAddr scalbnlCst16Off0CanonId := rfl

private theorem scalbnl_cst16Off0_decode :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 scalbnlCst16Off0CanonAtom.bytes)) =
      .v128 scalbnlCNeg := by
  decide

private theorem scalbnl_cst16Off10_decode :
    Val.decodeLE .w128 (List.take MemW.w128.bytes (List.drop 0 scalbnlCst16Off10CanonAtom.bytes)) =
      .v128 scalbnlCPos := by
  decide

private theorem bv32_toInt_add_16269_ge (n : BitVec 32)
    (hHi : (4294934644#32).ult n = true) :
    -16382 ≤ (n + 16269#32).toInt := by
  have h1 : (4294934644#32).toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hHi
  have h2 : (4294934644#32).toNat = 4294934644 := by decide
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  split <;> omega

private theorem bv32_toInt_add_16269_lt (n : BitVec 32)
    (hLe : ¬ (-16382 ≤ n.toInt)) (hNotHi : ¬ (4294934644#32).ult n = true) :
    ¬ (-16382 ≤ (n + 16269#32).toInt) := by
  have h1 : ¬ ((4294934644#32).toNat < n.toNat) := fun h => hNotHi (BitVec.ult_iff_toNat_lt.mpr h)
  have h2 : (4294934644#32).toNat = 4294934644 := by decide
  rw [BitVec.toInt_eq_toNat_cond] at hLe ⊢
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  split at hLe <;> split <;> omega

private theorem bv32_toInt_sub_16383_le (n : BitVec 32)
    (hGt : 16383 < n.toInt) (hUlt : n.ult 32767#32 = true) :
    ¬ (16383 < (n - 16383#32).toInt) := by
  have h1 : n.toNat < (32767#32).toNat := BitVec.ult_iff_toNat_lt.mp hUlt
  have h2 : (32767#32).toNat = 32767 := by decide
  rw [BitVec.toInt_eq_toNat_cond] at hGt ⊢
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  split at hGt <;> split <;> omega

private theorem bv32_toInt_sub_16383_gt (n : BitVec 32)
    (hGt : 16383 < n.toInt) (hNotUlt : ¬ n.ult 32767#32 = true) :
    16383 < (n - 16383#32).toInt := by
  have h1 : ¬ (n.toNat < (32767#32).toNat) := fun h => hNotUlt (BitVec.ult_iff_toNat_lt.mpr h)
  have h2 : (32767#32).toNat = 32767 := by decide
  rw [BitVec.toInt_eq_toNat_cond] at hGt ⊢
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  split at hGt <;> split <;> omega

private theorem bv32_neg_clamp (n : BitVec 32)
    (hLe : ¬ (-16382 ≤ n.toInt)) (hNotHi : ¬ (4294934644#32).ult n = true) :
    (if (4294918376#32).ult n = true then n else 4294918376#32) + 32538#32 =
      if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382) := by
  have h1 : ¬ ((4294934644#32).toNat < n.toNat) := fun h => hNotHi (BitVec.ult_iff_toNat_lt.mpr h)
  have h2 : (4294934644#32).toNat = 4294934644 := by decide
  have h3 : (4294918376#32).toNat = 4294918376 := by decide
  have hC : (4294918376#32 + 32538#32 : BitVec 32) = BitVec.ofInt 32 (-16382) := by decide
  rw [BitVec.toInt_eq_toNat_cond] at hLe
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  by_cases hhi : (4294918376#32).ult n = true
  · have hhi' : (4294918376#32).toNat < n.toNat := BitVec.ult_iff_toNat_lt.mp hhi
    have hGe : -16382 ≤ (n + 32538#32).toInt := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      split at hLe <;> split <;> omega
    simp only [hhi, hGe, ↓reduceIte]
  · have hhi' : ¬ ((4294918376#32).toNat < n.toNat) := fun h => hhi (BitVec.ult_iff_toNat_lt.mpr h)
    by_cases heq : n.toNat = 4294918376
    · have hnEq : n = 4294918376#32 := BitVec.eq_of_toNat_eq (by rw [heq, h3])
      subst hnEq
      decide
    · have hLt2 : ¬ (-16382 ≤ (n + 32538#32).toInt) := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        split at hLe <;> split <;> omega
      simp only [hhi, hLt2, Bool.false_eq_true, ↓reduceIte, hC]

private theorem bv32_pos_clamp (n : BitVec 32)
    (hGt : 16383 < n.toInt) (hNotUlt : ¬ n.ult 32767#32 = true) :
    (if n.ult 49149#32 = true then n else 49149#32) + 4294934530#32 =
      if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32 := by
  have h1 : ¬ (n.toNat < (32767#32).toNat) := fun h => hNotUlt (BitVec.ult_iff_toNat_lt.mpr h)
  have h2 : (32767#32).toNat = 32767 := by decide
  have h3 : (49149#32).toNat = 49149 := by decide
  have hC : (49149#32 + 4294934530#32 : BitVec 32) = 16383#32 := by decide
  have hSub : ∀ m : BitVec 32, m + 4294934530#32 = m - 32766#32 := fun m => by bv_omega
  rw [BitVec.toInt_eq_toNat_cond] at hGt
  have hlt : n.toNat < 2 ^ 32 := n.isLt
  by_cases hlo : n.ult 49149#32 = true
  · have hlo' : n.toNat < (49149#32).toNat := BitVec.ult_iff_toNat_lt.mp hlo
    have hLe2 : (n - 32766#32).toInt ≤ 16383 := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      split at hGt <;> split <;> omega
    simp only [hlo, hLe2, ↓reduceIte, hSub]
  · have hlo' : ¬ (n.toNat < (49149#32).toNat) := fun h => hlo (BitVec.ult_iff_toNat_lt.mpr h)
    by_cases heq : n.toNat = 49149
    · have hnEq : n = 49149#32 := BitVec.eq_of_toNat_eq (by rw [heq, h3])
      subst hnEq
      decide
    · have hGt2 : ¬ ((n - 32766#32).toInt ≤ 16383) := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        split at hGt <;> split <;> omega
      simp only [hlo, hGt2, Bool.false_eq_true, ↓reduceIte, hC]

private theorem scalbnl_roundtrip_cNeg :
    word128OfBytesLE (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 scalbnlCNeg)))) 0 =
      scalbnlCNeg := by
  decide

private theorem scalbnl_roundtrip_cPos :
    word128OfBytesLE (List.take MemW.w128.bytes (List.drop 0 (Val.encodeLE MemW.w128 (Val.v128 scalbnlCPos)))) 0 =
      scalbnlCPos := by
  decide

private theorem scalbnl_wp
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop)
    (n64 : BitVec 64) (x : BitVec 128) :
    (ptsTo (pl.atomAddr scalbnlCst16Off0CanonId) .discarded scalbnlCst16Off0CanonAtom.bytes ∗
     ptsTo (pl.atomAddr scalbnlCst16Off10CanonId) .discarded scalbnlCst16Off10CanonAtom.bytes) ⊢
      wpProgCall arm64V4Arch .erased scalbnlProg (scalbnlExt pl mulRel)
        { tlsBase := 0#64 } (fun o _ => onExit o) scalbnlSym 0 [.int .w64 n64, .v128 x]
        ((scalbnlV4Spec mulRel).post [.int .w64 n64, .v128 x]) := by
  prog_inline
  intro ab _
  prog_alloca_split (ab 0) into [16, 8, 8, 16]
  prog_steps
  generalize hn : BitVec.truncate 32 n64 = n
  split
  · rename_i hLt
    have hNotGt : ¬ (16383 < n.toInt) := by
      have h : n.toInt < (16384#32).toInt := (BitVec.slt_iff_toInt_lt).mp hLt
      have h16384 : (16384#32).toInt = 16384 := by decide
      omega
    prog_steps
    split
    · rename_i hGt
      have hGeMin : -16382 ≤ n.toInt := by
        have h : (4294950913#32).toInt < n.toInt := (BitVec.slt_iff_toInt_lt).mp hGt
        have hMin : (4294950913#32).toInt = -16383 := by decide
        omega
      prog_steps_block
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
         ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 x)) ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToUninit (ab 0 + 32#64) 16)) ?_
      refine scalbnl_epilogue_wp onExit pl mulRel ab x n _ fun r hr => ?_
      dsimp only [scalbnlV4Spec]
      exact pure_intro (by rw [hn]; unfold ScalbnlRel; simp [hNotGt, hGeMin, hr])
    · rename_i hLe
      have hNotGeMin : ¬ (-16382 ≤ n.toInt) := by
        have h : ¬ ((4294950913#32).toInt < n.toInt) := by
          intro hc; exact hLe ((BitVec.slt_iff_toInt_lt).mpr hc)
        have hMin : (4294950913#32).toInt = -16383 := by decide
        omega
      prog_steps
      rw [scalbnl_progArch_symAddr_2]
      prog_steps
      rw [scalbnl_cst16Off0_decode]
      refine wpProgOps_call_scalbnlMul rfl fun x1 hx1 => ?_
      prog_steps
      split
      · rename_i hHi
        have hN1Ge := bv32_toInt_add_16269_ge n hHi
        prog_steps_block; prog_steps_block; prog_steps_block
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
           ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 x1)) ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 16)) ?_
        refine scalbnl_epilogue_wp onExit pl mulRel ab x1 (n + 16269#32) _ fun r hr => ?_
        dsimp only [scalbnlV4Spec]
        exact pure_intro (by
          rw [hn]; unfold ScalbnlRel
          simp only [hNotGt, hNotGeMin, ↓reduceIte, hN1Ge]
          exact ⟨x1, hx1, hr⟩)
      · rename_i hLoEq
        have hN1Lt := bv32_toInt_add_16269_lt n hNotGeMin hLoEq
        prog_steps
        refine wpProgOps_call_scalbnlMul rfl fun x2 hx2 => ?_
        rw [scalbnl_roundtrip_cNeg] at hx2
        prog_steps_block; prog_steps_block
        have hN2Eq := bv32_neg_clamp n hNotGeMin hLoEq
        rw [hN2Eq]
        refine Entails.trans (by sep_perm : _ ⊢
          (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
           ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 x2)) ∗
           ptsToUninit (ab 0 + 16#64) 8 ∗
           ptsToUninit (ab 0 + 24#64) 8 ∗
           ptsToUninit (ab 0 + 32#64) 16)) ?_
        refine scalbnl_epilogue_wp onExit pl mulRel ab x2
          (if -16382 ≤ (n + 32538#32).toInt then n + 32538#32 else BitVec.ofInt 32 (-16382)) _
          fun r hr => ?_
        dsimp only [scalbnlV4Spec]
        exact pure_intro (by
          rw [hn]; unfold ScalbnlRel
          simp only [hNotGt, hNotGeMin, ↓reduceIte, hN1Lt]
          exact ⟨x1, hx1, x2, hx2, hr⟩)
  · rename_i hGe
    have hGtMax : 16383 < n.toInt := by
      have h : ¬ (n.toInt < (16384#32).toInt) := by
        intro hc; exact hGe ((BitVec.slt_iff_toInt_lt).mpr hc)
      have h16384 : (16384#32).toInt = 16384 := by decide
      omega
    prog_steps
    rw [scalbnl_progArch_symAddr_0]
    prog_steps
    rw [scalbnl_cst16Off10_decode]
    refine wpProgOps_call_scalbnlMul rfl fun x1 hx1 => ?_
    prog_steps
    split
    · rename_i hUlt
      have hN1Le := bv32_toInt_sub_16383_le n hGtMax hUlt
      prog_steps_block; prog_steps_block; prog_steps_block
      have hSubEq : n + 4294950913#32 = n - 16383#32 := by bv_omega
      rw [hSubEq]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
         ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 x1)) ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToUninit (ab 0 + 32#64) 16)) ?_
      refine scalbnl_epilogue_wp onExit pl mulRel ab x1 (n - 16383#32) _ fun r hr => ?_
      dsimp only [scalbnlV4Spec]
      exact pure_intro (by
        rw [hn]; unfold ScalbnlRel
        simp only [hGtMax, ↓reduceIte, hN1Le]
        exact ⟨x1, hx1, hr⟩)
    · rename_i hUge
      have hN1Gt := bv32_toInt_sub_16383_gt n hGtMax hUge
      prog_steps
      refine wpProgOps_call_scalbnlMul rfl fun x2 hx2 => ?_
      rw [scalbnl_roundtrip_cPos] at hx2
      prog_steps_block; prog_steps_block
      have hN2Eq := bv32_pos_clamp n hGtMax hUge
      rw [hN2Eq]
      refine Entails.trans (by sep_perm : _ ⊢
        (⌜(ab 0).toNat + ({ size := 48, align := 16 } : AllocaSlot).size ≤ 2 ^ 64⌝ ∗
         ptsTo (ab 0) .full (Val.encodeLE .w128 (.v128 x2)) ∗
         ptsToUninit (ab 0 + 16#64) 8 ∗
         ptsToUninit (ab 0 + 24#64) 8 ∗
         ptsToUninit (ab 0 + 32#64) 16)) ?_
      refine scalbnl_epilogue_wp onExit pl mulRel ab x2
        (if (n - 32766#32).toInt ≤ 16383 then n - 32766#32 else 16383#32) _
        fun r hr => ?_
      dsimp only [scalbnlV4Spec]
      exact pure_intro (by
        rw [hn]; unfold ScalbnlRel
        simp only [hGtMax, ↓reduceIte, hN1Gt]
        exact ⟨x1, hx1, x2, hx2, hr⟩)

/-! ### Pure `ScalbnlRel` Bridges (`scalbnlModel` & `scalbnlModelStd`) -/

private theorem scalbnlRel_fn (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (x : BitVec 128) (n : BitVec 32) (r : BitVec 128)
    (h : ScalbnlRel (fun a b r => r = mulFn a b) x n r) :
    r = scalbnlModel mulFn x n := by
  unfold ScalbnlRel at h
  unfold scalbnlModel
  dsimp only [scalbnlCPos, scalbnlCNeg] at h
  by_cases h1 : 16383 < n.toInt
  · simp only [h1, ↓reduceIte] at h ⊢
    refine Exists.elim h fun x1 h1' => ?_
    by_cases h2 : 16383 < (n - 16383#32).toInt
    · simp only [h2, ↓reduceIte] at h1' ⊢
      refine Exists.elim h1'.2 fun x2 h2' => ?_
      rw [h2'.2, h2'.1, h1'.1]
    · simp only [h2, ↓reduceIte] at h1' ⊢
      rw [h1'.2, h1'.1]
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : -16382 ≤ n.toInt
    · simp only [h2, ↓reduceIte] at h ⊢
      exact h
    · simp only [h2, ↓reduceIte] at h ⊢
      refine Exists.elim h fun x1 h1' => ?_
      by_cases h3 : -16382 ≤ (n + 16269#32).toInt
      · simp only [h3, ↓reduceIte] at h1' ⊢
        rw [h1'.2, h1'.1]
      · simp only [h3, ↓reduceIte] at h1' ⊢
        refine Exists.elim h1'.2 fun x2 h2' => ?_
        rw [h2'.2, h2'.1, h1'.1]

private theorem unpackFp128_isNaN_iff (x : BitVec 128) :
    (∃ sig, fpFormat128.unpackFp x = .nan sig) ↔ f128IsNaN x = true := by
  have hExp : (x.toNat >>> 112) &&& (1 <<< 15 - 1) = (f128Exp x).toNat := by
    have h1 : (1 <<< 15) - 1 = 2 ^ 15 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
    simp [f128Exp, BitVec.extractLsb'_toNat]
  have hMant : x.toNat &&& (1 <<< 112 - 1) = (f128Mant x).toNat := by
    have h1 : (1 <<< 112) - 1 = 2 ^ 112 - 1 := by decide
    rw [h1, Nat.and_two_pow_sub_one_eq_mod]
    simp [f128Mant, BitVec.extractLsb'_toNat]
  have hMax : 1 <<< 15 - 1 = 32767 := by decide
  have hExpMax : (0x7fff#15).toNat = 32767 := by decide
  have hMant0 : (0#112).toNat = 0 := by decide
  have hUnpack : fpFormat128.unpackFp x =
      if (f128Exp x).toNat == 32767 then
        if (f128Mant x).toNat == 0 then AsmCore.UnpackedFp.inf (x.toNat >>> (15 + 112) &&& 1 != 0)
        else AsmCore.UnpackedFp.nan (((f128Mant x).toNat >>> (112 - 1) &&& 1) == 0)
      else if (f128Exp x).toNat == 0 && (f128Mant x).toNat == 0 then
        AsmCore.UnpackedFp.zero (x.toNat >>> (15 + 112) &&& 1 != 0)
      else
        let uf := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite uf.1 uf.2.1 uf.2.2 := by
    unfold AsmCore.FpFormat.unpackFp AsmCore.FpFormat.unpackRaw AsmCore.FpFormat.maxExp
    change (if ((x.toNat >>> 112 &&& (1 <<< 15 - 1)) == (1 <<< 15 - 1)) then
        if ((x.toNat &&& (1 <<< 112 - 1)) == 0) then AsmCore.UnpackedFp.inf (x.toNat >>> (15 + 112) &&& 1 != 0)
        else AsmCore.UnpackedFp.nan (((x.toNat &&& (1 <<< 112 - 1)) >>> (112 - 1) &&& 1) == 0)
      else if ((x.toNat >>> 112 &&& (1 <<< 15 - 1)) == 0 && (x.toNat &&& (1 <<< 112 - 1)) == 0) then
        AsmCore.UnpackedFp.zero (x.toNat >>> (15 + 112) &&& 1 != 0)
      else
        let uf := fpFormat128.unpackFinite x.toNat
        AsmCore.UnpackedFp.finite uf.1 uf.2.1 uf.2.2) = _
    rw [hExp, hMant, hMax]
  rw [hUnpack]
  unfold f128IsNaN
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨sig, h⟩
    by_cases hE : (f128Exp x).toNat = 32767
    · by_cases hM : (f128Mant x).toNat = 0
      · simp only [hE, hM, ↓reduceIte] at h
        cases h
      · constructor
        · exact BitVec.eq_of_toNat_eq (by rw [hExpMax]; exact hE)
        · intro hc; apply hM; rw [hc, hMant0]
    · by_cases hZ : (f128Exp x).toNat = 0 ∧ (f128Mant x).toNat = 0
      · simp only [hZ.1, hZ.2, and_self, ↓reduceIte] at h
        cases h
      · simp only [hE, hZ, ↓reduceIte] at h
        cases h
  · rintro ⟨hE, hM⟩
    have hE' : (f128Exp x).toNat = 32767 := by rw [hE, hExpMax]
    have hM' : (f128Mant x).toNat ≠ 0 := fun hc => hM (BitVec.eq_of_toNat_eq (by rw [hc, hMant0]))
    simp only [hE', hM', ↓reduceIte]
    exact ⟨_, rfl⟩

private theorem f128IsNaN_of_unpack_nan {x : BitVec 128} {sig : Bool}
    (h : fpFormat128.unpackFp x = .nan sig) : f128IsNaN x = true :=
  (unpackFp128_isNaN_iff x).mp ⟨sig, h⟩

private theorem f128IsNaN_or_quietBit (x : BitVec 128) (h : f128IsNaN x = true) :
    f128IsNaN (x ||| BitVec.ofNat 128 (1 <<< 111)) = true := by
  unfold f128IsNaN f128Exp f128Mant at h ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h ⊢
  rcases h with ⟨hE, _⟩
  have hQ : (BitVec.ofNat 128 (1 <<< 111)).toNat = 2 ^ 111 := by decide
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [← hE]
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_or, hQ, Nat.shiftRight_eq_div_pow]
    apply Nat.eq_of_testBit_eq
    intro i
    have hne : 111 ≠ i + 112 := by omega
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_or, Nat.testBit_two_pow,
      hne, decide_false, Bool.or_false]
  · intro hc
    have hbit := congrArg (fun v : BitVec 112 => v.getLsbD 111) hc
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_zero] at hbit
    simp at hbit

private theorem f128IsNaN_f128Mul_of_nan_left (x y : BitVec 128)
    (hx : f128IsNaN x = true) :
    f128IsNaN (f128Mul x y) = true := by
  unfold f128Mul fpMulRN fpProcessNaNs2
  obtain ⟨sig, hux⟩ := (unpackFp128_isNaN_iff x).mpr hx
  rw [hux]
  cases sig
  · cases huy : fpFormat128.unpackFp y with
    | nan sb =>
      cases sb
      · exact hx
      · exact f128IsNaN_or_quietBit y (f128IsNaN_of_unpack_nan huy)
    | _ => exact hx
  · exact f128IsNaN_or_quietBit x hx

private theorem f128ResultEq_f128Mul_step {x x' y r : BitVec 128}
    (hx : F128ResultEq x x') (hr : F128ResultEq (f128Mul x' y) r) :
    F128ResultEq (f128Mul x y) r := by
  unfold F128ResultEq at hx hr ⊢
  by_cases hNan : f128IsNaN x = true
  · simp only [hNan, ↓reduceIte] at hx
    have hMul1 : f128IsNaN (f128Mul x y) = true := f128IsNaN_f128Mul_of_nan_left x y hNan
    have hMul2 : f128IsNaN (f128Mul x' y) = true := f128IsNaN_f128Mul_of_nan_left x' y hx
    simp only [hMul2, ↓reduceIte] at hr
    simp only [hMul1, ↓reduceIte]
    exact hr
  · simp only [hNan] at hx
    subst hx
    exact hr

private theorem pow2F128Bits_lo64 (biasedExp : BitVec 32) :
    (pow2F128Bits biasedExp).extractLsb' 0 64 = 0#64 := by
  unfold pow2F128Bits
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftRight_zero,
    Nat.zero_mod, Nat.or_zero, Nat.shiftLeft_eq]
  exact Nat.mul_mod_left _ _

private theorem scalbnlRel_std (x : BitVec 128) (n : BitVec 32) (r : BitVec 128)
    (h : ScalbnlRel (fun a b r => b.extractLsb' 0 64 = 0#64 → F128ResultEq (f128Mul a b) r) x n r) :
    F128ResultEq (scalbnlModelStd x n) r := by
  have hCPos : (0x7ffe000000000000#64 ++ 0#64 : BitVec 128).extractLsb' 0 64 = 0#64 := by decide
  have hCNeg : (0x0072000000000000#64 ++ 0#64 : BitVec 128).extractLsb' 0 64 = 0#64 := by decide
  unfold ScalbnlRel at h
  unfold scalbnlModelStd scalbnlModel
  dsimp only [scalbnlCPos, scalbnlCNeg] at h
  by_cases h1 : 16383 < n.toInt
  · simp only [h1, ↓reduceIte] at h ⊢
    refine Exists.elim h fun x1 h1' => ?_
    by_cases h2 : 16383 < (n - 16383#32).toInt
    · simp only [h2, ↓reduceIte] at h1' ⊢
      refine Exists.elim h1'.2 fun x2 h2' => ?_
      exact f128ResultEq_f128Mul_step
        (f128ResultEq_f128Mul_step (h1'.1 hCPos) (h2'.1 hCPos))
        (h2'.2 (pow2F128Bits_lo64 _))
    · simp only [h2, ↓reduceIte] at h1' ⊢
      exact f128ResultEq_f128Mul_step (h1'.1 hCPos) (h1'.2 (pow2F128Bits_lo64 _))
  · simp only [h1, ↓reduceIte] at h ⊢
    by_cases h2 : -16382 ≤ n.toInt
    · simp only [h2, ↓reduceIte] at h ⊢
      exact h (pow2F128Bits_lo64 _)
    · simp only [h2, ↓reduceIte] at h ⊢
      refine Exists.elim h fun x1 h1' => ?_
      by_cases h3 : -16382 ≤ (n + 16269#32).toInt
      · simp only [h3, ↓reduceIte] at h1' ⊢
        exact f128ResultEq_f128Mul_step (h1'.1 hCNeg) (h1'.2 (pow2F128Bits_lo64 _))
      · simp only [h3, ↓reduceIte] at h1' ⊢
        refine Exists.elim h1'.2 fun x2 h2' => ?_
        exact f128ResultEq_f128Mul_step
          (f128ResultEq_f128Mul_step (h1'.1 hCNeg) (h2'.1 hCNeg))
          (h2'.2 (pow2F128Bits_lo64 _))

/-! ### Machine Linking (`Arm64ExtSound` + `Arm64ProgLinked` → `AbiCallOk`) -/

private theorem scalbnl_ext_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {mulStack extStack : Nat}
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulRelSpec mulRel mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack)) :
    Arm64ExtSound onExit ctx (scalbnlExt pl mulRel) (scalbnlStackOf mulStack extStack) .sysv := by
  unfold scalbnlExt
  refine arm64ExtSound_withCall
    (arm64ExtSound_withCall
      (arm64ExtSound_empty (scalbnlSymAddr pl) scalbnl_ccTable (scalbnlStackOf mulStack extStack))
      (cc := aapcs64CallConv 0 0 2 1 false)
      (sig := { argLocs := [.v 0, .v 1], retLocs := [.v 0], stackNeed := mulStack, flavor := .sysv })
      rfl rfl ?_)
    (cc := aapcs64CallConv 0 0 1 1 false)
    (sig := { argLocs := [.v 0], retLocs := [.v 0], stackNeed := extStack, flavor := .sysv })
    rfl rfl ?_
  · refine abiCallOk_seam_fnSpecAt
      (cc := aapcs64CallConv 0 0 2 1 false) (stackNeed := mulStack)
      (v4Spec := scalbnlMulV4Spec mulRel) rfl (Nat.le_refl _) ?_ ?_ hMul
    · intro rb
      dsimp only [scalbnlMulRelSpec]
      sep_perm
    · intro rb rb'
      exact Entails.refl _
  · refine abiCallOk_seam_fnSpecAt
      (cc := aapcs64CallConv 0 0 1 1 false) (stackNeed := extStack)
      (v4Spec := scalbnlExtV4Spec) rfl (Nat.le_refl _) ?_ ?_ hExt
    · intro rb
      dsimp only [scalbnlExtenddftf2Spec]
      sep_perm
    · intro rb rb'
      exact Entails.refl _

private theorem scalbnl_prog_linked
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {mulStack extStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded scalbnlCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded scalbnlCanonAtom pl)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulRelSpec mulRel mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack)) :
    Arm64ProgLinked onExit ctx scalbnlProg (scalbnlExt pl mulRel)
      (scalbnlStackOf mulStack extStack) .sysv := by
  refine arm64ProgLinked_add (arm64ProgLinked_empty (scalbnl_ext_sound hMul hExt))
    (cc := scalbnl_cc) rfl ?_
  intro envCtx hSym _ hConv hCalls
  have hStackEq : scalbnlStackOf mulStack extStack scalbnlSym =
      scalbnl_hints.frameSize + Nat.max mulStack extStack := rfl
  rw [hStackEq]
  refine scalbnl_lowerSoundWith onExit pl ctx envCtx (Nat.max mulStack extStack)
    (fun d => scalbnlStackOf mulStack extStack d.sym) hCode hVen ?_ ?_ ?_
  · intro d hd
    have hMem : d ∈ scalbnl_hints.callees := hd
    simp only [scalbnl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact Nat.le_max_left mulStack extStack
    · exact Nat.le_max_right mulStack extStack
  · intro desc calleeCc sig spec hd hLk hSig hCall
    have hMem : desc ∈ scalbnl_hints.callees := hd
    simp only [scalbnl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · refine ⟨rfl, ?_⟩
      have hFn := hCalls 1 1 calleeCc sig spec hLk hSig hCall
      have hAddr : (scalbnlExt pl mulRel).symAddr 1 =
          pl.resolveTarget (.sym "__multf3" false) 0 := by
        change pl.symAddr "__multf3" = pl.symAddr "__multf3" + 0#64
        bv_omega
      rw [← hAddr]
      exact hFn
    · refine ⟨rfl, ?_⟩
      have hFn := hCalls 3 2 calleeCc sig spec hLk hSig hCall
      have hAddr : (scalbnlExt pl mulRel).symAddr 3 =
          pl.resolveTarget (.sym "__extenddftf2" false) 0 := by
        change pl.symAddr "__extenddftf2" = pl.symAddr "__extenddftf2" + 0#64
        bv_omega
      rw [← hAddr]
      exact hFn
  · intro desc hd
    have hMem : desc ∈ scalbnl_hints.dataRefs := hd
    simp only [scalbnl_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · rw [hSym]
      change pl.atomAddr scalbnlCst16Off10CanonId + 0#64 =
        pl.atomAddr scalbnlCst16Off10CanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]
    · rw [hSym]
      change pl.atomAddr scalbnlCst16Off0CanonId + 0#64 =
        pl.atomAddr scalbnlCst16Off0CanonId + 0#64 + 0#64
      rw [BitVec.add_zero, BitVec.add_zero]

private theorem roData_cst16Off0_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded scalbnlCst16Off0CanonAtom pl ⊢
      ptsTo (pl.atomAddr scalbnlCst16Off0CanonId) .discarded scalbnlCst16Off0CanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := scalbnlCst16Off0CanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr scalbnlCst16Off0CanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr scalbnlCst16Off0CanonId := BitVec.add_zero _
  have hTake : (scalbnlCst16Off0CanonAtom.bytes.drop 0).take 16 =
      scalbnlCst16Off0CanonAtom.bytes := by decide
  rw [hAdd, hTake] at h
  exact h

private theorem roData_cst16Off10_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded scalbnlCst16Off10CanonAtom pl ⊢
      ptsTo (pl.atomAddr scalbnlCst16Off10CanonId) .discarded scalbnlCst16Off10CanonAtom.bytes := by
  have h := RODataAtomLoaded.to_ptsTo_slice (atom := scalbnlCst16Off10CanonAtom) (pl := pl)
    (off := 0) (len := 16) rfl (by decide) (by decide)
  have hAdd : pl.atomAddr scalbnlCst16Off10CanonAtom.id + BitVec.ofNat 64 0 =
      pl.atomAddr scalbnlCst16Off10CanonId := BitVec.add_zero _
  have hTake : (scalbnlCst16Off10CanonAtom.bytes.drop 0).take 16 =
      scalbnlCst16Off10CanonAtom.bytes := by decide
  rw [hAdd, hTake] at h
  exact h

private theorem scalbnl_of_callees_rel_canon_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {mulStack extStack : Nat}
    (hCode : ctx ⊢ CodeAtomLoaded scalbnlCanonAtom pl)
    (hRo0 : ctx ⊢ RODataAtomLoaded scalbnlCst16Off0CanonAtom pl)
    (hRo10 : ctx ⊢ RODataAtomLoaded scalbnlCst16Off10CanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded scalbnlCanonAtom pl)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulRelSpec mulRel mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr scalbnlCanonAtom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.x 0, .v 0], retLocs := [.v 0],
          stackNeed := scalbnlStackNeed mulStack extStack, flavor := .sysv }
        (scalbnlV4Spec mulRel)) := by
  have hLinked := scalbnl_prog_linked hCode hVen hMul hExt
  exact fnSpecAt_of_wpProgCall_ctx (tp := 0#64) (sym := scalbnlSym) (ccId := 0)
    (cc := scalbnl_cc)
    (sig := { argLocs := [.x 0, .v 0], retLocs := [.v 0],
              stackNeed := scalbnlStackNeed mulStack extStack, flavor := .sysv })
    (spec := scalbnlV4Spec mulRel) hLinked rfl rfl fun args => by
      dsimp only [scalbnlV4Spec]
      refine Entails.trans (by sep_perm : (ctx ∗ ⌜∃ n64 x, args = [.int .w64 n64, .v128 x]⌝) ⊢
        (⌜∃ n64 x, args = [.int .w64 n64, .v128 x]⌝ ∗ ctx)) ?_
      refine sep_pure_left_elim fun ⟨n64, x, hArgs⟩ => ?_
      subst hArgs
      have hRoPair : ctx ⊢
          (ptsTo (pl.atomAddr scalbnlCst16Off0CanonId) .discarded scalbnlCst16Off0CanonAtom.bytes ∗
           ptsTo (pl.atomAddr scalbnlCst16Off10CanonId) .discarded scalbnlCst16Off10CanonAtom.bytes) := by
        refine Entails.trans (Entails.of_eq (pers_dup ctx)) ?_
        exact sepConj_mono (Entails.trans hRo0 (roData_cst16Off0_ptsTo pl))
          (Entails.trans hRo10 (roData_cst16Off10_ptsTo pl))
      exact Entails.trans hRoPair (scalbnl_wp onExit pl mulRel n64 x)

private theorem scalbnl_of_callees_rel_codeAtom_fnSpecAt
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (rodata : ScalbnlRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulRelSpec mulRel mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (V4CallSpec.toCallSpec
        { argLocs := [.x 0, .v 0], retLocs := [.v 0],
          stackNeed := scalbnlStackNeed mulStack extStack, flavor := .sysv }
        (scalbnlV4Spec mulRel)) := by
  unfold ScalbnlRodataBundle.matchesScalbnl ScalbnlRodataBundle.matchesRodata at hMatch
  simp only [Bool.and_eq_true] at hMatch
  rcases hMatch with ⟨hCodeMatch, hRo0Match, hRo10Match⟩
  let idMap := rodata.idMap atom.id
  let pl' := remapAtomPlacement idMap pl
  have hCode' : ctx ⊢ CodeAtomLoaded scalbnlCanonAtom pl' :=
    Entails.trans hcode (codeAtomLoaded_of_matchesCodeAtomTemplate hCodeMatch)
  have hRo0' : ctx ⊢ RODataAtomLoaded scalbnlCst16Off0CanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Off0 pl := by
      unfold ScalbnlRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hRo0Match))
  have hRo10' : ctx ⊢ RODataAtomLoaded scalbnlCst16Off10CanonAtom pl' := by
    have hProj : rodata.loaded pl ⊢ RODataAtomLoaded rodata.cst16Off10 pl := by
      unfold ScalbnlRodataBundle.loaded; sep_perm
    exact Entails.trans hrodata (Entails.trans hProj
      (roDataAtomLoaded_of_matchesRODataAtomTemplate hRo10Match))
  have hIdCode : idMap scalbnlCanonAtom.id = atom.id := by
    change idMap scalbnlAtomId = atom.id
    simp [idMap, ScalbnlRodataBundle.idMap]
  have hVen' : ctx ⊢ AtomVeneersLoaded scalbnlCanonAtom pl' := by
    refine Entails.trans (by sep_perm : ctx ⊢ emp) (atomVeneersLoaded_of_noVeneers fun off => ?_)
    change pl.veneerAt (idMap scalbnlCanonAtom.id) off = none
    rw [hIdCode]
    exact hven off
  have hCanon := scalbnl_of_callees_rel_canon_fnSpecAt (pl := pl') hCode' hRo0' hRo10' hVen' hMul hExt
  have hAddr : pl'.atomAddr scalbnlCanonAtom.id = pl.atomAddr atom.id := by
    change pl.atomAddr (idMap scalbnlCanonAtom.id) = pl.atomAddr atom.id
    rw [hIdCode]
  rw [hAddr] at hCanon
  exact hCanon

private theorem scalbnl_of_callees_post_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (rodata : ScalbnlRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    {mulRel : BitVec 128 → BitVec 128 → BitVec 128 → Prop}
    {postRel : BitVec 128 → BitVec 32 → BitVec 128 → Prop}
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulRelSpec mulRel mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true)
    (hPost : ∀ x n r, ScalbnlRel mulRel x n r → postRel x n r) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      { stackNeed := scalbnlStackNeed mulStack extStack
        pre := fun _ => emp
        post := fun rb rb' => ⌜postRel rb.simd.v0 (BitVec.truncate 32 rb.x0) rb'.simd.v0⌝ }
      .sysv := by
  have hFn := scalbnl_of_callees_rel_codeAtom_fnSpecAt atom rodata hcode hrodata hven
    mulStack extStack hMul hExt hMatch
  refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun rb => ?_) (fun rb rb' _ => ?_) hFn
  · change emp ⊢ ⌜∃ n64 x, [Val.int .w64 rb.x0, Val.v128 rb.simd.v0] = [Val.int .w64 n64, Val.v128 x]⌝
    exact pure_intro ⟨rb.x0, rb.simd.v0, rfl⟩
  · change ⌜ScalbnlRel mulRel rb.simd.v0 (BitVec.truncate 32 rb.x0) rb'.simd.v0⌝ ⊢
      ⌜postRel rb.simd.v0 (BitVec.truncate 32 rb.x0) rb'.simd.v0⌝
    exact Entails.trans (by sep_perm : ⌜_⌝ ⊢ (⌜_⌝ ∗ emp))
      (sep_pure_left_elim fun h => pure_intro (hPost _ _ _ h))

end Internal

public section

/-- Parametric `scalbnl` verification for an arbitrary functional `__multf3` model `mulFn`
    (`scalbnlModel mulFn`), over caller-supplied `CodeAtom` and `ScalbnlRodataBundle`. -/
theorem scalbnl_of_callees_fn_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (rodata : ScalbnlRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulFnSpec mulFn mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (scalbnlSpecOf mulFn (scalbnlStackNeed mulStack extStack)) .sysv :=
  scalbnl_of_callees_post_codeAtom_ok atom rodata hcode hrodata hven mulStack extStack
    hMul hExt hMatch (scalbnlRel_fn mulFn)

/-- Symbol-addressed wrapper for `scalbnl_of_callees_fn_codeAtom_ok`. -/
theorem scalbnl_of_callees_fn_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (rodata : ScalbnlRodataBundle)
    (hsym : pl.symAddr "scalbnl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (mulFn : BitVec 128 → BitVec 128 → BitVec 128)
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulFnSpec mulFn mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "scalbnl") ctx
      (scalbnlSpecOf mulFn (scalbnlStackNeed mulStack extStack)) .sysv := by
  rw [hsym]
  exact scalbnl_of_callees_fn_codeAtom_ok atom rodata hcode hrodata hven mulFn mulStack extStack
    hMul hExt hMatch

/-- Standard IEEE-754 `F128ResultEq`-compatible `scalbnl` verification (`scalbnlModelStd`),
    parameterized over caller-provided `AbiCallOk` contracts for `__multf3` and `__extenddftf2`. -/
theorem scalbnl_of_callees_codeAtom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (rodata : ScalbnlRodataBundle)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulSpec mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (scalbnlSpec (scalbnlStackNeed mulStack extStack)) .sysv :=
  scalbnl_of_callees_post_codeAtom_ok atom rodata hcode hrodata hven mulStack extStack
    hMul hExt hMatch scalbnlRel_std

/-- Symbol-addressed wrapper for `scalbnl_of_callees_codeAtom_ok`. -/
theorem scalbnl_of_callees_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (rodata : ScalbnlRodataBundle)
    (hsym : pl.symAddr "scalbnl" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hrodata : ctx ⊢ rodata.loaded pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (mulStack extStack : Nat)
    (hMul : AbiCallOk onExit (pl.symAddr "__multf3") ctx (scalbnlMulSpec mulStack))
    (hExt : AbiCallOk onExit (pl.symAddr "__extenddftf2") ctx (scalbnlExtenddftf2Spec extStack))
    (hMatch : rodata.matchesScalbnl atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "scalbnl") ctx
      (scalbnlSpec (scalbnlStackNeed mulStack extStack)) .sysv := by
  rw [hsym]
  exact scalbnl_of_callees_codeAtom_ok atom rodata hcode hrodata hven mulStack extStack
    hMul hExt hMatch

end

end VerifiedLibraries.Musl.Math
